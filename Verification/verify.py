"""Reproduce the four-result audit on the pinned toolchain (Python 3.8+)."""
import argparse
import datetime
import json
import hashlib
import shutil
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
V = ROOT / "Verification"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true", help="static checks only; never writes PASS.txt")
    parser.add_argument("--fresh", action="store_true", help="discard only this project's .lake/build before compiling")
    parser.add_argument("--mathlib-cache", action="store_true", help="fetch Mathlib build artifacts before compilation")
    args = parser.parse_args()
    timestamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S-%f")
    logs = V / "LocalLogs" / timestamp
    logs.mkdir(parents=True, exist_ok=False)
    print(f"Logs: {logs}", flush=True)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    manifest_path = ROOT / "lake-manifest.json"
    manifest_bytes = manifest_path.read_bytes()
    manifest = json.loads(manifest_bytes)
    manifest_digest = hashlib.sha256(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    if manifest_digest != "9b534ce36086a315fc9593d50728c4187c0e0f872372fccc145dff91dc184f3b":
        raise SystemExit("Dependency manifest differs from the reviewed lock")
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if pin != "leanprover/lean4:v4.34.1":
        raise SystemExit(f"Unexpected toolchain: {pin}")
    mathlib = next(x for x in manifest["packages"] if x["name"] == "mathlib")
    if mathlib["rev"] != "d13f23b723b8a846827a245b89c10fc7d3f11612":
        raise SystemExit("Mathlib manifest pin differs from reviewed revision")

    def source_fingerprint():
        paths = [ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json",
                 *ROOT.glob("*.lean"), *(ROOT / "MMN").rglob("*.lean"),
                 *(ROOT / "Verification").glob("*.py"), *(ROOT / "Verification").glob("*.lean"), V / "statement_lock.json"]
        return {str(x.relative_to(ROOT)): hashlib.sha256(x.read_bytes()).hexdigest()
                for x in sorted(paths)}

    original = source_fingerprint()
    (logs / "source-hashes.json").write_text(json.dumps(original, indent=2) + "\n", encoding="utf-8")

    stages = []
    def record_stage(stage, argv, rc, error=None):
        stages.append({"stage": stage, "command": list(map(str, argv)), "exit_code": rc, "error": error})
        (logs / "exit-codes.json").write_text(json.dumps(stages, indent=2) + "\n", encoding="utf-8")

    def run(stage, argv, cwd=ROOT, quiet=False):
        path = logs / (stage + ".log")
        print(f"[{stage}] {' '.join(map(str, argv))}", flush=True)
        try:
            with path.open("wb") as out, subprocess.Popen(
                list(map(str, argv)), cwd=cwd, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT
            ) as proc:
                for chunk in iter(proc.stdout.readline, b""):
                    out.write(chunk)
                    out.flush()
                    if not quiet:
                        print(chunk.decode("utf-8", errors="replace").rstrip("\r\n"), flush=True)
                rc = proc.wait()
        except OSError as e:
            record_stage(stage, argv, None, str(e))
            raise SystemExit(f"{stage}: {e}; logs: {logs}") from e
        record_stage(stage, argv, rc)
        if rc:
            raise SystemExit(f"{stage} failed with exit code {rc}; see {path}")
        return path

    def check_deps(require_present, phase):
        for pkg in manifest["packages"]:
            if pkg.get("type") != "git":
                continue
            path = ROOT / manifest["packagesDir"] / pkg["name"]
            if not path.exists() and not require_present:
                continue
            if not path.is_dir():
                raise SystemExit(f"Missing dependency checkout: {path}")
            rev = run(phase + "-dep-" + pkg["name"] + "-rev", ["git", "rev-parse", "HEAD"], cwd=path, quiet=True)
            if rev.read_text(encoding="utf-8").strip() != pkg["rev"]:
                raise SystemExit(f"Dependency revision mismatch: {pkg['name']}")
            dirty = run(phase + "-dep-" + pkg["name"] + "-status", ["git", "status", "--porcelain", "--untracked-files=no"], cwd=path, quiet=True)
            if dirty.read_bytes().strip():
                raise SystemExit(f"Dependency has tracked modifications: {pkg['name']}")
        if manifest_path.read_bytes() != manifest_bytes:
            raise SystemExit("Lake manifest changed; restore the reviewed pins")

    for script in ("check_statements.py", "check_source.py", "check_imports.py"):
        run(script.removesuffix(".py") if hasattr(str, "removesuffix") else script[:-3], [sys.executable, V / script])
    run("audit-parser-tests", [sys.executable, V / "test_audit.py"])
    if args.preflight:
        print("Static preflight passed. No Lean build or axiom audit was performed.")
        return
    ver = run("lean-version", ["lean", "--version"])
    if not re.search(rb"\bversion 4\.34\.1(?:[, )]|$)", ver.read_bytes()):
        raise SystemExit("Wrong Lean executable version; use the pinned Elan toolchain")
    lake_ver = run("lake-version", ["lake", "--version"])
    if not (re.search(rb"\bLake version 5\.0\.0(?:[-+, )]|$)", lake_ver.read_bytes()) and
            re.search(rb"\bLean version 4\.34\.1(?:[, )]|$)", lake_ver.read_bytes())):
        raise SystemExit("Lake is not reporting the reviewed Lean version")
    check_deps(False, "pre")
    if args.mathlib_cache:
        run("mathlib-cache", ["lake", "exe", "cache", "get"])
    if args.fresh:
        local_build = ROOT / ".lake" / "build"
        if local_build.is_symlink() or local_build.parent.is_symlink():
            raise SystemExit("Refusing to remove a symlinked project build directory")
        if local_build.exists():
            shutil.rmtree(local_build)
    # Both roots are included: MMN.Results is the compatibility import.
    run("core-build", ["lake", "build", "+MMN", "+MMN.Results"])
    audit = "CoreAudit.lean"
    check_deps(True, "post-build")
    env_ver = run("lake-env-lean-version", ["lake", "env", "lean", "--version"])
    if not re.search(rb"\bversion 4\.34\.1(?:[, )]|$)", env_ver.read_bytes()):
        raise SystemExit("Lake environment selected a different Lean version")
    run("specifications", ["lake", "env", "lean", "Verification/Specifications.lean"])
    log = run("core-audit", ["lake", "env", "lean", audit])
    run("core-axiom-check", [sys.executable, V / "check_axioms.py", audit, log])
    check_deps(True, "final")
    if source_fingerprint() != original:
        raise SystemExit("Project sources or verification scripts changed during the run")
    for script in ("check_statements.py", "check_source.py", "check_imports.py"):
        run("final-" + script[:-3], [sys.executable, V / script])
    (logs / "PASS.txt").write_text(
        "The pinned Lean build, specification checks and specified axiom audits passed.\n",
        encoding="utf-8")
    print(f"Requested checks passed. Logs: {logs}")


if __name__ == "__main__":
    main()
