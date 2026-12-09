"""Scan Lean sources for prohibited declarations and commands."""
import re
from pathlib import Path
root = Path(__file__).resolve().parent.parent

def strip_comments_and_strings(s):
    out, i, depth = [], 0, 0
    while i < len(s):
        if depth:
            if s.startswith('/-', i):
                depth += 1; i += 2
            elif s.startswith('-/', i):
                depth -= 1; i += 2
            else:
                out.append('\n' if s[i] == '\n' else ' '); i += 1
        elif s.startswith('/-', i):
            depth = 1; out.append(' '); i += 2
        elif s.startswith('--', i):
            j = s.find('\n', i)
            i = len(s) if j < 0 else j
        elif s[i] == '"':
            out.append(' '); i += 1
            while i < len(s):
                if s[i] == '\\':
                    i += 2
                elif s[i] == '"':
                    i += 1; break
                else:
                    if s[i] == '\n': out.append('\n')
                    i += 1
        else:
            out.append(s[i]); i += 1
    if depth:
        raise ValueError('unclosed comment')
    return ''.join(out)

sources = sorted(root.glob('*.lean')) + sorted((root/'MMN').rglob('*.lean')) + sorted((root/'Verification').glob('*.lean'))
for path in sources:
    code = strip_comments_and_strings(path.read_text(encoding='utf-8-sig'))
    bad = re.search(r'\b(?:sorry|admit|sorryAx|native_decide|implemented_by|extern)\b|(?m:^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|constant|unsafe)\b)', code)
    if not bad:
        bad = re.search(r'\b(?:debug\.skipKernelTC|Lean\.trustCompiler|addDeclUnchecked)\b|(?m:^\s*partial\s+def\b)', code)
    if bad:
        raise SystemExit(f'Trust-bypass token in {path.relative_to(root)}: {bad.group().strip()}')
print(f'Static trust-bypass scan: {len(sources)} source files passed')
