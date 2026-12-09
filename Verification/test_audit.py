"""Regression tests for axiom-log parsing."""
import tempfile
import unittest
from pathlib import Path
from check_axioms import validate, read_log


SOURCE = "#print axioms MMN.foo\n#print axioms MMN.bar\n"
GOOD = "'MMN.foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n'MMN.bar' does not depend on any axioms\n"


class AuditTests(unittest.TestCase):
    def test_allowed(self):
        self.assertEqual(validate(SOURCE, GOOD), 2)

    def test_empty_axioms(self):
        self.assertEqual(validate(SOURCE, GOOD.replace("[propext, Classical.choice, Quot.sound]", "[]")), 2)

    def test_multiline(self):
        self.assertEqual(validate(SOURCE, GOOD.replace("Classical.choice,", "Classical.choice,\n  ")), 2)

    def test_missing(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.splitlines()[0])

    def test_duplicate_log_entry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD + GOOD)

    def test_duplicate_source_entry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE + SOURCE, GOOD)

    def test_extra(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD + "'MMN.baz' does not depend on any axioms\n")

    def test_sorry(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.replace("Quot.sound", "sorryAx"))

    def test_custom_axiom(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.replace("Quot.sound", "MMN.unproven"))

    def test_native_axiom(self):
        with self.assertRaises(ValueError):
            validate(SOURCE, GOOD.replace("Quot.sound", "MMN._native"))

    def test_encodings(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "log"
            for enc in ("utf-8", "utf-8-sig", "utf-16"):
                path.write_bytes(GOOD.encode(enc))
                self.assertEqual(validate(SOURCE, read_log(path)), 2)

    def test_ansi(self):
        self.assertEqual(validate(SOURCE, "\x1b[32m" + GOOD + "\x1b[0m"), 2)


if __name__ == "__main__":
    unittest.main()
