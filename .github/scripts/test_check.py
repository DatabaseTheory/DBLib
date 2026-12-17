"""Checks of source discovery, Lake diagnostics and compiled module metadata."""

from contextlib import chdir, redirect_stdout
from io import StringIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check


class ContributionTests(unittest.TestCase):
    def test_unimported_module(self):
        with TemporaryDirectory() as tmp, chdir(tmp):
            Path("DBLib/Foo").mkdir(parents=True)
            Path("DBLib/Foo/Unused.lean").touch()
            self.assertEqual(check.modules(), ["DBLib.Foo.Unused"])

    def test_header(self):
        header = Path("Tests/CheckLibrary.lean").read_text(encoding="utf-8")
        self.assertRegex(header, check.HEADER)
        for invalid in ["\n" + header, header.replace("Authors:", "Author:"),
                        header.replace("module\n", "import Lean\nmodule\n", 1)]:
            self.assertNotRegex(invalid, check.HEADER)

    def run_shake(self, status, output):
        result = subprocess.CompletedProcess([], status, output, "")
        with patch("subprocess.run", return_value=result), redirect_stdout(StringIO()) as log:
            check.shake(["DBLib.A"])
            return log.getvalue()

    def test_suggestions_are_advisory(self):
        self.assertEqual(self.run_shake(0, ""), "")
        msg = "DBLib/A.lean:3:1: warning: unused import\n"
        self.assertIn("::warning file=DBLib/A.lean,line=3::", self.run_shake(1, msg))

    def test_shake_failure_even_with_other_suggestions(self):
        msg = "DBLib/A.lean:3:1: warning: unused import\n"
        for status, output in [(1, ""), (0, "parse errors in file\n"),
                               (1, msg + "error: failed to find source file for DBLib.B\n")]:
            with self.assertRaises(SystemExit):
                self.run_shake(status, output)

    @patch("subprocess.check_output")
    def test_import_comparison_keeps_renamed_baseline(self, output):
        output.side_effect = [
            ":100644 100644 abc def R090\0Old.lean\0New.lean\0"
            ":000000 100644 000 ghi A\0Added.lean\0",
            "module\nimport all X\n", "Local.lean\0",
        ]
        self.assertEqual(list(check.changed_sources("HEAD")), [
            {"path": "New.lean", "previous": "module\nimport all X\n"},
            {"path": "Added.lean", "previous": ""},
            {"path": "Local.lean", "previous": ""},
        ])
        self.assertEqual(output.call_args_list[1].args[0], ["git", "cat-file", "blob", "abc"])

    @unittest.skipUnless(os.getenv("LEAN_PATH"), "run under lake env for the Lean fixture")
    def test_only_new_import_all_directives_warn(self):
        with TemporaryDirectory() as tmp:
            changed = Path(tmp, "Changed.lean")
            changed.write_text("module\n-- import all Fake\nimport all Kept\n"
                               "import /- private -/ all Changed\n"
                               "def text := \"import all Fake\"\n")
            added = Path(tmp, "New,File.lean")
            added.write_text("module\nmeta import all Other\n")
            changes = [
                {"path": str(changed), "previous": "module\nimport Changed\nimport all Kept\n"},
                {"path": str(added), "previous": ""},
            ]
            with patch("check.changed_sources", return_value=changes), redirect_stdout(StringIO()) as log:
                check.review_import_all("HEAD")
            self.assertEqual(log.getvalue().count("::warning "), 2, log.getvalue())
            self.assertIn("Changed.lean,line=4::", log.getvalue())
            self.assertIn("New%2CFile.lean,line=2::", log.getvalue())

    @unittest.skipUnless(os.getenv("LEAN_PATH"), "run under lake env for the Lean fixture")
    def test_compiled_modules(self):
        # Both parents share A. Lean generates D.toC and D.z, whereas D.w needs a docstring.
        checker = Path("Tests/CheckLibrary.lean").resolve()
        overview = "/-!\nTest the contribution checks.\n\nKey declarations:\n\n* `D`\n-/\n"
        with TemporaryDirectory() as tmp, chdir(tmp):
            Path("Parent.lean").write_text("module\nimport Mathlib.Init\n" + overview + """
public section
/-- Base. -/
structure A where
  /-- Common field. -/
  x : Nat
/-- Left. -/
structure B extends A where
  /-- Left field. -/
  y : Nat
/-- Right. -/
structure C extends A where
  /-- Right field. -/
  z : Nat
/-- Combined. -/
structure D extends B, C where
  w : Nat
end
""")
            # A private import enables the parent's linters but does not propagate.
            Path("Client.lean").write_text("module\nimport Parent\n" + overview +
                                           "private axiom extra : False\n")
            env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
            for name in ["Parent", "Client"]:
                subprocess.run(["lean", "-o", name + ".olean", name + ".lean"], env=env, check=True)
            result = subprocess.run(["lean", "--run", checker, "Parent", "Client"],
                                    env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("missing docstring for D.w", result.stderr)
            self.assertEqual(result.stderr.count("missing docstring"), 1, result.stderr)
            self.assertIn("Client does not import Mathlib.Init", result.stderr)
            self.assertNotIn("Parent does not import Mathlib.Init", result.stderr)
            self.assertIn("extra depends on forbidden axiom", result.stderr)
