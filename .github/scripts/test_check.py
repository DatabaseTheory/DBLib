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


def compile_fixture(tmp, *names):
    """Compile the fixture in dependency order and put it first on the import path."""
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
    for name in names:
        subprocess.run(["lean", "-o", name + ".olean", name + ".lean"], env=env, check=True)
    return env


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
            # Leave this dependency off the list of modules checked below.
            Path("Dependency.lean").write_text("""module
/-- Forbidden axiom outside the checked modules. -/
public axiom externalAxiom : False
/- Keep the dependency behind a private helper. -/
private theorem hiddenStep : False := externalAxiom
/-- An ordinary import hides this proof. -/
public theorem exportedStep : False := hiddenStep
""")
            # A private import enables the parent's linters but does not propagate.
            Path("Client.lean").write_text("module\nimport Parent\nimport Dependency\n" + overview + """
private axiom extra : False
/-- Only this proof uses the imported axiom. -/
public theorem clientResult : False := exportedStep
/-- An unrelated proof in the same environment. -/
public theorem independentResult : True := True.intro
""")
            env = compile_fixture(tmp, "Parent", "Dependency", "Client")
            result = subprocess.run(["lean", "--run", checker, "Parent", "Client"],
                                    env=env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("missing docstring for D.w", result.stderr)
            self.assertEqual(result.stderr.count("missing docstring"), 1, result.stderr)
            self.assertIn("Client does not import Mathlib.Init", result.stderr)
            self.assertNotIn("Parent does not import Mathlib.Init", result.stderr)
            self.assertIn("extra depends on forbidden axiom", result.stderr)
            self.assertIn("Client: clientResult depends on forbidden axiom externalAxiom",
                          result.stderr.splitlines())
            self.assertNotIn("independentResult depends on forbidden axiom", result.stderr)

    @unittest.skipUnless(os.getenv("LEAN_PATH"), "run under lake env for the Lean fixture")
    def test_private_test_proofs(self):
        checker = Path("Tests/CheckLibrary.lean").resolve()
        with TemporaryDirectory() as tmp, chdir(tmp):
            Path("Library.lean").write_text("""module
import Mathlib.Init
/-!
Provide a library with no forbidden axioms.

Key declarations:

* `result`
-/
/-- A proof with no dependencies on the client. -/
public theorem result : True := True.intro
""")
            Path("Witness.lean").write_text("""module
import Library
private axiom extra : False
/- Select just one proof from this module. -/
private theorem good : True := result
private theorem bad : False := extra
""")
            env = compile_fixture(tmp, "Library", "Witness")
            cmd = ["lean", "--run", checker, "Library", "--test-proofs"]
            for proof, message in [("good", ""), ("bad", "bad depends on forbidden axiom"),
                                   ("absent", "missing declaration")]:
                with self.subTest(proof=proof):
                    result = subprocess.run([*cmd, f"Witness:{proof}"], env=env,
                                            text=True, capture_output=True)
                    self.assertEqual(result.returncode, 1 if message else 0, result.stderr)
                    if message:
                        self.assertIn(message, result.stderr)

    @unittest.skipUnless(os.getenv("LEAN_PATH"), "run under lake env for the Lean fixture")
    def test_proof_cannot_mask_an_axiom_in_another_module(self):
        checker = Path("Tests/CheckLibrary.lean").resolve()
        header = """module
import Mathlib.Init
/-!
Declare the same proposition in independent modules.

Key declarations:

* `Sample.x`
-/
/-- A shared name, with different dependencies. -/
"""
        with TemporaryDirectory() as tmp, chdir(tmp):
            Path("Library.lean").write_text(header + "public axiom Sample.x : True\n")
            Path("Witness.lean").write_text(header + """
public theorem Sample.x : True := True.intro
/- This client proof is independent of the library. -/
private theorem good : True := Sample.x
""")
            # The collision can also happen inside one module's private imports.
            Path("Bridge.lean").write_text("module\nimport Witness\n")
            Path("Foreign.lean").write_text("module\npublic axiom Sample.bad : True\n")
            Path("UsesBad.lean").write_text("module\nimport Foreign\n"
                                             "public theorem Sample.x : True := Sample.bad\n")
            Path("Indirect.lean").write_text("module\nimport UsesBad\n"
                                              "public theorem Sample.y : True := Sample.x\n")
            Path("Deep.lean").write_text("""module
import Mathlib.Init
import Indirect
import Bridge
/-!
The proof uses the version of Sample.x from UsesBad.

Key declarations:

* `Sample.z`
-/
/-- Reach the forbidden axiom through two theorems. -/
public theorem Sample.z : True := Sample.y
""")
            env = compile_fixture(tmp, "Library", "Witness", "Bridge", "Foreign",
                                  "UsesBad", "Indirect", "Deep")
            for args in [["Library", "--test-proofs", "Witness:good"],
                         ["Library", "Witness"], ["Witness", "Library"]]:
                with self.subTest(args=args):
                    result = subprocess.run(["lean", "--run", checker, *args], env=env,
                                            text=True, capture_output=True)
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn("Library: Sample.x depends on forbidden axiom Sample.x",
                                  result.stderr.splitlines())
                    self.assertEqual(result.stderr.count("depends on forbidden axiom"), 1,
                                     result.stderr)
            result = subprocess.run(["lean", "--run", checker, "Deep"], env=env,
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("Deep: Sample.z depends on forbidden axiom Sample.bad",
                          result.stderr.splitlines())
