"""Offline regression checks for coordinated dependency updates."""

from contextlib import chdir, redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import toolchain as tc


class ToolchainTests(unittest.TestCase):
    def test_release_order(self):
        tags = ["v4.9.2", "v4.10.0-rc9", "v4.10.0-rc10", "v4.10.0", "v4.10.1-rc1"]
        self.assertEqual(sorted(reversed(tags), key=tc.version), tags)

    @patch("subprocess.check_output")
    def test_annotated_tag(self, output):
        output.return_value = (
            "abc refs/tags/v4.9.0\ndef refs/tags/v4.9.0^{}\n"
            "ghi refs/tags/v4.9.0-nightly\njkl refs/tags/v4.10.0-rc1\n"
        )
        self.assertEqual(tc.releases(tc.DOCGEN), {"v4.9.0": "def", "v4.10.0-rc1": "jkl"})

    @patch("toolchain.current")
    @patch("toolchain.releases")
    def test_only_newer_common_releases(self, releases, current):
        releases.return_value = {"v4.10.0-rc1": 1}
        current.return_value = "v4.9.0"
        self.assertEqual(tc.discover(), "v4.10.0-rc1")
        for current.return_value in ["v4.10.0-rc1", "v4.10.0"]:
            self.assertEqual(tc.discover(), "")

    @patch("sys.argv", ["toolchain.py", "discover"])
    @patch("toolchain.current", return_value="v4.9.0")
    @patch("toolchain.releases")
    def test_pending_tags(self, releases, current):
        newest = "v4.10.0"
        for missing, intermediate in [
            (["Mathlib"], False), (["doc-gen4"], True), (["Mathlib", "doc-gen4"], False)
        ]:
            with self.subTest(missing=missing), TemporaryDirectory() as tmp:
                common = {current.return_value: 1}
                if intermediate:
                    common["v4.10.0-rc1"] = 2
                all_tags = {**common, newest: 3}
                releases.side_effect = [
                    all_tags,
                    common if "Mathlib" in missing else all_tags,
                    common if "doc-gen4" in missing else all_tags,
                ]
                summary = Path(tmp) / "summary"
                stdout, stderr = StringIO(), StringIO()
                with patch.dict("os.environ", GITHUB_STEP_SUMMARY=str(summary)):
                    with redirect_stdout(stdout), redirect_stderr(stderr):
                        tc.main()
                self.assertEqual(stdout.getvalue(), "v4.10.0-rc1\n" if intermediate else "")
                self.assertIn(newest, stderr.getvalue())
                for name in ["Mathlib", "doc-gen4"]:
                    self.assertEqual(name in stderr.getvalue(), name in missing)
                self.assertEqual(summary.read_text(), stderr.getvalue())

    @patch("subprocess.run")
    def test_prepare_and_verify(self, lake):
        with TemporaryDirectory() as tmp, chdir(tmp):
            tc.DOCS.mkdir(parents=True)
            tc.TOOLCHAIN.write_text("leanprover/lean4:v4.9.0\n")
            for directory, package in [(tc.ROOT, "mathlib"), (tc.DOCS, "doc-gen4")]:
                (directory / "lakefile.toml").write_text(
                    f'[[require]]\nname = "{package}"\nrev = "old"\n'
                )
            tag = "v4.10.0-rc1"
            tc.prepare(tag, "doc")
            self.assertEqual(tc.current(), tag)
            self.assertEqual([c.kwargs["cwd"] for c in lake.call_args_list], [tc.ROOT, tc.DOCS])
            math = {"name": "mathlib", "type": "git", "inputRev": tag, "rev": "math"}
            doc = {"name": "«doc-gen4»", "type": "git", "inputRev": "doc", "rev": "doc"}
            (tc.ROOT / "lake-manifest.json").write_text(json.dumps({"packages": [math]}))
            lock = tc.DOCS / "lake-manifest.json"
            lock.write_text(json.dumps({"packages": [math, doc]}))
            tc.verify(tag, "math", "doc")
            with self.assertRaisesRegex(ValueError, "doc-gen4"):
                tc.verify(tag, "math", "wrong")
            lock.write_text(json.dumps({"packages": [doc]}))
            with self.assertRaisesRegex(ValueError, "mathlib"):
                tc.verify(tag, "math", "doc")

    @patch("subprocess.check_output")
    @patch("subprocess.run")
    def test_targeted_cache(self, lake, sources):
        with TemporaryDirectory() as tmp, chdir(tmp):
            Path("DBLib").mkdir()
            path = Path("DBLib/A.lean")
            path.write_text("import DBLib.B\n/-! Example\nimport Mathlib\n-/\n")
            local = Path("DBLib/B.lean").resolve()
            sources.side_effect = ["src\n", f"{local}\n"]
            tc.cache()
            lake.assert_not_called()
            Path("Tests").mkdir()
            Path("Tests/C.lean").write_text("public import Mathlib.X\nimport Mathlib.X\n")
            dep = Path(".lake/packages/mathlib/Mathlib/X.lean").resolve()
            sources.side_effect = ["src\n", f"{local}\n", f"{dep}\n{dep}\n"]
            tc.cache()
            self.assertEqual(sources.call_args_list[1].args[0], ["lean", "--src-deps", path])
            lake.assert_called_once_with(["lake", "exe", "cache", "get", "Mathlib.X"], check=True)
