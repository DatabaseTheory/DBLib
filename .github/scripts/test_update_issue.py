"""Offline tests for the dependency upgrade issue workflow."""

from contextlib import redirect_stdout
from io import StringIO
import json
import subprocess
import unittest
from unittest.mock import patch

import update_issue


TAG = "v4.38.0-rc1"
ENDPOINT = "repos/DatabaseTheory/DBLib/issues"
RUN = "https://github.com/DatabaseTheory/DBLib/actions/runs/123"
ISSUE = "https://github.com/DatabaseTheory/DBLib/issues/45"
BOT = {"user": {"login": "github-actions[bot]"}, "body": f"<!-- dblib-toolchain:{TAG} -->\n"}


def invoke(command, tag=TAG):
    output = StringIO()
    with patch("sys.argv", ["update_issue.py", command, tag]), redirect_stdout(output):
        update_issue.main()
    return output.getvalue()


@patch.dict("os.environ", clear=True, GITHUB_REPOSITORY="DatabaseTheory/DBLib",
            GH_TOKEN="test", RUN_URL=RUN, RESULT="success", STAGE="complete")
@patch("subprocess.check_output")
class UpdateIssueTests(unittest.TestCase):
    def test_check_ignores_prs_unrelated_releases_and_spoofed_markers(self, gh):
        gh.return_value = json.dumps([[
            {**BOT, "pull_request": {}},
            {**BOT, "body": "<!-- dblib-toolchain:v4.38.0 -->"},
            {**BOT, "user": {"login": "someone"}},
        ]])
        self.assertEqual(invoke("check"), TAG + "\n")
        gh.assert_called_once_with(
            ["gh", "api", ENDPOINT + "?state=all&per_page=100", "--paginate", "--slurp"],
            text=True,
        )

    def test_report_rechecks_for_issues_opened_after_discovery(self, gh):
        for state in ["open", "closed"]:
            with self.subTest(state=state):
                gh.side_effect = ["[[]]", json.dumps([[], [{**BOT, "state": state}]])]
                self.assertEqual(invoke("check"), TAG + "\n")
                self.assertIn("Already reported", invoke("report"))
                gh.return_value = json.dumps([[BOT]])
                gh.side_effect = None
                self.assertEqual(invoke("check"), "")

    def test_success(self, gh):
        gh.side_effect = ["[[]]", json.dumps({"html_url": ISSUE})]
        self.assertEqual(invoke("report"), ISSUE + "\n")
        args, kwargs = gh.call_args
        self.assertEqual(args[0], ["gh", "api", ENDPOINT, "--method", "POST", "--input", "-"])
        issue = json.loads(kwargs["input"])
        self.assertIn(TAG, issue["title"])
        body = issue["body"]
        self.assertTrue(body.startswith(BOT["body"]))
        self.assertEqual(body.count("@"), 1)
        for text in ["@DatabaseTheory/dblib-owners", RUN, "passed", f"toolchain.py prepare {TAG}"]:
            self.assertIn(text, body)

    @patch.dict("os.environ", RESULT="failure", STAGE="docs",
                ERRORS="error\n```\n@someone\n[link](bad)\u202e" + "x" * 3000 + "tail")
    def test_failure_quotes_and_bounds_untrusted_logs(self, gh):
        gh.side_effect = ["[[]]", json.dumps({"html_url": ISSUE})]
        invoke("report")
        body = json.loads(gh.call_args.kwargs["input"])["body"]
        self.assertIn("failed while building the API documentation", body)
        self.assertIn("```text\nerror", body)
        self.assertEqual(body.count("```"), 4)
        self.assertIn("@DatabaseTheory/dblib-owners", body)
        self.assertEqual(body.count("@"), 1)
        self.assertNotIn("\u202e", body)
        self.assertNotIn("tail", body)

    def test_invalid_tag(self, gh):
        with self.assertRaises(ValueError):
            invoke("report", TAG + "\n@someone")
        gh.assert_not_called()

    def test_failed_lookup_never_posts(self, gh):
        gh.side_effect = [subprocess.CalledProcessError(1, "gh"), "invalid", "[]"]
        with self.assertRaises(subprocess.CalledProcessError):
            invoke("report")
        for _ in range(2):
            with self.assertRaises(ValueError):
                invoke("report")
        self.assertEqual(gh.call_count, 3)

    @patch.dict("os.environ", RESULT="cancelled")
    def test_unexpected_result_never_posts(self, gh):
        gh.return_value = "[[]]"
        with self.assertRaises(ValueError):
            invoke("report")
        gh.assert_called_once()

    def test_failed_post_fails_the_job(self, gh):
        gh.side_effect = ["[[]]", subprocess.CalledProcessError(1, "gh")]
        with self.assertRaises(subprocess.CalledProcessError):
            invoke("report")
        self.assertEqual(gh.call_count, 2)
