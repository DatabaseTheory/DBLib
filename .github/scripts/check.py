"""Run DBLib's required checks, or report advisory import suggestions."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys


HEADER = re.compile(
    r"\A/-\n"
    r"Copyright \(c\) [0-9]{4} \S[^\n]*\. All rights reserved\.\n"
    r"Released under Apache 2\.0 license as described in the file LICENSE\.\n"
    r"Authors: \S[^\n]*\n"
    r"-/\nmodule[ \t]*(?:--[^\n]*)?(?:\n|$)"
)


def modules():
    # DBLib has no root import. Include new modules even before another file imports them.
    names = sorted(".".join(p.with_suffix("").parts) for p in Path("DBLib").rglob("*.lean"))
    if not names:
        sys.exit("No library modules found. Run this command from the repository root.")
    return names


def check_headers():
    files = subprocess.check_output(
        ["git", "ls-files", "-co", "--exclude-standard", "-z", "--", "*.lean"], text=True
    )
    bad = []
    for filename in files.split("\0"):
        path = Path(filename)
        if path.is_file() and not HEADER.match(path.read_text(encoding="utf-8")):
            bad.append(path)
    if bad:
        for path in bad:
            print(f"{path}:1: expected the copyright and authorship header followed by module",
                  file=sys.stderr)
        sys.exit(1)


def warn(path, line, message):
    # GitHub workflow commands use commas and colons to delimit properties.
    path = path.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    path = path.replace(":", "%3A").replace(",", "%2C")
    print(f"::warning file={path},line={line}::{message.replace('%', '%25')}")


def changed_sources(base):
    # Git's raw format gives us the original blob even for renamed files.
    diff = subprocess.check_output([
        "git", "diff", "--raw", "--no-abbrev", "--find-renames", "--diff-filter=AMRT",
        "-z", "--end-of-options", base, "--", "*.lean",
    ], text=True)
    fields = iter(diff.split("\0")[:-1])
    for header in fields:
        _, _, old_blob, _, status = header.split()
        if status.startswith("R"):
            next(fields)  # old path
        path = next(fields)
        previous = "" if status == "A" else subprocess.check_output(
            ["git", "cat-file", "blob", old_blob], text=True
        )
        yield {"path": path, "previous": previous}
    untracked = subprocess.check_output(
        ["git", "ls-files", "-o", "--exclude-standard", "-z", "--", "*.lean"], text=True
    )
    for path in untracked.split("\0")[:-1]:
        yield {"path": path, "previous": ""}


def review_import_all(base):
    changes = list(changed_sources(base))
    if not changes:
        return
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "Tests/CheckLibrary.lean", "--import-all"],
        input=json.dumps(changes, ensure_ascii=False) + "\n", text=True,
    )
    for path, line in json.loads(output):
        warn(path, line, "`import all` exposes private implementation details within this module. "
             "Please explain why ordinary imports are insufficient.")


def shake(names):
    # Lake returns 1 for suggestions and also for execution failures.
    flags = ["--gh-style", "--keep-public", "--keep-implied", "--keep-prefix"]
    result = subprocess.run(["lake", "shake", *flags, *names], capture_output=True, text=True)
    print(result.stdout, end="")
    print(result.stderr, end="", file=sys.stderr)
    suggestions = re.findall(r"^(.+\.lean):(\d+):\d+: warning: (.+)$", result.stdout, re.MULTILINE)
    # Shake reports individual module failures on stdout, sometimes alongside suggestions.
    errors = re.search(r"^(?:parse errors in file|error:)|: error: ", result.stdout, re.MULTILINE)
    if result.returncode == 0 and not result.stdout.strip() and not result.stderr:
        return
    if result.returncode != 1 or not suggestions or errors or result.stderr:
        sys.exit("::warning::Could not complete lake shake. See the tool output above.")
    for filename, line, message in suggestions:
        path = Path(filename).resolve().relative_to(Path.cwd()).as_posix()
        if message.startswith("unused import"):
            message = "Possibly unused import. Check downstream users before removing it."
        warn(path, line, message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    advisory = parser.add_mutually_exclusive_group()
    advisory.add_argument("--shake", action="store_true", help="suggest import changes after building")
    advisory.add_argument("--import-all", metavar="BASE", help="flag new import all uses since BASE")
    args = parser.parse_args()
    if args.import_all:
        review_import_all(args.import_all)
        return
    names = modules()
    if args.shake:
        shake(names)
        return
    check_headers()
    subprocess.run(["lake", "--wfail", "build", "DBLib", "Tests"], check=True)
    # These private proofs live outside the library, in ordinary-import clients.
    subprocess.run([
        "lake", "env", "lean", "--run", "Tests/CheckLibrary.lean", *names, "--test-proofs",
        "Tests.Polymatroid.ProofSequence:proves_path",
        "Tests.Polymatroid.WeightedProofSequence:weightedProves_triangle",
    ], check=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        sys.exit(exc.returncode)
