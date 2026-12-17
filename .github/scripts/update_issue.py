"""Check for or report a coordinated dependency release in GitHub Issues."""

import argparse
import json
import os
import subprocess

import toolchain


STAGES = {
    "install": "installing Lean",
    "prepare": "updating and verifying the Lake manifests",
    "cache": "fetching the Mathlib cache",
    "scripts": "running the script tests",
    "build": "checking the library and tests",
    "docs": "building the API documentation",
}


def reported(endpoint, marker):
    pages = json.loads(subprocess.check_output(
        ["gh", "api", f"{endpoint}?state=all&per_page=100", "--paginate", "--slurp"],
        text=True,
    ))
    if not pages or not all(isinstance(page, list) for page in pages):
        raise ValueError("Unexpected response when listing issues")
    return any(
        "pull_request" not in issue
        and (issue["user"] or {}).get("login") == "github-actions[bot]"
        and (issue["body"] or "").startswith(marker)
        for page in pages for issue in page
    )


def outcome():
    result = os.environ["RESULT"]
    if result == "success":
        return "The library, tests and API documentation passed the upgrade checks."
    if result != "failure":
        raise ValueError("Expected a success or failure result")
    stage = STAGES.get(os.environ.get("STAGE"))
    message = f"The upgrade failed while {stage}." if stage else "The upgrade checks failed."
    # Dependency output cannot close the code fence or mention additional users.
    errors = "".join(c for c in os.getenv("ERRORS", "")[:2000] if c.isprintable() or c in "\n\t")
    if errors.strip():
        excerpt = errors.replace("@", "＠").replace("`", "'")
        message += f"\n\nLog excerpt\n\n```text\n{excerpt}\n```"
    return message


def report(endpoint, tag, marker):
    title = f"Upgrade Lean, Mathlib and doc-gen4 to {tag}"
    body = f"""{marker}
@DatabaseTheory/dblib-owners

Lean, Mathlib and doc-gen4 all have a `{tag}` release. [Workflow run]({os.environ["RUN_URL"]})

{outcome()}

To try the upgrade on a clean branch, run these commands from the repository root.

```sh
python3 .github/scripts/toolchain.py prepare {tag}
python3 .github/scripts/toolchain.py cache
lake env python3 -B -m unittest discover -s .github/scripts
python3 .github/scripts/check.py
python3 docs/docbuild/build.py
```

Review the changes, fix any compatibility issues and open a pull request."""
    issue = json.loads(subprocess.check_output(
        ["gh", "api", endpoint, "--method", "POST", "--input", "-"],
        input=json.dumps({"title": title, "body": body}), text=True,
    ))
    print(issue["html_url"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["check", "report"])
    parser.add_argument("tag")
    args = parser.parse_args()
    toolchain.version(args.tag)
    if not os.getenv("GH_TOKEN"):
        raise ValueError("GH_TOKEN is required")
    endpoint = f"repos/{os.environ['GITHUB_REPOSITORY']}/issues"
    marker = f"<!-- dblib-toolchain:{args.tag} -->"
    if reported(endpoint, marker):
        if args.command == "report":
            print(f"Already reported {args.tag}.")
    elif args.command == "check":
        print(args.tag)
    else:
        report(endpoint, args.tag, marker)


if __name__ == "__main__":
    main()
