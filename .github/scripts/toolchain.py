"""Coordinate Lean, Mathlib and doc-gen4 releases. Run from the repository root."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib


LEAN = "leanprover/lean4"
MATHLIB = "leanprover-community/mathlib4"
DOCGEN = "leanprover/doc-gen4"
TOOLCHAIN = Path("lean-toolchain")
ROOT = Path(".")
DOCS = Path("docs/docbuild")
RELEASE = re.compile(r"v4\.([0-9]+)\.([0-9]+)(?:-rc([0-9]+))?")


def version(tag):
    match = RELEASE.fullmatch(tag)
    if not match:
        raise ValueError(f"Expected a Lean 4 release or release candidate, got {tag!r}")
    minor, patch, rc = match.groups()
    return int(minor), int(patch), rc is None, int(rc or 0)


def releases(repo):
    refs = subprocess.check_output(
        ["git", "ls-remote", "--tags", f"https://github.com/{repo}.git", "refs/tags/v4.*"],
        text=True,
    )
    tags = {ref.removeprefix("refs/tags/"): sha for sha, ref in map(str.split, refs.splitlines())}
    # Lake resolves annotated tags to commits. Git also lists the tag objects themselves.
    return {tag: tags.get(tag + "^{}", sha) for tag, sha in tags.items() if RELEASE.fullmatch(tag)}


def current():
    pin = TOOLCHAIN.read_text().strip()
    if not pin.startswith(LEAN + ":"):
        raise ValueError(f"Unexpected Lean toolchain {pin!r}")
    return pin.removeprefix(LEAN + ":")


def discover():
    lean, mathlib, docgen = releases(LEAN), releases(MATHLIB), releases(DOCGEN)
    pinned = version(current())
    if lean:
        newest = max(lean, key=version)
        dependencies = {"Mathlib": mathlib, "doc-gen4": docgen}
        missing = [name for name, tags in dependencies.items() if newest not in tags]
        if version(newest) > pinned and missing:
            notice = f"Lean {newest} is waiting for the matching tag in {' and '.join(missing)}."
            print(notice, file=sys.stderr)
            if summary := os.getenv("GITHUB_STEP_SUMMARY"):
                with open(summary, "a") as stream:
                    print(notice, file=stream)

    common = lean.keys() & mathlib.keys() & docgen.keys()
    if not common:
        raise ValueError("No matching Lean, Mathlib and doc-gen4 releases")
    latest = max(common, key=version)
    return latest if version(latest) > pinned else ""


def revision(directory, name):
    config = tomllib.loads((directory / "lakefile.toml").read_text())
    (rev,) = [p["rev"] for p in config["require"] if p["name"] == name]
    return rev


def pin(directory, name, rev):
    path = directory / "lakefile.toml"
    text = path.read_text()
    old = f'rev = "{revision(directory, name)}"'
    if text.count(old) != 1:
        raise ValueError(f"Cannot uniquely locate {name} revision in {path}")
    path.write_text(text.replace(old, f'rev = "{rev}"'))


def locked(directory):
    packages = json.loads((directory / "lake-manifest.json").read_text())["packages"]
    return {
        p["name"].strip("«»"): (p["inputRev"], p["rev"]) for p in packages if p["type"] == "git"
    }


def verify(tag, mathlib, docgen):
    root, docs = locked(ROOT), locked(DOCS)
    if current() != tag:
        raise ValueError(f"Expected Lean {tag}, found {current()}")
    if revision(ROOT, "mathlib") != tag or root["mathlib"] != (tag, mathlib):
        raise ValueError(f"Mathlib must match Lean {tag} at {mathlib}")
    if revision(DOCS, "doc-gen4") != docgen or docs["doc-gen4"] != (docgen, docgen):
        raise ValueError(f"doc-gen4 must match Lean {tag} at {docgen}")
    for name, pin in root.items():
        if docs.get(name) != pin:
            raise ValueError(f"Documentation manifest disagrees with the library about {name}")
    print(f"Verified both manifests for {tag}.")


def prepare(tag, docgen):
    if version(tag) <= version(current()):
        raise ValueError(f"Expected an upgrade from {current()} to a newer version")
    TOOLCHAIN.write_text(f"{LEAN}:{tag}\n")
    pin(ROOT, "mathlib", tag)
    pin(DOCS, "doc-gen4", docgen)
    for directory, packages in [(ROOT, ["mathlib"]), (DOCS, ["doc-gen4", "DBLib"])]:
        subprocess.run(
            ["lake", "--keep-toolchain", "update", *packages],
            cwd=directory, env={**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"}, check=True,
        )


def cache():
    # Let Lean parse the imports, so examples in comments cannot expand the download.
    src_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_SRC_PATH"], text=True)
    env = {**os.environ, "LEAN_SRC_PATH": src_path.strip()}
    mathlib = Path(".lake/packages/mathlib").resolve()
    modules = set()
    for directory in ("DBLib", "Tests"):
        for path in Path(directory).rglob("*.lean"):
            deps = subprocess.check_output(["lean", "--src-deps", path], text=True, env=env)
            for source in map(Path, deps.splitlines()):
                source = source.resolve()
                if source.is_relative_to(mathlib):
                    modules.add(".".join(source.relative_to(mathlib).with_suffix("").parts))
    if modules:
        subprocess.run(["lake", "exe", "cache", "get", *sorted(modules)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("discover", help="Print the newest common upgrade, if any")
    commands.add_parser("prepare", help="Update pins and both manifests").add_argument("tag")
    commands.add_parser("verify", help="Check the current pins against upstream tags")
    commands.add_parser("cache", help="Fetch Mathlib artifacts for the imported modules")
    args = parser.parse_args()
    if args.command == "cache":
        cache()
    elif args.command == "discover":
        if tag := discover():
            print(tag)
    else:
        tag = args.tag if args.command == "prepare" else current()
        if tag not in releases(LEAN):
            raise ValueError(f"Unknown Lean release {tag!r}")
        mathlib, docgen = releases(MATHLIB)[tag], releases(DOCGEN)[tag]
        if args.command == "prepare":
            prepare(tag, docgen)
        verify(tag, mathlib, docgen)


if __name__ == "__main__":
    main()
