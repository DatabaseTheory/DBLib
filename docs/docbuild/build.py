"""Build a fresh doc-gen4 site and check coverage against the DBLib sources."""

from html.parser import HTMLParser
import json
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


class ModulePage(HTMLParser):
    """Read a module title and declaration anchors from the generated HTML."""

    declaration_classes = {"decl", "constructor", "structure_field", "structure_fields"}

    def __init__(self) -> None:
        super().__init__()
        self.title = ""
        self.in_title = False
        self.in_header = False
        self.in_parents = False
        self.declarations = set()

    def handle_starttag(self, tag, attrs):
        self.in_title = tag == "title"
        attrs = dict(attrs)
        classes = attrs.get("class", "").split()
        if tag == "div":
            self.in_header = "decl_header" in classes
            self.in_parents = False
        # doc-gen4 puts each parent projection on a span between "extends" and ":".
        if self.in_header and tag == "span":
            if "decl_extends" in classes:
                self.in_parents = True
            elif "decl_args" in classes:
                self.in_parents = False
        parent = self.in_parents and tag == "span"
        if "id" in attrs and (parent or self.declaration_classes.intersection(classes)):
            self.declarations.add(attrs["id"])

    def handle_data(self, data):
        if self.in_title:
            self.title += data

    def handle_endtag(self, tag):
        if tag == "title":
            self.in_title = False
        if tag == "div":
            self.in_header = False
            self.in_parents = False


def check_site(root: Path, site: Path) -> None:
    sources = sorted((root / "DBLib").rglob("*.lean"))
    if not sources:
        raise SystemExit("No DBLib source files found")

    # doc-gen4 stores JSON in files with a .bmp extension.
    data = site.parent / "doc-data"
    index = json.loads((site / "declarations/declaration-data.bmp").read_bytes())
    count = 0
    for source in sources:
        path = source.relative_to(root)
        module = ".".join(path.with_suffix("").parts)
        page = path.with_suffix(".html")
        url = "./" + page.as_posix()
        if not (site / page).is_file():
            raise SystemExit(f"Missing page for {module}")
        html = ModulePage()
        html.feed((site / page).read_text(encoding="utf-8"))
        html.close()
        if html.title != module:
            raise SystemExit(f"Missing or incorrect title for {module}")
        if index["modules"].get(module, {}).get("url") != url:
            raise SystemExit(f"Missing or incorrect module link for {module}")

        # An import-only module may have no declarations in either representation.
        entries = json.loads((data / f"declaration-data-{module}.bmp").read_bytes())
        names = {entry["info"]["name"] for entry in entries["declarations"]}
        if html.declarations != names:
            mismatch = sorted(html.declarations ^ names)
            raise SystemExit(f"HTML and search data disagree for {module}: {mismatch}")
        for name in names:
            if index["declarations"].get(name, {}).get("docLink") != f"{url}#{name}":
                raise SystemExit(f"Missing or incorrect search link for {name} in {module}")
            count += 1
    if not count:
        raise SystemExit("No DBLib declarations found in the search index")
    print(f"Verified {len(sources)} DBLib module pages and {count} searchable declarations.")


def main() -> None:
    os.environ.setdefault("MATHLIB_NO_CACHE_ON_UPDATE", "1")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    subprocess.run(["lake", "clean", "docbuild"], cwd=HERE, check=True)
    # The library's docInfo facet follows its globs even without a DBLib.lean root.
    subprocess.run(["lake", "build", "@DBLib/DBLib:docInfo"], cwd=HERE, check=True)
    subprocess.run(
        ["lake", "exe", "doc-gen4", "fromDb", ".lake/build/api-docs.db"], cwd=HERE, check=True
    )
    check_site(ROOT, HERE / ".lake/build/doc")


if __name__ == "__main__":
    main()
