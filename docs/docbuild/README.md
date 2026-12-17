# API documentation

Run the [library build](../../README.md#build) in a Git checkout with an `origin` remote.
Then, from the repository root, run

```sh
python3 docs/docbuild/build.py
```

The [build script](build.py) uses Python's standard library. Building
[doc-gen4](https://github.com/leanprover/doc-gen4) requires a C compiler on Linux and macOS.
The script defaults to two Lean threads to limit memory use. Set `LEAN_NUM_THREADS` to override
this choice.

To preview the site with working search, serve the generated files over HTTP and open
[the local site](http://127.0.0.1:8000/).

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docs/docbuild/.lake/build/doc
```

The manual [documentation workflow](../../.github/workflows/docs.yml) runs the same script and
uploads the site as an `api-docs` artifact. Publishing is separate.

## Coverage

Each run cleans the nested project's build directory so that removed or renamed modules disappear
from the site and search index. The library and dependency build caches are preserved.

DBLib has no single root file importing every module. The `@DBLib/DBLib:docInfo` target collects
the modules selected by the [library's globs](../../lakefile.toml) and their imports. The
`doc-gen4 fromDb` command renders them together, including dependency documentation.

For every Lean source under [DBLib/](../../DBLib), the script checks the module page's title
and its link in the search index. It compares the declaration anchors in the HTML with the
module's generated data, then checks that each search result links to the corresponding anchor.
An import-only module can have an empty declaration list. After changes to the generator, inspect
a public docstring in the browser as well. For example, search for `RelAlgRelCalc.codd`.

## Maintenance

The nested project inherits the root [Lean toolchain](../../lean-toolchain) and depends on DBLib
by path. Keep doc-gen4 in the nested [Lake configuration](lakefile.toml) and
[manifest](lake-manifest.json) so the library stays independent of documentation tooling.
Follow the [dependency update procedure](../MAINTENANCE.md#dependency-updates) to update Lean,
Mathlib and doc-gen4 together. Keep generated files under the ignored build directory.
