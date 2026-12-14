# API Documentation Build

This nested Lake project generates searchable HTML documentation from the public declarations
and docstrings in `Theory`. It uses [doc-gen4](https://github.com/leanprover/doc-gen4)
at the release matching the repository's Lean toolchain. Documentation dependencies are isolated
from the production library's dependency graph.

From this directory, run:

```sh
lake clean docbuild
lake build +Theory.Core.Instance:docs
```

The site includes dependency documentation supplied by doc-gen4. The current target documents
`Theory.Core.Instance` and its imported Core foundations:
Basic, Interpretation, Heading, Tuple, FinRelation, and Schema. Expand the target when
broader documentation coverage is needed.

The clean step clears only this project's generated data, preserving dependency build caches.
Use it for each documentation build: this pinned generator can retain old HTML after docstring
edits, and retains module and search data after source modules are renamed or removed.

The [documentation workflow](../../.github/workflows/docs.yml) is run manually
and uploads the generated site as an `api-docs` artifact. It does not run automatically because
it currently runs out of memory on GitHub's hosted runners; use the local build above instead.
Serve the generated site over HTTP for local preview; search does not work reliably when HTML
files are opened directly. The workflow does not publish a website.

`lakefile.toml` pins the documentation generator; `lake-manifest.json` locks the complete
documentation dependency set. The project inherits the root `lean-toolchain`. When updating Lean, update
the generator to its matching release and refresh this manifest from this directory:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake --keep-toolchain update doc-gen4 DBLib
```

The `DBLib` dependency points to the repository root at `../..`. Keep dependency
versions compatible with the root manifest. Generated files remain under ignored build paths;
ordinary documentation maintenance does not publish or commit them.

## Maintenance

Production Lean modules must not import or depend on this tooling. For layout changes, check
the configuration, locked dependency paths, and [workflow paths](../../.github/workflows/docs.yml)
together.

After changes affecting generation, run the clean and build commands above and inspect generated
declaration pages and search data for public docstrings and API tags. Check that the selected
targets and their import closures cover the intended published modules.
