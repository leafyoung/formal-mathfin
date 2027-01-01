# MathFinLib website

The [Pages workflow](../../../.github/workflows/docs-site.yml) uses the standard library generator in
[`docs_site.py`](../docs_site.py). No Lean process, package installation or network request is needed
to render the site once the inputs are present.

## Preview the production data

Run from the repository root. Put the three JSON files from **one** successful main build's
`decl-index` artifact in `dist/input/`. Use that run's head SHA for `revision` and the matching
library, example and corpus sources. Record the issue snapshot separately. It changes independently
of the index revision. The workflow shows the read-only query and exact JSONL fields.

```sh
python3 -m tools.verify.docs_site dist/input/decl-index.json \
  --examples dist/input/examples-index.json --frontier dist/input/frontier-index.json \
  --issues dist/input/issues.jsonl --require-landmarks --revision "$revision" \
  --out dist/preview/mathfinlib
python3 -m http.server --bind 127.0.0.1 --directory dist/preview 8741
```

Open [the local preview](http://127.0.0.1:8741/mathfinlib/). Generation replaces the output directory.
Use a fresh destination for another build and compare the two directories with `diff -qr`.
For a source-only preview, omit unavailable optional indexes, the issue snapshot and
`--require-landmarks`. That mode cannot establish downstream coverage.

## Editing and checking

- [Home](home.py) selects statements from the landmark records. [The plot](surface.py) samples a
  lognormal density numerically. Its link leads to the library's strike derivative theorem.
- [Application pages](applications.py) use the [downstream checker](../downstream.py) for compiled
  theorem use and the exclusion of shared inputs. Source mentions alone do not establish use.
  Keep the corpus status and scope fields visible when adding links to named literature results.
- [The shell](shell.py) owns navigation, page-relative paths and runtime assets. CSS variables,
  fonts and breakpoints live in [site.css](../site_assets/site.css). Keep vendor versions and
  licenses with [the local assets](../site_assets/vendor/README.txt).
- Preserve `search.json`, `corpus.json`, `llms.txt`, declaration IDs, group IDs and builder hashes.
  [The search worker](../site_assets/search.js) merges the additive directory with the original
  declaration rows. [The dependency view](../site_assets/graph.js) and optional D3 tree read the
  same embedded graph. Keep planned edges, proved cores and mathematical status distinct.
- Run `python3 -m pytest tests/test_docs_site.py tests/test_site_builder.py`. These use fixtures.
  Also check real indexes with `python3 -m tools.verify.downstream check dist/input/decl-index.json
  dist/input/examples-index.json --require-landmarks`. In the browser, follow a result through its
  scope, module, proof and worked client. Test a filtered URL with a fragment, a builder link after
  reload, both graph views, keyboard focus, a narrow screen and the Pages subpath.
