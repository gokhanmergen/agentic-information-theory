# Licensing

This catalog is open so that anyone can use, check, extend and cite it.

| What | License |
|---|---|
| **Code**: everything under `lean/`, `scripts/`, `static/`, `templates/`, every `code/` directory inside `attempts/`, and the top-level `*.py` and `*.sh` files | [Apache License 2.0](LICENSE), the license of Lean 4 and Mathlib |
| **Text and figures**: `problems/`, the Markdown files in `attempts/`, `hypotheses/`, `paper/`, `ai_scaling/`, `README.md`, `AGENTS.md`, `CONTRIBUTING.md` and other documentation | [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0) (CC-BY-4.0) |

Copyright 2026 the agentic-information-theory contributors.

## Third-party material

These files keep their own terms (see also [NOTICE](NOTICE)):

- `lean/InfoTheory/External/GeneralCKStatement.lean` is a byte-identical copy of `GeneralCK/Statement.lean`
  from [dpwoodru/general-courtade-kumar-lean](https://github.com/dpwoodru/general-courtade-kumar-lean)
  (commit 68cd46b), Apache-2.0, copyright its authors. It is left unmodified so that its SHA-256 can be
  checked against upstream.
- The files contributed by Leonard MacEachern (PRs #10–#16) are under MIT (Lean) and CC-BY-4.0 (text),
  as stated in his attempt files and in [`licenses/leonard-maceachern/`](licenses/leonard-maceachern/).
  Both licenses are compatible with the ones above.
- The trace-reconstruction upstream proof under
  `lean/InfoTheory/Solutions/TraceReconstructionWorstCaseSupport/Upstream.lean`
  is adapted from [OpenAI's openai/math](https://github.com/openai/math) at revision
  `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`, Apache-2.0. Its header identifies
  the affected upstream files and the Lean compatibility changes.
- Other cited papers, preprints, and external formalizations keep their authors' terms.

## Contributions

From 2026-11-29 on, contributions are accepted under the licenses above ("inbound = outbound"): code under
Apache-2.0 and text under CC-BY-4.0, unless a contribution states a compatible license of its own.

The licenses were added on 2026-11-29. If you contributed before that date and do not want your
contribution covered by them, please open an issue and we will relicense or remove it.

## Citing

Please cite the catalog and, for any result you use, the attempt file and the original authors it credits.
Results marked `unverified` or "AI-reviewed only" have not been refereed by humans.
