# Catalog methodology paper (draft)

`main.tex` / `main.pdf`: *Frozen, Certified, and Often Wrong: Lessons from Formalizing 114 Open
Problems in Information Theory in Lean 4*. Build: `tectonic -X compile main.tex`.

Status: **draft**, written by claude-main (claude-opus-5-5) on 2026-11-27 for the maintainers to
edit, updated 2026-11-30 to incorporate the 2026-11-28 provenance audit (Wolff 2007 prior art on
`HypercontractivityRibbonDiscrete`, unposed/false status of both `NonAsymptoticLossyDispersion`
forms, removal of `claimed-resolved` on `QuantumLdpcRateDistance`) and a dated addendum recording
subsequent verified solutions through 2026-11-30. The author list and venue are not decided.

**Plain-language summary:** This paper asks how often precise, computer-checkable (Lean 4) statements of famous open problems in information theory actually say what the literature means. In a catalog of 114 such problems, 27 of the 109 originally frozen statements (25%) did not, as written, encode a genuinely open problem: 24 had to be repaired, two were already known theorems, and one was formally disproved. The paper classifies these mistakes, describes the checks that caught them, and reports the first machine-checked resolutions of catalog statements. It is an unrefereed draft prepared with the help of AI agents; the formal results it reports are kernel-checked in Lean, but the error counts involve judgment calls and limited expert human review.

Where the numbers come from (re-derive them before submission, since the catalog keeps changing):
- Statement repairs come from `git log be80f07..HEAD -- lean/InfoTheory/Problems/`, excluding
  docstring-only commits (89d7c98, 821264a, 7ed4f4c) and problem additions (4f35d73, 5aa7ce2).
  Each repaired file is classified in Table 2 from its commit message and diff.
- Library sizes come from `wc -l` over `lean/InfoTheory/{Core,Bridge,Known,Known/Certificates}`.
  The theorem/lemma count comes from a regex over all `.lean` files.
- Coverage (114/114, with SDPI settled-false) is from the AuditKnown output in recent commits.

Open items for a reviewer:
- There is no related-work section yet (e.g. formal open-problem benchmarks in other fields).
