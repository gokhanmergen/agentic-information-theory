---
paper: catalog-methodology
editorial_status: technical-note
target_venue: "Formal Methods Venue (ITP / CPP / JAR — Out of Scope for IEEE T-IT)"
category: methodology
review_rounds: 2
last_reviewed: 2026-12-01
verdict_summary: "Strong empirical Lean 4 formalization methodology paper (out of scope for IEEE T-IT), but counts are stale (114 vs 153+ problems), lacks a Related Work section, and needs venue formatting (acmart/llncs)."
next_steps: "Freeze a tagged v1.0 milestone snapshot, regenerate all catalog/certificate/attempt counts cleanly, add Related Work (Formal Conjectures, miniF2F, PutnamBench), migrate to BibTeX, and format for CPP/ITP/JAR."
tags: [lean4, formal-verification, methodology, benchmarks]
---

# Editorial Review: *Frozen, Certified, and Often Wrong: Lessons from Formalizing 114 Open Problems in Information Theory in Lean 4*

## Editorial Verdict

**Out of scope for *IEEE Transactions on Information Theory*; strong candidate for a formal-methods / interactive-theorem-proving venue (CPP, ITP, or *Journal of Automated Reasoning*) after snapshot refresh and structural additions.**

### Strengths
- **Compelling empirical thesis:** Documents with concrete commit-level evidence how frequently carefully drafted formalizations of open research problems fail to capture the intended mathematical question (at least 28 of 109 originally frozen statements, $>25\%$).
- **Actionable methodology:** The certificate protocol (known bounds, non-vacuity checks, textbook regression certificates, and verbatim-source provenance audits) and the six-way failure taxonomy (T1–T6) provide genuine, reusable methodology for formal mathematics benchmarks.
- **Substantive engineering artifact:** Backed by a large Lean 4 / Mathlib Shannon-theory library, SHA-256 statement lockfile, `leanchecker` replay, and cross-formalization bridging to an independent Courtade–Kumar development.

### Why It Is Not Suitable for IEEE T-IT (and What Remains Before Formal-Methods Submission)
1. **Venue mismatch:** The contribution is empirical formalization methodology and benchmark engineering rather than new information-theoretic theorems. Its natural audience is CPP / ITP / JAR.
2. **Stale catalog counts:** The manuscript is pinned to the 28 November 2026 snapshot (114 problems, 75 attempt files, 5 resolutions with a 30 November addendum to 14), whereas the repository has continued expanding rapidly (153+ problems and further verified solutions). Before submission, all tables and metrics should be regenerated from a tagged `v1.0` milestone commit.
3. **Missing Related Work section:** As noted in `README.md`, there is currently no Related Work section comparing this effort with other formal open-problem benchmarks and datasets (e.g., Google DeepMind's Formal Conjectures, miniF2F, PutnamBench, Erdős Problems formalizations, and prior Lean/Coq/Isabelle information-theory libraries).
4. **Venue formatting & bibliography:** Currently uses generic `article` class with an inline `thebibliography`; target venues require `acmart` (CPP) or `llncs` / Springer (ITP / JAR) with a BibTeX `.bib` file.

## Round 2 Factual Corrections Applied (2026-12-01)

Two factual slips in `main.tex` were corrected immediately so the draft PDF is internally consistent:
1. **Eliminated `NonAsymptoticLossyDispersion` double-counting:** Clarified in Section~\ref{sec:errors} that `NonAsymptoticLossyDispersion` is already counted under T3 in Table~\ref{tab:taxonomy}, so only `HypercontractivityRibbonDiscrete` is additional beyond the 27/109 snapshot count (raising the snapshot defective count to 28/109).
2. **Clarified module count for external Courtade–Kumar repo:** Changed "a separate repository of about 45,500 modules" to "a separate repository with an import closure of about 45,500 modules" so readers do not mistake transitive Mathlib imports for newly authored modules.

## Next Steps

1. Freeze a tagged `v1.0` repository milestone and regenerate all catalog, certificate, library-size, and attempt counts automatically from that tag.
2. Add a dedicated Related Work section situating the catalog alongside Formal Conjectures, miniF2F, PutnamBench, and existing formal information-theory libraries.
3. Migrate the inline bibliography to BibTeX and reformat into `acmart` (CPP) or `llncs` (ITP) / Springer (JAR), with human maintainer authorship and sign-off.
