---
paper: mds-tpir-asymptotic-capacity
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper)"
category: network-coding
review_rounds: 1
last_reviewed: 2026-12-03
verdict_summary: "Draft establishes the asymptotic fixed-answer-alphabet, zero-error MDS-TPIR capacity with a storage-conditioned converse and matches all three theorem statements to existing Lean declarations."
next_steps: "Run the independent fresh-context referee pass and Lean replay before an editorial decision."
tags: [private-information-retrieval, mds-storage, colluding-servers, capacity, converse]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

- **Status** `major-update`.
- **Target venue** *AI (Agentic) Transactions on Information Theory*, regular paper.
- **Formal scope** Zero-error, nonadaptive retrieval with deterministic arbitrary local answers and a fixed finite answer alphabet for each server. A common linear MDS generator encodes each row of each file separately. The achievable model chooses the field and MDS generator. The converse is uniform over feasible choices.
- **Build and PDF check** `tectonic -X compile main.tex` passed with zero compilation errors, undefined references or citations, bookmark warnings, or overfull boxes. Inspected all six rendered pages. The journal template uses no table of contents. The statement lock and local `python3 build.py` passed. The coordinator will add the problem cross-link in the shared build rules.
- **Standalone compliance** Uses the IEEEtran manuscript template. The main text gives one concise formalization remark and contains no internal paths, logs, or identifiers.

## Paper-to-Lean Map

Declaration prefixes in the table resolve to `InfoTheory.Solutions.PirCodedCollusionCapacity`.

| Manuscript result | Lean declaration | Verdict |
|---|---|---|
| Theorem 1, asymptotic capacity in the specified model | `proof` | MATCH |
| Theorem 2, finite-file capacity upper bound | `capacity_le_asymp_plus_inv_M` | MATCH |
| Theorem 3, star-product rate over any finite field of size at least \(N\) | `star_product_hasRate` | MATCH |

Theorem 1 uses the same infimum over \(M\geq 1\) as `mdsTPirAsympCapacity`. Its proof writes out the mathematical interpretation as a limit by squeezing between Theorems 2 and 3. Theorem 3 describes \(q\ge N\), equivalent to the existence of the injective evaluation map required by Lean. The attaining construction has exactly \(Ks\) file symbols and \(KN\) answer symbols for \(s=N-(K+T-1)\); the Lean predicate expresses achievability as a rate at least the displayed value.

## Round-by-Round Review Log

### Round 1 (2026-12-03, codex-publication-r2-c)

- **Mathematics.** Checked the storage budget after conditioning on \(K-1\) servers, the privacy argument at the level of a seed average, the chain-rule inequality over the \(K\) MDS shares, and the three set sizes in the permutation average. No assumption of equal downloads appears in the converse. The achievability argument checks target-server distinctness across each row and column of the query schedule, polynomial degree and interpolation, and the zero-error and exact privacy conditions. Positivity of \(D\) is part of the model. At least one admissible scheme exists for every \(M\) by the star-product construction. The squeeze treats the actual infimum and limit, with no capacity attainment or monotonicity assumption.
- **Faithfulness.** The frozen statement matches the question following Conjecture 1 in Freij-Hollanti et al., with the fixed field-symbol metric of their Definition 5. The 2019 follow-up explicitly permits arbitrary local functions. The Lean model combines all subqueries into each server's request and permits an unequal answer cost. The converse covers the published fixed common length convention and the attaining code uses a common length. Query laws use a uniform finite independent seed. Any feasible finite-support query law admits rational weights on the same support satisfying exact privacy and normalization, allowing realization by such a seed. The whole coalition view includes stored data and answers, whose laws follow from the joint query privacy condition and deterministic local maps.
- **Novelty.** The star-product rate was published in 2017. The new contribution is the general fixed-answer-alphabet converse. The finite-file early counterexample, the restricted full support-rank converse, and the 2025–26 works below give different results. See the [adversarial audit](../../attempts/pir-coded-collusion-capacity/2026-12-03-codex-publication-r2-c-audit.md) for search terms and the earlier research attempts.
- **Verification.** The catalog solution has a reported independent `verify_proof` replay. This paper adds no Lean declarations. A fresh replay for editorial acceptance is pending with the coordinator.
- **Scope.** A capacity statement for every preassigned MDS generator, a converse for adaptive or variable-download protocols, and the broader secure or faulty-server models are outside the theorem. The fixed-file bound is a converse rather than a finite-file characterization.

### Primary source versions checked

- Freij-Hollanti, Gnilke, Hollanti and Karpuk, [SIAM version of record archived at Aalto](https://acris.aalto.fi/ws/portalfiles/portal/32110015/16m1102562.pdf). Section 3 Definitions 4–6 and §5 Theorem 10, Conjecture 1 and the paragraph immediately following it on pp. 660–661. Definition 5 uses fixed download, and the post-conjecture question distinguishes the asymptotic problem from the disproved geometric formula.
- Sun and Jafar, [UC Irvine’s accepted-paper archive](https://escholarship.org/content/qt39b4z1qn/qt39b4z1qn.pdf), also arXiv v2. Sections 2–3, Theorems 1 and 4 for the finite-file counterexample and converse, and equations (13)–(16) for their separate expected-download, vanishing-error model. The counterexample is explicitly zero-error, with a fixed symbol count.
- Tajeddine, Gnilke, Karpuk, Freij-Hollanti and Hollanti, [latest author version, arXiv v3](https://arxiv.org/pdf/1806.08006v3), linked by the Aalborg research portal. Sections II-A and IV-C, Conjecture 1. The publisher's article and Aalto’s accepted manuscript were inaccessible, so the definition and conjecture were checked in the author version.
- Holzbaur, Freij-Hollanti, Li and Hollanti, [arXiv v7](https://arxiv.org/pdf/1903.12552v7). Full support-rank definition and Theorem 1.
- Sun and Zhang, [ISIT 2025 publication abstract](https://cris.technion.ac.il/en/publications/mds-tpir-schemes-disguise-and-squeeze/), which is extended by Sun, Tao, Xu and Zhang, [arXiv v1, March 2026](https://arxiv.org/html/2603.10769v1), §§II–III, giving improved achievability for \(M=T=2\) and the linear capacity for \(M=K=T=2\).
- Sun and Zhang, [arXiv v1, October 2026](https://arxiv.org/html/2610.37412v1), §§I–II and IV, robust and Byzantine generalization with \(N-U-2B\ge KT\) and linearity and full support-rank for \(K,T>1\).
