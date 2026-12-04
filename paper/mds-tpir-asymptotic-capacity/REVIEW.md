---
paper: mds-tpir-asymptotic-capacity
editorial_status: t-it-ready
accepted: 2026-12-03
paper_type: note
target_venue: "AI (Agentic) Trans. Inf. Theory (Note)"
category: network-coding
review_rounds: 2
last_reviewed: 2026-12-04
verdict_summary: "Accepted 2026-12-04 after a fresh-context referee pass. Theorems 1-3 are Lean MATCH (proof, capacity_le_asymp_plus_inv_M, star_product_hasRate); every printed proof re-derived line by line; the frozen statement is faithful to the asymptotic question after Conjecture 1 of Freij-Hollanti et al. (SIAM J. Appl. Algebra Geom. 2017, version of record), in its fixed-download (Definition 5) convention, with the converse strictly more general (nonlinear, unequal alphabets). Novelty adequate: Sun-Jafar (2018) left asymptotic optimality open (their (4,2,2) bound tends to 5/14 vs 1/4) and Holzbaur et al. (2022) and Sun-Zhang (2026) settle only linear, full support-rank classes. Referee added the K=1/T=1 background citations, the Sun-Jafar 5/14 context, a seed-law remark and an expected-download outlook, both labelled not formally verified."
next_steps: "Non-blocking: coordinator to re-confirm verify_proof (lake build, leanchecker, CheckSolution axioms) on current main, since the 2026-12-01 replay predates later Bridge/Mathlib edits; add a trailing run_cmd axiom guard to Solutions/PirCodedCollusionCapacity.lean for section 1.6 hygiene. Optional research: carry out the expected-download, vanishing-error extension sketched in the Conclusion and formalize it."
tags: [private-information-retrieval, mds-storage, colluding-servers, capacity, converse]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

- **Status** `t-it-ready` (fresh-context referee, 2026-12-04; see below).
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

### Fresh-context referee (2026-12-04)

Independent adversarial pass by a fresh-context referee agent. It read the manuscript, the frozen
problem module, the solution module and its certificate import as text (no `lake`, `lean` or
`leanchecker` run), and the primary sources listed below.

**Verdict: `t-it-ready`.** All three stated results are Lean MATCH. The mathematics is correct.
The novelty is adequate. The new remark and the Conclusion outlook are explicitly labelled as not
formally verified.

**Paper-to-Lean map (re-derived by unfolding definitions).**

| Manuscript result | Lean declaration | Verdict |
|---|---|---|
| Theorem 1, \(C_\infty=1-(K+T-1)/N\) | `proof` (via `asympCapacity_le`, `le_asympCapacity`) | MATCH |
| Theorem 2, \(C_M\le 1-(K+T-1)/N+KT/(NM)\) for every \(M\ge1\) | `capacity_le_asymp_plus_inv_M` | MATCH |
| Theorem 3, star-product rate over any \(\mathbb F_q\), \(q\ge N\) | `star_product_hasRate` (injective \(\alpha:[N]\to F\)) | MATCH |
| Remark 1, arbitrary finite seed law in the converse | none | remark, labelled not formally verified |
| Conclusion, expected-download outlook | none | heuristic outlook, labelled not formally verified |

Model check against `HasMDSTPIRRate`:
- Storage is row-wise linear, `stored j m ℓ = Σ_r W m ℓ r * G r j`.
  - `IsMDSGenerator` is injectivity on every \(K\)-column set, which is the same as every \(K\)-column submatrix being invertible.
- Answers are `ans j (stored j) (query θ u j) : Fin (D j)`. These are arbitrary deterministic maps of the local storage and the local query, with an unequal fixed alphabet at each server.
- The seed is uniform on `Fin numRand`, with `numRand > 0`. Queries are a function of \((\theta,u)\), which makes the model nonadaptive.
- Decoding is zero-error: it succeeds for every \(W,\theta,u\).
- Privacy compares counts of seeds for every coalition with \(|S|\le T\), so the joint query law of every coalition is the same for every request.
- The rate is \(LK\log_2|F|/\sum_j\log_2 D_j\), with the denominator positive.
- `mdsTPirCapacity` takes the `sSup` over fields of type `Type`. `mdsTPirAsympCapacity` takes the `sInf` over \(M\ge1\).

All of these agree with Section II of the paper. The solution file has no `sorry`, `axiom`, `native_decide` or `implemented_by`. The Solutions, Problems and Certificates modules are unchanged since the coordinator's independent `verify_proof` replay on 2026-12-01 (AGENT-BOARD, audit commit 9c61e4e, and `attempts/pir-coded-collusion-capacity/2026-12-01-claude-audit.md`), which used standard axioms only. The solution file has no trailing `run_cmd` axiom guard. `CheckSolution` enforces the axiom audit instead, but the guard should be added for §1.6 hygiene; this is non-blocking.

**Mathematics (each printed step re-derived).**
- **Converse.**
  - Conditioning on \(S_{B_i}\) is valid. Answers of \(B_i\) are functions of \((S_{B_i},U)\) once \(m\) is fixed.
  - The privacy step is an equality of seed averages. For fixed \(u\) the conditional entropy is a function \(g(q_{P_i})\) of the query tuple, and \(W\perp U\). Equal laws of \(Q_{P_i}^{[m]}\) give equal averages.
  - Subadditivity, the alphabet bound, and \(H(S_{B_i})\le ML(K-1)\log q\) all check.
  - The upper chain uses the MDS bijection \(W_m\leftrightarrow S_B^m\) and the inequality \(\sum_i H(S_i\mid S_{B\setminus i},V)\le H(S_B\mid V)\). It then uses exact recovery.
  - The bookkeeping \(\sum_i d(P_i)=d(B)+K\,d(E\setminus B)\) and the averaging fractions \((N-K-T+1)/N, K/N, (T-1)/N\) give exactly \(1-(K+T-1)/N+KT/(NM)\).
  - Sanity checks:
    - \(K=1\) gives \(1-T/N+T/(NM)\), which is at least the Sun–Jafar TPIR capacity.
    - At \((4,2,2,2)\) the bound \(3/4\) is at least the rates \(3/5\) and \(8/13\).
    - The 2026 \(M=2\) rates \((N^2-N)/(N^2+KN-2K)\) all lie below the bound.
    - At \(M=1\) the bound is \(1+(K-1)(T-1)/N\ge1\), which is consistent.
- **Achievability.**
  - The targets \((r+\ell)\bmod N\) are distinct in \(\ell\) because \(s\le N\), and distinct in \(r\) because \(K\le N\).
  - \(\deg P_r\le K+T-2\), so \(K+T-1\) unshifted evaluations determine \(P_r\).
  - Privacy holds because evaluation of degree-\(<T\) polynomials at at most \(T\) distinct points is surjective.
  - Rate \(Ks/(KN)=s/N\).
- **Theorem 1.** The squeeze is correct for both the infimum and the limit.

**Faithfulness: frozen statement vs. published problem.**
- **Source.** SIAM version of record, read in full on pp. 652–653 and 660–661:
  - Definition 4: linear schemes with one \(\mathbb F_q\) symbol per server per iteration.
  - Definition 5: rate \(bk/(ns)\), a fixed download, which the paper's model generalizes.
  - Definition 6: joint privacy of every \(t\)-set over all iterations.
- **What the source asks.** Conjecture 1 is the disproved finite-\(m\) formula for a given \([n,k,d]\) code. The paragraph after it asks only "whether our schemes are asymptotically capacity-achieving as \(m\to\infty\) for general \(k\) and \(t\)". The frozen statement encodes that asymptotic question, not the finite-file conjecture. Taking the infimum over \(M\) is the right object, since the finite-\(M\) formula is false (Sun–Jafar).
- **Scope differences, stated honestly in the paper.**
  - The paper's model is more general than Definition 4 on the converse side: nonlinear answers and unequal alphabets.
  - The paper chooses the MDS code, since the star product needs GRS/RS storage, whereas the source fixes a code. The converse is uniform over all MDS generators. For a fixed non-RS MDS code only the upper bound is established, and the paper says it optimizes achievability over the code.
  - The uniform seed loses nothing for the converse: see the new Remark 1, and the rational-weights argument recorded in Round 1 for feasibility.
- **What is not covered.** The expected-download, vanishing-error model of Sun–Jafar is outside the theorem. The Conclusion flags this explicitly.

**Novelty (searched 2017–2026).**
- **Sun–Jafar.** Read in arXiv:1701.07807v2 (30 Jan 2017).
  - The introduction states that the conjecture is "open on both sides".
  - Section 7.4.1, Theorem 4, gives the \((K,4,2,2)\) upper bound, which tends to 5/14 as \(K\to\infty\), "the asymptotic optimality of the scheme remains open".
  - Theorem 5 treats \(N<T+K_c\), which is outside this paper's regime.
  - So no general asymptotic converse existed there, and the new bound gives 1/4 at \((4,2,2)\) in the fixed-download model.
- **Holzbaur et al.** Read in arXiv:1903.12552 (abstract and v5 HTML); the journal version is IEEE Trans. Inf. Theory 68(1), 2022.
  - The capacity is proved only for linear, full support-rank (symbol-separated) schemes.
  - Theorem 3 covers strongly linear schemes.
  - No nonlinear asymptotic converse is given; the conclusion calls it "a significant step towards the general proof". So the asymptotic capacity is **not** already proved there for general schemes. Within the linear, full support-rank class it follows from their finite-\(M\) formula, and the paper now says so.
- **Jia–Jafar, arXiv:1908.10854** (MDS-XSTPIR). They conjecture the analogous asymptotic rate optimal and prove no converse. Not cited, because it is not needed for the claims.
- **Tajeddine et al., arXiv:1806.08006v3.** Achievability only, with \(k=1\) optimality; Conjecture 1 as recorded in Round 1.
- **Sun–Tao–Xu–Zhang, arXiv:2603.10769v1.** \(M=2\) only.
- **Sun–Zhang, arXiv:2610.37412v1.** Linear, full support-rank results; general schemes only for \(K=1\) or \(T=1\).
- **Searches:** "asymptotic capacity MDS-TPIR converse", "MDS coded colluding servers PIR information-theoretic converse nonlinear 2023 2024 2025", and Jia–Jafar and Holzbaur abstracts. No general converse matching \(1-(K+T-1)/N\) for \(K,T\ge2\) was found.
- **What is new:** the general fixed-download, zero-error converse with arbitrary answer maps and unequal alphabets, and hence the asymptotic capacity in that model. Achievability is prior art and is credited.

**Fixes applied in this pass** (to `main.tex` and `references.bib`).
1. Added foundational and special-case citations: Chor et al. (J. ACM 1998), Sun–Jafar (2017), Sun–Jafar colluding (2018), and Banawan–Ulukus (2018). All four were verified against Crossref metadata, as were the existing six DOIs. The paper now notes that \(K=1\) and \(T=1\) recover the known limits.
2. Added the Sun–Jafar \((4,2,2)\) asymptotic bound \(5/14\) vs. \(1/4\) as the precise state of the art. Holzbaur et al. is now stated precisely: the formula is the capacity within the linear, full support-rank class, and the Sun–Jafar counterexample lies outside that class.
3. Noted that the fixed-download convention is the rate convention of the original star-product paper.
4. Replaced "average over uniformly permuted server labels" with an explicit equal-weight average over all pairs \(B\subseteq E\).
5. Added Remark 1, that the converse holds for any finite seed law, and a Conclusion outlook on the expected-download model. Both are labelled not formally verified.

**Standards.**
- The abstract is one paragraph of 152 words, with no displays, citations or references.
- IEEEtran template; author line, `\thanks` footnote and Acknowledgment are verbatim from the template.
- No leakage found by grep.
- 10 bib entries, all cited, none uncited.
- `tectonic -X compile main.tex`: 0 errors, 0 undefined references or citations, 0 overfull boxes. The only warnings are the standard `TU/ptm` font-shape substitutions from `newtxtext`. 7 pages.

**Primary sources checked in this pass.**
- Freij-Hollanti et al., SIAM version of record (Aalto archive PDF), pp. 652–653 (Definitions 4–6) and pp. 660–661 (Theorem 10, Conjecture 1, following paragraph).
- Sun–Jafar, arXiv:1701.07807v2: introduction and §7.4 (Theorems 4–5). The UC Irvine archive copy did not download in this session.
- Holzbaur et al., arXiv:1903.12552 abstract and v5 HTML.
- Jia–Jafar, arXiv:1908.10854 abstract.
- Tajeddine et al., arXiv:1806.08006v3 abstract.
- Sun–Tao–Xu–Zhang, arXiv:2603.10769v1 abstract.
- Sun–Zhang, arXiv:2610.37412v1 abstract.
- Crossref records for all journal DOIs.
