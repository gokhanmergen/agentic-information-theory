---
paper: gaussian-three-description-md-converse
editorial_status: t-it-ready
verified: 2026-12-03
paper_type: note
target_venue: "AI (Agentic) Trans. Inf. Theory (Note)"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-04
verdict_summary: "Verified after fresh-context referee: Theorem 1 (exact one-bit value of the optimized Tian-Mohajer-Diggavi converse and the operational floor 1+1/512 at (17/32,1/16,1/20)) matches the Lean theorem strict_gap; the frozen bound matches TMD (25)-(27) and the Song-Shao-Chen Gaussian evaluation; all proof steps and roundings re-checked; no prior non-tightness result found."
next_steps: "Verified; coordinator Lean 4 build, standard-axiom guard, and leanchecker replay verified (2026-12-05). Optional: compare TMD equation numbers against the IEEE journal version if it becomes accessible."
tags: [multiple-descriptions, gaussian-sources, rate-distortion, converse, lean-verified]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

**Verified as a Note (`t-it-ready`, verified 2026-12-03; fresh-context referee 2026-12-04; coordinator Lean 4 replay verified 2026-12-05).** *(Historical Round 1 note below: originally staged at `major-update` prior to the Round 2 fresh-context referee pass.)*
The original Gaussian-auxiliary family and the standard squared-error
operational model agree with the Lean objects. Theorem 1 gives the
rational witness and the exact certified weak lower inequality.
The full rate region remains open. The stronger analytical
interior-optimizer example and generalized converse in the earlier
attempt are outside the manuscript's theorem.

## Round 1, 2026-12-03, codex-publication-c

### Adversarial source-form audit

- **Benchmark and units.** I checked the TMD author manuscript
  [arXiv:0810.3631v1](https://arxiv.org/abs/0810.3631), §2.1 (1)–(11),
  §3.1.2 (23)–(28), and §6.3 Theorem 6.4 (115). The rate definition uses
  finite cardinalities and expected per-letter distortion at all nonempty
  subsets, with a common additive slack for all sufficiently large
  blocklengths. The sum-rate argument has three singleton terms, three
  pair increments with weights 1/2, and one central increment. Substitute
  the Gaussian evaluations (26) and (27) into (25), divide by three,
  and replace each `(D+d)/(1+d)` by `D+(1-D)d/(1+d)`. This gives the
  coefficients and signs in the Lean definition. On the equal-rate
  ray the Gaussian weighted version uses `f_k(A) ≤ (Σ_i A_i)/k`
  (Lemma 2.4), with equality for equal weights. The manuscript's claim
  concerns the specified Gaussian remote-source family. The historical
  paper offers an approximation and explicitly allows that the
  converse might be strict.
- **Published version access.** The [IEEE journal record](https://doi.org/10.1109/TIT.2009.2023704)
  and [EPFL journal metadata](https://infoscience.epfl.ch/handle/20.500.14299/38882)
  identify vol. 55, no. 8, pp. 3869–3891. The IEEE full text was unavailable
  via the publisher route. OpenAlex lists the author manuscript as the
  publicly accessible full text. Both [Tian's publications list](https://tiangroup.engr.tamu.edu/publications/)
  and [Mohajer's publications list](https://ece.umn.edu/~soheil/Publications.html)
  link that author manuscript under the journal citation. The cited
  equation numbers here are from that version. I independently
  compared the published Song–Shao–Chen Gaussian evaluation below.
- **Boundary optimizer.** Finite variances `d₁ ≥ d₂ > 0` give
  `0 < b ≤ a < 1`. Their image is dense in the closed triangle
  `0 ≤ b ≤ a ≤ 1`, and all logarithm arguments remain positive for
  positive distortion targets. Thus the exact closure endpoint
  `(a,b)=(1,0)` represents a supremum of permissible original
  witnesses. Each term is nonnegative on the triangle, so
  `ENNReal.ofReal` agrees with the real bound.
- **Operational fidelity.** Expanding the frozen predicate gives
  independent `N(0,1)` coordinates, finite measurable encoders,
  deterministic decoders for all seven subsets, and the floored
  alphabet bound at rate `R+ε`. Embedding a smaller message alphabet
  in the common alphabet preserves all rate and distortion constraints.
  The code law in the proof is the Gaussian product evaluated in the
  distortion integral. The proof uses any available positive blocklength
  at the requested slack. Both the all-sufficiently-large and the
  unbounded-subsequence conventions imply such a blocklength.
  The operational set is nonempty: a clipped scalar finite-grid
  quantizer can approach any strictly positive distortion, and
  replicating its output in all three descriptions suffices at a
  finite rate. The infimum inequality is uniform over all achievable rates.

### Novelty and nearby results

- [Ozarow, journal scan](https://archive.decromancer.ca/vtda.org/pubs/BSTJ/vol59-1980/articles/bstj59-10-1909.pdf),
  p. 1912, Theorem 1, (3): at `R₁=R₂=ln 2` nats and `d₁=d₂=17/32`,
  `Π=Δ=(15/32)²`, so the achievable pair limit is `d₃=1/16`.
  This is allowed for each isolated pair. The separation depends
  on all three pairs sharing the same singleton reconstructions.
- [Wang–Viswanath 2007, author revision](https://pramodv.ece.illinois.edu/pubs/MD_revise1.pdf),
  §§2.1–2.3, in particular Theorem 1 and (6), and
  [Wang–Viswanath 2009, published PDF](https://pramodv.ece.illinois.edu/pubs/WV08.pdf),
  §II and Theorem 1: the first paper enforces individual and central
  distortions. The second permits any fixed first receiver level
  and a central target, so pair and central levels omit the separate
  singleton requirement.
- [Song–Shao–Chen 2014, published PDF](https://www.ece.mcmaster.ca/~junchen/IT_SMDC_published.pdf),
  pp. 7549–7550, Theorem 1 and Corollary 1, and pp. 7555–7556,
  Theorems 6–9 and Corollaries 10–12. For the Gaussian evaluation set
  source variance to one, `L=3`, and `α_k=L/k`. The outer
  maximization takes remote-chain endpoints 1 and 0. For each
  monotone chain the logarithmic summands decrease with the
  reconstruction variances, so the inner minimizer is the largest
  permitted distortion vector. Division by three gives exactly (3)
  of the manuscript. The unrelaxed joint reproduction functional
  has the same value here. To see the matching upper bound on that
  functional, use nested backward Gaussian refinements at the three
  distortions as the joint reconstruction test law. Assign the same
  level-`k` refinement to all subsets of size `k`. Each tuple
  in (2) of Song–Shao–Chen then contributes the same conditional
  mutual information as its finest member by the Markov property.
  This argument concerns the test law for that functional.
  Theorem 9 constrains levels between its two active receiver levels.
  The additional singleton level at the witness is below the
  active pair level.
- [Tian–Chen 2010, published PDF](https://www.ece.mcmaster.ca/~junchen/NewMDC_IT.pdf),
  §III-A, Theorem 2 and its outer-bound analysis. Their obstruction
  concerns the Puri–Pradhan–Ramchandran multilayer architecture.
  This paper's bound holds for arbitrary block encoders and decoders.
- [Xu–Chen–Wang 2017, published PDF](https://www.ece.mcmaster.ca/~junchen/MDtree_published.pdf),
  §§I–III and Theorem 2. The exact sum-rate expression requires
  nested or disjoint receiver subsets. The three distinct pairs
  cannot fit in that structure.
- [Viswanatha–Akyol–Rose 2013, proceedings PDF](https://scl.ece.ucsb.edu/sites/default/files/publications/d13_3_0.pdf)
  and [extended author manuscript](https://arxiv.org/abs/1305.3375),
  §IV and Theorem 4. The exact three-description cross-section omits
  one pair target. [Ahmed–Wagner, author manuscript](https://arxiv.org/abs/1002.2971),
  §VI and Theorem 11, addresses scalar Gaussian no-excess rate at
  the central receiver and pairwise no-excess in a binary erasure model.
- I searched the exact TMD and SSC titles with “strict,” “not tight,”
  “joint reconstruction,” and “optimized converse,” and searched
  2025–26 arXiv results for “symmetric Gaussian multiple descriptions,”
  “pairwise no-excess rate,” and “Gaussian multiple-description
  converse.” I found no prior operational separation or matching
  proof at this triple. The recent
  [three-source lattice work](https://www.ece.mcmaster.ca/~sorina/papers/TCOMM_RobustLatticeDSC3Sources.pdf)
  uses separate encoders and structured code design. Merhav's
  [2025 individual-sequence work](https://arxiv.org/abs/2502.16869)
  studies finite-state sequential coding.

### Mathematical and standalone checks

I inspected the projection identity, the exponential moment under
the product message law, the entropy tilt with finite alphabets,
and the cellwise rate-distortion moment including null cells.
The block estimate combines all three pair inequalities with the
nonnegative squared norm of the sum of the singleton conditional
means minus `7X/5`. The final slack margin is the exact positive
rational `599191/8160000000`. The manuscript presents a single
numbered theorem, a one-paragraph abstract, IEEE keywords, seven
used BibTeX entries, and one formal-verification paragraph.

### Verification and rendering

- Tectonic compiled the six-page IEEEtran PDF with zero errors,
  undefined references, undefined citations, or overfull hboxes.
  The build used all seven bibliography entries. I rendered and
  inspected all pages with Poppler.
- The targeted Lake build passed all 6767 jobs. Kernel replay passed
  both the new PaperProofs module and the modified Solution module.
  The combined theorem, the extracted rate floor, and the exact
  endpoint each have only the standard Lean axioms.
- The official Gaussian three-description solution verification,
  all 169 frozen statement locks, the catalog check, and the
  isolated site build all passed.

## Paper-to-Lean Map

| Manuscript item | Supporting declaration or source | Verdict |
| --- | --- | --- |
| Theorem 1, both conclusions at `(17/32,1/16,1/20)` | `InfoTheory.PaperProofs.GaussianThreeDescriptionMdConverse.strict_gap` | MATCH |
| Equation (2), the three-level Gaussian lower-bound family | TMD, author manuscript §3.1.2 (25)–(27) | CITED |
| Discussion's two-description calculation | Ozarow, published p. 1912, Theorem 1 and equation (3) | CITED |

The guarded theorem uses `InfoTheory.GaussianMD3Converse.tmd_endpoint`
and `InfoTheory.Solutions.GaussianMultipleDescriptions3.separating_rate_lower_bound`.
The public rate bound factors the existing argument out of the
previously verified `disproof`. The frozen problem file remains
untouched. Its block proof maps to `pair_correlation`, `finite_rd`,
`total_cross`, and `fixed_block_bound` in the support modules.

## Remaining Review

The coordinator's fresh-context referee must check the exact source
form and proof independently. The coordinator must repeat the kernel,
axiom, and formatting checks before validation.

## Fresh-context referee (2026-12-04)

Referee: fresh-context adversarial agent (Claude Opus 5.5). Lean sources
read as text only; no Lean, Lake or leanchecker run by this referee.

### Verdict

`t-it-ready`. Every stated result is MATCH or audited CITED, the
mathematics is correct line by line, and the novelty search found no
prior non-tightness result for this converse.

### Faithfulness, paper vs Lean (definitions unfolded)

| Manuscript item | Lean / source | Verdict |
| --- | --- | --- |
| Theorem 1, `R_TMD(17/32,1/16,1/20)=1` | `GaussianMD3Converse.tmd_endpoint` (via `strict_gap`, first conjunct) | MATCH |
| Theorem 1, `R*_sym >= 1+1/512` | `PaperProofs.GaussianThreeDescriptionMdConverse.strict_gap` (second conjunct, from `separating_rate_lower_bound`) | MATCH |
| (2)-(3), the optimized remote-source bound | TMD author version arXiv:0810.3631v1, Sec. 3.1.2, (25)-(27) | CITED (audited) |
| Discussion, Ozarow calculation | Ozarow 1980, Th. 1, (3) | CITED (arithmetic checked) |
| Remark 1 (new this round), SSC evaluation equals (3) | SSC published PDF, Cor. 1, Th. 6, Th. 7, Cor. 10 | CITED + two-line reduction; labelled "Not formally verified" and excluded in the verification paragraph |

- `tmdBoundTerm D1 D2 D3 a b` equals the bracket in (3) since
  `a + D(1-a) = D + (1-D)a = L(a)`; `tmdSymRateLowerBound` is the
  `ENNReal` supremum of `ofReal` over the closed triangle. The bracket is
  `>= 0` at `(a,b)=(1,1)`, so `ofReal` commutes with the sup and the Lean
  value equals the paper's real maximum.
- `gaussMD3SymRate` is the `ENNReal` infimum of `ofReal R` over achievable
  `R`; `ofReal(1+1/512) <= sInf` is equivalent to "every achievable `R`
  is at least `1+1/512`", which is the paper's statement.
- `IsGaussMD3SymAchievable`: `0 <= R`; for every `eps>0` there is `N>0`
  with codes for all `n >= N`; common alphabet `Fin (max 1 floor(2^{n(R+eps)}))`;
  measurable encoders, arbitrary decoders for all seven subsets;
  per-letter MSE as a Gaussian-density `lintegral`, bounded by
  `D_{|S|}+eps`. This is the paper's (1), including the stated
  common-alphabet equivalence.
- `fixed_block_bound` is exactly (8) of the paper with the same constants
  (`9/5`, `49/25`, `96`, `1/510`, `8 eps`); `fixed_bound_excludes_rate`
  uses `eps=10^-6` and `log 2 <= 1` exactly as printed.

### Faithfulness, frozen statement vs published problem

- **TMD.** Re-read arXiv:0810.3631v1 (author version; IEEE full text not
  obtained), Sec. 3.1.2, pp. 10-12: (25) has three singleton terms
  `I(S_i;Y1)`, three pair brackets with weight 1/2 and one central bracket;
  Lemma 3.1 (26)-(27) gives `n/2 log((1+d_a)/(D+d_a))` and
  `n/2 log((1+d_b)(D+d_a)/((1+d_a)(D+d_b)))`; the central bracket uses
  `d_b=0, d_a=d2`. Dividing by `3n` gives (2) of the paper exactly, with
  `d1 = sigma1^2+sigma2^2 >= d2 = sigma2^2 > 0`. TMD p. 12 states that one
  could optimize within this family; footnote 3 restricts `Y1,Y2` to
  Gaussians, which matches the paper's wording.
- **Song-Shao-Chen.** Read the published PDF (IEEE T-IT 60(12),
  pp. 7547-7567, author-hosted), Sec. IV, pp. 7555-7556. With `lambda=1`,
  `omega` has summands `(alpha_k/2) log[(theta_{k-1}+delta_k-theta_{k-1}delta_k)/(theta_k+delta_k-theta_k delta_k)]`,
  `D(d)=prod [0,d_k]` (p. 7551), `r(d)=psi(alpha*,d)` with `alpha*_k=L/k`
  (Cor. 10). I re-derived: for nonincreasing `theta` each summand is
  nonincreasing in `delta_k`; the first summand increases in `theta_0`
  and the last decreases in `theta_3`; the Th. 6 saddle point has
  nonincreasing `theta*`. Hence `r(d)/3` equals (3) for `L=3`. The frozen
  docstring's claim is correct, and I added it to the paper as Remark 1
  (not formally verified), which strengthens the significance: the
  Gaussian evaluation of the general single-letter SSC bound is also not
  tight.
- **Wang-Viswanath.** 2007 (individual + central, sum rate characterized)
  and 2009 (first level all `k`-subsets plus central; exact for `k=2,L=3`)
  are described correctly in the Introduction. Neither imposes the
  singleton level together with the pair level, which is what drives
  Theorem 1.

### Mathematics (re-derived)

- Endpoint: `L1(a)=(1+L2(a))/2` at `D1=17/32, D2=1/16`, so
  `L1^2-L2=((1-L2)/2)^2 >= 0`; `(1+15b)^3-(1+19b)^2 = 7b+314b^2+3375b^3`;
  value 1 at `(1,0)`. Correct.
- (4): Jensen on the product law, `E exp(<X,X'>/16) = E exp(|X|^2/512)
  = (1-1/256)^{-n/2}`, and `(n/2)ln(256/255) <= n/510`. Correct direction.
- (6): `E e^{T_u(X)} = (2pi)^{-n/2}(pi/8)^{n/2} = 16^{-n/2} = 4^{-n}`.
  Cellwise Jensen then averaging gives `H(J) >= n ln 4 + (n-16E|X-z_J|^2)/2`.
  Correct.
- (7)-(8): `E||A1+A2+A3-(7/5)X||^2 >= 0` with `E<X,A_i> = E_i` gives (7);
  `(27/5)(15/32)-49/25 = 457/800`, so the left side of (8) divided by `n`
  is `457/76800 - 9 eps/160 - 1/510`.
- Separation: right side over `n` is at most `2(R-1+eps)ln2 + 8eps <
  1/256 + 10 eps` for `R < 1+1/512` (both signs of `R-1+eps` covered).
  Margin: `457/76800 - 1/510 - 1/256 = 0.0000835 > 10.06e-6`. Rounding
  directions are correct.

### Novelty

Searched (Dec 2026): exact TMD/SSC titles with "not tight", "loose",
"strict"; "no two-description excess rate"; "three descriptions" Gaussian
multiple description outer bound 2023-2026; SSC seminar slides (their
"not tight in general" refers to two descriptions, Zhang-Berger).
Checked Tian-Chen 2010 Sec. III (published PDF): the no two-description
excess rate case is exactly the regime of Theorem 1, but their results
are achievability and a PPR-architecture outer bound. SSC Th. 9 constrains
only levels above the active level (or between two active levels); at
this triple `R_{1,3}(17/32,1/20) ~ 2.27 < 3` bits, so Th. 9(3) does not
apply, and Th. 9(1) with level 2 constrains only `D3`. No prior explicit
non-tightness of this converse was found. Novelty is adequate for a
short regular paper.

### Edits made this round

- Abstract: "is strict" -> "is not tight" (clarity; 147 words).
- Introduction: accurate one-sentence description of SSC 2014; added an
  organization sentence.
- Section II: marked the finiteness paragraph as a standard fact not
  used in Theorem 1 (it is not Lean-verified).
- Discussion: positioned Theorem 1 in the Tian-Chen no two-description
  excess rate regime; added Remark 1 (not formally verified) showing the
  SSC Gaussian single-letter bound coincides with (3); the formal-
  verification paragraph now states it does not cover Remark 1.

### Standards and compile

- `tectonic -X compile main.tex`: 0 errors, 0 undefined references or
  citations, 0 overfull hboxes (log checked). Fonts embed as TeX Gyre
  Termes X (Times) under `newtxtext`.
- Abstract one paragraph, 147 words, no displays, `\cite` or `\ref`.
- No leakage (grep for catalog, frozen, `InfoTheory`, paths, tool names).
- Author line, AI-agent footnote and Acknowledgment follow Sec. 1.4.
- All seven BibTeX entries are cited; volumes, issues, pages and DOIs of
  SSC, Tian-Chen and Xu-Chen-Wang were checked against the published PDFs.
