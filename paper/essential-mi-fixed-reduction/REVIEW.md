---
paper: essential-mi-fixed-reduction
editorial_status: t-it-ready
verified: 2026-12-06
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: source-coding
review_rounds: 3
last_reviewed: 2026-12-07
verdict_summary: "Verified Note Preprint: exact fixed-reduction large-alphabet retention limit c_r = r(r+1)ln(1+1/r), universal O_r(N^{-1/3}) single-merge upper bound, and matching uniform-marginal lower bound are kernel-verified in Lean 4 and passed Pass-2 adversarial review after all blocking proof and alignment revisions."
next_steps: "Verified Note Preprint; archived and published on the companion site."
tags: [essential-mutual-information, quantizers, alphabet-reduction, laplace-transform, kl-divergence, lean4-verified]
---

# Peer Review & Editorial Ledger: `essential-mi-fixed-reduction`

## Editorial Verdict

- **Status:** `Verified Note Preprint`
- **Preprint category:** `Note Preprint` — focused, sharp resolution of the fixed-reduction asymptotic regime $M = N - r$ ($N \to \infty$) of Abu-Mostafa's 1987 worst-case quantization problem, combining two crisp analytic KL Bregman inequalities with a matching combinatorial witness.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-Pass-2 revision):**
  - **Correctness & Rigor:** `5/5` (all blocking prose errors from Pass 2 repaired; exact 1-to-1 match with kernel-verified Lean 4 suite `InfoTheory.PaperProofs.EssentialMIFixedReduction`)
  - **Originality & Technical Novelty:** `4/5` (exact transcendental constant $c_r = r(r+1)\ln(1+1/r)$, novel Laplace-transform averaging + clipped-dual KL absorption architecture, and disjoint-block uniform-marginal witness)
  - **Significance & Scope:** `3/5` (clears the Note bar: settles the fixed-$r$ asymptotic regime of Abu-Mostafa 1987, strictly sharpens Bhatt et al. 2021 Prop. 1, and proves asymptotic extremality of uniform marginals and single-cell merges)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean $M$ vs. $L$ disambiguation, airtight self-contained proofs, zero repo leakage)
- **Standalone compliance:** Zero codebase/catalog/Lean-identifier leakage verified; required personal-capacity disclaimer present in Acknowledgment; 0 uncited `.bib` entries.
- **Build check:** `python3 scripts/check_papers.py --strict-bib --compile essential-mi-fixed-reduction` — `0 errors, 0 warnings, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* referee could object on two grounds: (1) **regime narrowness** — fixing $r = N - M$ as $N \to \infty$ addresses only the near-lossless tail where Bhatt *et al.* (2021, Prop. 1) already retain $1 - (r+1)/N \to 1$ of the mutual information, while proportional reduction $a(N, \lfloor \alpha N \rfloor)$ and small fixed $M \ge 3$ (starting at $a(4, 3)$) remain open; and (2) **non-explicit finite-$N$ remainder** — Theorem 1 gives an $O_r(N^{-1/3})$ remainder with a large implicit constant $C_r$ (versus $O_r(N^{-1})$ in Theorem 2).

**Why this objection is overcome for a Note Preprint:** Neither the known universal bound ($r+1$) nor the quadratic/$\chi^2$ heuristic ($r$) predicts the true transcendental constant $c_r = r(r+1)\ln(1+1/r)$, and establishing it requires genuinely new, reusable KL Bregman inequalities (Laplace-transform averaging via complete monotonicity and clipped-dual KL absorption) alongside a clean combinatorial witness showing that both uniform marginals and single-cell merges are asymptotically extremal. That cleanly merits a **Verified Note Preprint**.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean 4 declaration (`InfoTheory.PaperProofs.EssentialMIFixedReduction.*`) | Verdict |
|---|---|---|
| §II Centroid, cell loss, single-merge loss, $r < c_r < r+1$ | `weighted_kl_centroid`, `mutualInfo_loss_eq_weighted_cells`, `exists_structured_single_merge_quantizer`, `singleMergeLoss_eq_contributions`, `lt_cConst`, `cConst_lt_add_one` | `MATCH` |
| Lemma 1(1)–(3) (Scalar mixing & Laplace averaging) | `phi_mixing_lower`, `tendsto_laplaceKernel`, `tendsto_laplaceMoment`, `laplace_averaging`, `iid_klJensen_gap_le` | `MATCH` |
| Eq. (14) Comparable-mass bound | `iidInjectiveMass_uniform`, `iidInjectiveMass_uniform_ge`, `exists_injective_le_of_iid_average`, `comparable_mass_bound_of_supported`, `dense_bin_charge` | `MATCH` |
| Lemma 2 (Clipped-dual KL absorption) | `kl_absorption`, `small_group_merge_loss`, `exists_sparse_merge_charge` | `MATCH` |
| Theorem 1 (Universal single-merge upper bound, all $L \ge 1$) | `exists_single_merge_fixed_reduction_bound` | `MATCH` |
| Theorem 2 (Matching uniform-marginal lower bound) | `fixedReductionWitness_relative_loss`, `exists_uniform_witness_finite_loss`, `exists_uniform_witness_loss_ge` | `MATCH` |
| Theorem 3 (Exact large-alphabet limit for $a$ and $a_{\mathrm{unif}}$) | `fixed_reduction_limits_of_quantizer_bounds`, `essentialAvgMI_fixed_reduction_limit` | `MATCH` |
| Corollary 1 (Strict violation of $(N-r-1)/(N-1)$) | `essentialAvgMI_eventually_lt_linear` | `MATCH` |
| Remark 1 (Unrestricted target alphabet limit $a^*(N, N-r)$) | Explicitly labelled as not separately formalized in Lean 4 | `COMPLIANT` |
| Remark 2 (First-order proportional limit, Eq. (first-order)) | Lower bound cited from Bhatt et al. (2021, Prop. 1); elementary upper-bound construction explicitly labelled as not formally verified in Lean 4 | `COMPLIANT` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / bibliographic record | Equations / theorems checked |
|---|---|---|---|
| Abu-Mostafa (1987) | Published chapter, *Open Problems in Communication and Computation* (Cover & Gopinath, eds.), pp. 75–76 | DOI `10.1007/978-1-4612-4808-8_18` | Definition of $a(N, M)$ on $[N] \times [M]$ and $a(3, 2) < 1$ |
| Bhatt, Nazer, Ordentlich, Polyanskiy (2021) | *IEEE Trans. Inf. Theory* 67(4), pp. 2472–2487, Apr. 2021 (and `arXiv:1812.03031`) | DOI `10.1109/TIT.2021.3061630` | Prop. 1 ($a(N, M) \ge (M-1)/N$, uniform over finite $|\mathcal{C}|$) |
| Kurkoski & Yagi (2014) | *IEEE Trans. Inf. Theory* 60(8), pp. 4544–4552, Aug. 2014 (`arXiv:1107.5637`) | DOI `10.1109/TIT.2014.2327016` | Optimal DMC-output quantization framing |
| Kartowsky & Tal (2019) | *IEEE Trans. Inf. Theory* 65(8), pp. 4821–4834, Aug. 2019 (`arXiv:1701.02119`) | DOI `10.1109/TIT.2019.2908660` | Greedy-merge absolute-loss power-law bounds |
| Cover & Thomas (2006) | *Elements of Information Theory*, 2nd ed., Wiley | ISBN `978-0-471-24195-9` | Ch. 2 mutual information and KL divergence conventions |

## Round-by-Round Review Log

### Round 1 (2026-12-06, Author Draft)
- Drafted standalone IEEEtran Note preprint aligned with `InfoTheory.PaperProofs.EssentialMIFixedReduction` (30 modules, 33 guarded declarations, standard axioms only, kernel-replayed with `leanchecker`).
- Compiled with `tectonic` and verified 0 lint errors/warnings via `check_papers.py --strict-bib --compile`.

### Round 2 (2026-12-06, Fresh-Context Adversarial Referee & Revision)
- **Independent fresh-context referee audit** identified five blocking issues (B1–B5) and minor polish items:
  1. **B1 (Lemma 2 proof):** Replaced false $B(x, a) - B(x_0, a) \le a e^{-H}$ step with the exact Legendre dual gap identity $B(x, a) - [t(x-a) - a F(t)] = B(x, a e^t)$ plus quadratic Taylor envelopes for $F(z)$ and $\phi(e^t) = e^t F(-t)$, matching `Absorption.lean`.
  2. **B2 (Theorem 2 Step 1):** Fixed $(t-1)M > (t-1)rt \ge t^2-1$ (which failed at $r = 1$) to the exact integer identity $M \ge t + 1 \implies t(M-t) - (M-1) = (t-1)(M-t-1) \ge 0$, matching `MatchingLower.lean`.
  3. **B3 (Section V Taylor coefficient):** Corrected $-1/(12r)$ to $-1/(6r)$ in $c_r = r + \frac{1}{2} - \frac{1}{6r} + O(r^{-2})$.
  4. **B4 (§1.6 & §1.3 domain of $a(N, M)$):** Aligned Eq. (1) and Abstract with Abu-Mostafa (1987) and Lean's `essentialAvgMI` ($[N] \times [M]$), kept Theorem 1 uniform over all finite target alphabet sizes $L \ge 1$, and moved the unrestricted-target limit $a^*(N, N-r)$ into labelled Remark 1.
  5. **B5 (Notation clash on $M$):** Reserved $M$ strictly for quantizer output cardinality and renamed arbitrary target alphabet size to $L \ge 1$ throughout Section II and Theorem 1.
  6. **Polish:** Fixed Section II zero-marginal edge cases ($B(0,0) := 0$), Lemma 1(2) unified integration-by-parts boundary identity, comparable-mass KL-centroid step, $d \in \{0, 1, 2, \dots\}$ indexing, removed unused macros, and upgraded `REVIEW.md` to full schema compliance.
- **Disposition:** All blocking issues resolved; promoted to `t-it-ready` (`Verified Note Preprint`, `verified: 2026-12-06`).

### Round 3 (2026-12-07, Post-Acceptance Erratum to Open Problem 1)
- **Issue:** Open problem 1 asked for $\lim_{N\to\infty} a(N, \lfloor \alpha N \rfloor)$ as if unknown. It is already forced to equal $\alpha$ by the sandwich $(M-1)/N \le a(N, M) \le (M-1)/(N-1)$: the lower bound is Bhatt et al. (2021, Prop. 1); the upper bound is an elementary weak-dependence construction (binary target, letter masses $\propto \beta^{-2(s-1)}$, centred posterior offsets $\propto (0, \beta, \dots, \beta^{N-1})$, so each light letter carries one unit of variance and each cell explains at most $1 + O(\beta^{-1})$, the heavy-letter cell only $O(\beta^{-2})$). The reviewer re-derived the construction and the limit; both $(\lfloor \alpha N \rfloor - 1)/N$ and $(\lfloor \alpha N \rfloor - 1)/(N-1)$ tend to $\alpha$. The same sandwich gives $(N-M)/(N-1) \le \lambda(N, M) := N(1 - a(N, M)) - (N - M) \le 1$.
- **Change:** Added Remark 2 (labelled not formally verified in Lean 4) stating the sandwich, its sources, and the first-order limit $\alpha$. Rewrote open problem 1 to ask for the second-order proportional deficit $\lambda(\alpha)$, noting that the sandwich only places it in $[1-\alpha, 1]$, that the fixed-$r$ deficit is $c_r - r = \tfrac12 - \tfrac1{6r} + O(r^{-2})$ (Theorem 3) against $(N-M)/(N-1) \to 0$ for the linear benchmark, and asking whether $\lambda(\alpha) \to \tfrac12$ as $\alpha \to 1^-$. The "Strongest Case for Rejection" above should be read with this correction: proportional reduction is open only at second order.
- **Scope:** No theorem, lemma, corollary, constant, or Lean correspondence changed; scores, `editorial_status`, and `paper_type` are unchanged.
