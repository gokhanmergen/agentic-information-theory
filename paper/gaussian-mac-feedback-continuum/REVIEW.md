---
paper: gaussian-mac-feedback-continuum
editorial_status: t-it-ready
verified: 2026-12-06
paper_type: full-paper
human_contributors: []
target_venue: "Full-Paper Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Verified Full-Paper Preprint: proves exact all-SNR linear-feedback optimality along the entire non-symmetric continuum (1, lambda, lambda) for lambda in [0, lambda_U(P/N)] on the 3-user Gaussian MAC; kernel-verified in Lean 4 and passed Pass-2 adversarial review after all blocking revisions."
next_steps: "Verified Full-Paper Preprint; archived and published on the companion site."
tags: [gaussian-mac, feedback-capacity, linear-feedback, cut-set-bound, rate-splitting, lean4-verified]
---

# Peer Review & Editorial Ledger: `gaussian-mac-feedback-continuum`

## Editorial Verdict

- **Status:** `Verified Full-Paper Preprint`
- **Preprint category:** `Full-Paper Preprint` — delivers the first exact all-SNR non-symmetric linear-feedback optimality continuum for the $K = 3$ Gaussian MAC, uniting four analytical pillars (closed-form four-mode rational KKT algebra, operational genie-aided nonlinear converse, deterministic paired-use linear-feedback coding for all blocklengths, and derandomized Gaussian overlay rate-splitting with compact continuation to $\lambda = 0$).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-Pass-2 revision):**
  - **Correctness & Rigor:** `5/5` (all blocking prose proof and guard items from Pass 2 repaired; exact 1-to-1 match with kernel-verified Lean 4 suite `InfoTheory.PaperProofs.GaussianMacFeedbackCorner`)
  - **Originality & Technical Novelty:** `4/5` (closed-form 4-mode rational covariance and shifted-positive-polynomial KKT cone, paired-use operational achievability, and derandomized Gaussian overlay with exact message-count truncation)
  - **Significance & Scope:** `4/5` (first unrestricted non-symmetric boundary continuum for $K = 3$ Gaussian MAC with feedback across all SNRs, covering $> 96\%$ of $\lambda \in [0, 1]$ for $P/N \ge 1$)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean complex-to-real encoding exposition, zero notation collisions, zero repo leakage)
- **Standalone compliance:** Zero codebase/catalog/Lean-identifier leakage verified; required personal-capacity disclaimer present in Acknowledgment; 0 uncited `.bib` entries; 0 PDF bookmark warnings.
- **Build check:** `python3 scripts/check_papers.py --strict-bib --compile gaussian-mac-feedback-continuum` — `0 errors, 0 warnings, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue that the manuscript does not settle the full $K = 3$ conjecture $\overline{\mathcal{C}}_{\mathrm{FB}}(3, P, N) = \overline{\mathcal{C}}_{\mathrm{LF}}(3, P, N)$: its converse relies solely on the cut-set bound (not dependence-balance bounds), so at low SNR ($P/N \le 0.3$) $\lambda_U(P/N)$ is small, and at every SNR both the narrow interval $(\lambda_U(P/N), 1)$ and the entire two-dominant-user regime $\lambda > 1$ (plus fully asymmetric weights) remain open.

**Why this objection is overcome for a Full-Paper Preprint:** Prior to this work, *no* non-symmetric positive-weight supporting hyperplane of $\overline{\mathcal{C}}_{\mathrm{FB}}(3, P, N)$ was known to be achieved by linear feedback at *any* positive SNR. Discovering an exact all-SNR rational four-mode KKT family tight on five cuts and proving end-to-end operational achievability and converse across the full continuum $[0, \lambda_U(P/N)]$ (covering $> 96\%$ of $[0, 1]$ for all $P/N \ge 1$) is a substantive, self-contained advance on a 40-year-old problem.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean 4 declaration (`InfoTheory.PaperProofs.GaussianMacFeedbackCorner.*`) | Verdict |
|---|---|---|
| Prop. 1(1) (Five tight cuts) | `tight_cut` | `MATCH` |
| Prop. 1(2) (KKT rays & $0 < \lambda_L < \lambda_U$) | `rayL_nonneg`, `rayU_nonneg`, `weight_first_L_pos`, `weight_first_U_pos`, `stationary_L`, `stationary_U`, `lambdaL_lt_lambdaU` (Eq. (12) scales `rayUBelow` by $B > 1$) | `MATCH` |
| Prop. 1(3) (Power bijection & equal-power curve) | `power_map_bijective`, `equal_power_curve` (both in `run_cmd` axiom guard) | `MATCH` |
| Lemma 1 (Operational tangent certificate converse) | `TangentCertificate.operational`, `fixed_u_code_converse`, `fixed_u_averaged_converse` | `MATCH` |
| Theorem 1(1)–(2) (All-SNR corner & split converses) | `corner_support_L`, `corner_support_U`, `all_snr_corner_converse`, `split_arc_support`, `all_snr_split_converse` | `MATCH` |
| Lemma 2(1)–(3) (Paired-use linear code, energy, achievability) | `fourModeCode_linear`, `information_tendsto`, `fourMode_stationary_energy`, `fourModeCode_block_energy`, `fourMode_base_family`, `fourMode_strict_achievable` | `MATCH` |
| Theorem 2 (All-SNR unsplit corner optimality) | `corner_mem_linearClosure`, `all_snr_corner` | `MATCH` |
| Lemma 3(1)–(3) (Overlay moments, LLR error, selection, truncation) | `splitConditionalEnergy_mean`, `splitConditionalEnergy_variance`, `gaussian_overlay_error_bound`, `select_split_codebook`, `derandomize_gaussian_overlay`, `truncate_first_user` | `MATCH` |
| Theorem 3(1)–(3) (All-SNR continuum) | `fourMode_split_strict`, `continuous_split_parameters`, `splitRate_mem_linearClosure`, `all_snr_continuum` | `MATCH` |
| Table 1, Remark 1, Remark 2 | Explicitly labelled as not formally verified in Lean 4 inside Remarks | `COMPLIANT` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / bibliographic record | Equations / theorems checked |
|---|---|---|---|
| Ozarow (1984) | *IEEE Trans. Inf. Theory* 30(4), pp. 623–629, Jul. 1984 | DOI `10.1109/TIT.1984.1056934` | $K = 2$ Gaussian MAC feedback capacity region and linear-feedback optimality |
| Kramer (2002) | *IEEE Trans. Inf. Theory* 48(6), pp. 1423–1438, Jun. 2002 | DOI `10.1109/TIT.2002.1003831` | Symmetric complex linear-feedback scheme for $K \ge 3$ |
| Ardestanizadeh, Wigger, Kim, Javidi (2012) | *IEEE Trans. Inf. Theory* 58(1), pp. 224–236, Jan. 2012 (author copy `arXiv:1002.1781`) | DOI `10.1109/TIT.2011.2169533` | Theorems 1–2, Sec. IV (linear-feedback sum-capacity via LQG) |
| Belhadj Amor, Steinberg, Wigger (2015) | *IEEE Trans. Inf. Theory* 61(11), pp. 5976–5998, Nov. 2015 (author copy `arXiv:1404.2584`) | DOI `10.1109/TIT.2015.2477092` | MIMO MAC–BC linear-feedback duality scope |
| Sula, Gastpar, Kramer (2020) | *IEEE Trans. Inf. Theory* 66(5), pp. 2860–2871, May 2020 (author copy `arXiv:1811.09525`) | DOI `10.1109/TIT.2019.2951000` | Unrestricted symmetric feedback sum-capacity for $K \ge 3$ |
| Cover & Thomas (2006) & El Gamal & Kim (2011) | Published textbooks | Wiley / Cambridge Univ. Press | Causal AWGN converse, Fano's inequality, feedback MAC definitions |

## Round-by-Round Review Log

### Round 1 (2026-12-06, Author Draft)
- Drafted standalone IEEEtran Full Paper aligned with `InfoTheory.PaperProofs.GaussianMacFeedbackCorner` (9 modules, 38 guarded declarations, standard axioms only, kernel-replayed with `leanchecker`).
- Compiled with `tectonic` and verified 0 lint errors/warnings via `check_papers.py --strict-bib --compile`.

### Round 2 (2026-12-06, Fresh-Context Adversarial Referee & Revision)
- **Independent fresh-context referee audit** independently checked every algebraic identity in exact rational arithmetic and all 28 entries of Table 1, and flagged six blocking items:
  1. **B1 (Section V paired-use complex-to-real encoding):** Fixed encoding to user 1 owning two complex modes $(\theta_1, \theta_2) \in \CC^2$ (four real coords, sending $u_{t,1} = s_{t,1} + s_{t,2}$), user 2 owning $\theta_3 \in \CC$ (sending $s_{t,3}$), and user 3 owning $\theta_4 \in \CC$ (sending $s_{t,4}$) independently over real pairs $(2t+1, 2t+2)$; fixed off-by-one noise indexing $\zeta_t = Z_{2t+1} + i Z_{2t+2}$; wrote explicit linear estimator $\hat\theta = \sum_{r=0}^{m-1} A^{-(r+1)} g \Upsilon_r = \theta(W) - A^{-m} s_m$.
  2. **B2 (Lemma 3(1) fourth-moment conditioning):** Kept conditioning on $W_{\mathrm{base}}$ inside the square before applying the Gaussian fourth-moment bound, matching `RateSplitArc.lean`.
  3. **B3 (Theorem 3(2) boundary injectivity):** Added the third boundary segment $(1, M] \times \{1\}$ ($p_2 = 0$, $p_1 = B^2 - 1$ strictly increasing), matching `SplitSlope.lean`.
  4. **B4 (Section VII scope qualification):** Qualified the uncovered gap to $\lambda \in [0, 1]$ and noted candidly that $\lambda > 1$ and fully asymmetric weights remain open.
  5. **B5 (PDF bookmark):** Wrapped $\lambda = 0$ in `\texorpdfstring{$\lambda = 0$}{lambda = 0}` in Section VI.B.
  6. **B6 (Guard & schema):** Added `equal_power_curve` to the `run_cmd` axiom guard in `GaussianMacFeedbackCorner.lean` (rebuilt and kernel-replayed via `leanchecker`), aligned Lemma 2(2) seed bound to $|\theta_p(W)| \le 2$, and upgraded `REVIEW.md` to full schema compliance.
  7. **Polish:** Eliminated $p_1, p_2$ collision in Section III ($z^+, z^-$), added Section I technical barrier and organization paragraph, updated Remark 1 minimum $\lambda_U \approx 0.9615$ at $P/N \approx 7.48$, clarified midpoint base rate $\widetilde R_{1,\mathrm{base}}$, and used the self-contained $q \uparrow P$ closure limit at $\lambda = 0$.
- **Disposition:** All blocking issues resolved; promoted to `t-it-ready` (`Verified Full-Paper Preprint`, `verified: 2026-12-06`).
