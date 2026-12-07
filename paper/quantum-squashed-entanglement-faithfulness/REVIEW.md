---
paper: quantum-squashed-entanglement-faithfulness
editorial_status: t-it-ready
accepted: 2026-12-06
paper_type: full-paper
authors: ["Leonard MacEachern", "Gökhan Mergen"]
human_contributors: ["Leonard MacEachern | maceacla | mathematical proof and Lean 4 formalization"]
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 2
last_reviewed: 2026-12-06
verdict_summary: "Accepted as a Full-Paper Preprint (scores 5/4/4/4): proves the optimal inverse-minimum-dimension faithfulness bound E_sq(rho) >= T(rho, SEP)^2 / (6 min(d_A, d_B) ln 2) via a self-contained 12-atom complex Gaussian quadrature, quadratic score tilt, twice-pinched recovery, potential cancellation, and resolvent-integral Umegaki DPI; all numbered results are kernel-verified in Lean 4 and passed Pass-2 adversarial referee audit."
next_steps: "None (accepted Full-Paper Preprint)."
tags: [squashed-entanglement, quantum-information, faithfulness, one-way-locc, gaussian-quadrature, spectral-pinching]
---

# Peer Review & Editorial Ledger: `quantum-squashed-entanglement-faithfulness`

## Editorial Verdict

- **Status:** `Accepted Full-Paper Preprint` (`t-it-ready`, `paper_type: full-paper`)
- **Preprint category:** `Full-Paper Preprint` — settles the sharp inverse-minimum-dimension exponent $\alpha = 1$ for quadratic trace-distance faithfulness of squashed entanglement via a completely self-contained, black-box-free, reusable proof architecture (12-atom complex Gaussian quadrature, quadratic score tilt, Petz-free one-way entropy-gain theorem, and resolvent-integral Umegaki DPI).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, post-Pass-2 revision):**
  - **Correctness & Rigor:** `5/5` (all numbered results Lean-verified via `verify_proof.py --verify`; all Pass-2 mathematical/citation fixes applied)
  - **Originality & Technical Novelty:** `4/5`
  - **Significance & Scope:** `4/5`
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** Zero repository/catalog leakage verified (`check_papers.py --strict-bib --compile`).
- **Attribution note:** Leonard MacEachern is registered in `contributors/humans.yml` (`maceacla`, Carleton University, ORCID `0009-0006-4396-520X`) and listed as first co-author at the project lead's direction (with non-self-referential contribution disclosure in `\thanks` and `\section*{Acknowledgment}`).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Pass-2 adversarial objection:** (i) Combining Li–Winter (2014, Thm. 2: $E_{\mathrm{sq}} \ge \frac{1}{2} E_{r,\mathrm{LOCC}^\to}$) with a Hellinger/Cauchy–Schwarz step applied to the continuous complex Gaussian second-moment bound ($2d+1$) in Appendix A of Zhi Li's concurrent unrefereed preprint (`arXiv:2608.06308`, Aug./Nov. 2026) already suggests $E_{\mathrm{sq}}(\rho) \ge \frac{T^2}{2(2d+1)\ln 2}$; (ii) the main theorem certifies $c = \frac{1}{6\ln 2}$ rather than the tighter $c = \frac{1}{5\ln 2}$ or analytic spherical-design $c = \frac{1}{2\ln 2}$; (iii) the matching antisymmetric-state obstruction ($\alpha \ge 1$) is cited rather than formalized, and $\alpha = 1$ was a natural sharpening of BCY (2011) and Fawzi–Renner (2015) rather than a named conjecture in those papers.
- **Why overcome:** Zhi Li (2026) is an unrefereed preprint that never mentions squashed entanglement and relies on continuous Gaussian measures, so the sharp $\alpha = 1$ squashed-entanglement faithfulness theorem is genuinely new. Replacing external recovery-map black boxes and continuous Gaussian ensembles with an explicit 12-atom finite quadrature, a positive quadratic score tilt, and a completely self-contained Petz-free entropy-gain theorem (Theorem 2) provides a transparent, unconditional, reusable proof architecture warranting a **Full-Paper Preprint**.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Verified independently by the coordinator on 2026-12-06 via `python3 scripts/verify_proof.py --verify quantum-squashed-entanglement-faithfulness`:
`VERIFIED quantum-squashed-entanglement-faithfulness: OK proof of InfoTheory.Problems.QuantumSquashedEntanglementFaithfulness.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)`.

All declarations live in `lean/InfoTheory/Solutions/QuantumSquashedEntanglementFaithfulness.lean` under `InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness` unless another root namespace is explicitly noted.

| Stated result in `main.tex` | Backing Lean declaration | Verdict |
|---|---|---|
| Theorem 1 (`thm:main`, $c = \frac{1}{6\ln 2}$) | `proof`, `statement_of_gain_bound` (instantiates `c := 1 / (6 * Real.log 2)` at L5696 via `Regularize.statement_of_fullRank_bound`) | `MATCH` |
| Lemma 1 (`lem:reductions`) | `InfoTheory.QuantumFaithfulness.exists_traceDistance_eq_sepInf`, `faithfulness_min_one`, `statement_of_smaller_left`, `Regularize.statement_of_fullRank_bound` | `MATCH` |
| Lemma 2 (`lem:witness`) | `exists_uniform_separating_witness` | `MATCH` |
| Proposition 1 (`prop:quadrature`) | `Readout.gaussian_protocol_moments`, `InfoTheory.Squashed.FiniteGaussian.one_coordinate`, `Gaussian.mean_first`, `Gaussian.mean_second_le` | `MATCH` |
| Lemma 3 (`lem:tilt`) | `OneWayTest.tilt_gain`, `OneWayTest.exists_tilt_gain` | `MATCH` |
| Theorem 2 (`thm:entropy-gain`) | `entropyGainBound_proof` (`EntropyGainBound`) | `MATCH` |
| Lemma 4 (`lem:recovery-dpi`) | `RecoveryLocal.recover_preserves_sepCone`, `RecoveryLocal.trace_recover`, `RecoveryEntropy.relNat_comparison`, `DPI.relNat_forward_le`, `DPI.relNat_sum_le`, `DPI.relNat_instrument_le` | `MATCH` |
| Lemma 5 (`lem:master-step`) | `entropy_gain_step`, `PositiveTest.tensor_bounded`, `PositiveTest.null_readout_bound`, `spectrum_tensorWord_ncard`, `spectrum_tensorPower_ncard`, `potential_cancel` | `MATCH` |
| Remark 1 (`rem:exponent`) | Literature antisymmetric-state obstruction (Christandl–Schuch–Winter 2012); explicitly labelled not formalized in Lean 4 | `CITED` |
| Remark 2 (`rem:constants`) | Analytical constant tightenings ($1/(5\ln 2)$, spherical 3-design $1/(2\ln 2)$); explicitly labelled not formally verified in Lean 4 | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Brandão–Christandl–Yard (2011) | Published metadata + arXiv:1010.1750v5 (checked in 2026-12-01 audit) | `https://doi.org/10.1007/s00220-011-1302-1` | $\frac{1}{16\ln 2}\|\rho-\sigma\|_{\mathrm{LOCC}^\to}^2$ bound $\Rightarrow \frac{1}{612\ln 2}\frac{T^2}{d_A d_B}$ via MWW; antisymmetric remark |
| Li–Winter (2014) | Published metadata + arXiv:1210.3181v2 (checked in 2026-12-01 & 2026-12-05 audits) | `https://doi.org/10.1007/s00220-013-1871-2` | Theorem 2 ($E_{\mathrm{sq}} \ge \frac{1}{2} E_{r,\mathrm{LOCC}^\to}$) |
| Fawzi–Renner (2015) | Published metadata + arXiv:1410.0664v3 (checked in 2026-12-01 audit) | `https://doi.org/10.1007/s00220-015-2466-x` | App. D, Cor. D.3 (quartic bound) |
| Christandl–Schuch–Winter (2012) | Published metadata | `https://doi.org/10.1007/s00220-012-1446-7` | Antisymmetric state $E_{\mathrm{sq}}$ & $T = 1/2$ |
| Sutter–Tomamichel–Harrow (2016) | Published metadata | `https://doi.org/10.1109/TIT.2016.2545680` | Pinched Petz recovery |
| Berta–Tomamichel (2024) | Published metadata | `https://doi.org/10.1007/s00220-023-04920-5` | Multivariate trace inequalities |
| Matthews–Wehner–Winter (2009) | Published metadata (Vol. 291, no. 3, pp. 813–843) | `https://doi.org/10.1007/s00220-009-0890-5` | One-way LOCC Frobenius bound ($\|X\|_{\mathrm{LOCC}^\to} \ge \|X\|_2/\sqrt{153}$) |
| Zhi Li (2026) | arXiv:2608.06308v2 (checked in 2026-12-01 audit; unrefereed) | `https://arxiv.org/abs/2608.06308` | One-way LOCC data-hiding ratio, Gaussian moment context |

## Round-by-Round Review Log

### Round 1 (2026-12-06, `gemini-neon`)
- Independently ran `python3 scripts/verify_proof.py --verify quantum-squashed-entanglement-faithfulness` (PASSED: standard axioms only, `leanchecker + CheckSolution`).
- Unfolded all 60 `-- Source:` sections of the 5,791-line Lean solution and drafted the standalone IEEEtran manuscript with self-contained Appendix A for the resolvent-integral Umegaki DPI proof.

### Round 2 (2026-12-06, fresh-context adversarial referee)
- Audited `main.tex`, `references.bib`, `README.md`, `REVIEW.md`, `contributors/humans.yml`, and the unfolded Lean declarations line by line.
- **Blocking issues identified and resolved:**
  1. Fixed factor-of-2 constant error in Eq. (2) (BCY's $\frac{1}{16\ln 2}$ $\mathrm{LOCC}^\to$ bound with MWW's $1/\sqrt{153}$ and $\|X\|_1 = 2T$ yields $\frac{1}{612\ln 2}\frac{T^2}{d_A d_B}$, not $\frac{1}{306\ln 2}$).
  2. Completed the $a=1$ argument in Lemma 1(2) proof (proving $I(A;B|E)_\tau = 0$ for every extension $\tau_{ABE}$, establishing $E_{\mathrm{sq}}(\rho) = 0$ from both sides).
  3. Fixed the slot typo $\mathcal{Q}(R_{AE}, I_A\otimes R_E, I_A\otimes Q_E)$ in Lemma 4(1) proof (with explicit PSD linear extension), added `nonempty` to Lemma 4(3), and added `Hermitian` $M$ to Lemma 5(3).
  4. Removed the unverified Lean-check claim for $c = 1/(5\ln 2)$ in Remark 2 (clearly stating only $c = 1/(6\ln 2)$ is verified in Lean 4) and corrected all Lean root/sub-namespaces in `REVIEW.md`.
  5. Added `note = {arXiv:quant-ph/0202144}` to `Tucci2002` so `IEEEtran.bst` renders the arXiv ID in `main.pdf`, and fixed `ChristandlWinter2004` opening quotes.
  6. Resolved the self-referential Acknowledgment wording while retaining clean co-author attribution (`Leonard MacEachern and Gökhan Mergen`, `Ottawa, Canada`).
- **Polish items also applied:** Qualified $S_{\mathrm{nat}}(\rho) = -\ReTr(\rho\ln\rho)$ for $\rho\succ 0$ with continuous extension, noted $0^0=1$ at $p=0$, split the four $\ReTr(\cdot)$ terms in Lemma 4(2), and generalized Appendix A to rectangular Kraus operators $K_\alpha \in \mathbb{C}^{d'\times d}$.
- **Final disposition:** Promoted to `editorial_status: t-it-ready`, `paper_type: full-paper` (4-axis scores: `5/4/4/4`).
