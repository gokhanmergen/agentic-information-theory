---
paper: cascade-rate-distortion
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: source-coding
review_rounds: 3
last_reviewed: 2026-12-01
verdict_summary: "Strong, airtight Gaussian diffeomorphism converse and unbounded finite-alphabet gap for cascade rate-distortion (all 6 rounding inequalities, tail bounds, Caratheodory compactness, and BEC tangent-line proofs verified in Pass 2), but novelty still awaits full-text check against TMP (ISIT 2011) and Cuff/Su theses."
next_steps: "Inspect full texts of Tandon-Mohajer-Poor (ISIT 2011), Cuff and Su Stanford Ph.D. theses, and El Gamal-Kim Ch. 20 exercises to verify novelty; then complete human author verification for IEEE T-IT submission."
tags: [cascade-source-coding, rate-distortion, side-information, exponential-family, outer-bound]
---

# Editorial Review Ledger — Cascade Rate–Distortion with Side Information

## Summary of Revisions (Pass 1 — 2026-12-01)

All technical and formatting issues identified in editorial review have been resolved in `main.tex` and `references.bib`:

1. **Outward-rounding inequalities & tail claim fixed (Theorem 3, Part 2 & Proof):** Corrected all six outward-rounded inequalities at $\Delta = 5\times 10^{-3}, L = 9.0$ ($K = 3601$) against 50-digit arithmetic: all Gaussian tail terms $T(\cdot)$ are bounded below $2\times 10^{-8}$ (replacing the incorrect $10^{-10}$ claim); $\eta_X \le 2.50001\times 10^{-3}$, $\eta_Y \le 2.50334\times 10^{-3}$, $\eta_{\hat{X}} \le 2.50021\times 10^{-3}$; $R_1^{\mathrm{ub}} \le 0.50383$, $D_G^{\mathrm{ub}} \le 0.25693$, $v_0^{\mathrm{lb}} \ge 0.24867$, $D_G^{\mathrm{ub}} - v_0^{\mathrm{lb}} \le 0.00825$, $R_2^{\mathrm{ub}} \le 1.29534$ bits; basic lower bound $\ge 1.45337$ bits (strict margin $> 0.15803$ bits); EPI addend $\ge 0.29120$ bits, EPI lower bound $\ge 1.74457$ bits (strict margin $> 0.44924$ bits). Clarified Table I caption for five-decimal nearest rounding vs. Theorem 3's outward-rounded bounds.
2. **Proof gaps closed:**
   - *Theorem 1, Part 1:* Added an explicit Fenchel–Eggleston–Carathéodory cardinality bound ($|\mathcal{U}| \le |\mathcal{X}||\mathcal{Y}||\hat{\mathcal{X}}|$ preserving $P_{X,Y,\hat{X}}$ and $H(X \mid U, Y)$) establishing compactness of the feasible space and unconditional inclusion $\mathcal{R}_{\mathrm{op}}(P_{X,Y}, d, D) \subseteq \mathcal{R}_{\mathrm{out}}(P_{X,Y}, d, D)$.
   - *Theorem 4, Part 3:* Added the supporting tangent-line argument at $D \in (0, \varepsilon/2)$ ($\ell(t) = R_{\mathrm{WZ}}(D) + R_{\mathrm{WZ}}'(D)(t - D)$ with $R_{\mathrm{WZ}}'(D) < 0$), ruling out time-sharing components with $D_j \ge \varepsilon/2$ and clarifying convex hull vs. closure via compactness.
3. **Standalone IEEE T-IT formatting & bibliography:** Removed `amsthm`, `\tableofcontents`, `\IEEEpeerreviewmaketitle`, non-standard prose blocks, and all internal repository/catalog/Lean-harness references. Condensed the abstract to a single paragraph ($\le 220$ words) without forward references. Added `TMP12` (Tandon–Mohajer–Poor, *IEEE Trans. Inf. Theory* 2012) and `ATSP13` (Ahmadi–Tandon–Simeone–Poor, *IEEE Trans. Inf. Theory* 2013), removed uncited `CT06`, and verified 0 errors, 0 undefined references/citations, and 0 overfull hboxes.

## Prior Mathematical Verification (Round 1 — 2026-11-28)

- **Theorem 1** (tensorization & multi-letter deterministic characterization): independently re-derived and verified.
- **Theorem 2** (continuous quadratic-Gaussian exponential-family Jacobian converse): all five steps independently re-derived and verified; EPI bound is exact at $R_1 = 0$.
- **Theorem 3** (finite-alphabet pullback & unbounded gap): independently verified analytically and numerically at $K = 3601$.
- **Theorem 4** (binary erasure side-information inner–outer separation): independently re-derived and cross-checked numerically on 400 random corner tuples (max identity error $2.4 \times 10^{-15}$). Note that Theorem 4 separates only the CSE inner bound from $\mathcal{R}_{\mathrm{out}}$; operational non-achievability remains open as Conjecture 1.

## Remaining `major-update` Requirements Prior to Journal Submission

1. **Exhaustive primary-literature verification:** Before submitting to *IEEE Transactions on Information Theory*, perform a direct full-text check against:
   - R. Tandon, S. Mohajer, and H. V. Poor, "Cascade source coding with erased side information," *Proc. IEEE ISIT*, 2011, pp. 2944–2948 (potentially bearing on Theorem 4 and Conjecture 1);
   - The Stanford Ph.D. theses of P. Cuff and H.-I. Su;
   - Chapter 20 exercises and bibliographic notes of A. El Gamal and Y.-H. Kim, *Network Information Theory* (2011).
2. **Human author verification and sign-off:** Independent human expert line-by-line review of all proofs and authorship sign-off are required prior to submission.
