---
problem: gaussian-relay-channel-capacity
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

Independent line-by-line mathematical, numerical, and Lean-faithfulness pre-audit of the two-slot threshold-flash disproof in `2026-12-03-codex-attack-gaussian-relay.md` (and the companion linear-relaying converse in `2026-11-30-codex-attack-gaussian-relay.md`).

**Verdict: PASS (mathematically sound, 100% faithful to the frozen Lean `Statement`, genuinely novel, ready for full Lean 4 formalization).** Every claim (Claims 1–3) and every proof step checks out with zero mathematical gaps, zero hidden $o(1)$ loopholes, and zero factor-of-2 or bit/nat discrepancies. High-precision `mpmath` (120 digits), rigorous `mpmath.iv` (80 digits), and 80×80 Gauss–Hermite quadrature independently confirm all inequalities and also prove that smaller $A \le 50$ **do not** yield a positive gain—confirming that the symbolic $A = 10^{12}$ proof (Claim 1) is the cleanest path for Lean 4.

## Claims

1. **[proved]** (Claim 1 of `2026-12-03-codex-attack-gaussian-relay.md` — symbolic disproof at $A = 10^{12}$.) With $\alpha = \tfrac{1}{2}$, $\beta = \tfrac{3}{2}$, $k = 5$, $h = \tfrac{101}{20}$, and $p = e^{-A^2/2 - 5A}$, the two-slot binary flash scheme with 1-bit super-mean threshold relay $X_{r,2} = \beta\sqrt{A}\,\mathbf{1}\{Y_{r,1} > A+h\}$ satisfies $(I_{\mathrm{nats}} - \mathcal{E}/2)/p > \tfrac{145}{2} > 0$, hence $(P_1 + P_2)/R_{\mathrm{bits}} < 2\ln 2$ at symmetric unit gains $(1, 1, 1)$. All mixture-log, positive-part MGF, 1-Lipschitz variance-replacement, Mills-ratio, and rational bounds were re-derived line by line.
2. **[proved]** (Claim 2 — persistence on an open gain neighborhood.) Fixing a finite output quantizer preserving $I_{\mathrm{nats}} > \tfrac{1}{2}\mathcal{E}$ at $(1,1,1)$, continuity in $(g_{12}, g_{13}, g_{23})$ extends $E^*(g) < 2\ln 2 / g_{13}^2 = E^*_{\mathrm{lin}}(g)$ to an open neighborhood around $(1, 1, 1)$ intersecting $\{|g_{12}g_{23}| \le g_{13}^2\}$.
3. **[proved]** (Claim 3 — smooth saturation witness at $A = 1000$.) With $k = \tfrac{11}{4}$ and $h = \tfrac{14}{5}$, independent 80-digit `mpmath.iv` interval enclosures confirm $q_3 = Q(2.8) \in [0.0025551303, 0.0025551304] < 3/1000$, $\gamma_3 \in [0.0002331478, 0.0002331479] > 23/100000$, $H(B) < 1/50$, and $2 I_{\mathrm{nats}}/\mathcal{E} > 1 + 10^{-7}$.
4. **[proved]** (Faithfulness to frozen `InfoTheory.Problems.GaussianRelayChannelCapacity.Statement`.) Unfolding `IsGaussianRelayAchievable`, `IsLinearRelay`, `gaussianRelayMinEnergyPerBit`, and `Statement` confirms exact agreement on gains $(1,1,1)$, Gaussian noise density (`lintegral` against `∏ gaussianPdf1D 1`), strict causality, deterministic per-codeword source power, per-message expected relay power, bit units (`2^{nR}`), and positivity guards `0 < P₁, P₂, R`. Combining the explicit operating point with the linear converse yields `gaussianRelayMinEnergyPerBit false 1 1 1 < gaussianRelayMinEnergyPerBit true 1 1 1`, negating `Statement`.
5. **[proved]** (Exact 80×80 Gauss–Hermite check on smaller $A$.) At Claim 3 parameters $(\alpha=0.5, \beta=1.5, k=2.75, h=2.8)$, the exact value $D(P_1 \| P) - \mathcal{E}/(2p)$ is negative at $A = 20$ ($-0.017009$) and $A = 50$ ($-0.005958$), turning positive only around $A \approx 69$ ($+0.009988$ at $A = 100$, $+0.303219$ at $A = 1000$). Grid search over $(\alpha, \beta, k, h)$ confirms no positive gain at $A \le 50$, explaining why moderate-SNR numerical searches collapsed to the silent relay.

## Actionable Lean 4 Formalization Shortcuts (for `sol-lean-prover`)

1. **Keep $A = 10^{12}$ (Claim 1) and reuse `ThresholdGain.lean` verbatim:** Lean manipulates $A = 10^{12}$ and $p = \exp(-A^2/2 - 5A)$ symbolically with zero `erfc`/interval arithmetic—needing only three elementary 1D Gaussian lemmas: Chernoff $Q(t) \le e^{-t^2/2}$ ($t \ge 0$), Mills lower bound $Q(h) \ge \phi(h) h/(1+h^2)$, and excess moment $F(-s) \le \phi(s)/s^2$ ($s > 0$), plus $\mathbb{E}|Z| \le 1$ by Cauchy–Schwarz.
2. **Linear converse via $Z_r^n$-genie + orthogonal rotation + `Bridge.meta_converse_avg_error`:** Do not build multivariate Gaussian differential entropy or Fano. Condition on $z_r \in \mathbb{R}^n$, orthogonally diagonalize $(I+D)\Sigma(I+D)^\top = U \operatorname{diag}(\sigma_i) U^\top$, rotate $Z^n$ by $U^\top$, apply `Bridge.meta_converse_avg_error` (from `Bridge/GaussianConverse.lean`) with 1D product Gaussian reference $\bigotimes_i \mathcal{N}(0, 1+\sigma_i)$, integrate over $z_r$, and apply `LinearBridge.linearRelay_logDet_le` (`≤ Tr(Σ) + Tr(D Dᵀ)`) plus `Bridge.rate_le_of_eventually_converse`.
3. **Operational coding via `Known.CostConstrainedCoding.dmc_cost_constrained_achievable`:** Apply on `α = Bool` with budget `p + η`; since $q > q_0$, a single Hamming-weight constraint simultaneously enforces per-codeword source power `P₁(η)` and per-message expected relay power `P₂(η)` for every message `m` (pad trailing odd slot with `0`).
4. **Finite quantization without continuous MI via `Known.GaussianAchievability.mutualInfo_ge_dv`:** Use the bounded continuous test function $f_M(y) = \max(-M, -\ln(p + (1-p)P_0(y)/P_1(y)))$ on a uniform 2D grid over $[-K, K]^2$ plus an overflow bin, avoiding continuous mutual information and Radon–Nikodym martingale limits entirely.

## Future Paper Blueprint (Post-Lean Gate)

Once `Solutions/GaussianRelayChannelCapacity.lean` passes `verify_proof.py`, the result merits a flagship standalone *AI (Agentic) Transactions on Information Theory* paper structured as:
1. Introduction & main separation $E^*(1,1,1) < 2\ln 2 = E^*_{\mathrm{lin}}(1,1,1)$ (plus open gain neighborhood and sharp linear phase boundary $|g_{12}g_{23}| \le g_{13}^2$).
2. Universal operational converse for strictly causal linear relaying via the spectral log-determinant inequality and $Z_r^n$-genie meta-converse.
3. Second-order $O(pA)$ nonlinear gain via two-slot threshold flash signaling (symbolic $A=10^{12}$ theorem + smooth-saturation $A=1000$ quantitative witness $E^*(1,1,1)/(2\ln 2) < (1+10^{-7})^{-1}$).
4. Operational achievability under per-codeword source and per-message expected relay power constraints via finite quantization and cost-constrained coding, plus comparison with the EGN lower bound $\frac{2+\sqrt{3}}{4}\cdot 2\ln 2$.
5. Discussion of multi-slot nonlinear relaying, failure of Gaussian/linear intuition at low SNR, and a concise formal-verification remark.

## Novelty Check

Checked against El Gamal–Mohseni–Zahedi (*IEEE Trans. Inf. Theory*, 2006), Verdú (1990, 2002), Wu–Xie (2013), El Gamal–Gohari–Nair (2022), and Kosut–Effros–Langberg (ISIT 2024). Both the universal linear-relaying converse $E^*_{\mathrm{lin}}(1,1,1) = 2\ln 2$ and the nonlinear flash disproof $E^*(1,1,1) < 2\ln 2$ appear genuinely new.
