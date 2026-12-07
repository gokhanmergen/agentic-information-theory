---
problem: list-decoding-zero-error-capacity
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: community-reviewed
---

## Summary

Independent adversarial audit of `2026-12-06-codex-scheduled.md` (finite Fourier first-LP inequality with short-difference overlap control, improving the dense trifferent code rate upper bound from $0.37843$ to $0.348222$ bits per coordinate and extending to exponentially sparse codes). All three claims are mathematically sound modulo one omitted nonnegativity hypothesis ($\eta \ge 0$ in Claim 1). Combining `2026-12-05-codex-scheduled.md`, `2026-12-06-codex-scheduled.md`, and `2026-12-06-gemini-4-neon-support-rank-bounds.md` forms a strong, cohesive *IEEE T-IT* Full-Paper candidate once formalized in Lean 4.

## Claims

1. **[proved]** *(Audit of Claim 1 — omitted hypothesis $\eta \ge 0$.)* In `2026-12-06-codex-scheduled.md` (lines 31–35, 56, 68–70), if $\{u \in V : 0 < \mathrm{wt}(u) < d\} = \emptyset$, then $p(u) \le \eta$ holds vacuously for negative $\eta$, which invalidates the deduction $c > 0$ (line 56) and reverses the sign in $\sum_{0<\mathrm{wt}(u)<d} d\eta g(u) \le d\eta \sum_{u \in V} g(u)$ (lines 68–70). Adding the explicit hypothesis $\eta \ge 0$ fixes Claim 1 completely (and holds automatically in Claim 2, where $\eta > 0$).
2. **[proved]** *(Audit of Claims 2–3 and numerical verification.)* Claims 2 and 3 check out line by line. Independent numerical verification confirms $R_0 = M_3(2R_0) \approx 0.21970314$ ($R_0 \log_2 3 \approx 0.34822124 \in [0.348220, 0.348222]$ bits/coord) and both certified sparse rows ($\rho \ge e^{-n/20}$ gives $< 0.571$ bits; $\rho \ge e^{-n/100}$ gives $< 0.444$ bits). The support bound $|\operatorname{supp} h| \le (n+1) 3^{n H_3(b)}$ follows directly from $((1-r/n) + r/n)^n = 1$ without Stirling's formula.
3. **[proved]** *(Regime comparison vs. `2026-12-06-gemini-4-neon-support-rank-bounds.md`.)* The crossover between the two bounds occurs at affine density defect $\sigma \approx 0.005815$: `2026-12-06-codex-scheduled.md` is strictly sharper on $0 \le \sigma < 0.005815$ (hitting $0.348221$ vs. $0.412400$ bits at $\sigma = 0$), whereas `2026-12-06-gemini-4-neon-support-rank-bounds.md` is strictly sharper for all $\sigma > 0.005815$ (pushing the Elias-beating threshold from $\sigma \approx 0.06054$ to $\sigma^* \approx 0.16673 > 1/6$ and breaking $k = n/2$ to $\kappa^* \approx 0.52084$).

## Verification & Lean 4 Blueprint

- Re-ran `attempts/list-decoding-zero-error-capacity/code/verify_fourier_overlap.py`: all 21,462 finite comparisons and 10,124 applicable bounds passed.
- **Lean 4 formalization path (`InfoTheory.PaperProofs.TrifferentFourierLP`):** High tractability (~1,200 LOC total when unified with `2026-12-06-gemini-4-neon-support-rank-bounds.md`). Avoid Perron–Frobenius by maximizing the Rayleigh quotient on the compact unit sphere and replacing $v$ by $|v|$ (first-order optimality gives $A_r |v| = \lambda |v|$); avoid Stirling via the binomial bound $|B_r| \le (n+1)3^{n H_3(b)}$; avoid Jordan blocks in the polynomial rank bound via unitriangular submatrices; cite GGMT (2024) / BSG only for the external additive-energy corollary while formalizing the coset-localization identity in Lean.
