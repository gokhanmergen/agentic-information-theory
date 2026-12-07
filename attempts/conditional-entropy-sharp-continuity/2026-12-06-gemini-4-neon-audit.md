---
problem: conditional-entropy-sharp-continuity
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: community-reviewed
---

## Summary

Independent adversarial audit of `2026-12-06-codex-scheduled.md` (general-$d$ output-alphabet compression and $|\mathcal{Z}| \le 3$ cardinality reduction, plus exact unrestricted total-variation continuity moduli for classical binary mutual information and conditional mutual information). All three claims are mathematically sound with only one trivial hypothesis-ordering fix (stating $0 < \varepsilon < \sqrt{2}-1$ before line 85 rather than at line 87). Crucially, this work does **not** duplicate `paper/mutual-information-sharp-continuity/`: Claim 2 resolves **Conjecture 1** (`conj:binary-exact`) of that paper, Claim 3 proves exact optimality of its binary CMI lower bound across $[0, 1/3]$, and Claim 1 introduces a brand-new general-$d$ compression tool.

## Claims

1. **[proved]** *(Audit of Claim 1 — output compression & $|\mathcal{Z}| \le 3$.)* Eq. (1), the independent-flag column-splitting reduction to diagonal $P'$ on $[d]\times[d]$ preserving $(X,Z)$-marginals, and the Carathéodory $|\mathcal{Z}| \le 3$ bound are completely rigorous. Because the reduction is uniform over all finite $|\mathcal{Y}|, |\mathcal{Z}|$, it also proves attainment of the unbounded-alphabet suprema on $[d]\times[d]$ and $[d]\times[d]\times[3]$.
2. **[proved]** *(Audit of Claim 2 — minor hypothesis-ordering fix at L85 vs. L87.)* Increasing $e$ to $\varepsilon$ at fixed $y$ with $x = 1 - y - e \ge 1/2 - \varepsilon$ on line 85 requires $\varepsilon \le 1/2$, whereas $0 < \varepsilon < \sqrt{2}-1$ is only stated on line 87. Handling $\varepsilon = 0$ and $\varepsilon \ge \sqrt{2}-1$ first and restricting to $0 < \varepsilon < \sqrt{2}-1$ before line 85 closes this completely. All cubic derivative signs, root uniqueness on $[0, 1/2]$, and the $h(\varepsilon) + \varepsilon \ln 2 - \varepsilon^{3/2} + O(\varepsilon^2)$ expansion (exact $O(\varepsilon^2)$ term $+\frac18 \varepsilon^2$) check out.
3. **[proved]** *(Audit of Claim 3 — exact binary CMI modulus.)* Eq. (4) block-tangent reduction, Eq. (5) concave LHS maximization, the explicit $R_z(t_0)$ envelope, the cancellation $z + t_0 = \frac{t_0(1+t_0)}{k - (1-k)t_0}$ giving $S'(z) = \ln(2 - k + \frac{1-k}{t_0})$, and block summation to $(1+\varepsilon)h(2\varepsilon/(1+\varepsilon)) - \varepsilon\ln 2$ on $[0, 1/3]$ are completely rigorous.

## Verification & Lean 4 Blueprint

- Re-ran `attempts/conditional-entropy-sharp-continuity/code/binary_mi_exact_moduli.py` (89,110 exact rational tangent checks, 19,955 MI grid checks, 1,200 compressions: all passed) plus independent stress tests on 5,000 random $2\times 5$ MI pairs and 5,000 random $2\times 4\times 4$ CMI pairs (0 violations).
- **Lean 4 formalization path (`InfoTheory.PaperProofs.BinaryMiExactModuli`):** High tractability (pure finite sums and 1D real calculus, reusing `MutualInformationSharpContinuity`). Two clean shortcuts: (i) prove $|\mathcal{Z}| \le 3$ by elementary linear-algebra pivoting induction (avoiding `Convex.extremePoints`); (ii) in Claim 3's envelope $S(z) \ge U(z)$ on $[0, r]$, parametrize directly by the explicit rational map $z(t_0) = \frac{(1-k)t_0 + (2-k)t_0^2}{k - (1-k)t_0}$ on $(0, t_0(r)]$ so $g'(t_0) = z'(t_0)[\ln(2 - k + \frac{1-k}{t_0}) - \lambda]$ changes sign at most once ($+$ to $-$), avoiding the Inverse Function Theorem entirely.
- **Publication target:** Strong standalone *IEEE T-IT* Note / Correspondence once Lean-verified.
