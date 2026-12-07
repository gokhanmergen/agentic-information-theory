# Exact Continuity Moduli for Binary Mutual Information and Conditional Mutual Information

**Plain-language summary:** We determine the exact worst-case change in binary mutual information and conditional mutual information when two joint distributions are within total variation distance $\varepsilon$, resolving an open conjecture from our companion sharp-continuity study and proving finite-alphabet attainment for every fixed smaller alphabet size $d \ge 1$.

## Main Results

1. **General output compression and finite-alphabet attainment (Lemma 1 & Theorem 1):** For every $d \ge 1$ and $\varepsilon \ge 0$, compressing outputs via common-part proportional splitting and pivoting on the conditioning alphabet proves that $M_d(\varepsilon)$ is attained on $[d] \times [d]$ (with the first law diagonal) and $M_d^{\mathrm{c}}(\varepsilon)$ is attained on $[d] \times [d] \times [3]$.
2. **Exact binary MI continuity modulus (Theorem 2):** Confirms Conjecture 1 of `mutual-information-sharp-continuity`. For $0 < \varepsilon < \sqrt{2}-1$, $M_2(\varepsilon) = 2(h(p)-h(b)) + p\,h(\varepsilon/p) + \varepsilon$ bits where $b \in (\varepsilon/2, 1/2 - \varepsilon/2)$ is the unique root of $b^3 + (\varepsilon/2 - 1)b^2 - (\varepsilon/2)b + \varepsilon/4 = 0$ and $p = b + \varepsilon/2$, expanding as $h(\varepsilon) + \varepsilon - (\ln 2)^{-1}\varepsilon^{3/2} + O(\varepsilon^2)$; for $\varepsilon \ge \sqrt{2}-1$, $M_2(\varepsilon) = 1$ bit.
3. **Exact binary CMI continuity modulus (Theorem 3):** Via an unequal-mass homogeneous block-tangent inequality proved using an explicit rational parametrization of the stationary branch, $M_2^{\mathrm{c}}(\varepsilon) = (1+\varepsilon)h(2\varepsilon/(1+\varepsilon)) - \varepsilon$ bits for $0 \le \varepsilon \le 1/3$ (expanding as $2h(\varepsilon) - 3\varepsilon + O(\varepsilon^2)$) and $1$ bit for $\varepsilon \ge 1/3$.

## Verification

- **Lean 4 formalization:** `InfoTheory.PaperProofs.BinaryMiExactModuli` (14 modules, 25 guarded declarations, standard axioms only, kernel-replayed with `leanchecker`).
- **Build:** `tectonic -X compile main.tex`
