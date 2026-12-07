---
problem: shannon-capacity-union-product
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: community-reviewed
---

## Summary

Independent adversarial audit of `2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md` (elementary $m$-fold water-filling equivalence, universality and exact Lovász theta of projective antiflag graphs $A_{r,q}$, and explicit $C=6,7$ lower bounds). All three main theorems and all exact parameters are confirmed by independent exact Python verification. The audit identified one genuine proof bug on line 77 (trivially repaired in place via an unconditional case split on $P(C) \le 2C$ vs. $P(C) \ge 2C$), one notation typo ($Q^-(6,2) \to Q^-(5,2)$ on line 136), and three minor wording imprecisions, all corrected in place.

## Claims

1. **[proved]** *(Audit & repair of Claim 1.)* The $m$-fold water-filling lower bound and linear upper bound (lines 54–73) are completely rigorous. **Bug repaired (line 77):** the original proof asserted $P(C) \ge C^2 > 2C$ for arbitrary $C > 2$, which is unproved because $\{\Theta(G)\}$ is not known to be dense in $[2, \infty)$. The stated inequality $U(C) \le \max(2+C, 2+P(C)/2)$ nevertheless holds unconditionally for all $C > 2$ by a two-line case split: if $P(C) \le 2C$ then $C + P(C)/C \le C + 2$; if $P(C) \ge 2C$ then $(2 + P(C)/2) - (C + P(C)/C) = (C - 2)(P(C)/(2C) - 1) \ge 0$. Also clarified that Claim 1's tightness is over abstract compact spectral subsets $S \subset [1,\infty)^m$ (not realizability by graphs in $\mathbf{X}$) and that $m$-fold $\iff$ $2$-fold boundedness holds globally across all $C$.
2. **[proved]** *(Audit of Claim 2.)* Universality $G \to_{\mathrm{cohom}} A_{r,q}$, $\alpha = \Theta = \operatorname{minrk}_{\mathbb{F}_q} = r$, parameters $(n, d)$, the $W/W^\perp$ swap-Kronecker spectrum proof of $\lambda_{\min}(F_{r,q}) = -q^{3(r-2)/2}$, exact $\vartheta(A_{r,q}) = 1 + \frac{q^{r-1}-1}{(q-1)q^{(r-2)/2}}$, and the fractional clique-cover bound are 100% sound (including $r = 2$). Moreover, applying Claim 1 to $(A_{3,q}, t F_{3,q})$ as $t \to \infty$ gives $U(A_{3,q}) \ge \vartheta(A_{3,q})$ completely elementarily without Zuiddam duality. (Before drafting a manuscript, check Brouwer–Van Maldeghem 2022 for prior citations of $\lambda_{\min}(F_{r,q})$.)
3. **[proved]** *(Audit of Claim 3.)* Independent exact matrix checks confirmed $A_{\bar G}^2 = 9I + 6J$ ($\mathrm{srg}(36,15,6,6)$), $\operatorname{rank}_{\mathbb{F}_3}(M) = 5$, $\operatorname{rank}_{\mathbb{F}_2}(A_{\bar G}+I) = 7$, exact backtracking $\alpha(\overline{G_{36}}) = 5$, $\alpha(G_{36}) = 4$, $P(6) \ge 41$, $U(6) \ge 13$, and for $S_{63}$ confirmed $A_{\bar S}^2 = 16I + 16J$, $\operatorname{rank}_{\mathbb{F}_2}(M) = 7$, $P(7) \ge 63$, $U(7) \ge 6\sqrt{7}$. Fixed typo $Q^-(6,2) \to Q^-(5,2)$ on line 136 and noted that $b = \Theta(\overline{G_{36}}) \le 6$ still satisfies $P \ge 36 \ge b^2$.

## Verification & Lean 4 Blueprint

- Re-ran `attempts/shannon-capacity-union-product/code/verify_union_product_bounds.py` plus independent exact integer/mod-$p$/eigendecomposition checks on $G_{36}$, $S_{63}$, and $A_{r,q}$ for $(r,q) \in \{(2,2),(2,3),(3,2),(3,3)\}$: all passed.
- **Lean 4 formalization path (`InfoTheory.PaperProofs.ShannonUnionProductAntiflag`):** Zero SDP duality and zero Zuiddam duality required: prove $\vartheta$ lower bounds directly from the PSD pairing against `IsOrthonormalRep`, and $\vartheta$ upper bounds directly from explicit PSD Gram matrices ($G_{\text{gram}} = \frac{1}{t}J + c P_-$ for $A_{r,q}$, $I + \frac{1}{3}A_{\bar G}$ for $\overline{G_{36}}$, and $I + 2^{-(m-1)}A_{\bar S}$ for $\overline{S_{4^m-1}}$).
- **Publication target:** Clean Verified Note Preprint once Lean-verified.
