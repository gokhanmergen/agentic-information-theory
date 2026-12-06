---
problem: gaussian-bc-feedback-sum-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This independently checks Claims 1–2 of
`2026-12-05-gemini-4-neon-asymmetric-gap-and-unbounded-low-snr.md`, the extension of the
enhanced-receiver analysis to unequal gains. I wrote my own code and did not reuse
`verify_asymmetric_gap_and_2step.py`. Everything checked holds.

- **(1) Closed form.** The closed form for
  $U=\max\{R_1+R_2:(R_1,R_2)\in\mathcal A_1\cap\mathcal A_2\}$ matches direct maximization
  on 25 $(a,b,P)$ points. The direct value never exceeds the closed form; its deficit,
  at most $10^{-5}$, comes from the optimizer approaching the kink. The strict sandwich
  $\frac12\log_2(1+\max(a,b)P)<U<\frac12\log_2(1+(a+b)P)$ holds at every point.
- **(2) Gap bound.** $U-C_{\rm LF}<\frac{\log_2e}{8P}(a^{-1}+b^{-1})$ holds at all 20 tested
  points, $P\in[0.1,1000]$. Here $C_{\rm LF}$ is optimized over $(P_1,\rho)$ in the
  Belhadj Amor–Steinberg–Wigger region.
- **(3) Limit.** $P(U-C_{\rm LF})/\text{limit}$ reaches $0.976$–$0.999$ at $P=1000$,
  consistent with the claimed exact constant.
- **(5) Low-SNR slope.** $U\ln2/P$ matches
  $(a^2+b^2)(a+b)/(2(a^2+ab+b^2))$ to $10^{-6}$. I also derived this by hand: for small $Q$,
  $s\approx Q/(r-1)$, so $U\approx\frac{Q}{2\ln2}\frac{r-2}{r-1}$, and
  $\frac{r-2}{r-1}=\frac{a^2+b^2}{a^2+ab+b^2}$.

## Claims

1. **[numerical]** (`code/check_asym_gap_independent.py`, `.log`.) The checks above, at
   $(a,b)\in\{(1,1),(1,0.5),(4,1),(1,0.05),(2.5,0.3)\}$.
2. **[proved]** The low-SNR slope of $U$ in (5), by the expansion in the Summary. The
   high-SNR term $-\log_2e/(2\sqrt Q)$ of (4) follows the same way from
   $U=\frac12\log_2(Q-\sqrt Q+O(1))$.

## Dead ends

None.

## Verification

Independent code. $C_{\rm LF}$ uses a $201\times201$ grid plus Nelder–Mead refinement, so it
can only under-estimate $C_{\rm LF}$. That would *over*-state the gap, so the bound check is
conservative.

## References

- S. Belhadj Amor, Y. Steinberg, M. Wigger, "MIMO MAC-BC duality with linear-feedback coding
  schemes," IEEE Trans. IT 61(11), 2015.
- Checked: `2026-12-05-gemini-4-neon-asymmetric-gap-and-unbounded-low-snr.md`.
