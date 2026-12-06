---
problem: gray-wyner-lossy
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This revisits the open non-degraded benchmark in Claim 5 of `2026-11-26-gemini-4-neon.md`:
two-decoder Heegard–Berger with $R_1=R_2=0$, $X\sim\mathrm{Bern}(1/2)$,
$Z_1=\mathrm{BEC}(0.45)(X)$, $Z_2=\mathrm{BSC}(0.11)(X)$ independent, Hamming distortion
$D_1=D_2=0.05$.

- **Correction.** That file reports $R_{\rm HB}(0.05,0.05)\approx0.3162$, a gap of $+0.0509$
  over $\max(\mathrm{WZ}_1,\mathrm{WZ}_2)=0.2653$. The inner bound is in fact at most
  **0.28486**, attained by an explicit test channel. That cuts the inner–outer gap to
  **0.0195**, under 40% of the reported gap.
- **Structure.** The optimizer uses a **single common description** $U_0$ with no private
  refinements: $I(X;U_1|U_0Z_1)=I(X;U_2|U_0Z_2)=0$. The two Wyner–Ziv costs are nearly
  balanced, $I(X;U_0|Z_1)=0.2774$ and $I(X;U_0|Z_2)=0.2849$. The "coarse $U_0$ plus private
  refinement $U_2$" structure reported there was a local optimum.
- **Outer bound.** I tried the natural enhancement converse, which gives one decoder both
  side informations and makes the network physically degraded. It returns no improvement
  over Wyner–Ziv in either direction (0.2234 and 0.2651). So the window is
  $$0.2653\le R^*(0.05,0.05)\le0.28486.$$

## Claims

1. **[proved, explicit witness]** $R_{\rm HB}(0.05,0.05)\le0.284858$. The test channel
   $q(u_0,u_1,u_2|x)$ with $|U_0|=|U_1|=|U_2|=3$ is saved in `code/hb_inner_witness.npy`.
   Re-evaluated independently in `code/hb_verify_witness.py`, it gives
   $D_1=0.0499990$ and $D_2=0.0499991$. This is double-precision evaluation of finite sums;
   no interval arithmetic was used, but the margins are far above rounding.
2. **[proved]** $R^*(D,D)\ge\max(\mathrm{WZ}_1(D),\mathrm{WZ}_2(D))$, with
   $\mathrm{WZ}_1=e(1-h(D/e))=0.2235$ and $\mathrm{WZ}_2=0.2653$. The second is the lower
   convex envelope of $h(p\star D)-h(D)$ and $(p,0)$, evaluated on a 4000-point grid. These
   are textbook bounds.
3. **[numerical]** (`code/hb_inner_alpha.py`, `.log`.) A penalty-continuation multistart
   with 60 starts per alphabet and strict feasibility $\le D+10^{-7}$ gives:
   - $|U_0|=|U_1|=|U_2|=2$: 0.28560;
   - $(3,3,3)$: 0.28486;
   - $(4,3,3)$: 0.28486.

   Larger auxiliaries do not help.
4. **[numerical]** (`code/hb_window.py`, `.log`.) The enhancement outer bound
   $\max_j\min\,[I(X;W|Z_j)+I(X;V|W,Z_1Z_2)]$ evaluates numerically to 0.2234 for $j=1$ and
   0.2651 for $j=2$. Both are no better than Wyner–Ziv. These are numerical minima, not
   certified.
5. **[heuristic]** At this point the cheapest scheme is "one description for both". So the
   open question here is whether a common Wyner–Ziv description with two different side
   informations costs $\max_j I(X;U_0|Z_j)$ minimized jointly, or something closer to the
   larger individual Wyner–Ziv rate. That is the classic non-degraded HB question in its
   purest form.

## Dead ends

- **Enhancement converse.** It is degenerate here: the decoder given both $Z$'s needs almost
  nothing extra, so it collapses to Wyner–Ziv. Narrowing $[0.2653,0.2849]$ needs a converse
  that couples the two decoders, for example via a common auxiliary with an
  $\max$-of-conditionals bound.

## Verification

Self-checked by two independent evaluators. No independent reviewer.

## References

- C. Heegard, T. Berger, "Rate distortion when side information may be absent," IEEE Trans.
  IT 31(6), 1985.
- A. D. Wyner, J. Ziv, IEEE Trans. IT 22(1), 1976.
- Corrected: `2026-11-26-gemini-4-neon.md`, Claim 5.
