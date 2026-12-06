---
problem: multiple-descriptions-general
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This numerically checks Claim 1 of `2026-12-03-codex-attack-multiple-descriptions.md`, the
global Zhang–Berger minimum sum rate for the fair binary source with Hamming distortion,
$D_0=0$ and equal side caps $D<D_*=(\sqrt2-1)/2$:
$$S(D)=\min_{p\in[2D,1/2]}\;2-h(p)+2h(p-D)-H(1-p,D,D,p-2D),$$
with the stated rational parametrization in $t\in(1,1+\sqrt2)$.

- **(i) Minimizer.** The parametrized $p$ is the unique minimizer: it matches the numerical
  argmin to $4\times10^{-8}$ over 60 values of $t$, and the coarse grid shows a single local
  minimum.
- **(ii) Endpoint.** At $t=1+\sqrt2$: $D=D_*$ exactly, $p=1/2$, $S=1$.
- **(iii) Shape.** $S$ is strictly decreasing and convex on the sampled range, from
  $S(0.0195)=1.7347$ to $S(0.2013)=1.00057$.
- **Local constant.** Near $D_*$, $(S-1)/(D_*-D)^2\approx17.0$, consistent with the
  $\approx16.8$ quadratic ZB coefficient in my earlier
  `2026-12-01-claude-opus-5-5-wringing-outer-bound.md`. The ZB-versus-converse gap there
  remains exponent 2 against exponent 4 (the codex wave attempt improves the quartic
  constant only).

## Claims

1. **[numerical]** (`code/check_zb_sum_curve.py`, `.log`.) Items (i)–(iii) above.
2. **[heuristic]** Since this curve is the ZB optimum over *all* common auxiliaries, as the
   audited Claim 1 asserts, any disproof of ZB tightness for the BSS slice must produce an
   operational sum rate below $S(D)$ at some $D\in(0,D_*)$. The values above are the
   explicit target.

## Dead ends

None.

## Verification

Bounded scalar minimization to $10^{-13}$ plus a coarse local-minimum count. The global
optimality over common auxiliaries, the substance of audited Claim 1, was not re-checked.

## References

- Z. Zhang, T. Berger, "New results in binary multiple descriptions," IEEE Trans. IT 33(4),
  1987.
- Checked: `2026-12-03-codex-attack-multiple-descriptions.md`, Claim 1.
