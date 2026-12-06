---
problem: union-closed-sets-conjecture
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an exact LP check of two "union of $k$ coupled copies" claims that feed the
entropy route to Frankl's conjecture (Sawin / Gilmer-type arguments).

- **(W)** `2026-12-03-codex-wave-union-closed.md`, Claim 1: every law $q$ dominating $\nu$ for
  inclusion is the union law of some coupling of $k$ copies with marginal $\nu$ once
  $k\ge\max_Bq(B)/\nu(B)$.
- **(A)** `2026-12-03-codex-attack-union-closed.md`, Claim 2: the Euclidean isotonic
  regression $\widehat\nu$, the entropy maximizer over the dominance polytope, is attainable
  with $k\ge\lceil1/(2\alpha)\rceil$ copies, $\alpha=\min\nu$.

For each random instance, an LP over all joint laws on $\mathcal F^k$ (fixed marginals, union
law prescribed) finds the **minimal** feasible $k$, which I compare with the claimed
sufficient $k$. The families are the square $\{\emptyset,1,2,12\}$, the chain
$\{\emptyset,1,12\}$, the V $\{1,2,12\}$ and a 5-member family on 3 points.

- **(W).** 24 instances, 0 violations. The claimed bound is attained in 15 of 24 and slack in
  the others, e.g. claimed 8 versus minimal 2, or 105 versus 5.
- **(A).** 16 instances, 0 violations. The minimal $k$ is typically 2, much below
  $\lceil1/(2\alpha)\rceil$, which is a *universal* worst-case bound. Sharpness is claimed only
  over all supports.

## Claims

1. **[numerical]** (`code/union_copies_lp.py`, `.log`, seed 11.) No instance contradicts (W)
   or (A). For chain supports in (W) the claimed $\lceil\max q/\nu\rceil$ was attained in
   all 6 instances, consistent with the exactness claimed there for chains.
2. **[heuristic]** On these small supports, the copy count needed for entropy saturation is
   far below the universal $\lceil1/(2\alpha)\rceil$. If this persists on large families, the
   quantitative link in the attack file's Claim 4 (entropy gain $\ge2\gamma^2$ versus a
   frequency bound) could be applied with much smaller $k$.

## Dead ends

None.

## Verification

The LPs are exact feasibility problems (HiGHS) over $|\mathcal F|^k\le5^5$ variables. The
isotonic regression uses SLSQP to $10^{-14}$ and is renormalized.

## References

- Checked: `2026-12-03-codex-wave-union-closed.md` (Claim 1),
  `2026-12-03-codex-attack-union-closed.md` (Claim 2).
- J. Gilmer, "A constant lower bound for the union-closed sets conjecture," arXiv:2211.09055.
