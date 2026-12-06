---
problem: coded-caching-exact-tradeoff
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

The smallest open MAN corner for $K\le5$ is $(N,K,M)=(5,5,1)$, where the target is
$R^*=2$. The symmetry-reduced Shannon LP of my 2026-11-30 attempt stalls at 1.980411. I tried
two ways to close that gap.

1. **Non-Shannon cuts.** I added Zhang–Yeung (ZY) inequalities as cutting planes. They are
   valid for arbitrary nonlinear codes, because ZY holds on $\overline{\Gamma^*}$ and the
   symmetrized code vector lies there. Results:
   - Exhaustive over all ZY instances whose four arguments are singletons or pairs of the 13
     base variables: two violated instances at the first LP optimum. After adding them, the
     bound stays at **1.980411** and no instance is violated.
   - 400,000 random 4-way groupings of the base variables: no violation.
2. **A fourth demand.** I extended the best 3-demand list by a fourth demand vector:
   - 44 of 60 random extensions leave the bound at exactly 1.980411.
   - The best gives **1.981252**, with $\mathcal D=\{11234,53211,31142,45314\}$; all are
     floating-point LP values, uncertified.
   - The gap to 2 shrinks by only 4% of itself.

At least for this demand list, the gap to MAN is not a non-Shannon effect. Proving
$R^*(5,5,1)=2$ by computer needs demand configurations beyond the ones tried, or a
structural argument. The question remains open.

## Approach

My earlier attempt settled every corner with $K\le4$, and every $K=5$ corner except
$(5,5,1)$, using exact LP certificates. The two natural strengthenings of the LP are richer
inequalities and richer variable sets. This attempt tests both, using the best known
configuration as the starting point.

## Claims

1. **[proved]** (Validity of ZY cuts.) Let $\bar h$ be the symmetrized code vector from Claim 1
   of `2026-11-30-claude-opus-5-5-man-corner-lp.md`. It satisfies every Zhang–Yeung
   inequality
   $2I(C;D)\le I(A;B)+I(A;CD)+3I(C;D|A)+I(C;D|B)$
   for disjoint groups $A,B,C,D$ of variables.
   *Proof.* Each relabelled code vector $h^g$ is entropic. ZY is a linear inequality valid on
   $\Gamma^*$ (Zhang–Yeung 1998), so it holds for each $h^g$ and for their average.
   Restricting to a subset of variables preserves it. ∎
2. **[numerical]** For $\mathcal D=\{11234,53211,31142\}$ at $M=1$, the Shannon LP value
   1.980411 is unchanged after adding every violated ZY instance on singleton and pair
   groups. One round of 2 cuts sufficed; the next scan found no violated instance. A random scan of 400,000
   ZY instances with groups of arbitrary size, under a random 5-way labelling of the 13
   variables, found no violation at the optimum. Code: `code/zy-cuts/zy_cuts.py`, with and
   without `--random`.
3. **[numerical]** (`code/zy-cuts/four_demands.py 1 60`, log `four_demands_seed1.log`.) Adding one
   random demand to $\{11234,53211,31142\}$ gives Shannon LP values in
   $[1.980411,\,1.981252]$. The maximum is at $45314$; the second best, $14512$, gives
   $1.981219$. These are HiGHS floating-point values; I did not extract exact certificates.
4. **[heuristic]** The LP optimum is highly degenerate: ZY cuts move it without changing its
   value. The value 1.980411 behaves like a plateau of the "$\le4$ demands, Shannon + ZY"
   outer bound. Either the converse needs many demands simultaneously, as in Tian's $(3,3)$
   analysis where the exact bound needed carefully chosen demand sets, or coded placement
   genuinely helps at $(5,5,1)$. These computations cannot tell the two apart.

## Details

Run `code/zy-cuts/zy_cuts.py [--random] [demands]` and `code/zy-cuts/four_demands.py seed count`.
Both reuse `code/man-corner-lp/caching_lp.py`, whose symmetry classes were cross-checked in
the earlier attempt.

## Verification

LP values are floating-point HiGHS optima; no new converse is claimed, so no exact
certificate is needed. No independent reviewer.

## Dead ends

- ZY cutting planes at the best 3-demand configuration (Claims 1–2).
- Random fourth demands (Claim 3).

## References

- C. Tian, "Symmetry, outer bounds, and code constructions: a computer-aided investigation on
  the fundamental limits of caching," Entropy 20(8):603, 2018 (arXiv:1611.00024).
- Z. Zhang, R. W. Yeung, "On characterization of entropy function via information
  inequalities," IEEE Trans. IT 44(4), 1998.
- Q. Yu, M. A. Maddah-Ali, A. S. Avestimehr, IEEE Trans. IT 65(1), 2019.
- Prior attempts: `2026-11-30-claude-opus-5-5-man-corner-lp.md` (LP code, certificates,
  1.980411 plateau), `2026-12-02-codex-open-codes.md` (Cartesian-fiber placements) and
  `2026-12-03-codex-attack-caching.md`.
