---
problem: universal-lossy-redundancy
date: 2026-12-02
attempter: codex-wave7-hamming
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Lean verifies the exact single-letter Hamming rate-distortion formula used in the
compact-interior redundancy argument. The proof includes an explicit attaining
joint law, uniqueness, and positivity of the rate on the frozen source class.

## Claims

1. **[proved]** Let $m\ge2$, $0<D<1$, $b=D/(m-1)$, and $B_D=h_2(D)+D\log_2(m-1)$.
   For any joint law $J$ with marginals $p,q$, let $d(J)$ be its mismatch
   probability and $W_D(x\mid y)$ be $1-D$ on the diagonal and $b$ elsewhere.
   Then
   $$
   I_J(X;Y)=H(p)-B_D+D_{\mathrm{KL},2}(J\Vert qW_D)
          +(D-d(J))\log_2((1-D)/b).
   $$
2. **[proved]** If also $D<1-1/m$ and every $p(x)\ge b$, then
   $R(p,D)=H(p)-B_D$. The unique attaining law is $q^*W_D$, with
   $q^*(x)=(p(x)-b)/(1-mb)$. It has distortion $D$.
3. **[proved]** If $p\in\mathcal P_\delta(m,D)$ with $\delta>0$, the
   optimizing reproduction law has full support and $R(p,D)>0$.

## Approach

The source marginal of $qW_D$ is $b\mathbf{1}+(1-mb)q$, which gives a
probability law $q^*$ with the required source marginal. The KL expansion
handles zero reproduction columns by observing that $q(y)=0$ forces
$J(x,y)=0$ for every $x$. On feasible laws the KL term and the distortion
slack term are both nonnegative. At $q^*W_D$ both vanish. At any other
attainer, vanishing KL identifies its joint law as a backward-channel joint
law, and the source marginal then fixes $q=q^*$. Under strict regularity,
zero mutual information would make distinct positive-mass columns of
$W_D$ identical, which is impossible since $1-D>b$.

## Verification

Lean elaboration and target-module kernel replay passed for
[BackwardChannel.lean](../../lean/InfoTheory/Solutions/UniversalLossyRedundancySupport/BackwardChannel.lean).
The six principal theorems have standard-axiom guards. The exact formula uses
the same `rateDistortion`, `hammingDist`, and `interiorClass` as the frozen problem.

## Dead ends

The single-letter decomposition does not give the $\log n$ terms in
semifaithful coding. The analytical proof in the previous attempt derives
those terms from fixed-composition covering probabilities
and uniform counts of entropy slabs inside distortion balls.
Those estimates and the coding argument remain to be formalized.

## References and novelty check

The regular Hamming formula and its cutoff at $D=(m-1)\min_x p(x)$ are
classical. Pinkston computes them in Section 3.3 of his 1967 report. This
attempt formalizes the formula and equality argument against the repository
definitions. [Encoding Independent Sample Information Sources](https://ntrs.nasa.gov/api/citations/19680010646/downloads/19680010646.pdf)

The KL decomposition in Claim 1 is Equation (1) of the preceding analytical
attempt, which lays out the separate finite-block arguments needed for the
pre-log. [2026-12-02-codex-solve-first.md](2026-12-02-codex-solve-first.md)
