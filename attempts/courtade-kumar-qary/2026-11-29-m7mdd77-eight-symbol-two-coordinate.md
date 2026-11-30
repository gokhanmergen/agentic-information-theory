---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=8$ and $n=2$, the only maximizers of
   mutual information are the permuted coordinate projections
   throughout $0<\alpha<7/8$.

## Fiber comparison and size recurrence

Use the [column compression from the seven-symbol case](2026-11-29-m7mdd77-seven-symbol-two-coordinate.md).
At fixed size $k$, it suffices to compare fibers whose rows are
initial segments sorted by length. The verifier finds 6,562
different profiles from these grids. If a fiber other than a
line compresses to a line, the compression strictly improves its
score. Thus a strict comparison between the line and every nested
size-eight profile other than a line suffices for balanced
partitions and gives the stated equality cases.

Write $\rho=1-\tfrac87\alpha$ and $B_A=kF_\ell-8F_A$ for the
signed score, where $F_A$ and $F_\ell$ are the scores of $A$ and a
full line. For an unbalanced partition, lower bounds on $B_A$
at each size give a lower bound on $\sum_A B_A$.
Pad with size-zero fibers of cost zero to use eight slots. For
slot count $i$ and total size $t$, track the least possible cost
among sequences of $i$ sizes summing to $t$ with at least one size
different from eight. The next entry for total $t$ is the
minimum obtained by either extending a previously unbalanced
sequence with a size $k$ or extending the all-eight prefix with
$k\ne8$. The all-eight prefix has total $8i$ and cost $i$ times
the size-eight cost. This checks every unbalanced partition
at the final total 64. The verifier uses the same recurrence
on negated coefficients for the high-noise comparison.

## Endpoint estimates

The verifier computes $Q_\ell=7/8$ for the coefficient of
$\rho^2/2$. For nested size-eight fibers other than lines, the
coefficient gap is at least $3/16$. For unbalanced partitions,
the sum of the per-size coefficient maxima is at most
$8Q_\ell-7/36$. For $0\le\rho\le1/16$, the product kernel
gives $u\ge p/2$, $|u'|\le21p$, $|u''|\le98p$ and
$|u'(0)|\le14p$. The Taylor bound per posterior term is at most
$$
\frac{4(21p\rho)^3}{6p^2}+\frac{(49p\rho^2)(35p\rho)}{2p}
<8192p\rho^3 .
$$
The gap is therefore at least
$\tfrac3{32}\rho^2-16384\rho^3>0$ for $0<\rho\le2^{-18}$.
This bounds both the full unbalanced comparison and the balanced
comparison of individual nested fibers, using $p\le1$.

For a nested size-eight fiber other than a line, the verifier
finds at most 44 ordered distance-one pairs within it. At least
$112-44=68$ ordered distance-one pairs leave it, compared with
56 for a line. For outputs outside the fiber, its posterior mass
is at most $2\alpha$. Counting one-coordinate errors gives the
same lower bound on its entropy contribution as in the
seven-symbol proof, here at least
$$
\frac{68}{64\cdot7}\alpha(1-\alpha)(\ln(1/\alpha)-\ln2)
\ge \frac{\alpha}{8}\frac{119}{100}(\ln(1/\alpha)-\ln2)
$$
for $0<\alpha\le2^{-32}$. The line's contribution is at most
$(\alpha/8)(\ln(1/\alpha)+1+\ln7)$. The former is strictly
larger, since
$\tfrac{19}{100}\ln(1/\alpha)-\tfrac{119}{100}\ln2-1-\ln7
\ge\tfrac{189}{100}\ln2-1>0$.
This establishes the balanced comparison. For an unbalanced
output law, the entropy deficit is at least $1/4096$ from the
quadratic tangent bound at $1/8$. The dictator's loss from
$\ln8$ is at most $2\sqrt\alpha+3\alpha<1/4096$ on this
low-noise interval.

## Exact middle interval

The verifier bounds the fiber differences on
$[2^{-18},1-2^{-32}]$ in $\rho$ by the same center and derivative
interval method as the preceding cases. The upper endpoint is
$\alpha=\tfrac78 2^{-32}$, so the middle range and endpoint proofs
cover the full admissible range.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_eight_symbols.py

The run covers 106 intervals, with maximum bisection depth 30.
