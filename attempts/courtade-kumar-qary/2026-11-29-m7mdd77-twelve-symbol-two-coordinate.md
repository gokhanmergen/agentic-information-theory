---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=12$ and $n=2$, the only maximizers are permuted
   coordinate projections for every $0<\alpha<11/12$.

As in the [seven-symbol proof](2026-11-29-m7mdd77-seven-symbol-two-coordinate.md),
each fiber can be compressed to a nested profile. Each fiber other than a
line that compresses to a line has strictly lower score. The verifier
compares other size-twelve profiles directly with a line. For unbalanced
partitions it uses the [exact size recurrence](2026-11-29-m7mdd77-eight-symbol-two-coordinate.md),
with zero-size slots allowed.

## High and low noise

Write $\rho=1-\tfrac{12}{11}\alpha$. The verifier checks a gap of at
least $5/36$ in the coefficient of $\rho^2/2$ for a nested size-twelve
fiber other than a line. For unbalanced partitions the total gap
using the per-size coefficient maxima is at least $11/78$.
For $\rho\le1/16$, the kernel gives
$u\ge p/2$, $|u'|\le38p$, $|u''|\le242p$, and $|u'(0)|\le22p$.
The Taylor remainder per posterior term is bounded by
$$
\frac{4(38p\rho)^3}{6p^2}+\frac{(121p\rho^2)(60p\rho)}{2p}
<65536p\rho^3 .
$$
The resulting gap is at least $\tfrac5{72}\rho^2-131072\rho^3>0$
for $0<\rho\le2^{-21}$, both for the individual size-twelve comparison
and for the full unbalanced comparison.

A nested size-twelve fiber other than a line has at most 112
ordered internal distance-one pairs. At least $264-112=152$
ordered pairs leave it, compared with 132 for a line. Exactly one
channel error and $u_y\le2\alpha$ outside the fiber give the lower
bound on its entropy contribution
$$
\frac{152}{144\cdot11}\alpha(1-\alpha)(\ln(1/\alpha)-\ln2)
\ge \frac{\alpha}{12}\frac{229}{200}(\ln(1/\alpha)-\ln2)
$$
for $0<\alpha\le2^{-44}$. The line's contribution is at most
$(\alpha/12)(\ln(1/\alpha)+1+\ln11)$. After division by $\alpha/12$,
the excess is positive because $11^2<2^7$ and
$$
\frac{29}{200}\ln(1/\alpha)
-\left(\frac{229}{200}+\frac72\right)\ln2-1
\ge\frac{347}{200}\ln2-1>0 .
$$
For an unbalanced partition the output entropy is at most
$\ln12-1/20736$ by the quadratic tangent bound at $1/12$.
Over this same low-noise range, the dictator's loss from $\ln12$
is bounded by $2\sqrt\alpha+4\alpha<1/20736$.

## Exact middle interval

The verifier covers $[2^{-21},1-2^{-44}]$ in $\rho$. Its right
endpoint corresponds to $\alpha=\tfrac{11}{12}2^{-44}$.
It evaluates the same 128-bit enclosures as the earlier verifiers.
For a signed profile, write $v$ for the lower bound on the center
value, $d_-\le d_+$ for the derivative interval, and $r$ for the
radius. The comparison is bounded below by
$\min(v+rd_-,v-rd_+)$. Each of the two linear forms is evaluated
by summing terms with their signed profile multiplicities.

To accumulate a linear form in signed 64-bit integers, write
$S=2^{128}$ and scale the form by $S^2$ so that each contribution
is an integer $x$. For the whole interval the verifier chooses an
integer shift $s\ge0$ and replaces each contribution by
$2^s\lfloor x/2^s\rfloor$. This rounds down before the sum and the
minimum, preserving a lower bound. If $b$ is the bit length of
the greatest absolute unshifted contribution and $l$ the bit
length of the largest number of terms in a profile, then
$s=\max(0,b+l-62)$ bounds every partial sum of shifted terms by
$2^{62}$ in absolute value. The signed 64-bit sums are therefore
exact. All enclosure and product computations preceding that
shift use arbitrary-precision integers. NumPy accumulates the
bounded integer sums.

Run from the repository root with NumPy available.

    python3 attempts/courtade-kumar-qary/code/verify_twelve_symbols.py

The exact run covered 1,354,125 distinct profiles on 148 intervals,
with maximum bisection depth 41.
