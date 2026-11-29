---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=5$ and $n=2$, the permuted coordinate
   projections are the only maximizers of $I(f(X);Y)$ throughout
   $0<\alpha<4/5$. This includes all output laws and functions that
   use any number of labels up to five. The
   [exact interval verifier](code/verify_five_symbols.py) checks the
   finite profile bounds and the middle noise range.

## Exhausting fiber profiles

Set $\rho=1-\tfrac54\alpha$ and use natural logarithms. The reduction
in the [four-symbol proof](2026-11-29-m7mdd77-quaternary-two-coordinate.md)
works for five symbols with $s=(1-\rho)/5$, $p=k/25$, and
$$
u=ks^2+ds\rho+z\rho^2,\qquad
F_A=\frac1{25}\sum_y\bigl(u\ln(u/p)-u+p\bigr).
$$
Here $k$ is the fiber's size, $d$ is the sum of its row and column
counts at $y$, and $z$ indicates whether $y$ is in the fiber. The
score depends only on the multiplicities of $(k,d,z)$ and is invariant
under row permutations.

An arbitrary subset of the $5\times5$ grid is represented by five
five-bit row masks. Sorting those masks leaves its profile invariant.
The verifier also sorts the columns using the argument in the
[six-symbol proof](2026-11-29-m7mdd77-six-symbol-two-coordinate.md).
It visits 24,519 nonempty grids and finds 2,153 distinct profiles. It
checks that the size-five line profile occurs exactly for full rows
or columns. A partition into five lines uses only parallel lines
and gives a permuted coordinate projection.

Let $F_\ell$ be the score of a full line and $B_A=kF_\ell-5F_A$.
Then $\sum_A B_A=5(I_{\rm dict}-I_f)$. In the balanced partition,
it suffices to show that $B_A>0$ for every size-five fiber other
than a line. In an unbalanced partition, summing the per-size
lower bounds for $B_A$ bounds the gap over every assignment of
fibers of those sizes. There are 376 unbalanced unordered partitions
of 25 into at most five positive sizes.

## High-noise endpoint

As before, the coefficient of $\rho^2/2$ in the fiber score is
$$
Q_A=\sum_y\frac{(5d-2k)^2}{625k}.
$$
Exact enumeration gives $Q_\ell=4/5$. For size-five fibers
other than lines, it gives $Q_\ell-Q_A\ge6/25$. For each
unbalanced size partition, the sum of per-size maxima is at most
$5Q_\ell-4/15$. Thus the total coefficient gap is at least $6/25$.

For $0\le\rho\le1/16$, each kernel summand is a product of
two factors $1+c\rho$ divided by 25, with $c=-1$ or $c=4$.
Consequently $u\ge p/2$, $|u'|\le10p$, $|u''|\le32p$, and
$|G|\le8p$ for $G=u'(0)$. In particular
$|u-p|\le10p\rho$ and $|u-p-\rho G|\le16p\rho^2$.
The third derivative of $\phi_p(u)=u\ln(u/p)-u+p$ is bounded
in absolute value by $4/p^2$ on the segment from $p$ to $u$.
Taylor's formula and the correction from $(u-p)^2$ to $\rho^2G^2$
give a combined error at most
$$
\frac{4(10p\rho)^3}{6p^2}
+\frac{(16p\rho^2)(18p\rho)}{2p}
<1024p\rho^3.
$$
Averaging and summing the errors gives at most $1024\rho^3$ per
function. The gap is at least $\tfrac3{25}\rho^2-2048\rho^3>0$
for $0<\rho\le2^{-15}$.

## Low-noise endpoint

A balanced nondictator has at least two size-five fibers other than
lines, since four disjoint lines force the fifth parallel line.
A line contains 20 ordered pairs at Hamming distance one. The
enumeration checks that a size-five fiber other than a line contains
at most 14 such pairs. Of the 200 ordered distance-one pairs, at most
$3\cdot20+2\cdot14=88$ have matching labels. The sum of the label-change
probabilities for the two single-coordinate replacements is therefore
at least $112/100=28/25$.

For $0<\alpha\le2^{-39}$, the posterior probability $S_y$ outside
the label of $y$ satisfies $S_y\le2\alpha$. Exactly one channel
error gives $\mathbb E S_y\ge\tfrac{28}{25}\alpha(1-\alpha)
\ge\tfrac{1119}{1000}\alpha$. Thus the balanced nondictator's conditional
entropy is at least
$\tfrac{1119}{1000}\alpha(\ln(1/\alpha)-\ln2)$.
The dictator has conditional entropy at most
$\alpha(\ln(1/\alpha)+1+\ln4)$. The difference of these bounds,
divided by $\alpha$, is at least
$$
\frac{119}{1000}\ln(1/\alpha)-
  \frac{3119}{1000}\ln2-1
\ge \frac{761}{500}\ln2-1>0
$$
because $\ln2\ge2/3$.

For a nonuniform law on five labels, at least two probabilities
differ from $1/5$ by at least $1/25$. The second derivative of
$t\ln t$ is at least one on $(0,1]$. Summing the quadratic tangent
bound at $1/5$ and extending to zero by continuity gives
$H(f(X))\le\ln5-1/625$. A dictator loses at most
$2\sqrt\alpha+3\alpha<1/625$ by the conditional entropy bound above.
This proves the strict comparison for every nonuniform law near
the low-noise endpoint.

## Middle interval and verification

The interval verifier covers $[2^{-15},1-2^{-39}]$ in $\rho$,
overlapping the low-noise endpoint since its right endpoint is
$\alpha=\tfrac45 2^{-39}$. It uses the outward-rounded dyadic
arithmetic in the ternary verifier and the same signed fiber
comparisons as the four-symbol proof. A center value and a derivative
bound enclose each gap uniformly over the current interval. The
checker bisects an interval whenever any required lower bound fails
to be positive.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_five_symbols.py

The run covers 98 intervals, with maximum bisection depth 36.
