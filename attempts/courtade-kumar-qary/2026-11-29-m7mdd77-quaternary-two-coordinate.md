---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=4$ and $n=2$, the only maximizers for every
   $0<\alpha<3/4$ are the permuted coordinate projections. The proof
   includes functions with fewer than four used labels and functions with
   nonuniform output laws. It combines endpoint estimates with the
   [exact interval verifier](code/verify_quaternary.py).

## Reducing the comparison to individual fibers

Use natural logarithms and write $\rho=1-\tfrac43\alpha$ and
$s=(1-\rho)/4$. For a nonempty fiber $A$ of size $k$, use
$d$ for the sum of its row and column counts at $y$ and
$z=\mathbf 1_{\{y\in A\}}$. The prior is $p=k/16$ and the posterior
probability at $Y=y$ is $u=ks^2+ds\rho+z\rho^2$. The contribution to
mutual information is
$$
F_A=\frac1{16}\sum_y \phi_p(u),\qquad
\phi_p(u)=u\ln(u/p)-u+p .
$$
The mutual information is the sum of the $F_A$ over the nonempty fibers
because the linear corrections sum to zero. Each $F_A$ depends only on
the multiplicities of the triples $(k,d,z)$. Let $F_\ell$ denote the
common contribution for a full row or column $\ell$. Every dictator has
mutual information $4F_\ell$.

The verifier covers the $2^{16}-1=65{,}535$ nonempty subsets by
sorting their rows and columns as in the
[six-symbol proof](2026-11-29-m7mdd77-six-symbol-two-coordinate.md).
This visits 649 nonempty grids and finds 178 profiles. An individual fiber in a four-fiber size partition
$(4,4,4,4)$ has the line profile exactly when it is a full row or column.
Four disjoint full rows or columns must all be parallel, since an
intersecting row and column cannot coexist as fibers. They give exactly
the permuted coordinate projections.

For each fiber let $B_A=kF_\ell-4F_A$. Then
$$
4(I_{\rm dict}-I_f)=\sum_A B_A .
$$
On the middle interval, the verifier proves that every size-four
fiber other than a line has $B_A>0$. It also gives a uniform lower
bound for $B_A$ at each size $k$. Summing those bounds for each of the
63 other unordered size partitions proves a positive gap for all
unbalanced partitions. The size bounds range over all subsets of
each size and therefore also bound every collection of disjoint fibers.

## High-noise endpoint

For a fiber write
$$
Q_A=\sum_y\frac{(4d-2k)^2}{256k}.
$$
It is the coefficient of $\rho^2/2$ in $F_A$, since $u'(0)=(4d-2k)/16$
and $\phi_p''(p)=1/p$. Exact enumeration gives $Q_\ell=3/4$ and
$Q_A\le1/2$ for any size-four fiber other than a line. For every
unbalanced size partition, the sum of the per-size maxima of $Q_A$
is at most $27/10$. Thus the total coefficient for any nondictator
is at most $11/4$, a gap of at least $1/4$ from the dictator.

For $0\le\rho\le1/16$, each conditional kernel summand is a product of
two factors of the form $1+c\rho$, divided by 16, with $c=-1$ or $c=3$.
This gives $u\ge p/2$, $|u'|\le8p$, $|u''|\le32p$, and
$|G|\le6p$ for $G=u'(0)$. Thus $|u-p|\le8p\rho$ and
$|u-p-\rho G|\le16p\rho^2$. On the segment from $p$ to $u$,
$|\phi_p'''|\le4/p^2$. Taylor's theorem bounds the remainder after
$(u-p)^2/(2p)$ by $4|u-p|^3/(6p^2)$. Replacing the quadratic
term with $\rho^2G^2/(2p)$ adds at most
$|u-p-\rho G|(|u-p|+\rho |G|)/(2p)$.
The two errors sum to less than $512p\rho^3$.
Averaging over $y$ and summing over the fibers gives error at most
$512\rho^3$ for each function. The gap is therefore at least
$\rho^2/8-1024\rho^3>0$ on $0<\rho\le2^{-14}$.

## Low-noise endpoint

For a balanced nondictator, at least two of the four fibers are other
than lines. Indeed, three disjoint lines would be parallel and their
complement would be the fourth parallel line. A line contains 12 ordered
pairs of distinct points differing in one coordinate. The enumeration
checks that a size-four fiber other than a line contains at most eight
such ordered pairs. The total number of ordered one-coordinate pairs is
$16(2\cdot3)=96$. At most $2\cdot12+2\cdot8=40$ of these pairs have
matching labels. Thus the combined label-change probability for the two
random one-coordinate replacements is at least $56/48=7/6$.

Given $Y=y$, let $S_y$ be the posterior mass outside the label of $y$.
The union bound gives $S_y\le2\alpha$. Counting events with exactly
one channel error gives $\mathbb E S_y\ge(7/6)\alpha(1-\alpha)$.
For $0<\alpha\le2^{-32}$, the balanced nondictator therefore satisfies
$$
H(f(X)\mid Y)\ge \mathbb E S_y\,\ln(1/(2\alpha))
  \ge \tfrac{23}{20}\alpha(\ln(1/\alpha)-\ln 2).
$$
A dictator has conditional entropy at most
$\alpha(\ln(1/\alpha)+1+\ln3)$. The lower bound for the nondictator
exceeds this upper bound, since
$$
\tfrac3{20}\ln(1/\alpha)-\tfrac{23}{20}\ln2-1-\ln3
  \ge \tfrac{33}{20}\ln2-1>0 .
$$
Here $\ln3\le2\ln2$ and $\ln2\ge2/3$.

For a nonuniform label law on four labels, at least two probabilities
differ from $1/4$ by at least $1/16$. The function $t\ln t$ has
second derivative at least one on $(0,1]$. Applying its second-order
lower bound at $1/4$ and summing, with values at zero given by continuity,
yields $H(f(X))\le\ln4-1/256$. The dictator loses at most
$\alpha(\ln(1/\alpha)+1+\ln3)\le2\sqrt\alpha+3\alpha<1/256$
for $\alpha\le2^{-32}$, so it also strictly beats every unbalanced
label law on this endpoint interval.

## Middle interval and verification

The verifier covers $[2^{-14},1-2^{-32}]$ in $\rho$. At its right
endpoint $\alpha=\tfrac34 2^{-32}$, so the intervals overlap. It
uses the 128-bit dyadic interval and logarithm routines from
[the ternary verifier](code/verify_ternary.py). For a posterior term
the derivative of $\phi_p(u(\rho))$ is $u'(\rho)\ln(u(\rho)/p)$ with
$$
u'(\rho)=\frac{4d-2k+2(k-4d+16z)\rho}{16}.
$$
For each signed profile difference it bounds the value at the
dyadic center from below and the derivative over the entire interval
in absolute value from above. The center lower bound minus this
derivative bound times the radius bounds the difference everywhere
by the mean value theorem. An interval is accepted only if all the
balanced and unbalanced comparisons above have strictly positive
lower bounds throughout it. Otherwise both halves are checked.

Run the following from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_ternary.py
    python3 attempts/courtade-kumar-qary/code/verify_quaternary.py

The quaternary comparison uses 88 covering intervals with maximum
bisection depth 30. Its strict gap and the endpoint estimates prove the
claim on the entire admissible open interval.
