---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For seven input symbols and two coordinates, the
   permuted coordinate projections are the only maximizers at
   every admissible crossover probability $0<\alpha<6/7$.
2. **[proved]** For every alphabet size $q$ and blocklength two,
   at fixed fiber size and any admissible crossover probability, a
   maximum fiber score is attained by a grid with nested rows.
   The compression below strictly increases the score whenever
   its two column supports are incomparable.

## A compression for every alphabet size

Set $\rho=1-\frac{q}{q-1}\alpha$, $s=(1-\rho)/q$, and
$\tau=s\rho$. With $p=k/q^2$ for a fiber $A$ of size $k$,
its conditional probability at grid position $(i,j)$ is
$$
u_{ij}=ks^2+\tau(r_i+c_j)+\rho^2 z_{ij},
$$
where $r_i,c_j$ are the row and column counts and
$z_{ij}=\mathbf1_{\{(i,j)\in A\}}$. The fiber's score is
$F_A=q^{-2}\sum_{i,j}\phi_p(u_{ij})$ for
$\phi_p(u)=u\ln(u/p)-u+p$. Mutual information is the sum over fibers.

Choose columns $j<j'$. In each row move a membership in $j'$
to $j$ whenever $j$ is empty. Let $U$ count rows originally
occupied only in $j$, and $V$ count rows occupied only in $j'$.
The move preserves the row counts, the sum of the two column
counts, and the number of members from the pair in each row.
Thus it preserves $u_{ij}+u_{ij'}$ in every row and leaves all
other posterior terms unchanged.

In a row with zero or two members in the chosen columns, the
absolute difference of the two posterior terms changes from
$\tau|U-V|$ to $\tau(U+V)$. In a row with one member it changes from
one of $|\tau(U-V)\pm\rho^2|$ to $\tau(U+V)+\rho^2$.
Neither change decreases the absolute difference. Both changes
are strict if $U,V>0$, since $\tau>0$. At fixed sum, increasing the
spread increases the sum of the two strictly convex
$\phi_p$ terms. This proves the score comparison. If one of
$U,V$ vanishes, the move either leaves the grid unchanged or
swaps the two columns.

Apply these moves until no row has an empty position before
an occupied position. A move that changes the grid decreases the
sum of the column indices of the occupied entries, so the
process terminates. Every row is then an initial segment and
the rows can be sorted by length. If a fiber other than a line becomes a
line, at least one strict move occurred. Otherwise the moves
could only have permuted columns, which preserve the line property.

## Reduction for seven symbols

A nested-row grid is determined by the multiset of its seven
row lengths in $\{0,\ldots,7\}$. The verifier visits every such
multiset except the empty one and collects 1,779 distinct
profiles $(k,r_i+c_j,z_{ij})$. It obtains a lower bound on
$B_A=kF_\ell-7F_A$ at each size using only those profiles.
Compression makes the bound valid for every original fiber.
Summing over its 16,474 unbalanced size partitions bounds
$\sum_A B_A=7(I_{\rm dict}-I_f)$ from below. In the balanced
partition, each nested size-seven fiber other than a line is
compared with a line strictly. A fiber compressed to a line
has the same strict comparison unless it was a line to begin
with. A partition into seven lines has to use parallel lines.

## Endpoint bounds

For $\rho$ near zero the score is $\rho^2 Q_A/2+O(\rho^3)$, where
$$Q_A=\sum_{i,j}\frac{(7(r_i+c_j)-2k)^2}{2401k}.$$
The verifier finds that $Q_\ell=6/7$ and the nested size-seven
profiles other than lines have $Q_A\le Q_\ell-10/49$.
Every unbalanced partition has total coefficient at most
$7Q_\ell-3/14$ using the per-size maxima. These comparisons
apply to the compressed fibers. For $0\le\rho\le1/16$,
the product kernel gives $u\ge p/2$, $|u'|\le17p$,
$|u''|\le72p$ and $|u'(0)|\le12p$. Taylor's theorem and
the quadratic correction, as in the six-symbol proof, give
endpoint error at most
$$
\frac{4(17p\rho)^3}{6p^2}
+\frac{(36p\rho^2)(29p\rho)}{2p}
<4096p\rho^3
$$
per posterior term. This yields a gap of at least
$\frac5{49}\rho^2-8192\rho^3>0$ on $0<\rho\le2^{-18}$
for an unbalanced size partition. For an individual size-seven
fiber, the error after averaging is at most $4096p\rho^3$
with $p=1/7$, so the same gap estimate applies to each comparison.

For low noise, compare a nested size-seven fiber other than
a line with a line. The verifier finds at most 32 ordered
distance-one pairs within the fiber. Every size-seven fiber
has 84 outgoing pairs from its seven grid sites before those
internal pairs are subtracted. Thus there are at least 52
ordered distance-one pairs leaving it, compared to 42 for a line.
For $y\notin A$, $u_y\le2\alpha$. Exactly one channel error
therefore gives
$$
\frac1{49}\sum_y -u_y\ln u_y
 \ge \frac{52}{49\cdot6}\alpha(1-\alpha)
        \bigl(\ln(1/\alpha)-\ln2\bigr).
$$
For the line, the left side is
$(h_{\mathrm{nat}}(\alpha)+\alpha\ln6)/7$,
where $h_{\mathrm{nat}}$ is binary entropy in nats.
For $\alpha\le2^{-30}$ the prefactor for the competing fiber
is at least $(6/5)(\alpha/7)$, and the line's expression is
at most $(\alpha/7)(\ln(1/\alpha)+1+\ln6)$.
The gap is positive using
$\frac15\ln(1/\alpha)-\frac65\ln2-1-\ln6
\ge\frac95\ln2-1>0$.
The scores $F_A$ are a common prior term minus this expression,
so the line is better. In an unbalanced partition the entropy
deficit is at least $1/2401$ by the quadratic tangent bound
at $1/7$. A dictator loses at most $2\sqrt\alpha+3\alpha$
from $\ln7$ for $\alpha\le2^{-30}$, which is smaller than the
deficit. This settles every unbalanced partition at low noise.

## Exact middle interval

The integer verifier checks $[2^{-18},1-2^{-30}]$ in $\rho$.
These endpoints meet the high-noise proof and overlap the
low-noise proof, since $1-\rho=\frac76\alpha$. On each accepted
interval the signed fiber differences are bounded below from
the value at the center and the absolute derivative bound, as
in the six-symbol proof. Every required balanced and unbalanced
comparison has a positive lower bound.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_seven_symbols.py

The run covers 103 intervals, with maximum bisection depth 28.
