---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=6$ and $n=2$, the permuted coordinate
   projections are the only maximizers of $I(f(X);Y)$ for
   $0<\alpha<5/6$. The bound includes all output laws and all
   functions using up to six labels. The endpoint estimates and
   [exact verifier](code/verify_six_symbols.py) cover the full range.

## Sorting both rows and columns

For each nonempty fiber $A$ of size $k$, let $d$ denote its row
and column counts at $y$ added together and let $z$ indicate
membership at $y$. At $\rho=1-\tfrac65\alpha$ and $s=(1-\rho)/6$,
the posterior is $u=ks^2+ds\rho+z\rho^2$, and the prior is $p=k/36$.
The mutual information in nats is the sum of the fiber scores
$$
F_A=\frac1{36}\sum_y \phi_p(u),\qquad
\phi_p(u)=u\ln(u/p)-u+p .
$$
Each score depends on the multiplicities of $(k,d,z)$. These
are invariant under permuting rows and columns.

Within any orbit of these permutations, take the lexicographically
least row-major bit string. Its rows are lexicographically sorted,
since swapping two inverted rows would decrease the string. Its
columns are sorted too. At the first row on which an inverted
column pair differs, swapping them places a zero at the earlier
position and decreases the string. This proves that enumerating
all grids with both orders sorted includes every fiber profile.

The generator appends row masks in nondecreasing order, from the
leftmost bit to the rightmost bit when comparing masks. At each
adjacent column boundary, it tracks whether the column prefixes
already compare strictly. A newly appended row with a descent
at a boundary is allowed only if the earlier prefixes are already
strictly ordered. An ascent makes the comparison strict for all
later extensions. This enumerates exactly the doubly sorted grids.

The verifier finds 43,608 profiles in 2,625,116 nonempty sorted
grids. The profile of a full row or column, called a line, occurs
exactly for lines. Six disjoint lines are necessarily all parallel
and give only the permuted coordinate projections.

Let $F_\ell$ be the line score and $B_A=kF_\ell-6F_A$. Then
$\sum_A B_A=6(I_{\rm dict}-I_f)$. The verifier bounds $B_A$
uniformly for each size and sums those bounds over all 2,431
unbalanced size partitions. For balanced partitions, it requires
a positive bound for each size-six profile other than the line.

## High-noise endpoint

The coefficient of $\rho^2/2$ in a fiber score is
$$Q_A=\sum_y \frac{(6d-2k)^2}{1296k}.$$
The verifier computes $Q_\ell=5/6$, checks that other
size-six fibers have $Q_A\le Q_\ell-2/9$, and bounds the sum of
per-size maxima for all unbalanced partitions by $6Q_\ell-5/21$.
The total gap in this coefficient is at least $2/9$.

For $0\le\rho\le1/16$, each product kernel summand has factors
$1+c\rho$ for $c=-1$ or $c=5$, divided by 36. Hence
$u\ge p/2$, $|u'|\le14p$, $|u''|\le50p$, and $|G|\le10p$
for $G=u'(0)$. Thus $|u-p|\le14p\rho$ and
$|u-p-\rho G|\le25p\rho^2$. Taylor's theorem, with
$|\phi_p'''|\le4/p^2$ between $p$ and $u$, bounds the error
after replacing $\phi_p(u)$ by $\rho^2G^2/(2p)$ by
$$\frac{4(14p\rho)^3}{6p^2}+\frac{(25p\rho^2)(24p\rho)}{2p}
<4096p\rho^3.$$
Each function therefore has total error at most $4096\rho^3$.
The gap is at least $\rho^2/9-8192\rho^3>0$ on
$0<\rho\le2^{-17}$.

## Low-noise endpoint

In a balanced nondictator at least two fibers are other than
lines, since five disjoint lines would force the sixth parallel
line. A line contains 30 ordered pairs at distance one, and the
enumeration checks that any other size-six fiber contains at most
22. This gives at least $360-4\cdot30-2\cdot22=196$ ordered
pairs with different labels. Dividing by $36\cdot5=180$ gives a
total label-change probability of at least $49/45$ for the two
single-coordinate replacements.

Write $S_y$ for the posterior mass outside the label at $y$.
The union bound and the events with exactly one error give
$S_y\le2\alpha$ and $\mathbb E S_y\ge(49/45)\alpha(1-\alpha)$.
For $0<\alpha\le2^{-57}$, this gives conditional entropy at
least $\tfrac{136}{125}\alpha(\ln(1/\alpha)-\ln2)$ for the balanced
nondictator. The dictator's conditional entropy is at most
$\alpha(\ln(1/\alpha)+1+\ln5)$. Since $5^3<2^7$ and
$\ln2\ge2/3$, the difference of the bounds, divided by $\alpha$,
is at least
$$
\frac{11}{125}\ln(1/\alpha)
-\left(\frac{136}{125}+\frac73\right)\ln2-1
\ge \frac{598}{375}\ln2-1>0 .
$$

For a nonuniform law on six labels, at least two probabilities
differ from $1/6$ by at least $1/36$. Applying the quadratic
tangent bound from $(t\ln t)''\ge1$ gives entropy at most
$\ln6-1/1296$, including zero probabilities by continuity. A
dictator loses at most $2\sqrt\alpha+3\alpha<1/1296$ on this
interval, so it also beats every nonuniform law.

## Middle interval and verification

The middle interval is $[2^{-17},1-2^{-57}]$ in $\rho$.
Its right endpoint corresponds to $\alpha=\tfrac56 2^{-57}$,
so the three intervals cover all admissible probabilities.
The verifier bounds each signed comparison using
outward-rounded evaluations at a dyadic center and a derivative
bound on the entire interval, as in the five-symbol case.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_six_symbols.py

The run covers 124 intervals, with maximum bisection depth 54.
