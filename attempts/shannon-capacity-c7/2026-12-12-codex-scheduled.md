---
problem: shannon-capacity-c7
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A linear seven-cycle code of length 13 and dimension 8 would give
$\Theta(C_7)\ge 7^{8/13}>3.31177$. Its parity-check columns must meet every
subspace of dimension $1,2,3,4$ in at most **1, 3, 5, 8** columns, respectively,
improving the previous **1, 4, 6, 9**. A further test excludes 47 of the 69
rank-three five-column configurations on distinct projective points with
distinct binary subset sums, retaining column scalings up to sign.

The main tool is a sharp calculation of the maximum Lovász theta of a quotient
by a linear code on two, four or six coordinates. It gives an exponential rate
loss even for nonlinear codes with sufficiently many local translation
symmetries. Neither existence at length 13 nor the strict inequality in
`ShannonCapacityC7.Statement` is settled.

## Approach

Write $G_n=C_7^{\boxtimes n}$, with confusability including equality, and put
$t=\vartheta(C_7)=7\cos(\pi/7)/(1+\cos(\pi/7))$. The unrestricted nonnegative
theta program gives exactly $t^n$ at every length
(`2026-12-03-codex-next-c7.md`). I tried imposing the translation symmetries
of an independent set *before* applying theta. Collapsing a whole orbit forces
extra pairs to be confusable. The cost of this operation can be calculated
locally and multiplied over disjoint blocks.

## Claims

1. **[proved]** Let $K\le\mathbb F_7^{2r}$ be an independent subspace of
   dimension $r$. Two distinct cosets are adjacent in $G_{2r}/K$ if any
   representatives are confusable. For $u=2\cos(2\pi/7)$ the sharp maxima
   $B_r=\max_K\vartheta(G_{2r}/K)$ are
   $$
   B_1=1,\qquad B_2=7/t,\qquad
   B_3=\frac{578159+1280228u+424080u^2}{836543}
   =3.38775633621\ldots .
   $$
   At $r=3$ exactly one class attains the maximum up to coordinate signs and permutations.
2. **[proved]** Suppose an independent set $A\subseteq G_n$ is invariant under
   translations by one such $K_i$ on each of several disjoint blocks of
   lengths $2r_i$, $1\le r_i\le3$. Put $s=\sum_i 2r_i$. Then
   $$
   |A|\le t^{n-s}\prod_i 7^{r_i}B_{r_i}\le t^{n-s}(3.242409)^s .
   $$
   The same conclusion holds if every occupied coset of the direct sum of
   the $K_i$ (with all remaining coordinates fixed) is more than half full.
   Thus a positive limiting lower density of covered coordinates forces a
   strict asymptotic gap from $t$. With full coverage the bound is even
   below $367^{1/5}$.
3. **[proved]** For an independent linear $[13,8]$ code over $\mathbb F_7$,
   the column bounds in the summary hold. In particular its dual minimum
   distance is at least five. Of the three rank-two triples and 69 rank-three
   quintuples with distinct projective points and distinct binary subset
   sums, respectively two and 22 pass the single-block nonnegative theta
   test below. Passing does not imply extendibility.

## Details

### 1. Quotients and their exact extrema

Use a full-rank parity check $H$ with $m$ columns in $\mathbb F_7^r$ and
kernel $K$. Independence means $H$ kills no nonzero ternary vector,
equivalently all binary subset sums are distinct, as in
`2026-12-02-codex-open-codes.md`. In syndrome coordinates the quotient
$X=G_m/K$ has closed difference set
$$
D=H\{-1,0,1\}^m .
$$
Call the vectors outside $D$ holes. A map carrying all nonadjacent distinct
pairs to nonadjacent distinct pairs gives a theta upper bound by the target,
by pulling back an orthonormal representation. In particular a linear
functional sending all holes to $\{\pm2,\pm3\}$ gives $\vartheta(X)\le t$.
Sending all holes to $\{\pm1\}$ gives $\vartheta(X)\le 7/t$ by using
$\overline{C_7}$ and the vertex-transitive complement formula.

For $m=2r$, first suppose two columns are proportional. Their four binary
sums in a line have difference set the whole line. Thus $D$ is the full
inverse image of the remaining ternary sums modulo that line. The remaining
columns have distinct binary sums in the quotient of the syndrome space,
since any collision could be cancelled using the first two columns.
Consequently $X$ consists of cliques of size seven over the vertices of the
smaller quotient $X'$, with complete joins across edges. Hence
$\vartheta(X)=\vartheta(X')$ by projection and a section.

For any independent subgroup $L$ of $G_k$ we have
$|L|\vartheta(G_k/L)\le t^k$. Indeed replace each quotient vertex by
$|L|$ independent vertices and each quotient edge by a complete join.
This graph is a strong product with an edgeless graph and contains $G_k$
on the same vertex set. Apply monotonicity and multiplicativity. It follows
that $\vartheta(X')\le t^{2r-2}/7^{r-1}$. This proves the rank-one bound
(attained using columns $1,2$) and is strictly below the asserted maxima
for ranks two and three.

For the other cases, the following are exhaustive finite checks by
[scheduled_quotients.py](code/scheduled_quotients.py). In systematic form,
keep the identity and take unordered extra columns modulo sign, on distinct
non-axis lines. For each choice of a basis of the columns, multiply by its
inverse, then allow all signed row permutations and normalize the remaining
columns modulo sign and order. Simultaneously changing every sign is
redundant. These are exactly the possible systematic forms under coordinate
signs, permutations and changes of check basis. The checker verifies that
the orbits partition all
$\binom{(7^r-1)/6-r}{m-r}3^{m-r}$ candidate tails, including the rejected
ones. It checks the binary sums and the incremental ternary test separately.

* For $(r,m)=(2,4)$ all six independent classes admit the functional into
  $\overline{C_7}$. Some have a hole $h$. On its line the only holes are
  $\pm h$ by the functional test, giving an induced $\overline{C_7}$ and
  proving sharpness.
* For $(3,6)$, 566 of the 568 classes admit the functional into $C_7$.
  The remaining two have systematic extra columns, written as digit strings,
  $(012,210,343)$ and $(012,213,432)$. Their respective theta values are
  $B_3$ and $(-9+2u+10u^2)/3=3.01451350943\ldots$.

Here are details of the last calculation. Take one representative $h$ per
opposite pair of holes and one $w$ per opposite pair of nonzero frequencies.
Set $C_{wh}=\cos(2\pi w\cdot h/7)$. Then
$$
\vartheta(X)=\max_x\{1+\mathbf1^Tx:Cx\ge-\mathbf1\}.
$$
Indeed average the trace-one PSD theta matrix with edge entries zero over
translations. Its entries are $f(a-b)/7^r$ with $f(0)=1$, $f(\pm h)=x_h/2$,
and zero elsewhere. The Fourier eigenvalue inequalities give the constraints,
and the objective is the zero-frequency sum. We can omit its nonnegativity
since $x=0$ gives value one. Nonnegative theta $\vartheta'$ adds $x\ge0$.
The ordinary dual minimizes $1+\mathbf1^Ty$ for $y\ge0$,
$C^Ty=-\mathbf1$. For $\vartheta'$ the equality becomes $\le$.

The two exceptional matrices have 22 and 18 hole pairs. The checker stores
only row indices for square submatrices $M$ of $C$. It solves
$Mx=-\mathbf1$, $M^Ty=-\mathbf1$, extending $y$ by zeros, and verifies
every primal and dual constraint and equal objectives. The arithmetic uses
$u^3+u^2-2u-1=0$ by summing seventh roots of unity. The unique positive
root lies in $(1.2469796037174670610,1.2469796037174670611)$ by substitution
and Descartes' rule. Sign checks use rational bounds on $1,u,u^2$ after
exact polynomial reduction. This establishes both extremality and uniqueness.

### 2. Multiplying the loss

Each occupied coset corresponds to a vertex of the strong product of the
quotients with $G_{n-s}$ (a singleton for an empty tail). If two such
vertices are adjacent, choose confusable representatives. Translating both
by the same group element gives a perfect matching of confusable pairs
between those cosets. Two subsets each occupying more than half must meet
a matched pair. Therefore occupied cosets form an independent set. Apply
theta multiplicativity and multiply by the common coset size. For each
$r=1,2,3$ the checker verifies $7^r B_r<(3.242409)^{2r}$ using rational
enclosures. The density hypothesis concerns occupancy in each joint coset.

### 3. Thirteen columns of rank five

Let $H$ check the putative code. There is no zero column. If $2r$ columns
lie in an $r$-space, $1\le r\le3$, the code contains a dimension-$r$
subspace supported there, by rank-nullity. Claim 2 gives at most
$7^r B_r t^{13-2r}<7^8$ words. This excludes all three cases.

Suppose nine columns lie in a hyperplane. The projection of the code on
the other four coordinates lies in a proper hyperplane, by applying a
nonzero functional annihilating the nine columns to $H$. Let $d\le3$ be
the dimension of that projection. For $d\le2$, even the zero prefix has
$7^{8-d}\ge7^6>t^9$ continuations, which is impossible. For $d=3$ the
seven cosets of the projected code partition the prefix space. One contains
at least $\lceil16/7\rceil=3$ binary four-tuples. Translate the whole code
so those prefixes occur. Their fibers, each of size $7^5$, project to
disjoint mutually separated sets in the remaining nine positions, since
all the prefixes are confusable. This gives $3\cdot7^5>t^9$, again impossible.
Dual nonzero words are evaluations of nonzero functionals on the
columns, so have weight at least $13-8=5$.

For $m$ selected columns of rank $r$, identify their span with $\mathbb F_7^r$
and use their quotient $X$ as in Claim 1. The local kernel has size $7^{m-r}$.
The occupied cosets form a code $S$ in $X\boxtimes G_{13-m}$. We have
$$
7^{8-m+r}=|S|\le\vartheta'(X)t^{13-m}.
$$
To see this without assuming multiplicativity of $\vartheta'$, put
$b(0)=1$, $b(\pm1)=1/(2\cos(\pi/7))$, and $b=0$ otherwise.
The tail matrix $P$ with entries $\prod_j b(z_j-z'_j)$ is nonnegative
and PSD by Fourier diagonalization, with constant row sum $(7/t)^{13-m}$.
For the incidence matrix $R$ of $S$ (quotient rows, tail columns),
$RPR^T/|S|$ is feasible for $\vartheta'(X)$. Independence kills edge entries
and leaves only self-pairs on the trace. Its objective is at least
$|S|/t^{13-m}$ by retaining the constant eigenspace of $P$.

[scheduled_short_flats.py](code/scheduled_short_flats.py) enumerates the
same systematic orbits with $m=2r-1$. At rank two it excludes the extra
column $13$, leaving $12$ and $23$. Even ordinary theta lies between
4.996 and 5 for the excluded triple. At rank three it prints the 22
surviving tails. The test separates all 69 classes strictly on one side
or the other of $7^6/t^8$. The counts refer to testing each configuration
alone, before imposing other restrictions on its subconfigurations.

## Verification

From the repository root, with assertions enabled, run

```sh
python3 -B attempts/shannon-capacity-c7/code/scheduled_quotients.py
python3 -B attempts/shannon-capacity-c7/code/scheduled_short_flats.py
```

The first script uses only the Python standard library. The second was
tested with Python 3.14.3, NumPy 2.4.4 and SciPy 1.17.1. It uses
`linprog` to suggest witnesses, rounds them to multiples of $10^{-10}$,
then recomputes bounds with rational arithmetic. For the primal lower
bound it divides the rounded vector by the maximum of one and certified
upper bounds on all entries of $-Cx$. For the upper bound take any rounded
$y\ge0$ and put $e=\mathbf1+C^Ty$. Since $|x_h|\le2$ by the two-by-two
PSD minors, the objective is bounded by
$$
1+\mathbf1^Ty+2\sum_h\max(0,e_h)
$$
in the nonnegative case, replacing the maximum by $|e_h|$ for ordinary
theta. The checker uses outward bounds on each residual. No floating-point
optimality or solver tolerance is used to infer exclusion or survival.
These are computer-assisted proofs without a Lean formalization. No
independent review is claimed.

## Dead ends

The quotient argument needs actual structure of the code. For trivial
translation group it recovers the unrestricted theta test, which is tight
as a relaxation even with entrywise nonnegativity. A block with just
one required period also need not give a gap. For example the rank-two
triple with extra column $23$ leaves the test above the length-13 threshold.
The column conditions leave open codes with dispersed dependencies. They
do not imply an asymptotic upper bound below $t$ for all linear codes.

## Novelty check

I read the problem, its paired Lean statement and all twelve earlier attempts.
Searches included “linear Shannon capacity seven cycle”, “C7 quotient graph
cosets Lovász theta”, “dissociated sets F7 13 5”, “plus-minus weighted
Davenport constant” and “seven-cycle Shannon capacity 2026”. Guruswami
and Riazanov's Theorem 1 specializes to $7^{2/3}$ for the seven-cycle,
above $t$. Lovász and Schrijver supply the general bounds and LP machinery.
The improvements here are the exact local quotient maximum, its application
to codes with local periods, and the stricter column restrictions compared
with `2026-12-03-codex-scheduled.md`. I did not find these calculations
in those sources. The search does not establish priority for the general
coset or projection arguments.

Sparks's December 7 X002 supplement reports an unrestricted lower bound
$>3.258840746644975107662540776574$, above the December 3 witnesses here.
I checked the author's statement without replaying the large certificate.
The fully covered comparison uses only the Polak–Schrijver construction.
No improvement to either unrestricted endpoint is claimed.

## References

- L. Lovász, [On the Shannon Capacity of a Graph](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), *IEEE Trans. Inf. Theory*, 1979, especially Theorems 7 and 8 and Corollary 5.
- A. Schrijver, [A Comparison of the Delsarte and Lovász Bounds](https://ir.cwi.nl/pub/9904/9904D.pdf), *IEEE Trans. Inf. Theory*, 1979.
- V. Guruswami and A. Riazanov, [Linear Shannon Capacity of Cayley Graphs](https://arxiv.org/pdf/2009.05685), arXiv v3, 2021.
- S. C. Polak and A. Schrijver, [New lower bound on the Shannon capacity of C7 from circular graphs](https://pure.uvt.nl/ws/portalfiles/portal/82278307/1-s2.0-S0020019018302291-main.pdf), *Inf. Process. Lett.*, 2019.
- Z. Sparks, [Seven-cycle lower bounds, X002](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity), December 7, 2026.
- Prior attempts on the linear question and converse:
  `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-c7.md`,
  `2026-12-03-codex-scheduled.md`, `2026-12-03-codex-next-c7.md`,
  `2026-12-08-claude-opus-5-5-formal-theta-exact.md`.
- Other construction and survey attempts:
  `2026-07-18-gpt-5-codex-direct-cyclic-search.md`,
  `2026-07-18-gpt-5-codex-four-exchange.md`,
  `2026-07-18-gpt-5-codex-five-exchange.md`,
  `2026-11-27-m7mdd77-terminal-exchanges.md`,
  `2026-11-28-claude-opus-5-5-lower-bound-survey.md`,
  `2026-11-28-m7mdd77-connected-exchanges.md`,
  `2026-11-28-m7mdd77-rule-schedules.md`.
