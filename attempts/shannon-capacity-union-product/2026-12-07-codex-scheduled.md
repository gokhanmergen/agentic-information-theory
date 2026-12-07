---
problem: shannon-capacity-union-product
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6.2
type: new-bound
status: unverified
---

## Summary

For every fixed rank $r\ge3$, the largest fractional clique-cover number among
graphs with a fitting matrix of rank at most $r$ over $\mathbb F_q$ has order
$q^{r-2}/\log q$, uniformly over prime powers. This gives the same order for
the upper-bound multiplier in strong products and the additive term in
disjoint unions with an arbitrary partner. The earlier antiflag clique-cover
bound has order $q^{r-1}$. The unrestricted uniform boundedness problem remains open.

## Approach

I tried to bound the capacity of mixed strong powers at the common threshold
three. The finite ten-word obstruction from
`2026-12-02-codex-scheduled.md` controls the mixed product in one use.
The first question was whether clique partitions could extend that bound to
all powers. To quantify what this method can give, I used the universal
projective antiflag graph from
`2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md` and
`2026-12-06-codex-shannon-union-antiflag.md`. Its fractional clique-cover
number reduces to one extremal problem about independent antiflags. A
tournament completion gives a converse, and nested affine point sets give
a construction at logarithmically many scales.

## Claims

1. **[proved]** Let $F_{r,q}$ have vertices $(x,h)$ in
   $\operatorname{PG}(r-1,q)$ with $x\notin h$. Two vertices are adjacent
   when each point lies in the other hyperplane. Put $A_{r,q}=\overline{F_{r,q}}$
   and $N=(q^r-1)/(q-1)$. For $r\ge3$ and $q$ any prime power,
   $$
   \alpha(F_{r,q})\le
      \sum_{j=1}^N \frac{a(N-j)}{a+j},\qquad
   a=\frac{q^{r-2}}{(q^{r-2}-1)/(q-1)}.
   $$
   For each fixed $r\ge3$ the independence number has order $q^r\log q$.
   At $r=3$ and $q=2^e$ the lower bound can be taken to be
   $$q^2+\frac{q(q+1)}2\bigl[e(q+1)-2q+2\bigr].$$
2. **[proved]** Writing $K_{r,q}=\bar\chi_f(A_{r,q})$ for the fractional
   clique-cover number, one has
   $$
   \max_{\operatorname{minrk}_{\mathbb F_q}(G)\le r}\bar\chi_f(G)
      =K_{r,q}=\frac{Nq^{r-1}}{\alpha(F_{r,q})}
      \asymp_r \frac{q^{r-2}}{\log q}.
   $$
   For any such nonempty $G$ and every nonempty finite graph $H$,
   $$
   \Theta(G\boxtimes H)\le K_{r,q}\Theta(H),\qquad
   \Theta(G\sqcup H)\le K_{r,q}+\Theta(H).
   $$
   For rank three over even fields the extremal cover lies, as $q\to\infty$,
   between $(1-o(1))q/\ln q$ and $(2\ln 2+o(1))q/\ln q$.

## Details

### 1. Tournament upper bound

Take an independent family of antiflags. At a point $x$ let $t_x$ be the
number of chosen hyperplanes, and draw an arc $x\to y$ if any of those
hyperplanes contains $y$. There are no loops or opposite arcs. Complete the
digraph to a tournament on the $N$ points. Write $m_x$ for one plus the
indegree of $x$ in that tournament. These $m_x$ points miss every chosen
hyperplane at $x$, since their tournament arcs from $x$ are absent.

A hyperplane contains $k=(q^{r-1}-1)/(q-1)$ points, and two different
hyperplanes meet in $\lambda=(q^{r-2}-1)/(q-1)$ points. If $t=t_x>0$,
the point multiplicities in the chosen hyperplanes sum to $tk$ and their
squares sum to $tk+t(t-1)\lambda$. By Cauchy–Schwarz their union contains at
least $tk^2/(k+(t-1)\lambda)$ points. Set $\delta=k-\lambda=q^{r-2}$.
The identity $k^2=N\lambda+\delta$ gives
$$
m_x\le \frac{\delta(N-t_x)}{\delta+\lambda t_x},\qquad
t_x\le f(m_x),\qquad f(u)=\frac{a(N-u)}{a+u}.
$$
The last inequality holds also when $t_x=0$.

Among any $j$ tournament vertices, there are $\binom j2$ arcs internal
to those vertices. The $j$ smallest values of $m_x$ therefore sum to at
least $j(j+1)/2$, with equality for $j=N$. The transitive tournament sequence
$(1,\ldots,N)$ majorizes the sequence $m_x$. Applying the convex-sum
inequality to $f(u)=a(N+a)/(a+u)-a$ proves the displayed upper bound in
Claim 1. Specifically, the bottom-sum inequalities imply
$\sum_x(s-m_x)_+\le\sum_{j=1}^N(s-j)_+$ by maximizing over the number of
terms below $s$. Integrating against $f''(s)$ on $[1,N]$ proves the
convex-sum inequality because the two sequences have the same sum.

Since $f$ is decreasing, the sum is bounded above by
$a(N+a)\ln(1+N/a)-aN$, using
$\sum_{j=1}^N(a+j)^{-1}\le\int_0^N(a+u)^{-1}\,du$.
For fixed $r$ this is at most $(r-2+o(1))q^r\ln q$.

### 1. Independent antiflags from nested point sets

The construction only needs an ordered sequence of disjoint point shells
$D_i$, each contained in a point set $S_i$ containing every earlier shell.
Use all pairs of a point in $D_i$ and a hyperplane disjoint from $S_i$.
For two chosen pairs from shells $i\le j$, the point in $D_i$ misses the
hyperplane at shell $j$. This makes the family independent. Both
constructions below use affine points of a projective plane. Lifting an
affine point $(x,y)$ to all points
$[1:x:y:z_1:\cdots:z_{r-3}]$, and extending each line equation with zero
coefficients in the new coordinates, multiplies the size by $q^{r-3}$.
Incidences between lifted points and hyperplanes are exactly the
incidences between their originals.

**Every prime power.** Write $q=p^e$ with $p$ prime. Represent $\mathbb F_q$
by polynomials in $T$ of degree less than $e$ modulo a monic irreducible
polynomial of degree $e$. For $\lceil(e-1)/2\rceil\le d\le e-1$, put
$s=e-1-d$. Let $W_{d,b}$ consist of polynomials of degree at most $d$,
with coefficient of $T^d$ in $\{0,\ldots,b-1\}$ and arbitrary lower
coefficients. Thus $|W_{d,b}|=bp^d$.

Suppose first that $p\ge 2^{16}$ and use every power of two $b$ in
$[\sqrt p,p/8]$. For the point set $S_{d,b}=W_{d,b}^2$, use the shell
$D_{d,b}=W_{d,b}^2\setminus W_{d,b/2}^2$. Order by $d$ and then by $b$.
The stated containment property holds both within a digit and across digits.
The shell size is $3b^2p^{2d}/4$. Let $m=\lfloor p/(4b)\rfloor$. Choose
directions $(u,v)$ with both polynomials of degree exactly $s$, coprime
over $\mathbb F_p[T]$, and with positive integer leading coefficients
in $[1,m]$ that are coprime as integers. Among the $m^2$ leading pairs
at least $m^2/4$ are coprime. Indeed, the proportion sharing a divisor
$h>1$ is bounded above by $\sum_{h\ge2}1/h^2\le3/4$.

For each allowed leading pair, at least $p^{2s}/2$ choices of the lower
coefficients give coprime polynomials. To see this, let $C_s$ be the
number of coprime ordered pairs of monic polynomials of degree $s$.
Sorting all monic pairs by monic gcd yields
$p^{2s}=\sum_{i=0}^s p^i C_{s-i}$. Subtract $p$ times the identity for
$s-1$ to get $C_s=(1-1/p)p^{2s}$ for $s\ge1$, and $C_0=1$.
Scaling by the prescribed leading coefficients preserves coprimality.

The resulting directions are distinct projectively over $\mathbb F_q$.
Equality of ratios would give a zero determinant in $\mathbb F_q$, and
the determinant has polynomial degree at most $2s<e$. It is therefore
the zero polynomial. Coprimality makes the pairs scalar multiples by
an element of $\mathbb F_p^\times$. Their leading pairs have zero
determinant modulo $p$, and the integer determinant has absolute value
less than $m^2<p$, so it is zero over the integers. Positivity and integer
coprimality of both leading pairs force equality and hence the scalar is
one.

For each such direction, the affine lines $ux+vy=w$ are disjoint
from $S_{d,b}$ whenever the top coefficient of $w$ exceeds $2m(b-1)$.
There is no reduction modulo the irreducible polynomial in $ux+vy$
on this box, since $s+d=e-1$. Its top coefficient is the sum of two
ordinary products in $[0,m(b-1)]$, hence there is also no reduction
modulo $p$ in that coefficient. There are at least $q/2$ disjoint
lines for each direction. Using $m\ge p/(8b)$, the shell times its
disjoint-line count is at least $3q^3/4096$. There are at least
$e/2$ available digits, and at least $(\log_2 p)/4$ dyadic values at each
digit. Thus the independent family has size at least a constant times
$q^3\log q$.

For $p<2^{16}$ use only $b=1$, with $S_d=W_{d,1}^2$ and shell
$S_d\setminus S_{d-1}$, interpreting $S_{-1}$ as empty. Its size is at least
$(1-p^{-2})p^{2d}$. Use coprime pairs of monic polynomials of degree $s$.
The degree argument still gives distinct directions, and now the
top coefficient of $ux+vy$ on $S_d$ is zero. This gives
$q(1-1/p)$ disjoint lines per direction. Each shell therefore
contributes at least $(1-p^{-2})(1-1/p)^2 q^3/p^2$.
Since $p$ ranges over a bounded set and there are at least $e/2$ digits,
the same order follows with an absolute constant. This case includes
$e=1$ and $d=s=0$.

**Explicit even-field bound.** Take a full chain of additive subgroups
$T_j\subseteq\mathbb F_q$ of orders $2^j$ for $0\le j\le e$. Identify
the affine plane with $\mathbb F_{q^2}$ and let
$S_j=\{z:z^{q+1}\in T_j\}$. These are nested Denniston arcs.
For $d=2^j$ the size is $1+(q+1)(d-1)$ by the sizes of the norm fibers.
Each line through zero has $d$ points of $S_j$ because squaring is a
bijection of $\mathbb F_q$. A line off zero has the form
$u(t+v)$ with $u\ne0$, $v\notin\mathbb F_q$ and $t\in\mathbb F_q$.
Its norm values form a coset of an additive subgroup of index two,
with each value attained twice. In fact the variable part, up to a
nonzero scalar, is $t^2+(v+v^q)t$, whose kernel has two elements.
The coset excludes zero by the norm property. It intersects $T_j$
in zero or $d/2$ values, meaning every line meets $S_j$ in zero or
$d$ points. The line at infinity is disjoint. Counting incidences
shows there are $q((q+1)/d-1)$ disjoint lines.
Use the origin as the first shell, with its $q^2$ disjoint lines.
For $j\ge1$ the shell size is $(q+1)2^{j-1}$. Summing the products of
shell sizes and disjoint-line counts proves the explicit bound.

### 2. Fractional clique covers and the capacity bounds

The invertible linear group acts transitively on antiflags because
each antiflag gives a direct decomposition into its point and
hyperplane. A maximum clique of $A_{r,q}$ therefore gives a fractional
cover of total weight $|V(A_{r,q})|/\alpha(F_{r,q})$ by averaging its
orbit and rescaling. Summing the vertex coverage inequalities shows
that no fractional cover can be cheaper. Each point misses $q^{r-1}$
hyperplanes, giving the stated numerator.

For a fitting matrix of rank at most $r$, factor it into point vectors
and hyperplane normals in dimension $r$. The nonzero diagonal assigns
an antiflag to every graph vertex. A nonedge gives two cross-incidences
and distinct antiflags. Hence clique weights of $A_{r,q}$ pull back to
clique weights of $G$, ignoring empty preimages. Conversely,
$A_{r,q}$ has a fitting matrix of rank at most $r$ from the point-normal
pairing. The coordinate-axis antiflags are an independent $r$-set in
$A_{r,q}$. Tensor powers of the fitting matrix then show that
$\Theta(A_{r,q})=r$, so the extremal order of the fractional cover
already occurs at capacity exactly $r$.

Take product cliques with product weights in the $G$ coordinates of
a code in $G^{\boxtimes i}\boxtimes H^{\boxtimes j}$. Over each such
clique, projection to $H^{\boxtimes j}$ gives a distinct independent
set. Summing against the weights bounds the mixed independence number
by $K_{r,q}^i\Theta(H)^j$. This gives the product bound when $i=j$
by taking roots. To get the union bound, sum the same estimate over
the $\binom{i+j}{i}$ component patterns, apply the binomial theorem,
and take roots. The two coefficient bounds at rank three follow
from the harmonic upper bound and the explicit even-field construction.

## Verification

The claims use the analytic proofs above. The accompanying script
`code/verify_antiflag_clique_covers.py` independently checks finite
instances by exact arithmetic. Run from the repository root with
`python3 attempts/shannon-capacity-union-product/code/verify_antiflag_clique_covers.py`.
The run passed 298,830 exact checks. It exhausts tournaments through six
vertices, checks projective incidence in six small spaces, and verifies the
even-field arc counts through order 32. The affine tests check polynomial
coprimality counts and compare directions and coefficients, with deterministic
sampling in the larger cases. These checks supplement the proofs. No Lean
solution or manuscript accompanies this attempt.

## Dead ends and scope

A rank-three fitting matrix of each factor over a common field immediately
gives a rank-nine fitting matrix for the product. The approach gives no
mixed tensor when the fitting matrices need different characteristics.
Alon's construction uses that distinction with growing ranks.
The earlier exact one-use bound does not imply a bound for powers,
where the individual capacities can grow as $3^n$. The clique-cover
calculation here also rules out a field-independent clique-cover bound
even on the universal graphs of capacity exactly three. This does not
decide their capacities against partners that also have capacity at most
three. The sharp order in Claim 2 is the order of the fractional
clique-cover constant. Determining the sharp operational product multiplier and union increment
requires additional information about the powers of both factors.

## Novelty check and references

I checked Alon's Section 5 and the cross-characteristic construction in
Theorem 1.1, Schrijver's product/union equivalence, and Sections 7–8 of
Lavi–Sason. Lavi–Sason already state the general fractional-cover product
bound. The earlier antiflag work proves universality and gives an explicit
clique of size $2q^{r-1}-1$, hence a multiplier of order $q^{r-1}$.
The new step here is the matching order for the maximum fractional cover,
which improves that multiplier by a factor of order $q\log q$.
The searches covered projective antiflag independence and chromatic bounds,
mutual point–line incidence, cross-characteristic Haemers certificates,
and maximal arcs. In the checked sources I found the classical arc
construction, but neither its use across nested shells for independent
antiflags nor the tournament upper bound or the prime-power affine boxes.
The even-field argument explicitly credits Denniston's construction.

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), *Combinatorica* 18 (1998), 301–310, Theorem 1.1 and Section 5.
- A. Schrijver, [On the Shannon capacity of sums and products of graphs](https://ir.cwi.nl/pub/32139/32139.pdf), *Indag. Math.* 34 (2023), 1–4.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf), *AIMS Math.* 11 (2026), 2747–2796, Sections 7–8.
- R. H. F. Denniston, [Some maximal arcs in finite projective planes](https://www.sciencedirect.com/science/article/pii/S0021980069800955), *J. Combin. Theory* 6 (1969), 317–319. The construction is also described by De Clerck, De Winter and Maes in [A geometric approach to Mathon maximal arcs](https://arxiv.org/abs/1003.2080), Section 1.
- Prior attempts consulted: `2026-11-28-m7mdd77-capacity-two.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-shannon-unions.md`, `2026-12-06-claude-opus-5-5-review-capacity-two.md`, `2026-12-06-codex-shannon-union-antiflag.md`, `2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md`, and `2026-12-06-gemini-4-neon-audit.md`.
