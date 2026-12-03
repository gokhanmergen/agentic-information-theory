---
problem: shannon-capacity-complement-product
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Alon's modular-intersection construction cannot yield polylogarithmic
capacity products by changing the modulus, layer size, or ground-set size.
We prove a uniform lower bound on the capacity product for these graphs,
extend it to dense induced subgraphs, and bound the rank of every
intersection-invariant fitting matrix for the complement over any field.

## Approach

The frozen statement quantifies over all simple graphs on `Fin n`. We
first tried to reach its polylogarithmic bound by varying the sizes in
Alon's construction. A common core gives an independent set on one side,
and unions of disjoint blocks give one on the other. Estimating both
families uniformly in the layer and modulus gives the obstruction.
For fitting matrices, alternating rows isolate the highest binomial
coefficient of the intersection kernel even in small characteristic.

## Claims

Write $G=G(r,k,p)$ for the graph on all $k$-subsets of $[r]$, where distinct
$U,V$ are adjacent if $p\mid k-|U\cap V|$, with integer $p\ge2$. Let
$N=\binom rk$ and $T_N=\sqrt{\ln N\,\ln\ln N}$ for $N\ge3$. Logarithms
in the proof are natural.

1. **[proved]** Uniformly as $N\to\infty$ over this family,
   $\ln(\Theta(G)\Theta(\bar G))\ge(\sqrt2-o(1))T_N$.
   For every nonempty $W\subseteq V(G)$,
   \[
   \ln\bigl(\Theta(G[W])\Theta(\overline{G[W]})\bigr)
     \ge(\sqrt2-o(1))T_N-2\ln(N/|W|).
   \]
   Both inequalities follow already from the product of the two independence
   numbers. The coefficient is sharp for the two explicit witness families
   used in the proof.
2. **[proved]** The order $T_N$ of the logarithm is attained along a sequence
   of full layers by the published Frankl–Wilson variant in Alon,
   with upper coefficient $2\sqrt2$. Induced subgraphs from this construction
   give the same upper coefficient for every sufficiently large vertex count.
3. **[proved]** Suppose $r\ge3k$ and $2\le p\le k$. Every scalar
   fitting matrix for $\bar G$ with entries depending only on $|U\cap V|$
   has rank at least $\binom{r-k}{\lfloor k/p\rfloor}$ over any field.
   In the Frankl–Wilson variant $k=p^2-1$, $r=p^3$, $p$ prime, this
   lower bound is within a factor $e^{1+o(1)}$ of the published complementary
   upper certificate. On the $G$ side the same factor comparison holds
   even for fitting matrices with arbitrary entries.

## Details

### Claim 1

Taking complements of the $k$-sets preserves all distances $k-|U\cap V|$,
so take $k\le r/2$. If $p>k$, the graph is edgeless and the independence
product is $N$. Otherwise let $m=\lfloor k/p\rfloor\ge1$, $s=k-pm$,
$h=r/k\ge2$, $x=\ln h$, and $d=\lfloor(r-s)/p\rfloor$. The following
two families give lower bounds on the independence numbers:
\[
 \alpha(G)\ge\binom{r-k+p-1}{p-1},
 \qquad \alpha(\bar G)\ge\binom d m.                                      \tag{1}
\]
For the first family, put a common $(k-p+1)$-set in every vertex and
choose any $p-1$ other points. Distinct vertices have distance in
$[1,p-1]$. For the second family, set aside a common $s$-set and partition
as much of the remainder as possible into disjoint $p$-sets. Choose any
$m$ blocks. Distances between those vertices are multiples of $p$.

Let $A,B$ denote the logarithms of the respective right sides of (1).
The inequality $\binom uv\ge(u/v)^v$ follows by multiplying
$(u-i)/(v-i)\ge u/v$ for $0\le i<v$. In particular
\[
 A\ge(p-1)\ln(1+(h-1)m)\ge(p-1)\ln m,\qquad
 A\ge px/2,\qquad B\ge mx/2.                                              \tag{2}
\]
The second bound on $A$ uses $1+(h-1)m\ge h$. For $B$, we have
$d=m+\lfloor(r-k)/p\rfloor\ge2m$ and $d\ge hm-1$, giving
$d/m\ge\max(2,h-1)\ge\sqrt h$. With $S=\ln N$, the upper binomial
bound $\binom rk\le (er/k)^k$ gives
\[
 S\le k(1+x)\le 5pmx.                                                     \tag{3}
\]
Here $k<p(m+1)\le2pm$ and $2(1+1/\ln2)<5$.

Consider any sequence with $S\to\infty$ and $A+B=O(\sqrt{S\ln S})$.
A violation of the desired uniform bound by a fixed amount in the leading
coefficient would supply such a sequence. By (2)–(3),
\[
 \frac{S}{10(A+B)}\le p,m\le\frac{2(A+B)}{\ln2},
 \qquad x=O(\ln S).
\]
Consequently $\ln m=(1/2+o(1))\ln S$, $p\to\infty$, and
$\ln r=x+\ln k=O(\ln S)$.

To compare $B$ to $S/p$, define
\[
 E(u,v)=u\ln u-v\ln v-(u-v)\ln(u-v).
\]
For integers $1\le v<u$,
\[
 E(u,v)-\ln(u+1)\le\ln\binom uv\le E(u,v).
\]
This follows by considering the probability of $v$ successes in
$u$ independent trials with success probability $v/u$. This term
is a mode and lies between $1/(u+1)$ and $1$. By homogeneity,
$E(r,k)/p=E(r/p,k/p)$. The arguments $(r/p,k/p)$ and $(d,m)$ differ by less
than 2 and 1 in their respective coordinates. Both lie in $u\ge2v$,
$v\ge1$, as does the segment joining them. On that segment
$0\le\partial_u E\le\ln2$ and $0\le\partial_v E\le\ln r$. It follows that
\[
 S/p\le B+\ln(d+1)+2\ln2+\ln r.
\]
Since $p\ln r=o(S)$ along the sequence, $B\ge(1-o(1))S/p$.
By (2), $A\ge(1/2-o(1))p\ln S$. Using $A+B\ge 2\sqrt{AB}$
gives the coefficient $\sqrt2$. The edgeless case has $S/T_N\to\infty$,
so the bound is uniform across all parameters.

For sharpness of the coefficient for these witnesses, take
$r=2k$, $k=pm$, and $m=\lfloor p\ln p/(2\ln 2)\rfloor$ as $p\to\infty$.
The binomial bounds used above give $A\sim p\ln m\sim p\ln p$.
The bounds using $E$ give $B=\ln\binom{2m}{m}\sim 2m\ln 2\sim p\ln p$
and $S=\ln\binom{2k}{k}\sim 2pm\ln 2\sim p^2\ln p$. Thus
$(A+B)/T_N\to\sqrt2$.

The symmetric group on $[r]$ acts transitively on the vertices and
preserves both graphs. A uniformly permuted independent family of size
$a$ has expected intersection $a|W|/N$ with $W$. Applying this separately
to both independent families proves the induced-subgraph bound.
In particular, a sequence of induced subgraphs with polylogarithmic products
and parent orders $N\to\infty$ must satisfy
$|W|/N\le\exp(-(1/\sqrt2-o(1))T_N)$.

### Claim 2

Use the variant in Alon §3, with $p$ prime and $k=p^2-1$.
The matrix with entries $\binom{|U\cap V|}{p-1}\bmod p$ fits $G$ because
it equals 1 on the residue $p-1$ modulo $p$ and 0 elsewhere.
It factors through the inclusion matrix on $(p-1)$-subsets. Over the
rationals the polynomial
\[
  f(t)=\prod_{j=1}^{p-1}\bigl(t-(k-pj)\bigr)
\]
gives a fitting matrix for $\bar G$ by evaluation on intersections.
Its degree is $p-1$. In its binomial expansion, each matrix with entries
$\binom{|U\cap V|}{j}$ factors through the $j$-subset inclusion matrix.
The two ranks are therefore at most $\binom r{p-1}$ and
$\sum_{j=0}^{p-1}\binom rj$. Each rank bounds capacity. The tensor power of
the fitting matrix, restricted to a strong-power independent set, is
diagonal with nonzero diagonal and has rank equal to the set size.

For $r=p^3$, the binomial bounds give $\ln N=(1+o(1))p^2\ln p$. The
logarithm of the product of the two rank bounds is $(4+o(1))p\ln p$,
giving $2\sqrt2$ after division by $T_N$. For a prescribed order $n$, use
the prime number theorem to take $p\sim\sqrt{2\ln n/\ln\ln n}$.
With $k=p^2-1$, choose the least $r$ with $\binom rk\ge n$. For any fixed
$0<\epsilon<1$, the binomial estimates at the rounded values
$r=p^{3\pm\epsilon}$ bracket $n$ for sufficiently large $n$, so
$r=p^{3+o(1)}$. The same rank estimates give an upper bound
$\exp((2\sqrt2+o(1))T_n)$ upon taking an $n$-vertex induced subgraph.

### Claim 3

Let $F$ be a field and $f\colon\{0,\ldots,k\}\to F$ be the entry function
of a fitting matrix for $\bar G$. Write
$f(t)=\sum_{i=0}^{b} a_i\binom ti$ with $a_b\ne0$. The binomial values
are integers mapped into $F$, and the expansion exists uniquely by
unitriangularity. We have $f(k)\ne0$ and $f(k-pj)=0$ for $1\le j\le m$.

First $b\ge m$. Suppose $b<m$. If the characteristic is zero or
does not divide $p$, consider the integer evaluation matrix at the
$b+1$ points $k-pj$, $1\le j\le b+1$, with columns $\binom ti$ for
$0\le i\le b$. Its determinant is $(-p)^{b(b+1)/2}$ by dividing the
Vandermonde determinant by $\prod_{i=0}^b i!$ over the rationals.
Reducing this integer determinant in $F$ gives a unit, so the evaluations
cannot all vanish. If the characteristic is a prime $\ell$ dividing $p$,
let $\ell^a$ be the least power of $\ell$ greater than $b$. All
$\binom ti$ with $i\le b$ are periodic in $t\ge0$ with period $\ell^a$
in $F$. This follows by taking the coefficient of $z^i$ in
$(1+z)^{t+\ell^a}=(1+z)^t(1+z^{\ell^a})$ in $F[z]$.
When $a=0$ take $j=1$. Otherwise take $j=\ell^{a-1}\le b<m$.
In both cases $\ell^a\mid pj$ and $1\le j\le m$, contradicting
$f(k-pj)=0$ by periodicity.

For the rank bound fix a core $C$ of size $k-b$ and a disjoint ordered
list of $b$ markers. The remaining set $D$ has size $r-k$.
Index new rows by $b$-subsets $I$ of $D$. For each $I$ pair its ordered
elements with the $b$ markers. The new row is the alternating sum
of the rows formed by adding to $C$ one element per pair,
with sign $(-1)$ for each chosen marker. Keep the columns $C\cup J$
for all $b$-subsets $J$ of $D$. If $I\ne J$ some pair consists of
two points outside $C\cup J$, so its two choices cancel. If $I=J$,
the resulting entry is
\[
   \sum_{u=0}^b(-1)^{b-u}\binom bu f(k-b+u)=a_b,
\]
using iterated Pascal differences. This gives a nonsingular diagonal
matrix of size $\binom{r-k}{b}$. Since $m\le b\le k\le(r-k)/2$,
its rank is at least $\binom{r-k}{m}$.

For $k=p^2-1$, $r=p^3$ we have $m=p-1$ and
\[
 \frac{\binom r{p-1}}{\binom{r-k}{p-1}}
 =\prod_{i=0}^{p-2}\left(1+\frac{k}{r-k-i}\right)=e^{1+o(1)}.
\]
The terms below the leading term of $\sum_{j=0}^{p-1}\binom rj$ add
a relative $o(1)$ by the ratio of consecutive terms.
For $G$ itself, (1) lower bounds every fitting rank by
$\binom{r-k+p-1}{p-1}\ge\binom{r-k}{p-1}$ via its independent diagonal.

## Verification

The proofs are analytic. The supplementary script
[code/verify_modular_intersections.py](code/verify_modular_intersections.py)
checks 3,943,316 pairs from the two witness families, 10,483 progression
determinants, 12,541 period witnesses, and 42,023 alternating-row entries
with exact integer arithmetic. Run it from the repository root with
`python3 attempts/shannon-capacity-complement-product/code/verify_modular_intersections.py`.
Claim 1's uniform asymptotic conclusion comes from its proof.
The frozen statement remains open and this attempt has no Lean formalization.

## Dead ends

Changing the sizes in the full modular-intersection construction
cannot reach the polylogarithmic target by Claim 1. The same argument
covers induced subgraphs at density $\exp(-o(T_N))$. Much sparser induced
subgraphs and other graph constructions remain possible. On the algebraic
side, Claim 3 uses intersection invariance to make alternating rows cancel.
Averaging arbitrary fitting matrices over the symmetric group can increase
rank, so unrestricted and fractional Haemers bounds for the complement
remain open in this approach.

## References

- The prior attempts `2026-11-30-claude-opus-5-5-small-n-search.md` and
  `2026-12-02-codex-open-codes.md` address small orders and general Ramsey
  lower bounds, respectively.
- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf),
  Combinatorica 18 (1998), §§3 and 5. Section 3 includes the Frankl–Wilson
  variant used in Claim 2.
- W. Linz, [L-systems and the Lovász number](https://doi.org/10.1007/s00493-025-00136-4),
  Combinatorica (2025), §§1, 3, and 4. The results there include
  fixed-parameter asymptotics for generalized Johnson graphs and upper bounds
  on their fitting ranks.
- J. E. Ducey et al., [Integer diagonal forms for subset intersection
  relations](https://doi.org/10.5802/alco.406), Algebraic Combinatorics 8 (2025),
  §4.1. These authors give formulas for Smith groups of integer matrices
  in the Johnson scheme.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://doi.org/10.3934/math.2026111),
  AIMS Mathematics 11 (2026), §§2 and 8, for recent context.

For the novelty check on 2026-12-03, we searched for "Shannon capacity modular
intersection Frankl Wilson lower bound varying parameters", "Alon Shannon
capacity union asymptotic sharp algebraic certificate", and "modular
intersection graph minimum invariant Haemers rank". We checked Alon's
construction, Linz's published fixed-parameter results, the published
Johnson-scheme diagonal-form paper, and recent work on capacity of graph
unions. We found neither the uniform lower bound with varying layer and
modulus nor the all-characteristic fitting-rank bound from the progression
of prescribed zeros. Claim 2 restates the order of Alon's upper bound
and gives its coefficient and interpolation in the vertex count.
