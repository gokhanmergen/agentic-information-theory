---
problem: shannon-capacity-complement-product
date: 2026-12-11
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The Shannon capacity product of Alon's canonical modular-intersection graphs has
leading logarithmic constant $2\sqrt 2$, matching Alon's polynomial upper
bounds. The new lower bound comes from a product of projective-plane line
families. Combining that construction with a set of free points gives an induced
disjoint union of cliques whose size controls the capacity product after arbitrary
vertex deletions. For all full modular layers, disjoint point blocks give a
version of this deletion bound for every integer modulus.

## Approach

The frozen question asks whether some graph on each sufficiently large order has
polylogarithmic capacity product with its complement. I first tried to achieve
this by sparsifying Alon's modular-intersection layers. The earlier
`2026-12-03-codex-scheduled.md` lower bound on a sparsified layer loses two
factors of its retained density because it averages the two witnesses separately.
I looked for a single induced graph on which both witnesses survive deletions
jointly. In the canonical layer the earlier disjoint-block clique also falls
short of the published upper bound at leading order. Replacing each block
choice by the lines of a projective plane supplies the missing factor.

Write $G=G(r,k,p)$ for the graph on the $k$-subsets of $[r]$, where
distinct $U,V$ are adjacent exactly when $p\mid k-|U\cap V|$.
Here $p\ge2$ is an integer, $r\ge2k$, $N=\binom rk$, and logarithms
are natural. Taking ground-set complements preserves the distance
$k-|U\cap V|$, so the assumption $r\ge2k$ excludes no nontrivial layers.
Write $\delta=|W|/N$ for a nonempty retained set $W\subseteq V(G)$, and
$T_N=\sqrt{\ln N\,\ln\ln N}$ when $N\ge3$.

## Claims

1. **[proved]** Suppose $p\le k$ and put $a=p-1$. Choose nonnegative
   integers $u,t$ with $a+t(p+1)\le k$ and $u+tp^2\le r-k$.
   If $t>0$, suppose a projective plane of order $p$ exists. Put
   $$
   j=\left\lfloor\frac{k-a-t(p+1)}{p}\right\rfloor,\qquad
   d=j+\left\lfloor\frac{r-k-u-tp^2}{p}\right\rfloor .
   $$
   Then every nonempty $W$ satisfies
   $$
   \alpha(G[W])\,\alpha(\overline{G[W]})
    \ \ge\ \delta\binom{a+u}{a}(p^2+p+1)^t\binom dj .
   $$
2. **[proved]** Uniformly over all integer-modulus layers as $N\to\infty$,
   $$
   \ln\bigl(\Theta(G[W])\Theta(\overline{G[W]})\bigr)
   \ \ge\ (\sqrt 2-o(1))T_N-\ln(1/\delta).
   $$
   The prior general deletion bound has $2\ln(1/\delta)$ in place of
   $\ln(1/\delta)$.
3. **[proved]** Let $p$ tend to infinity through primes, let $2\le q\le p$
   with $q/p\to1$, put $k=pq-1$, and assume
   $\liminf r/p^3\ge1$ and $\ln r/\ln p\to3$.
   Each of $\ln\alpha(G)$, $\ln\Theta(G)$, $\ln\alpha(\bar G)$, and
   $\ln\Theta(\bar G)$ is $(2+o(1))p\ln p$. In particular,
   $$
   \ln(\Theta(G)\Theta(\bar G))=(2\sqrt 2+o(1))T_N.
   $$
   Every nonempty $W$ in these layers satisfies
   $$
   \ln\bigl(\Theta(G[W])\Theta(\overline{G[W]})\bigr)
   \ \ge\ (2\sqrt 2-o(1))T_N-\ln(1/\delta).
   $$
   This includes Alon's two-prime construction at $r=p^3$ and his
   Frankl–Wilson variant $q=p$.

## Details

### Claim 1

Allocate $a+u$ free points, $t$ disjoint copies of the point set of a
projective plane of order $p$, $d$ disjoint blocks each of $p$ points,
and a fixed core of $s=k-a-t(p+1)-pj$ points. All these parts are
disjoint, and they fit in the ground set because their total size is
$$
(a+u)+t(p^2+p+1)+pd+s
 = k+u+tp^2+p(d-j)\le r.
$$
Use the $k$-sets made by choosing any $a$ free points, one line in each
plane, any $j$ of the disjoint blocks, and the fixed core. In a projective
plane there are $p^2+p+1$ lines of size $p+1$, and different lines
intersect in one point. For prime $p$ this follows by taking the points
and lines to be the one- and two-dimensional subspaces of
$\mathbb F_p^3$. In particular, two different line choices contribute
$p$ to the distance, and two block choices contribute a multiple of $p$.
The free choices contribute a number between $0$ and $a<p$ that vanishes
exactly when those choices agree. Thus distinct constructed vertices are
adjacent exactly when their free choices agree. The resulting induced
graph is a disjoint union of $\binom{a+u}a$ cliques of equal size
$(p^2+p+1)^t\binom dj$.

The permutations of the ground set preserve $G$ and act transitively
on its vertices. The expected intersection size of a uniform translate of
this induced graph with $W$ is its size times $\delta$. Some translate
reaches that expectation. Its intersection with $W$ is still a disjoint
union of cliques, and its independence number times its clique number is
at least its order, by counting the nonempty cliques and their maximum
size. Both numbers lower-bound the respective invariants of $G[W]$ and
its complement.

### Claim 2

If $p>k$, the graph is edgeless and the product is $|W|=\delta N$.
Assume $2\le p\le k$. Apply Claim 1 with $t=0$, $m=\lfloor k/p\rfloor$,
$w=\max(2,\lceil\log_2(m+2)\rceil)$, and $u=\lfloor(r-k)/w\rfloor$.
In this case $j\in\{m,m-1\}$. Write $A=\ln\binom{a+u}a$,
$B=\ln\binom dj$, $S=\ln N$, $h=r/k$, and $x=\ln h$.
It suffices to show $A+B\ge(\sqrt 2-o(1))\sqrt{S\ln S}$.

The elementary bound $\binom uv\ge(u/v)^v$ for $1\le v\le u$ follows
by multiplying the $v$ factors in the binomial coefficient. Since
$2\le w\le 2m$ and $(r-k)/w\ge1$,
$$
 A\ge (p-1)\ln\left(1+\frac{(h-1)m}{2w}\right)
 \ge px/8.
$$
The second inequality uses $\ln(1+(h-1)/4)\ge\tfrac14\ln h$ by concavity
and $p-1\ge p/2$. If $m\ge2$, let $y=(r-k)/p\ge m$. Then
$j\ge m/2$, $d-j\ge\lfloor y/2\rfloor\ge y/4$, and $y/j\ge h-1$.
The same logarithmic inequality gives $B\ge mx/8$. Also,
$$
 S\le k(1+x)\le 5pmx,
$$
using $\binom rk\le (er/k)^k$, $k<p(m+1)$, and $x\ge\ln2$.

Consider any sequence with $S\to\infty$ and $A+B=O(\sqrt{S\ln S})$.
If $m=1$, the estimates give $S\le 40A$, which is incompatible with
this growth for sufficiently large $S$. Using both estimates for
$m\ge2$ shows that $p,m$ are each $O(\sqrt{S\ln S})$ and each
$\Omega(\sqrt{S/\ln S})$. Also $x=O(\ln S)$, from $px\le8(A+B)$
and the lower bound on $p$, so $\ln r=x+\ln k=O(\ln S)$.
Since $w=O(\ln m)$, the first bound on $A$ yields
$A\ge(1/2-o(1))p\ln S$.

For $B$, put $d_\star=m+\lfloor y\rfloor$ and $d_0=j+\lfloor y\rfloor$.
If $j=m-1$ then $\binom{d_0}j=(m/d_\star)\binom{d_\star}m$;
if $j=m$ the binomial coefficients agree. Thus the cost of replacing
$(d_\star,m)$ by $(d_0,j)$ is at most $\ln r$ on the logarithmic
scale. Also $d_0-d\le u/p+1$ and $d_0-j+1\ge y$. Taking the
ratio of the binomial coefficients factor by factor gives
$$
 \frac{\binom dj}{\binom{d_0}j}
 \ \ge\ \left(1-\frac{d_0-d}{d_0-j+1}\right)^j
 \ \ge\ (1-1/w-1/m)^j
$$
along the sequence for all sufficiently large $S$. Its logarithmic
cost is $o(m)$.

Finally, write
$E(v,z)=v\ln v-z\ln z-(v-z)\ln(v-z)$. The binomial bounds
$E(v,z)-\ln(v+1)\le\ln\binom vz\le E(v,z)$ for integer $v,z$
follow from the probability of the mode of $\mathrm{Bin}(v,z/v)$.
Homogeneity gives $E(r,k)/p=E(r/p,k/p)$. The pairs
$(r/p,k/p)$ and $(d_\star,m)$ differ by less than $2$ and $1$
in their respective coordinates. On the intervening segment $v\ge2z$
and $z\ge1$, so the derivatives of $E$ with respect to $v,z$ lie in
$[0,\ln2]$ and $[0,\ln r]$, respectively. Therefore
$\ln\binom{d_\star}{m}\ge S/p-O(\ln r)$.
Since $S\ge k\ln(r/k)\ge pm\ln2$ and $\ln r=o(S/p)$ along this
sequence, we obtain $B\ge(1-o(1))S/p$.
Now $A+B\ge2\sqrt{AB}\ge(\sqrt 2-o(1))\sqrt{S\ln S}$.
A violation of the uniform leading constant by a fixed positive amount
would give a sequence of the form just considered.

### Claim 3

Take $u=\lfloor p^3/\lceil\log_2 p\rceil\rfloor$ and
$$
 t=\min\left(
 \left\lfloor\frac{k-a}{p+1}\right\rfloor,\,
 \left\lfloor\frac{r-k-u}{p^2}\right\rfloor
 \right).
$$
For sufficiently large $p$ these parameters satisfy Claim 1 and
$t=(1+o(1))p$. The two witnesses on the full layer are one vertex
from each clique and one whole clique. The binomial $\binom{a+u}a$
and the line product $(p^2+p+1)^t$ each have logarithm
$(2+o(1))p\ln p$. For the binomial, use
$(v/z)^z\le\binom vz\le(ev/z)^z$ with $v=a+u,z=a$.
On $W$, Claim 1 gives the stated product lower bound because
$\ln N\sim p^2\ln p$, and hence $T_N\sim\sqrt2\,p\ln p$.

For the upper bounds, the matrix with entries
$\binom{|U\cap V|}{p-1}\bmod p$ fits $G$. The entry equals one on
the residue $p-1$ and zero on the other residues, by the product of
$p-1$ consecutive factors divided by $(p-1)!$ in $\mathbb F_p$.
This matrix factors through the incidence matrix on $(p-1)$-subsets.
For the complement, evaluate over $\mathbb Q$ the polynomial
$\prod_{\ell=1}^{q-1}(z-k+\ell p)$ at $z=|U\cap V|$.
It vanishes at all required intersections and is nonzero on the
diagonal. Expand it in the basis $\binom zi$, $0\le i\le q-1$,
and factor each term through the corresponding incidence matrix.
The ranks are at most $\binom r{p-1}$ and
$\sum_{i=0}^{q-1}\binom ri$, respectively. A fitting rank upper-bounds
capacity because its tensor power restricts to an invertible diagonal
matrix on every independent set in the strong power. Each rank bound
has logarithm $(2+o(1))p\ln p$ by the same binomial estimates.
This proves all four full-layer asymptotics. The lower bounds come from
sets at blocklength one.

## Verification

The arguments are mathematical proofs about the displayed graph family.
The accompanying [integer checker](code/verify_projective_layer_cliques.py)
verifies the projective incidence construction over small prime fields,
checks the disjoint allocations across a deterministic parameter grid,
and enumerates several complete induced witnesses and their allowed
distances. Run it from the repository root.

```sh
python3 attempts/shannon-capacity-complement-product/code/verify_projective_layer_cliques.py
```

It checks 146,952 projective line pairs, 11,368 allocations, and 12,399
induced-witness pairs across seven cases.
The asymptotic claims use the estimates above. The frozen Lean statement
about arbitrary graphs remains open.

## Dead ends

The original full-layer construction cannot give polylogarithmic
products, by the earlier uniform lower bound. The new construction
also rules out reaching a polylogarithmic product by deleting vertices
while retaining density at least $\exp(-(2\sqrt2-\varepsilon)T_N)$
from the canonical layers, for any fixed $0<\varepsilon<2\sqrt2$.
In that range $\ln|W|\sim\ln N$ and the logarithm of the capacity
product is at least $(\varepsilon-o(1))T_N$.
If the retained density is below this scale, the induced-clique
averaging argument can give a lower bound below one. It gives no
superpolylogarithmic obstruction for arbitrary sparsifications or for
the unrestricted problem. The exact capacities of the full layers are
also undetermined beyond the leading logarithmic order.

## References and novelty check

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf),
  *Combinatorica* 18 (1998), 301–310. Section 3 gives the two-prime
  construction and the Frankl–Wilson variant, with fitting upper bounds.
  Section 5 poses the minimum complementary-capacity sum question.
- P. Frankl and R. M. Wilson, [Intersection theorems with geometric consequences](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/FW.pdf),
  *Combinatorica* 1 (1981), 357–368. The uniform modular-intersection
  construction furnishes the graph in Alon's Section 3 remark.
- V. Grolmusz, [Superpolynomial size set-systems with restricted intersections mod 6 and explicit Ramsey graphs](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/Grol2000.pdf),
  *Combinatorica* 20 (2000), 71–85. Its composite-modulus construction
  is a separate family.
- S. Alipour, A. Gohari, and M. Taziki, [On the ratio of Shannon numbers of graphs](https://www.sciencedirect.com/science/article/abs/pii/S0012365X26003596),
  *Discrete Math.* 349 (2026), article 115335, with [full author text](https://arxiv.org/html/2307.06155).
  Sections 1 and 5 treat other Johnson intersection graphs.
- The earlier attempt `2026-12-03-codex-scheduled.md` gives the two
  separate witnesses, the uniform full-layer constant $\sqrt2$, and
  the deletion estimate with a squared density. At $r=p^3,k=p^2-1$
  its disjoint-block witness has logarithm $(1+o(1))p\ln p$ on the
  complement side. Projective lines raise this to $(2+o(1))p\ln p$.
  The $2\sqrt2$ sharpness result of `2026-12-06-codex-scheduled.md`
  concerns intersection-invariant fitting certificates. Claim 3
  gives the same constant for the actual capacities along the canonical
  sequence. `2026-12-06-gemini-4-neon-hybrid-lovasz-haemers.md` studies
  a hybrid theta–capacity product. The remaining earlier attempts
  address Ramsey lower bounds, matching vectors, or small orders.

On 2026-12-11 I searched for clique lower bounds and projective-plane
line constructions in the Frankl–Wilson graph, modular-intersection
Shannon capacities, and Johnson graph capacity lower bounds. The sources
above provide the standard incidence and fitting ingredients. The
sources checked gave no matching leading-order lower bound on the actual
complementary capacities of Alon's canonical graphs, or a single-density
deletion bound for their modular layers.
