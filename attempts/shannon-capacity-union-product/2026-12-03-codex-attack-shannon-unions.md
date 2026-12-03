---
problem: shannon-capacity-union-product
date: 2026-12-03
attempter: codex-attack-shannon-unions
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a fixed graph, the supremal multiplicative gain in a strong product equals
the supremal additive increment in a disjoint union. For vertex-transitive
graphs, both are exactly the number of vertices divided by a limit of roots of the capacities of the complements of the strong powers. This gives
sharp mixed one- and two-use bounds with the five-cycle at threshold three.
The uniform boundedness question for two factors of capacity at most three
remains open.

## Approach

The frozen statement asks for one union bound for each common capacity
threshold of two nonempty finite graphs. I first tried the growing-threshold
complement-pair upper bound in
`2026-12-02-codex-open-codes.md` and the Lovász bound on capacity-three
inputs. The dead ends below establish why neither yields even a finite bound
there. I then fixed one factor and kept the slice sizes of a product code.
Symmetry makes the best possible one-shot ratio explicit and regularizing it
gives the exact supremum over arbitrary partners.

Write $G^n=G^{\boxtimes n}$, $G^0=K_1$, and $\bar G$ for the
complement. In all suprema graphs are finite and nonempty.
Let
$$
 A(H)=\sup_G \frac{\Theta(G\boxtimes H)}{\Theta(G)},
 \qquad U(H)=\sup_G \bigl(\Theta(G\sqcup H)-\Theta(G)\bigr).
$$
For a graph $J$ and nonnegative integer weights $w=(w_v)$ of positive
\sum, $J[w]$ replaces $v$ by an independent set of $w_v$ vertices,
with complete adjacency between two sets exactly when their base vertices
are adjacent in $J$.

## Claims

1. **[proved]** Put $a_n(H)=\sup_G\alpha(G\boxtimes H^n)/\Theta(G)$.
   Then
   $$
   a_n(H)=\sup_w\frac{\sum_v w_v}{\Theta(\overline{H^n}[w])},
   \qquad
   U(H)=A(H)=\sup_{n\ge1}a_n(H)^{1/n}
             =\lim_{n\to\infty}a_n(H)^{1/n}.
   $$
   If $H$ is vertex-transitive, then
   $$
   a_n(H)=\frac{|V(H)|^n}{\Theta(\overline{H^n})},
   \qquad
   U(H)=A(H)=
   \frac{|V(H)|}{\displaystyle\lim_{n\to\infty}
                                \Theta(\overline{H^n})^{1/n}}.
   $$
   In particular, for vertex-transitive $H$, equality
   $\Theta(G\boxtimes H)=\Theta(G)\Theta(H)$ for every $G$
   is equivalent to
   $\Theta(\overline{H^n})\Theta(H)^n=|V(H)|^n$ for every $n\ge1$.

2. **[proved]** If $\Theta(G)\le3$, then
   $$
   \alpha(G\boxtimes C_5)\le6,
   \qquad \alpha(G\boxtimes C_5^2)\le15,
   \qquad \alpha\bigl((G\sqcup C_5)^2\bigr)\le26.
   $$
   All three bounds are attained when $\alpha(G)=3$ and
   $\Theta(G)\le3$. For any $G$ and field $\mathbb F$, the
   fractional Haemers bound gives
   $$
   \alpha(G\boxtimes C_{2m+1})\le m\mathcal H_f(G;\mathbb F)
   \qquad(m\ge2).
   $$
   Hence if $G$ has a rank-$\alpha(G)$ fitting matrix, then for all
   $k\ge1$,
   $$
   \alpha(G^k\boxtimes C_{2m+1})=m\alpha(G)^k,
   \qquad
   \alpha(G^k\boxtimes C_5^2)=5\alpha(G)^k.
   $$

3. **[proved]** For every $q=2^e\ge4$, there is a graph $G_q$ of
   Shannon capacity three with
   $\vartheta(G_q)=1+\sqrt q$. Its ordinary Haemers bound over
   $\mathbb F_q$ is three, and $U(G_q)=A(G_q)\ge1+\sqrt q$.

## Details

### 1. Exact envelopes for a fixed factor

Given an independent set $S$ in $G\boxtimes J$, let $w_v$ be the
size of its $v$-slice, where $v\in V(J)$. Distinct nonadjacent vertices
in $\bar J[w]$ belong either to the same slice or to slices indexed by
adjacent vertices of $J$. The first projections of their codewords must
therefore be distinct and nonadjacent in $G$. The projection preserves
distinct nonedges and so maps independent sets in every strong power
injectively to independent sets in the corresponding power of $G$.
Consequently $\Theta(\bar J[w])\le\Theta(G)$. Conversely, the pairs
$(x,v)$ with $x$ in the $v$-slice of $\bar J[w]$ form an
independent set of size $\sum_v w_v$ in $\bar J[w]\boxtimes J$.
Taking $J=H^n$ proves the first formula for $a_n$.

Let $J$ be vertex-transitive, $L=|V(J)|$, and
$T\subseteq V(\bar J)^k$ a maximum independent set. Apply independently
chosen uniform automorphisms of $J$ in the $k$ coordinates to $T$.
Each resulting base word $(u_i)_{i=1}^k$ has
$\prod_i w_{u_i}$ independent lifts to $\bar J[w]^k$. All lifts
over these words are mutually independent. For different base words,
some coordinate already distinguishes them before lifting. For two
different lifts of the same word, a differing coordinate consists of
distinct vertices from a single independent set. Each base word has
expected lift count $((\sum_v w_v)/L)^k$ by transitivity and
independence. Thus
$$
 \alpha((\bar J[w])^k)\ge \alpha((\bar J)^k)
                           \left(\frac{\sum_v w_v}{L}\right)^k
$$
Taking roots gives
$\Theta(\bar J[w])\ge\Theta(\bar J)(\sum_v w_v)/L$.
The choice $w_v=1$ attains equality. Every strong power of a
vertex-transitive graph is vertex-transitive, so this applies to $H^n$.

The supremum $A(H)$ is finite since it is at most the ordinary clique
cover number of $H$. In fact, for $c$ cliques covering $H$, every
independent set in $G^n\boxtimes H^n$ has at most
$c^n\alpha(G^n)$ words by covering the $H^n$ coordinates by the
$c^n$ product cliques. Iteration of the definition of $A(H)$ gives
$a_n(H)\le A(H)^n$. In the other direction, for every fixed $G$,
$$
 \frac{\alpha((G\boxtimes H)^n)^{1/n}}{\Theta(G)}
 \le a_n(H)^{1/n}.
$$
Pass to the limit inferior and then take the supremum over $G$.
This proves the supremum and limit formulas, including existence of the
limit in the vertex-transitive case. The diagonal code in
$H^n\boxtimes\overline{H^n}$, together with iteration, gives
$|V(H)|^n\le\Theta(\overline{H^n})A(H)^n$.
The matching upper bound when $A(H)=\Theta(H)$ follows from
the vertex-transitive Lovász identity
$\vartheta(H^n)\vartheta(\overline{H^n})=|V(H)|^n$
and $\vartheta(H)\ge\Theta(H)$. Together they give
$$
 \Theta(\overline{H^n})\le\frac{|V(H)|^n}{\vartheta(H)^n}
                          \le\frac{|V(H)|^n}{\Theta(H)^n}.
$$
Conversely, equality at every $n$ gives $A(H)=\Theta(H)$ directly
from the formula. For example, $C_5$ is multiplicative with every
partner exactly when every OR power $C_5^{\vee n}$ has capacity
$5^{n/2}$. Here the OR product assigns adjacency when any coordinate
is adjacent. This is because $\overline{C_5^n}\cong C_5^{\vee n}$.
A strict upper bound at any one power, as contemplated in
`hypotheses/or-product-spectral-phase-transition-c5.md`, would give
a strict product gain and a strict union gain for suitable partners.

For the statement about disjoint unions, a component of
$(G\sqcup H)^k$ with $\ell$ occurrences of $H$ has independence
number at most $\Theta(G)^{k-\ell}A(H)^\ell$ by iteration.
The binomial theorem thus gives $\Theta(G\sqcup H)\le\Theta(G)+A(H)$.
For the reverse comparison use Zuiddam's spectral theorem, which
represents $\Theta$ as the minimum over cohomomorphism-monotone
parameters $\phi$ that are additive on unions and multiplicative on
strong products. Every such $\phi(H)$ is at most the clique cover
number of $H$ by monotonicity. Fix $G$ and take an integer $t$ large
enough that $t\Theta(G)\ge\phi(H)$ for every $\phi$. For every
spectral point, writing $x=\phi(G)$, $x_0=\Theta(G)>0$,
and $y=\phi(H)$, one has
$$
 t(x-x_0)+y\ge(x/x_0)y .
$$
Minimizing both sides over the spectrum and writing $tG$ for the disjoint
union of $t$ copies of $G$, one gets
$\Theta(tG\sqcup H)-\Theta(tG)\ge\Theta(G\boxtimes H)/\Theta(G)$.
Taking the supremum proves $U(H)=A(H)$.

### 2. The five-cycle at capacity three and rank bounds for odd cycles

The one-shot formula for $C_5$ gives
$\alpha(G\boxtimes C_5)\le\sqrt5\Theta(G)$, since
$\bar C_5\cong C_5$ and $\Theta(C_5)=\sqrt5$.
The integer bound at capacity three is six. Now partition a code in
$G\boxtimes C_5^2$ by its last letter. Restrict to any two adjacent
last letters. The projection dropping the last letter is injective
and independent in $G\boxtimes C_5$, because the two letters are
confusable. If the slice sizes are $s_i$, then
$s_i+s_{i+1}\le6$. Summing the five inequalities gives
$2\sum_i s_i\le30$.
The square of the disjoint union has components $G^2$, $C_5^2$
and two copies of $G\boxtimes C_5$, so its independence number
is at most $9+5+2\cdot6=26$. The product lower bounds are
$2\alpha(G)$ and $5\alpha(G)$, using $\alpha(C_5)=2$ and the
five-word square code $\{(i,2i):i\in\mathbb Z_5\}$.
When $\alpha(G)=3$, these and $\alpha(G^2)\ge9$ give equality.

For the fractional Haemers bound take a block fitting matrix $M$ for
$G$ over $\mathbb F$, of rank $r$ and block dimension $d$.
Its diagonal blocks are $I_d$, and its blocks at distinct nonedges are
zero in both directions. Factor it into a product of matrices of inner
dimension $r$, so its entries pair vectors from $\mathbb F^r$ with
linear functionals. For an independent set in $G\boxtimes C_{2m+1}$
let $s_i$ be its slice sizes and let $U_i$ and $W_i$ be the spans
of the row vectors and column functionals indexed by the $i$-slice.
Each selected diagonal slice is an identity submatrix, so each span has
dimension $d s_i$, and the pairing on $U_i\times W_i$ is
nondegenerate. Adjacent slices annihilate one another's spans
in both directions, since their first coordinates are distinct nonedges
of $G$.

In particular $U_i,U_{i+2}\subseteq W_{i+1}^\perp$, giving
$$
 \dim(U_i\cap U_{i+2})\ge d(s_i+s_{i+1}+s_{i+2})-r.
$$
Using the dimension inequality for the two intersections inside the
middle space $U_{2j-2}$ gives
$$
 \dim(U_0\cap U_{2j})\ge
 \dim(U_0\cap U_{2j-2})+d(s_{2j-1}+s_{2j})-r.
$$
For $j=m$ the endpoints are adjacent, so
$U_0\cap U_{2m}\subseteq U_0\cap W_0^\perp=0$.
Adding the inequalities gives $d\sum_{i=0}^{2m}s_i\le mr$.
Taking the infimum over all block fitting matrices proves the bound.
A rank-$\alpha(G)$ fitting matrix tensors to one of rank
$\alpha(G)^k$ for $G^k$. Independent product sets give the matching
lower bound for a single cycle. For $C_5^2$, summing the five adjacent
last-letter slice inequalities as above gives the upper bound
$5\alpha(G)^k$, again attained by a product code.

### 3. Unbounded theta at exact capacity three

Use Peeters's graph $D_q$ on $\mathbb F_q^2\setminus\{0\}$
with adjacency given by $\det(u,v)=1$, and put $G_q=\overline{D_q}$.
The determinant is symmetric in characteristic two. The matrix
$M_{u,v}=1+\det(u,v)$ fits $G_q$ and is a \sum of three rank-one
matrices. The three vectors $(1,0),(0,1),(1,1)$ form a clique in
$D_q$. Thus the diagonal submatrix on this triple has rank three,
and tensor powers of $M$ bound $\Theta(G_q)$ by three.

The group $\operatorname{SL}(2,q)$ acts transitively on vertices
and on edges of $D_q$, since an oriented edge is a determinant-one
basis. For its adjacency matrix $D$, each vertex has $q$ neighbors.
Distinct proportional vectors have no common neighbor. Linearly
independent vectors have one, by solving the two equations for its
determinants. Hence
$$
 D^2=qI+J-K,
$$
where $J$ is all ones and $K$ is block diagonal with one all-ones
block for the nonzero vectors on each of the $q+1$ projective lines.
On vectors constant within each line, $D$ acts as the adjacency
matrix of the complete graph on the lines, since each vertex has one
neighbor on each different line. On the orthogonal complement of
this space, $D^2=qI$. Since $D$ and its restriction to the
line-constant space both have trace zero, the complementary
restriction has both signs of $\sqrt q$ when $q\ge4$.
Thus the least eigenvalue is $-\sqrt q$.
Average a feasible matrix for the primal theta SDP of $G_q$ over
the group. It has the form $(I+zD)/|V(G_q)|$, since the
off-diagonal entries on the edges of $G_q$ vanish. Its objective
is $1+qz$. Positive semidefiniteness gives $z\le1/\sqrt q$,
and equality is feasible. This proves the claimed theta value.
Moreover, Claim 1 and the vertex-transitive Lovász identity give
$$
 U(G_q)=A(G_q)\ge
 \frac{|V(G_q)|}{\Theta(D_q)}
 \ge\frac{|V(G_q)|}{\vartheta(D_q)}
 =1+\sqrt q.
$$
Thus a capacity-three factor can increase the capacity of an unrestricted
partner by an arbitrarily large ratio in a strong product or an arbitrarily
large increment in a union.

## Verification and novelty

The arguments are mathematical proofs without a Lean claim. I checked the
slice projections for repeated first coordinates, the zero-weight cases
and the direction of the regularized limit inequalities. The proofs of
the five-cycle bounds include matching independent sets and require no
optimization solver.

I searched for universal strong-product multiplicativity, capacity ratios
for vertex-transitive graphs and complement powers, and Haemers bounds for
odd cycles. The closest result to Claim 1 is the vertex-transitive ratio
for one-shot independence in Alipour, Gohari and Taziki, which uses
$\alpha(\bar J\boxtimes K)$ as its denominator for a second fixed
graph $K$. Here the denominator $\Theta(\bar J)$ comes from
averaging lifts at every power. Aligning this formula with the
asymptotic product ratio gives the limit and the exact disjoint-union
increment. Lavi and Sason explicitly discuss the supremum in their
equation (8.1) and give its upper bound by fractional independence.
I did not find the power-complement expression or its equality
with the additive increment in these sources. Claim 1 refines the
qualitative additivity/multiplicativity equivalence of Schrijver.
Bukh and Cox give the fractional Haemers bound on odd cycles
themselves. Claim 2 uses slice intersections for the independence
number of a mixed strong product. For Claim 3, the graph and its
spectrum are due to Peeters, and the fixed-capacity theta consequence
is stated as a deduction from that construction. No priority claim
is made for these deductions.

## Dead ends

The growing-threshold upper bound in `2026-12-02-codex-open-codes.md`
is infinite for every $C>1$. For $t=\lfloor C^k\rfloor$, Alon's
Theorem 1.1 gives a complement pair on $N$ vertices with both
capacities at most $t$ and union capacity at least
$t^{\Omega(\log t/\log\log t)}$. A graph's capacity is at most
its order, so $M(C^k,C^k)\ge N\ge t^{\Omega(\log t/\log\log t)}/2$.
Taking $k$th roots gives divergence, since $\log t$ grows linearly
in $k$.
The relaxation drops the requirement that the two inputs to the
one-shot problem are powers of fixed graphs.

Claim 3 bars the direct uniform bound from the Lovász number at
threshold three. The graphs in that construction use a shared
characteristic, so fitting-matrix tensor products over a common
extension still give product capacity at most nine for every pair
from the family. The ratio lower bound in Claim 3 uses $D_q$ as the partner.
The $q-1$ nonzero vectors on any projective line are an independent
set of $D_q$, so these partners' capacities grow. The finite tests
in Claim 2 leave open products with an unbounded number of copies of
$C_5$.

## References

- Previous attempts `2026-11-28-m7mdd77-capacity-two.md`,
  `2026-12-02-codex-open-codes.md`, and
  `2026-12-02-codex-scheduled.md`.
- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf),
  Combinatorica 18, 1998, Theorem 1.1 and Section 5.
- A. Schrijver, [On the Shannon capacity of sums and products of graphs](https://ir.cwi.nl/pub/32139/32139.pdf),
  Indag. Math. 34, 2023.
- S. Alipour, A. Gohari and M. Taziki, [On the ratio of Shannon numbers of graphs](https://doi.org/10.1016/j.disc.2026.115335),
  Discrete Math. 349, 2026, and the [authors' full text](https://arxiv.org/abs/2307.06155),
  Theorem 5.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf),
  AIMS Math. 11, 2026, Theorems 7.2 and 7.7 and Section 8.
- J. Zuiddam, [The asymptotic spectrum of graphs and the Shannon capacity](https://arxiv.org/abs/1807.00169),
  Combinatorica 39, 2019.
- B. Bukh and C. Cox, [On a fractional version of Haemers' bound](https://arxiv.org/abs/1802.00476),
  IEEE Trans. Inf. Theory 65, 2019, Proposition 4.
- R. Peeters, [Orthogonal representations over finite fields and the chromatic number of graphs](https://pure.uvt.nl/ws/files/191434/orthogon.pdf),
  Combinatorica 16, 1996, Example 2.1.
