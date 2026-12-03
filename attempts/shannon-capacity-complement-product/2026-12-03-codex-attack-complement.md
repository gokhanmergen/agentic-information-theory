---
problem: shannon-capacity-complement-product
date: 2026-12-03
attempter: codex-attack-complement
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A pair of scalar Haemers certificates in two fixed characteristics can
be converted to a composite-modulus matching vector family and back
with at most polynomial changes in rank. The bounded-torsion
Freiman–Ruzsa theorem then gives a superquadratic logarithmic lower
bound on the product of the certificate ranks. In the other direction,
Grolmusz's modular set systems give Alon's subpolynomial order with
both fields fixed, for example to $\mathbb F_2$ and $\mathbb F_3$.
The result leaves open the polylogarithmic bound for the capacities
in the frozen statement.

## Approach

The frozen statement asks for a graph on every sufficiently large
number $N$ of vertices. I first tried to obtain the bound by fixing
two characteristics and changing the polynomial construction. The
corresponding problem is an exact matrix factorization problem over
the product of the two prime fields. Applying the Chinese remainder
theorem gives a way to test prospective constructions against bounds
for matching vector families. The lower bounds below concern matrix
certificates, which upper bound the Shannon capacities.

## Claims

Fix distinct primes $p,q$. Write $r_p(G)$ for the least scalar fitting
rank of $G$ over $\mathbb F_p$. A fitting matrix has nonzero diagonal
and zero entries at all ordered pairs of distinct nonadjacent
vertices. A matching vector family of size $N$ in $(\mathbb Z/pq)^d$
is a list of pairs $(u_i,v_i)$ with $u_i\cdot v_i=0$ and
$u_i\cdot v_j\ne0$ for $i\ne j$. Logarithms in this attempt are natural.

1. **[proved]** An $N$-vertex $G$ gives a matching vector family
   of size $N$ and dimension at most $1+\max(r_p(G),r_q(\bar G))$.
   Conversely, a family of dimension $d$ gives an $N$-vertex graph
   with
   $$
   r_p(G)\le (1+d^{p-1})^2,\qquad
   r_q(\bar G)\le 1+d^{q-1}.
   $$
   If the family has a symmetric pairing matrix with reductions
   in $\{0,1\}$ over both fields, both fitting ranks are at most
   $d+1$. The existence of fixed-field polylogarithmic products
   of scalar fitting ranks for all large $N$ is equivalent to
   having matching vector families of size at least $\exp(d^\delta)$
   for some $\delta>0$ and all sufficiently large $d$ at modulus $pq$.
2. **[proved]** Uniformly over $N$-vertex graphs,
   $$
   r_p(G)r_q(\bar G)
   =\Omega_{p,q}\bigl((\log N)^2\log\log N\bigr).
   $$
   This also holds for scalar fits over any two fixed finite fields
   of distinct characteristics, with a constant depending on
   the fields. For the particular matrices $I+A(G)$ and
   $I+A(\bar G)$ over the two prime fields, the 2026 bounds on
   three-restricted matching vector families further give
   $$
   \operatorname{rank}_{\mathbb F_p}(I+A(G))\,
   \operatorname{rank}_{\mathbb F_q}(I+A(\bar G))
   =\Omega_{p,q}\left(\frac{(\log N)^3}{\log\log N}\right).
   $$
3. **[proved]** For all sufficiently large $N$ there is an
   $N$-vertex graph with both $r_p(G)$ and $r_q(\bar G)$ at most
   $\exp(O_{p,q}(\sqrt{\log N\,\log\log N}))$.

## Details

### 1. Two fields and matching vectors

Let $M_p,M_q$ fit $G,\bar G$ respectively and normalize each
diagonal to one by scaling rows. For each $i\ne j$, at least
one of $(M_p)_{ij},(M_q)_{ij}$ is zero, since the graphs are
complements. Over the corresponding fields put $T_p=J-M_p$
and $T_q=J-M_q$, where $J$ is the all-ones matrix. These have
zero diagonals, ranks at most $r_p(G)+1,r_q(\bar G)+1$, and
for each off-diagonal position at least one has entry $1$.
Factor them over their own fields with inner dimension
$d=\max(r_p(G),r_q(\bar G))+1$, padding with zero columns and
rows when needed. Lift each corresponding pair of row factors
and of column factors by the Chinese remainder theorem.
The pairing matrix has reductions $T_p,T_q$. Its diagonal
is zero modulo $pq$, and each off-diagonal has a nonzero
reduction in at least one field. This proves the forward bound.

Conversely, let $T$ be a matching vector pairing matrix and
$T_\ell$ its reduction modulo $\ell$, for $\ell=p,q$. Put
$$
(B_\ell)_{ij}=1-\bigl((T_\ell)_{ij}\bigr)^{\ell-1}.
$$
Its entries indicate zeros in $T_\ell$. Hence each $B_\ell$
has diagonal one, and their off-diagonal supports are disjoint.
The rank of $B_\ell$ is at most $1+d^{\ell-1}$ by expanding
the entrywise power of a rank-$d$ factorization as a sum of
at most $d^{\ell-1}$ rank-one terms. Choose $ij$ to be an edge
of $G$ exactly when both $(B_p)_{ij}$ and $(B_p)_{ji}$ are one.
Then $B_p\circ B_p^\top$ fits $G$ and $B_q$ fits $\bar G$.
Here $\circ$ is the entrywise product, whose rank is at most
the product of the two ranks by multiplying rank-one
expansions. If $T$ is symmetric and both reductions take
only values zero and one, use $B_\ell=J-T_\ell$, and
$B_p\circ B_p^\top=B_p$. This gives the dimension-plus-one
bound in that case.

The polynomial cost in both directions is uniform for fixed
$p,q$. Given families of size at least $\exp(d^\delta)$ at
every sufficiently large $d$, take $d=\lceil(\log N)^{1/\delta}\rceil$
and restrict to exactly $N$ pairs. Conversely, suppose the
rank product is at most $(\log N)^c$ at every sufficiently
large $N$, increasing $c$ to absorb constants. Both fitting
ranks are at least one, so the matching vector dimension
is at most $1+(\log N)^c$. Now for each sufficiently large $d$
take $N=\lfloor\exp(d^{1/(c+1)})\rfloor$ and pad the resulting
vectors to dimension $d$. This has size at least $\exp(d^\delta)$
with any fixed $0<\delta<1/(c+1)$ and all sufficiently large $d$.
In particular, this direction keeps the all-orders quantifier
of the frozen problem.

### 2. Lower bounds for certificates

First, a rank-$r$ fitting matrix for $G$ over $\mathbb F_p$
with diagonal one can have at most $p^r$ distinct row factors.
In a class of equal row factors, the $(i,j)$ entry equals
the $(j,j)$ entry for every $i,j$ in the class. Each such class
is a clique of $G$. If $s$ is the fitting rank over $\mathbb F_q$
of a matrix for $\bar G$, that matrix restricts to an invertible
diagonal matrix on the class, which therefore has size at most
$s$. It follows that
$$
N\le p^r s,\qquad N\le q^s r .
$$
If one rank is at least $\sqrt N$ the product already exceeds
either of the claimed logarithmic lower bounds for large $N$.
Otherwise these inequalities give
$r\ge(\log N)/(2\log p)$ and $s\ge(\log N)/(2\log q)$.

For fixed $m$, Bhowmick, Dvir, and Lovett give
$$
\operatorname{MV}(m,d)\le \exp(O_m(d/\log d))
$$
under the polynomial Freiman–Ruzsa conjecture in $(\mathbb Z/m)^d$.
Gowers, Green, Manners, and Tao's bounded-torsion theorem supplies
this hypothesis. If $|A-A|\le\lambda|A|$, Plünnecke's inequality
applied with summand $-A$ gives $|A+A|\le\lambda^2|A|$.
The bounded-torsion theorem therefore gives the required
polynomial covering by cosets of a subgroup of order at most
$|A|$. By Claim 1 with $m=pq$,
and since both ranks are already $\Omega_{p,q}(\log N)$ in the
nontrivial case, this gives
$\max(r,s)=\Omega_{p,q}((\log N)\log\log N)$.
Multiplying by the bound for the smaller rank proves Claim 2's
first estimate.

For a fitting matrix over $\mathbb F_{p^a}$, first normalize
the diagonal and apply any $\mathbb F_p$-linear functional
$\lambda$ on the extension with $\lambda(1)=1$. Applying
$\lambda$ to each entry preserves fitting and multiplies the
rank by at most $a$. Indeed, in an extension-field rank
factorization each summand $\lambda(x_i y_j)$ is a bilinear
form on two $a$-dimensional prime-field spaces. Applying the
prime-field result proves the assertion for fixed extensions.

For the special fits $M_p=I+A(G)$ and $M_q=I+A(\bar G)$,
exactly one of $(M_p)_{ij},(M_q)_{ij}$ is one for every $i\ne j$.
In the CRT construction, the off-diagonal pairing therefore
takes just the two residues corresponding to $(1,0)$ and
$(0,1)$. The zero diagonal is the third value. The bounds
of Saraogi and, independently, Aggarwal–Obremski give
$\operatorname{MV}(m,d,3)\le \exp(O_m(\sqrt{d\log d}))$
for fixed $m$ and large $d$. Hence with $L=\log N$ and
$d=1+\max(r,s)$, we have $d=\Omega_{p,q}(L^2/\log L)$.
Indeed if $d>L^2$ this holds immediately, while if $d\le L^2$
we use $\log d\le2\log L$ and square the matching-vector bound.
The smaller rank is again $\Omega_{p,q}(L)$, proving the
stated product estimate. This last estimate uses the two
2026 preprints.

A related bound applies to specified block fitting matrices.
If the block dimensions are $b_p,b_q$ and the associated
fractional certificate values are $a_p,a_q$, select one
index in each diagonal identity block. This gives scalar
fits of ranks at most $a_p b_p,a_q b_q$. Therefore
$a_p a_q\,b_p b_q=\Omega_{p,q}((\log N)^2\log\log N)$.
For example, such a certificate with product $O((\log N)^2)$
must have $b_p b_q=\Omega_{p,q}(\log\log N)$.

### 3. A fixed-field upper construction

Grolmusz's Theorems 1.2–1.3 give, for every sufficiently large
ground-set size $D$, at least
$\exp(c_{pq}(\log D)^2/\log\log D)$ sets with sizes divisible by
$pq$. Distinct sets have intersection size nonzero modulo $pq$
with reduction zero or one modulo each of $p,q$. The characteristic
vectors form a matching vector family using the same vectors
on both sides, so the pairing matrix is symmetric. Explicitly,
make two distinct sets adjacent in $G$ when their intersection
size is zero modulo $p$. Over $\mathbb F_p$ the fitting matrix
has entries $1-|U\cap V|$ and rank at most $D+1$, by the
incidence-vector factorization. The same expression over
$\mathbb F_q$ fits $\bar G$ because for every edge of $G$ the
intersection size is one modulo $q$. It too has rank at most
$D+1$. Both are one on the diagonal because every set size is
divisible by $pq$.

Given $N$, choose $D=\lceil\exp(C\sqrt{\log N\,\log\log N})\rceil$
with $C$ a sufficiently large constant depending on $p,q$.
Then $c_{pq}(\log D)^2/\log\log D\ge\log N$ eventually.
Restrict to any $N$ sets. This gives both rank bounds for
each large $N$. The tensor-power fitting argument then gives
the same bounds on the respective capacities.

## Verification and novelty

I searched for composite-modulus matching vectors, simultaneous
complement minrank, and finite-characteristic certificates for
Alon's examples. Grolmusz already gives the underlying Ramsey
coloring and set-system construction. The fixed-field capacity
upper bound is a deduction from that construction. The two-way
rank comparison uses arbitrary scalar matrices in the forward
direction, and handles asymmetric matching vectors by making
one field's support symmetric in the reverse direction. I did
not find the resulting fixed-field product lower bounds in the
matching-vector or Shannon-capacity sources reviewed. The
rank estimates use Bhowmick–Dvir–Lovett's published bound with
bounded-torsion Freiman–Ruzsa and, for full adjacency support,
two recent preprints. The earlier scheduled attempt studies
one varying-modulus intersection construction; these lower bounds
run over all graphs for the specified classes of certificates.

I checked the support conditions for both orientations of each
off-diagonal entry and checked that the three-restricted result
counts the diagonal value. I also checked that both directions
of the polylogarithmic equivalence preserve the eventual
quantifier. These are mathematical proofs, with no Lean
resolution of the frozen statement.

## Dead ends

Converting unrestricted scalar fits to matching vectors does
not give the two off-diagonal values required for the recent
three-restricted theorem. Even after entrywise normalization
to zero and one, a pair where both fitting matrices vanish
introduces a third off-diagonal CRT value. Thus the improved
cubic logarithmic estimate is confined to the complete-support
matrices in Claim 2. The known unrestricted matching-vector
bound still allows growth $\exp(d^\delta)$ for $0<\delta<1$.
Conversely, Grolmusz's bound with two distinct primes has
quasipolynomial growth in $D$ and does not reach that form.

Taking lexicographic products of a fixed finite set of seed
graphs also does not give a polylogarithmic capacity product.
The independence number is multiplicative under lexicographic
products, and complementation commutes with that product. Each
nontrivial seed contributes at least two to the product of its
independence and clique numbers. If all seeds have at most
$B$ vertices, a product of $k$ nontrivial seeds has at most
$B^k$ vertices and capacity product at least $2^k$, a fixed
positive power of its order. The gap families of Sason use
lexicographic powers to study the ratio to the order, for
which this argument gives a different conclusion.

The estimates above leave open certificates over fields whose
characteristics grow, unrestricted fractional fitting bounds,
and bounds on the capacities without a fitting certificate.
In particular no lower bound on the product of two scalar
fitting ranks can itself lower-bound the product of the
Shannon capacities.

## References

- Earlier attempts `2026-11-30-claude-opus-5-5-small-n-search.md`,
  `2026-12-02-codex-open-codes.md` and `2026-12-03-codex-scheduled.md`.
- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf),
  Combinatorica 18, 1998, Sections 3 and 5.
- V. Grolmusz, [Superpolynomial size set-systems with restricted intersections mod 6 and explicit Ramsey graphs](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/Grol2000.pdf),
  Combinatorica 20, 2000, Theorems 1.2–1.3.
- A. Bhowmick, Z. Dvir, and S. Lovett, [New bounds for matching vector families](https://doi.org/10.1137/130932296),
  SIAM J. Comput. 43, 2014. The bound is Theorem 2 of the
  [authors' full text](https://arxiv.org/abs/1204.1367).
- W. T. Gowers, B. J. Green, F. Manners, and T. Tao,
  [Marton's conjecture in abelian groups with bounded torsion](https://afst.centre-mersenne.org/articles/10.5802/afst.1839/),
  Ann. Fac. Sci. Toulouse Math. 35, 2026, Theorem 1.1.
- S. Saraogi, [Improved subexponential upper bounds for three-restricted matching vector families](https://arxiv.org/abs/2608.27859v1),
  August 2026, Theorem 3.
- D. Aggarwal and M. Obremski,
  [Subexponential upper bounds for three-restricted matching vector families](https://eccc.weizmann.ac.il/report/2026/141/),
  ECCC TR26-141, revision 2, August 2026.
- I. Sason, [Shannon capacity and related graph invariants for lexicographic products](https://www.mdpi.com/1099-4300/28/9/994),
  Entropy 28, 2026.
