---
problem: shannon-capacity-union-product
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Suppose $G$ has minrank at most three over some field and $H$ has
Lovász number at most $D$. A one-use code in their strong product has
at most $(1+o(1))D^{4/3}$ words. The leading constant is sharp, even with exact
factor capacities $3$ and $D$ for integer $D$. With the same rank hypothesis, at
most $N$ vertices in $G$ and $D=N^{3/4}$, the supremum of the
**Shannon capacity** of the union is
$N^{3/4}+(1+o(1))N^{1/4}$. The unrestricted boundedness question remains open.

## Approach

Alon's question allows arbitrarily large alphabets at fixed capacity.
I tried to bound codes by looking only at the letters they use. The
complement-pair construction of `2026-12-02-codex-open-codes.md` retains
a rank-three certificate on one side and a theta certificate on the other.
This suggests asking how large theta can be at rank three on the *code*
alphabet, independently of the field.

The orthogonality graphs in Peeters's Example 2.1 suggest a fourth root.
The general point-line representation of
`2026-12-02-codex-scheduled.md` allows many four-cycles, so the
$C_4$-free theorem of Balla, Letzter and Sudakov does not apply directly.
I separate the pairs of columns responsible for these cycles, then rescale
each row of a Gram matrix to control triangles. A related argument with
a different row rescaling gives a uniform answer to the order-of-growth
question about $K_{2,t}$ in Section 4 of that paper.

## Claims

All graphs are finite and nonempty. Write $\Theta$ for Shannon capacity,
$\vartheta$ for the Lovász number, and $\alpha$ for independence number.
Write $r(G)\le3$ if **some** field admits a matrix of rank at most three
with nonzero diagonal and zeros on distinct nonedges of $G$. It need
not be symmetric. Put
$$
 L(n)=2+\sqrt{\sqrt n+2(1+\sqrt2)^2}.
$$

1. **[proved]** If $r(G)\le3$ and $|V(G)|\le n$, then
   $\vartheta(G)\le L(n)$. The maximum is $(1+o(1))n^{1/4}$.
2. **[proved]** As $D\to\infty$,
   $$
   \max_{r(G)\le3,\ \vartheta(H)\le D}\alpha(G\boxtimes H)
       =(1+o(1))D^{4/3}.
   $$
   In fact a code of size $m$ satisfies $m\le D L(m)$. For integer $D$
   the asymptotic still holds with $\alpha(G)=\Theta(G)=3$ and
   $\alpha(H)=\Theta(H)=\vartheta(H)=D$.
3. **[proved]** Under $r(G)\le3$, $|V(G)|\le N$, $\vartheta(H)\le D$,
   $$
   \Theta(G\boxtimes H)\le D L(N),\qquad
   \Theta(G\sqcup H)\le D+L(N).
   $$
   At $D=N^{3/4}$ the respective suprema are $(1+o(1))N$ and
   $D+(1+o(1))N^{1/4}$. A single pair attains both asymptotics with
   factor capacities $3$ and $\lfloor D\rfloor$.
4. **[proved]** Let $T(n,t)$ maximize $\vartheta(\bar F)$ on $n$-vertex
   graphs $F$ in which every two distinct vertices have at most $t$
   common neighbors. Uniformly for integers $1\le t\le n$,
   $$
   T(n,t)\asymp (nt)^{1/4}+t .
   $$
   More precisely, with $b=\sqrt{\sqrt{nt}+t+1}$,
   $$
   T(n,t)\le 1+\left(\frac{\sqrt t+\sqrt{t+4b}}2\right)^2.
   $$
   For each fixed $t$, $T(n,t)=(1+o(1))(nt)^{1/4}$. If $t/n^{1/3}$
   tends to infinity, $T(n,t)=(1+o(1))t$.

## Details

### 1. Theta at rank three

By Lovász's Theorem 5, $\vartheta(G)$ is the largest possible top
eigenvalue of a real Gram matrix $I+X$ of unit vectors $u_i$ orthogonal
on edges of $G$. Indeed maximizing the sum of squared projections
onto a unit handle gives the squared operator norm of the matrix of
vectors. We use Euclidean operator norms throughout.

Factor the fitting matrix as $M_{ij}=h_j(x_i)$ in dimension three,
padding if needed. Projectivizing gives a point $p_i$ and a line
$\ell_i$ with $p_i\notin\ell_i$. Off the diagonal, $X$ is supported on
the graph $F$ of mutual incidence
$$
 i\sim j\quad\Longleftrightarrow\quad
 p_i\in\ell_j,\quad p_j\in\ell_i.
$$
Indeed every distinct nonedge of $G$ has both incidences. We may
assume distinct pairs $(p_i,\ell_i)$. Within an identical-label class
the vectors are orthonormal. In a top unit eigenvector of the Gram
matrix, replace the coefficients of each class by their Euclidean
norm and its vectors by their normalized linear combination with those
coefficients. Omit zero classes. This preserves the Rayleigh quotient
and all required orthogonalities between classes. Write $s\le n$ for
the remaining number of labels and again use $I+X$ for the Gram matrix.

**Two incidence facts.** If $i,j$ differ in both labels, their common
neighbor must have point $\ell_i\cap\ell_j$ and line through $p_i,p_j$.
Thus they have at most one common neighbor. This applies in particular
to adjacent vertices, so every neighborhood induces a matching and
isolated vertices.

For a class $S$ with the same point $p$, the union $B$ of its
neighborhoods induces a bipartite graph. Every $j\in B$ has $p\in\ell_j$
and $p_j\ne p$. Give it the ordered pair of different lines
$(pp_j,\ell_j)$, writing $pp_j$ for their joining line. Adjacent
vertices have reversed pairs, so any ordering of the lines gives a
two-coloring. The same conclusion holds for a common-line class by
projective duality. The vectors on $S$ are orthonormal, and the vectors
on $B$ split into two orthonormal families. As $S\cap B$ is empty and
$X$ on columns $S$ vanishes off $B$, Bessel's inequality gives
$$
 \|X_{:,S}\|\le\sqrt2,\qquad \sum_j X_{ij}^2\le2 .
$$

**Controlling triangles.** For an edge $ij$, let $a_{ij}=|X_{jk}|$
if $k$ completes a triangle on $ij$, and zero otherwise. Set it to zero
on nonedges as well. Define the generally nonsymmetric matrix
$Y_{ij}=X_{ij}/\sqrt{1+a_{ij}}$. Every row of $Y$ has squared norm at
most one. In the neighborhood of $i$, different matching components span
orthogonal spaces. For a matched pair $j,k$, the sum of the two squared
inner products with $u_i$ is at most $1+|X_{jk}|$ times the squared
projection onto their span, by the eigenvalues of their two-vector Gram
matrix. Isolated neighbors use the ordinary projection inequality.

For fixed $j$, as $i$ runs through triangles on $j$, the opposite
neighbor $k$ is used at most once. Thus $\sum_i a_{ij}^2\le2$.
Since $1-(1+a)^{-1/2}\le a/2$ for $a\ge0$, for unit vectors $v,w$,
$$
 |v^T(X-Y)w|\le\tfrac12
 \left(\sum_{ij}v_i^2 X_{ij}^2\right)^{1/2}
 \left(\sum_{ij}w_j^2 a_{ij}^2\right)^{1/2}\le1 .
$$

**Counting two-step paths.** Put $Q=Y^TY$. For ordered pairs $j,k$
differing in both labels the sum defining $Q_{jk}$ has at most one
nonzero term. The matrix retaining just those entries has squared
Frobenius norm at most
$$
 \sum_{i,j,k}Y_{ij}^2Y_{ik}^2
   =\sum_i\left(\sum_jY_{ij}^2\right)^2\le s.
$$
The remaining matrix is the sum of the two block diagonals of $Q$ for
the point and line partitions, minus its ordinary diagonal. Each block
on $S$ has norm $\|Y_{:,S}\|^2\le(\sqrt2+1)^2$. The subtracted diagonal
is positive semidefinite. Hence
$\|Y\|^2=\lambda_{\max}(Q)\le\sqrt s+2(1+\sqrt2)^2$.
Now $\lambda_{\max}(I+X)\le2+\|Y\|$, proving the bound. The next
construction gives sharpness.

### 2–3. From the code alphabet to Shannon capacities

Given $m$ independent product words $(g_i,h_i)$, put an edge in $J$
between distinct indices when their first letters are equal or adjacent.
Pulling back the fitting matrix on the first letters gives $r(J)\le3$.
An edge of $J$ forces distinct nonadjacent second letters. Pulling back
a Lovász representation of $H$ orthogonal on nonedges therefore gives
a representation of $\bar J$ with the same handle bound. In particular
$\vartheta(\bar J)\le D$. The diagonal code and multiplicativity of theta
give
$$
 m\le\vartheta(J)\vartheta(\bar J)\le D L(m).
$$
Since $L(m)=m^{1/4}+O(1)$, this gives the stated asymptotic upper bound
along every sequence with $m\to\infty$, and bounded $m$ is harmless.
Applying Claim 1 directly to $G$ and using the product and sum laws of
theta gives Claim 3's upper bounds at all blocklengths.

**Construction.** For an odd prime $q$, use the polarity on
$\mathrm{PG}(2,q)$ with form
$B((x,y,z),(a,b,c))=xc-2yb+za$. The full symmetric orthogonality
matrix $A$, including loops, has order $v=q^2+q+1$, row sum $q+1$,
and $A^2=qI+J_v$ with $J_v$ all ones, since different lines meet once.
Delete the $q+1$ isotropic points $[1:y:y^2]$ and $[0:0:1]$. Call the
remaining orthogonality graph $H_0$ and set $G=\bar H_0$.
The form fits $G$, so tensoring its matrix bounds $\Theta(G)$ by three.
The three mutually orthogonal points represented by $(1,0,1),(1,0,-1)$
and $(0,1,0)$ give $\alpha(G)=3$.

The matrix $I+A/\sqrt q$ is positive semidefinite, with constant row
sum $b_q=1+(q+1)/\sqrt q$. On the retained points its Gram vectors are
unit and orthogonal on nonedges of $H_0$. The normalized sum of **all**
$v$ vectors has squared inner product $b_q/v$ with each retained vector.
Consequently
$$
 \vartheta(H_0)\le v/b_q\le q^{3/2},\qquad
 \vartheta(G)\ge q^2/\vartheta(H_0)\ge\sqrt q .
$$
Here the middle upper bound follows from $1\le q^{3/2}$. Taking the
largest prime $q\le\sqrt n$ for large $n$ proves Claim 1's lower bound
by the prime number theorem.

Put $d=\lfloor D\rfloor$ and take the largest prime $q\le d^{2/3}$ for
large $D$. Join $H_0$ completely to an independent set of size $d$ to
obtain $H$. This keeps $H_0$ induced and forces
$\alpha(H)=\Theta(H)=\vartheta(H)=d$. Indeed the new vertices can be
represented by $d$ orthonormal vectors with the old handle as their
normalized sum, enlarging the ambient space if necessary. All cross
pairs are edges and impose no orthogonality. The original diagonal gives
$m=q^2=(1+o(1))D^{4/3}$ independent product words. At $D=N^{3/4}$ we
have $q^2\le N$ and $m\sim N$, proving both product lower bounds.

For the union, take length $k$ and put $j=\lfloor km/(d^2+m)\rfloor$.
Here $m\le d^2$, so each pattern with $j$ positions from $G$ can pair
them with $j$ positions from $H$ and use the product code. The remaining
positions use the independent $d$-set. Different patterns distinguish
each other, giving $\binom{k}{j}m^j d^{k-2j}$ words. For fixed $m,d$
the $k$th root tends by Stirling's formula to $d+m/d$. At the indicated
threshold this is $D+(1+o(1))N^{1/4}$, as required.

### 4. Bounded common neighborhoods

**Upper bound.** Take a Gram matrix $I+X$ as before, now supported off
the diagonal on $F$. Put $A_{ij}=|X_{ij}|$, $\mu=\|A\|$, and take a
nonnegative unit eigenvector $w$ for $\mu$. We have
$\lambda_{\max}(I+X)\le1+\mu$. Each neighborhood $N_i$ induces a
graph of maximum degree at most $t$. Greedy coloring and Bessel give
$\sum_j A_{ij}^2\le t+1$.

For each $i$, write $a$ for row $i$ of $A$ and set
$$
 E_i(z)=\sum_{j,k\in N_i} A_{jk} z_j z_k .
$$
For $z\ge0$ supported on $N_i$, Cauchy–Schwarz against $u_i$ and the
vector $\sum_{j\in N_i}\operatorname{sign}(X_{ij})z_j u_j$ gives
$$
 a\cdot z\le\sqrt{\|z\|^2+E_i(z)}\le\|z\|+\sqrt{E_i(z)}.
$$
We construct a row $0\le y\le a$ with $\|y\|\le1$ and
$(a-y)\cdot w\le\sqrt{E_i(w)}$. First zero the entries of $a$ wherever
$w$ vanishes, which does not affect its pairing with $w$. If the
remaining row has norm at most one, use it. Otherwise choose $c>0$
so that $y_j=\min(a_j,cw_j)$ has norm one, possible by continuity.
Set $z=y/c$. Then $z\le w$, and wherever the clipping decreases $a_j$,
$z_j=w_j$. Consequently
$$
 (a-y)\cdot w=(a-y)\cdot z=a\cdot z-\|z\|\le\sqrt{E_i(w)}.
$$

Stack the rows as $Y$. The diagonal entries of $Y^TY$ are at most $t+1$
by symmetry of $A$ and the initial row bound. For distinct $j,k$,
Cauchy–Schwarz over their at most $t$ common neighbors gives
$$
 \sum_{j\ne k}((Y^TY)_{jk})^2
 \le t\sum_i\left(\sum_j Y_{ij}^2\right)^2\le tn .
$$
Thus $\|Y\|\le b$. Also $\sum_i E_i(w)\le t w^TAw=t\mu$ by the same
common-neighbor count, using $A_{jj}=0$. We obtain
$$
 \mu=w^TAw\le b+\sum_i w_i\sqrt{E_i(w)}\le b+\sqrt{t\mu}.
$$
Solving for $\sqrt\mu$ proves the bound. It is $O((nt)^{1/4}+t)$
and has leading constant one when $t=o(n^{1/3})$.

**Lower bounds.** Here is a shared calculation for two constructions.
Suppose a symmetric zero-one matrix $P$ of row sum $q$ (loops allowed)
satisfies
$$
 P^2=qI+t(J-K)
$$
where $J$ is all ones and $K$ is the matrix of a partition, including
its diagonal. The simple graph $F$ obtained by dropping loops has
codegrees at most $t$. On the orthogonal complement of the constant
vector, $P^2\preceq qI$ because $K\succeq0$. Thus for the diagonal
part $R$ of $P$, the matrix $I+(P-R)/(\sqrt q+1)$ is positive
semidefinite with unit diagonal. Its Rayleigh quotient on the constant
vector is at least $1+(q-1)/(\sqrt q+1)=\sqrt q$. This proves
$\vartheta(\bar F)\ge\sqrt q$.

For fixed $t$, take the largest prime $q\le\sqrt{nt+1}$ congruent to
$1$ modulo $t$. Then $q\sim\sqrt{nt}$ by the prime number theorem in
fixed progressions. Use Füredi's construction on nonzero pairs over
$\mathbb F_q$ modulo multiplication by the order-$t$ subgroup $U$ of
$\mathbb F_q^\times$, with $P_{[x],[y]}=1$ if $x\cdot y\in U$.
There are $(q^2-1)/t\le n$ vertices and row sum $tq/t=q$.
For two independent representatives there are $t^2/t=t$ common
neighbors by solving the two dot-product equations. Distinct classes
on the same projective line have none. Thus the displayed identity
holds with the partition by projective lines. Adding isolated vertices
to $F$ preserves the codegree condition and cannot decrease theta of
the complement. This gives the fixed-$t$ asymptotic.

For uniform constants let $s$ be the largest power of two at most $t$,
and $q$ the largest power of two at most $\sqrt{ns}$. Then $q\ge s$.
For $q\ge2$, take an additive subgroup $U$ of size $s$ in $\mathbb F_q$.
Use the $q^2/s$ vertices $(x,y+U)$ with $x\in\mathbb F_q$, and set
$P_{(x,y+U),(a,b+U)}=1$ if $y+b-xa\in U$. Each $a$ gives one neighbor
coset. Two different first coordinates give $s$ common neighbors since
$(x-x')a\in y-y'+U$ has $s$ solutions, each determining one coset.
Different vertices with equal first coordinate have none. The same
identity now holds with $s$ replacing $t$, and $\sqrt q\gg(nt)^{1/4}$.
The case $q=1$ has $nt$ bounded and follows from $T\ge1$.
Finally, a clique on $t$ vertices and $n-t$ isolates gives $T\ge t$.
This completes the uniform estimate. When $t/n^{1/3}$ tends to infinity,
$b=o(t)$, so the upper bound also matches this clique to leading order.

## Verification

The proofs above are analytic and await independent review. Run
`python3 attempts/shannon-capacity-union-product/code/scheduled_20261212_theta.py`
from the repository root. The [integer checker](code/scheduled_20261212_theta.py)
tests both incidence facts and the two bipartite neighborhood partitions
for all antiflags at orders 2, 3 and 5. It found 84, 936 and 18,600
unordered pairs of codegree greater than one, respectively, all within
the exceptional classes. It verifies the polarity identities and diagonal
codes at primes 3 through 19, the subgroup quotient identities for every
divisor of $q-1$ at those primes, and the additive construction for
$q=2,4,8,16,32$ at every subgroup size using the low-bit subspace.
These checks cover finite instances only. No numerical optimization or
Lean verification is used to establish the general claims.

## Dead ends and scope

The attempted bound using the code alphabet loses rank under blocking.
A length-$k$ product code pulls back a first fitting matrix of rank at
most $3^k$. Already in dimension four, two distinct points can share
many hyperplanes. The hyperplanes through two points in projective
three-space form a pencil, invalidating the unique intermediate label step. Also, a Shannon capacity bound on $H$ alone
does not bound $\vartheta(H)$, as Claim 1's examples show. Thus the
one-use estimate cannot be applied to the powers in the frozen Lean
statement. Claim 3 applies to all powers but retains the order bound
on $G$. Neither gives a bound depending only on the two Shannon capacities.

## Novelty check and references

I checked Alon's original Section 5, Lovász's representation and product
formulas, Peeters's finite-field examples, the activation result of Acín
et al., and the published Balla–Letzter–Sudakov bounds. Searches covered
bounded Shannon capacity under union, rank-three minrank versus theta,
theta of four-cycle-free graphs, and the dependence on $t$ for
$K_{2,t}$-free graphs. Peeters already gives the fourth-root lower scale
along a sequence. Acín et al. already optimize the one-use ratio against
unrestricted theta budgets. The added bounds here control the order of
the first graph and the budget of the second, with sharp leading terms.
Balla–Letzter–Sudakov give an upper bound of order $t^{3/4}n^{1/4}$ and
a lower scale $t^{1/4}n^{1/4}$ for $K_{2,t+1}$, up to absolute factors.
Claim 4 closes that dependence including the clique regime. I did not
find these estimates in the sources searched. No priority is claimed
for the underlying polarities, quotient graphs or interleaving method.

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), Combinatorica 18 (1998), Section 5.
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf), IEEE Trans. Inf. Theory 25 (1979), Theorems 5 and 7.
- R. Peeters, [Orthogonal representations over finite fields and the chromatic number of graphs](https://pure.uvt.nl/ws/files/191434/orthogon.pdf), Combinatorica 16 (1996), Lemma 2.1, Example 2.1 and Remark 2.1.
- A. Acín, R. Duan, D. E. Roberson, A. B. Sainz and A. Winter, [A new property of the Lovász number and duality relations between graph parameters](https://arxiv.org/abs/1505.01265), v2, Theorem 2.
- I. Balla, S. Letzter and B. Sudakov, [Orthonormal representations of H-free graphs](https://people.math.ethz.ch/~sudakovb/orthonormal-representations-graphs.pdf), Discrete Comput. Geom. 64 (2020), Definition 1.1, Theorem 1.4, Corollary 1.6, Sections 3–4, including Füredi's construction.
- Z. Rudnick, [Primes in arithmetic progressions, fixed modulus](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf), Section 2.
- Earlier attempts read in addition to the two cited above were
  `2026-11-28-m7mdd77-capacity-two.md`,
  `2026-12-03-codex-attack-shannon-unions.md` (fixed-factor ratios),
  `2026-12-06-claude-opus-5-5-review-capacity-two.md`,
  `2026-12-06-codex-shannon-union-antiflag.md`,
  `2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md`
  (the union lower bound and fixed-field theta formula),
  `2026-12-06-gemini-4-neon-audit.md`,
  `2026-12-07-codex-scheduled.md` (fractional covers), and
  `2026-12-08-claude-opus-5-5-rank3-oneshot-ip.md` (partners with
  bounded independence number).
