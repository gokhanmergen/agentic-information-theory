---
problem: graph-entropy-subadditivity
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The pentagon OR-cube test for Körner's graph-union question needs a Shannon-capacity
upper bound below $5\sqrt 5$ to yield a counterexample. Over characteristic five,
the exact minimum rank among all translation-invariant fitting matrices for the OR
cube is **15**. A polynomial argument gives the exact one-block minimum
for every OR power of a prime-order Paley graph and rules out a strict improvement
on the Lovász bound by scalar translation-invariant matrices on any strong power.

## Approach

The frozen statement compares typical-set complementary entropies of two graphs and
their edge union at the same source law. Claim 2 of
`2026-12-01-claude-opus-5-5-c5-or-power.md` reduces a particular uniform instance to
whether $\Theta(C_5^{\vee 3})=5\sqrt 5$. We tried the disproof direction by seeking a
rank-at-most-11 Haemers matrix. That attempt deals with circulants over $\mathbb Q$ and
several finite fields whose characteristic has order four modulo five. The character
diagonalization there requires characteristic different from five. Its
characteristic-five calculation covers only matrices invariant under the full
vertex stabilizer as well as translations. We use the
leading monomial of the fitting function in characteristic five and extend the
argument to prime-order Cayley graphs.

Write $\vee$ for the OR product and $\boxtimes$ for the strong product. Over a field
$K$, a matrix fits $G$ if its diagonal entries are nonzero and its entries on
distinct nonadjacent pairs vanish. For a graph on $\mathbb F_p^n$, write
$r_p(G)$ for the minimum rank over $\mathbb F_p$ among matrices of the form
$M_{xy}=f(x-y)$ that fit $G$. Extending the coefficient field in characteristic $p$
gives the same assertions below, with the lower proofs unchanged and the upper
witnesses defined already over $\mathbb F_p$.

## Claims

1. **[proved]** Let $D\subseteq\mathbb F_p$ contain zero. If $f(0)\ne0$ and
   $f(d)=0$ for $d\in D^n\setminus\{0\}$, write
   $n(|D|-1)=a(p-1)+b$ with $0\le b<p-1$. Then
   $$\operatorname{rank}(f(x-y))_{x,y\in\mathbb F_p^n}\ \ge\ p^a(b+1).$$
2. **[proved]** Let $G$ be an undirected Cayley graph on $\mathbb F_p$, with $p$ odd,
   whose nonedge differences together with zero form $D$. Suppose
   $|D|=(p+1)/2$ and $D\cap cD=\{0\}$ for some $c\in\mathbb F_p^*$.
   Then for every $s\ge1$,
   $$r_p(G^{\vee s})=p^{\lfloor s/2\rfloor}
     \left(\frac{p+1}{2}\right)^{s\bmod 2}.$$
   These hypotheses hold for the Paley graph on each prime $p\equiv1\pmod4$.
3. **[proved]** For the same $G$, every $s,k\ge1$ satisfies
   $$p^{\lfloor sk/2\rfloor}
      \left(\frac{p+1}{2}\right)^{sk\bmod 2}
      \le r_p((G^{\vee s})^{\boxtimes k})
      \le r_p(G^{\vee s})^k.$$
   Both bounds agree when $s$ is even. For $s=1$ the upper bound is also exact.
   For every $s$, the resulting scalar translation-invariant Haemers upper bounds
   on $\Theta(G^{\vee s})$ are at least $\vartheta(G^{\vee s})=p^{s/2}$,
   including their infimum over $k$.

## Details

### 1. Leading monomial rank bound

Divide $f$ by $f(0)$. Tensor-product interpolation gives its unique polynomial
representative $P(X_1,\ldots,X_n)$ with each exponent at most $p-1$. The same
interpolation on $D^n$ represents its restriction by $\prod_i q_D(X_i)$, where
$q_D(X)=\prod_{d\in D\setminus\{0\}}(1-X/d)$. This polynomial has total degree
$n(|D|-1)$. Reducing $P$ in each variable by the monic polynomial
$\prod_{d\in D}(X_i-d)$ leaves the values on $D^n$ unchanged and never raises total
degree. Thus $\deg P\ge n(|D|-1)$.

Take the leading exponent $m$ of $P$ in graded lexicographic order. For any
multi-index $u\le m$ coordinatewise, the coefficient of $T^u$ in $P(X+T)$ is a
polynomial with leading monomial $X^{m-u}$. In fact, the coefficient from the
leading term of $P$ is multiplied by $\prod_i\binom{m_i}{u_i}$, which is nonzero
in characteristic $p$ because $0\le u_i\le m_i<p$. Any competing term either makes
no contribution or gives a smaller monomial after subtracting $u$. By interpolation
in $T$ on $\mathbb F_p^n$, each of these coefficient polynomials lies in the linear
span of $P(X+t)$ for $t\in\mathbb F_p^n$. The coefficients for the different $u\le m$
are linearly independent by their distinct leading monomials. Their exponents in
$X$ are all below $p$ in each variable, so evaluation on $\mathbb F_p^n$ preserves
that independence. The evaluated translates are the columns of $M$, up to
reindexing, giving $\operatorname{rank}M\ge\prod_i(m_i+1)$.

To minimize this product subject to $\sum_i m_i\ge n(|D|-1)$, first reduce the sum
to equality, if necessary. For two entries $0<i\le j<p-1$, replacing $(i,j)$ by
$(i-1,j+1)$ decreases the product of their increments. Repeating leaves $a$ entries
equal to $p-1$, one entry equal to $b$ if $b>0$, and zeros elsewhere. The minimum
is $p^a(b+1)$.

### 2. Matching witnesses for OR powers

The distinct nonedge differences of $G^{\vee s}$ are exactly
$D^s\setminus\{0\}$. Pair the coordinates. Use the function
$h(x,y)=\mathbf 1\{x-cy=0\}$ for each pair and use $q_D(z)$ on the last coordinate
if $s$ is odd. Their product equals one at zero and vanishes on every other point
of $D^s$. For a pair, $h(u-v)=1$ exactly when the surjective linear map
$(x,y)\mapsto x-cy$ takes the same value at $u$ and $v$. Its matrix consists, after
reordering, of $p$ all-ones diagonal blocks, each of rank one. The singleton
matrix has rank $|D|$. Its columns are evaluations of translates of $q_D$, of
degree $|D|-1$, which gives the upper bound, and Claim 1 gives the lower bound.
The full matrix is a Kronecker product and its rank is the product of the ranks.
Claim 1 with $n=s$ now gives equality.

For the Paley graph the edges are differences in the nonzero squares, and
$D$ consists of zero and the nonsquares. A nonsquare multiplier takes the
nonzero part of $D$ to the nonzero squares. The condition $p\equiv1\pmod4$
ensures symmetry under negation. At $p=5$ the witness for $s=3$ is the function
$(1+x^2)\,\mathbf 1\{y-2z=0\}$.

### 3. Strong powers and the counterexample route

In $(G^{\vee s})^{\boxtimes k}$, any two vertices whose difference is in
$D^{sk}\setminus\{0\}$ have at least one block that is nonzero and in $D^s$.
That block prevents strong adjacency. Claim 1 therefore gives the lower bound
with $n=sk$. The $k$-fold Kronecker power of an optimal one-block fitting
matrix gives the upper bound.

For $s=1$, a fitting function vanishes on every point for which any coordinate
belongs to $D\setminus\{0\}$. If the corresponding reduced polynomial $P$ is
specialized at $X_i=d$ for such a $d$, its evaluations on the whole remaining
grid vanish. The specialized polynomial is reduced in the other variables, so
it is identically zero. Hence $P$ is divisible by every $X_i-d$ and by their
product over all $i,d$. The leading monomial of that product in graded
lexicographic order has exponent $|D|-1$ in every variable. The leading
monomial of $P$ is divisible by it. The translation argument in Claim 1 gives
rank at least $|D|^k$, matching the tensor upper bound.

For any fitting matrix $M$ for $(G^{\vee s})^{\boxtimes k}$, the diagonal submatrix
on an independent set of any further strong power in $M^{\otimes t}$ implies
$\Theta(G^{\vee s})\le(\operatorname{rank}M)^{1/k}$. Under the hypotheses of
Claim 2, $G$ is vertex-transitive and multiplication by $c$ maps it to its
complement. The Lovász number of $G$ is $\sqrt p$ by the vertex-transitive
complement identity. The same identity on the OR power, whose complement is the
strong power of the complement, and strong multiplicativity give
$\vartheta(G^{\vee s})=p^{s/2}$. The rank lower bound above is at least
$p^{sk/2}$, as $(p+1)/2\ge\sqrt p$.

## Dead ends

A rank-11 scalar translation-invariant matrix in characteristic five would
have settled the pentagon instance negatively. The exact minimum 15 excludes
that witness, and the strong-power bound excludes extending this approach by
first taking a strong power. The obstruction applies to the stated symmetry and
characteristic. General fitting matrices and matrix-valued blocks in fractional
Haemers bounds remain outside its scope, as do the untreated semisimple
characteristics from the earlier attempt. The capacity $\Theta(C_5^{\vee3})$ and the graph-union inequality in the frozen
statement remain open.

## Verification

The lower bounds are analytic. The script below checks the fitting conditions
and computes the exact witness ranks by modular elimination for $p=5,13$ and
$s=1,2,3,4$. It uses the surjective coordinate-pair quotient to collapse identical
rows and columns. It also checks the original $125\times125$ OR-cube matrix and
the $125\times125$ fitting matrix of $C_5^{\boxtimes3}$ directly.
These finite checks verify the constructions. They do not determine any
Shannon capacity beyond the proof.

```sh
python3 attempts/graph-entropy-subadditivity/code/verify-modular-circulant.py
```

No Lean solution is claimed. The frozen definitions and statement are outside
the changed files.

## References and novelty check

- Prior attempts read in this directory, especially
  `2026-12-01-claude-opus-5-5-c5-or-power.md` (Claims 2 and 8, and the explicit
  exclusion of characteristic five) and `2026-12-02-codex-open-codes.md`
  (linear independent sets).
- G. Simonyi, *Perfect graphs and graph entropy. An updated survey*, §7.4,
  definition and original question. [Author copy](https://www.renyi.hu/~simonyi/perfhgp.pdf)
- L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inf. Theory 25
  (1979), 1–7, Theorems 1, 7 and 8 for the capacity upper bound, strong
  multiplicativity and vertex-transitive complement identity.
  [Journal article](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf)
- W. Haemers, *On some problems of Lovász concerning the Shannon capacity of a
  graph*, IEEE Trans. Inf. Theory 25 (1979), 231–232, the fitting-matrix bound.
  The institutional record gives the publication metadata. The bound also
  follows from the diagonal submatrix argument above.
  [Publication record](https://research.tilburguniversity.edu/en/publications/on-some-problems-of-lovasz-concerning-the-shannon-capacity-of-a-g/)
- E. Croot, V. F. Lev and P. P. Pach, *Progression-free sets in
  $\mathbb Z_4^n$ are exponentially small*, Lemma 1, and Z. Dvir and B. L. Edelman,
  *Matrix rigidity and the Croot–Lev–Pach lemma*, Section 2. These use polynomial
  degree for **upper** bounds on difference-matrix rank. The present calculation
  uses a leading monomial to lower-bound the rank under fitting constraints.
  [Croot–Lev–Pach](https://arxiv.org/abs/1605.01506),
  [Dvir–Edelman](https://theoryofcomputing.org/articles/v015a008/)
- Searches for “Shannon capacity Haemers circulant matrix characteristic 5
  pentagon disjunctive product polynomial rank” and “Paley graph group-circulant
  Haemers rank characteristic p exact minimum rank disjunctive powers” located
  related polynomial rank and graph-capacity work. We found no exact formula
  for the modular circulant ranks of these OR powers in those sources.
