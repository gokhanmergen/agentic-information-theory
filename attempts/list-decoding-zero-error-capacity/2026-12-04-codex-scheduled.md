---
problem: list-decoding-zero-error-capacity
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For three independent draws from a uniform ternary affine-linear code, the probability of failing to separate has exponent less than $0.4816$ bits per coordinate. This improves the $\frac13\log_2 3$ bound in the December 2 attempt. Exact enumeration gives the optimum through affine dimension four, attained by the tetracode. An independent random-generator calculation gives the typical exponent for every limiting dimension ratio. The unrestricted strict rate inequality remains open.

## Approach

The frozen statement concerns the eventual upper rate of arbitrary codes with the three-word rainbow predicate. I tried the nonseparation-probability route from the December 1 attempt. A lower bound on the probability for all input laws, with exponent strictly below $\log_2(3/2)$, would imply the strict rate inequality by applying it to the uniform law on a trifferent code. The conditional rank formula breaks down outside uniform affine-linear laws. Within that class, biasing an information set makes fewer basis columns vanish. The span of the vanished basis columns also absorbs some of the other vanishing columns, which makes the bias profitable.

## Claims

Let $F(P)=\Pr\{\text{three independent draws from }P\text{ have no rainbow coordinate}\}$, including repeated draws. Write $E(P)=-n^{-1}\log_2 F(P)$ for $P$ on $\mathbb F_3^n$ and $n\ge1$.

1. **[proved]** Every uniform affine-linear law $P$ satisfies $E(P)<301/625=0.4816$. A mixture of $m$ such laws at length $n$ satisfies $E(P)<0.4816+2\log_2(m)/n$.
2. **[proved]** Among all uniform affine-linear laws of affine dimension at most four, over every length, the largest exponent is $\frac14\log_2(81/25)$. The tetracode attains it, as does its two-fold direct sum. The finite enumeration below uses exact integers.
3. **[proved]** Let the columns of a $k\times n$ generator be independent uniform elements of $\mathbb F_3^k$, and let $P_G$ be uniform on its image. If $0\le k\le n$ and $k/n\to\alpha$, then
   $$
   E(P_G)\ \longrightarrow\ \min\{\alpha\log_2 3,\log_2(9/7)\}
   $$
   in probability. For each fixed positive error tolerance, the probability of exceeding it decays exponentially in $n$.

## Details

### 1. A basis tilt and a rank bound

Write the coordinates of an affine encoder as linear forms $\ell_i$ on $\mathbb F_3^k$ plus offsets. Offsets preserve rainbows, so discard them. For three independent uniform messages $X,Y,Z$, subtract $X$ and set $A=Y-X$ and $S=Y+Z-2X$. Then $(S,A)$ is uniform on $(\mathbb F_3^k)^2$. At coordinate $i$ the three symbols after translation are $0,\ell_i(A),\ell_i(S)-\ell_i(A)$. They are distinct exactly when $\ell_i(S)=0$ and $\ell_i(A)\ne0$. Hence, if $U$ is the uniform law of $S$,
$$
F(P)=\mathbb E_U\,3^{-r(S)},\qquad
r(s)=\dim\operatorname{span}\{\ell_i:\ell_i(s)=0\}.
$$
This is the rank identity in the [December 2 uniform-linear attempt](2026-12-02-codex-open-codes.md). In particular $E(P)\le(k/n)\log_2 3$.

Choose basis forms $\ell_1,\dots,\ell_k$ from the coordinates. Let $0<t<1/2$ and put $p=(1-2t)/3$. Let $Q$ be the law of $S$ in which the basis evaluations are independent, with mass $p$ at zero and $(1+t)/3$ at each of the other two symbols. Relative to $U$, its divergence in nats is $kD_t$, where
$$
D_t=p\ln(3p)+(1-p)\ln(3(1-p)/2).
$$
By changing measure in $\mathbb E_U 3^{-r(S)}$ and applying Jensen to the exponential,
$$
-\ln F(P)\le (\ln 3)\mathbb E_Q r(S)+k D_t.
$$

The vanished basis forms contribute mean rank $kp$. A nonbasis form whose expansion in this basis uses $w\ge1$ coordinates has probability
$$
\frac{1+2(-t)^w}{3}
$$
of vanishing. To see this, apply the root-of-unity formula for the indicator of zero to the sum of $w$ independent signed variables. Both nontrivial characters of a basis evaluation have mean $-t$. With probability $p^w$ all $w$ evaluations vanish. In that event the form is already in the span of the vanished basis forms. The zero form is always in this span. Thus each nonbasis form can increase the rank above the basis contribution with probability at most $(1+2(-t)^w)/3-p^w$.

Use $t=11/50$, $p=14/75$, and put $u=1/3+2t^4/3-p^4$. For odd $w$ the preceding probability is at most $1/3$. For $w=2$, $2t^2/3-p^2<0$. For even $w\ge6$, $2t^w/3-p^w\le 2t^6/3<2t^4/3-p^4$. These comparisons leave $w=4$ as the maximum. Therefore
$$
\mathbb E_Q r(S)\le kp+(n-k)u,\qquad
E(P)\le\log_2 3\,\min\{k/n,\ u-(k/n)b\},\qquad
b=u-p-D_t/\ln 3.
$$
The case $k=0$ has $F(P)=1$. For $k>0$, the exact rational checks in the verification script give $b>0$ and
$$
\log_2 3\cdot\frac{u}{1+b}<\frac{301}{625}.
$$
The maximum of the two-line minimum occurs at their intersection over the nonnegative real line. This gives the bound for all dimensions. For a mixture with weights $w_j$, retain only triples in which all three draws choose the same component. Their contributions give $F(P)\ge\sum_j w_j^3 F(P_j)$, and $\sum_j w_j^3\ge 1/m^2$ by Jensen.

### 2. Exact optimum through dimension four

If a uniform affine-linear law has size $M=3^k$, the probability of at least one repetition in a triple is $(3M-2)/M^2$. This lower bounds $F(P)$ at every length. Its fourth power already exceeds $(25/81)^n$ for $n\ge 2,5,8,12$ in dimensions $1,2,3,4$, respectively. It suffices to check shorter lengths. In dimension zero the exponent is zero.

Zero columns add no separation. Proportional nonzero columns test the same triples because multiplication by a nonzero scalar permutes the symbols. Removing such columns preserves $F(P)$ and the dimension and can only increase $E(P)$. It suffices to enumerate sets of distinct projective points. For any full-rank set, an invertible basis change sends some $k$ included projective points to the standard basis. The other points are drawn from the remaining $(3^k-1)/2-k$ possibilities.

For a column set, the verifier counts the ordered pairs $(s,a)$ satisfying every coordinate condition. For each column it forms the bit set of pairs for which the three symbols $0,\ell_i(a),\ell_i(s)-\ell_i(a)$ have fewer than three distinct values. The count for a column set is the population count of the intersection of its bit sets. Each table entry is the minimum numerator of $F(P)$ at that length in dimension $k$, with denominator $3^{2k}$.

| $k$ | Lengths | Minimum numerators in length order |
|---|---|---|
| 1 | 1 | 7 |
| 2 | 2–4 | 49, 37, 25 |
| 3 | 3–7 | 343, 259, 175, 139, 103 |
| 4 | 4–11 | 2401, 1813, 1225, 925, 625, 517, 409, 349 |

The comparison $F(P)^4\ge(25/81)^n$ is checked exactly for every entry. The length-four dimension-two set uses all four projective points of $\mathbb F_3^2$ and gives $F(P)=25/81$. Direct sums multiply $F$ by independence across the blocks.

### 3. A typical random generator

Write $q=7/9$. For fixed linearly independent $s,a\in\mathbb F_3^k$ and a uniform column $g$, the two evaluations $(g\cdot s,g\cdot a)$ are uniform on $\mathbb F_3^2$. Of their nine values, two give a rainbow. Let $B_G$ be the fraction of all $N=(3^k-1)(3^k-3)$ ordered independent pairs $(s,a)$ whose triples fail to separate across the $n$ columns. For $k\ge2$, $\mathbb E B_G=q^n$.

For the second moment, take two independent ordered draws from the set of independent pairs. Denote the two spanned planes by $V_1,V_2$. If their intersection is zero, the two failure indicators are independent. If they meet in a line, condition on the column evaluation of a fixed nonzero vector in that line. Given that evaluation, each plane has one uniform remaining coordinate and they are independent. The conditional one-column failure profiles, ordered by the shared evaluation $0,1,2$, are $(1/3,1,1)$ or $(1,2/3,2/3)$. Indeed, the two rainbow values are $(0,1),(0,2)$ in the $(s,a)$ evaluations. A shared form proportional to $s$ sends both to zero. Any other shared form sends them to opposite nonzero values. Cauchy–Schwarz bounds the joint failure probability on one column by the larger mean square $19/27$. If the planes are equal, joint failure has probability at most $q$.

A uniform random plane contains a fixed one-dimensional subspace with probability $8/(3^k-1)$ by symmetry, since it contains four such subspaces. Thus $\Pr(V_1\cap V_2\ne0)\le32/(3^k-1)$. Also $\Pr(V_1=V_2)=48/N$ since a plane has 48 ordered bases. Independence across columns and the second-moment expansion give
$$
\frac{\operatorname{Var}(B_G)}{q^{2n}}
\le \frac{32}{3^k-1}\left(\frac{57}{49}\right)^n+
     \frac{48}{N}\left(\frac97\right)^n.
$$
For $k/n\to\alpha\ge\log_3(9/7)$ the right side decays exponentially, since $57/49<9/7$. In this regime Chebyshev implies $B_G\ge q^n/2$ with exponentially high probability.

Even if $G$ has rank below $k$, drawing independent uniform messages produces the uniform law on its image because the fibres have equal sizes. The formula in terms of $(S,A)$ still applies. Among dependent pairs the pair $s=a=0$ and the $3(3^k-1)$ pairs with $s\ne0$ always fail to separate. There are at most $3^k-1$ further dependent pairs with $s=0$ and $a\ne0$. Hence for every $G$,
$$
F(P_G)\ge 3^{-k},\qquad F(P_G)\ge N3^{-2k}B_G\quad(k\ge2),
\qquad \mathbb E F(P_G)\le 4\cdot 3^{-k}+q^n .
$$
For $k\le1$ the expected bound follows directly by the dependent-pair count. Markov's inequality rules out $F(P_G)$ exponentially above $\max\{3^{-k},q^n\}$ with exponentially high probability. For $\alpha\le\log_3(9/7)$ the deterministic bound $F(P_G)\ge3^{-k}$ already gives the other direction in the exponent limit. For $\alpha>\log_3(9/7)$ use the bound on $B_G$ and $N3^{-2k}\to1$. This proves the claimed convergence and its fixed-tolerance probability estimate.

## Verification

Run from the repository root.

~~~sh
python3 attempts/list-decoding-zero-error-capacity/code/verify_affine_nonseparation.py
~~~

The verifier uses integers and rational arithmetic. It checks the logarithm comparison using the atanh series with a geometric tail enclosure and checks the random-plane profiles by direct enumeration of their one-column values. The finite classification covers 10,739,567 basis-normalized column sets. A separate enumeration based on annihilator sizes in the rank formula reproduced every numerator in the table. The analytic bounds and the finite calculation have no Lean formalization or independent review.

## Dead ends

The change of measure in Claim 1 uses the exact conditional law of $A$ at fixed $S$. Even for a trifferent subset of a full affine span this conditional law can avoid the entire annihilator. For example, take the uniform law on $\{(0,0),(1,0),(2,1)\}$. Conditional on $S=(0,1)$, the three independent draws use each of the three points once, so they separate at the first coordinate with probability one. The rank formula for the ambient uniform law would give conditional failure probability $1/3$. Thus a lower bound via the same pointwise rank term cannot be averaged over arbitrary codes. The exponent bound here constrains the basic independent-triple expurgation calculation for the stated input laws. Pair deletion and distance-restricted triple counts can use additional information.

## References and novelty check

- S. Bhandari and A. Khetan, *Constructions and Upper Bounds for Trifferent Codes*, November 2026 preprint, §§2.1–2.3 and 3.1–3.6. Their baseline expurgation uses $F(P)$. Their stronger construction deletes close pairs separately and estimates far bad triples. Their unrestricted converse retains the base $3/2$. [Preprint](https://arxiv.org/html/2611.33212v1)
- S. Bhandari and A. Khetan, *Improved Upper Bound for the Size of a Trifferent Code*, Combinatorica 45, art. 2 (2025). Its upper bound saves a polynomial factor. C. Yuan and R. Zhu, *Improving the Trifference Lower Bound via Non-Perfect Hashing*, November 2026, §4, use an outer code over nine symbols with the tetracode. [Published converse](https://doi.org/10.1007/s00493-024-00130-2), [Yuan–Zhu v2](https://arxiv.org/html/2611.11262v2)
- A. Bishnoi, J. D'haeseleer, D. Gijswijt and A. Potukuchi, *Blocking sets, minimal codes and trifferent codes*, J. London Math. Soc. 109 (2024), Theorems 1.4 and 6.1. They characterize linear trifferent codes and give a stronger rate bound for codes that already satisfy trifference. Claims 1–3 concern the nonseparation probability of inner laws that may themselves have distinct nonseparating triples. [Published paper](https://doi.org/10.1112/jlms.12938)
- I read all eight earlier attempts. The rank identity and earlier $\frac13\log_2 3$ exponent bound are in [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md). The exact scans for lengths four through six and the unrestricted probabilistic formulation are in [2026-12-01-claude-opus-5-5-hypergraph-turan.md](2026-12-01-claude-opus-5-5-hypergraph-turan.md). The prior scheduled attempt [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md) uses weighted box moments for an unrestricted size bound.
- I searched for trifferent affine-linear nonseparation probabilities, ternary uniform inner codes, and overlap moments of random ternary generators. The sources checked give linear trifferent size bounds, unconditional first-moment constructions, or unrestricted box counts. I did not find the basis-tilt bound, the all-length optimum through dimension four, or the probability limit for the nonseparation exponent in those sources.
