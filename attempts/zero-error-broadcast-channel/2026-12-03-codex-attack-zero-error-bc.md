---
problem: zero-error-broadcast-channel
date: 2026-12-03
attempter: codex-attack-zero-error-bc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The pentagon broadcast tradeoff has an exact formula when each cluster is a Cartesian product of single-letter sets. The formula also applies when each cluster is a union of subexponentially many such products. Without that restriction the formula is a lower bound, and a symmetrized Lovász representation cannot furnish a matching converse using cluster size alone.

## Approach

The certified disproof of a free lunch leaves Hu–Shayevitz's Problem 1(ii), the exact value of $C_\rho(C_5)$. I tried to match the lower curve by assigning one orthogonal-representation vector to each cluster. The single-letter construction gives the exact answer for rectangles. For arbitrary clusters, averaging individual word vectors leads back to the tensor Gram matrix even if one permits signed coefficients and varies the optimal symmetric representation. Claim 4 isolates the resulting obstruction.

## Claims

1. **[proved]** Let $C_\rho^{\mathrm{rect}}$ be the pentagon tradeoff with each cluster a Cartesian product of nonempty subsets of $\mathbb Z_5$. For $\lambda\ge 0$ the support function of the restricted region is
   \[
     \sup_{\rho}\bigl(C_\rho^{\mathrm{rect}}+\lambda\rho\bigr)
       =\log_2\max\{\sqrt5,\ 1+2^\lambda,\ 5^\lambda\}.
   \]
   In particular, put $L=\log_2\sqrt5$, $\lambda_0=\log_2(\sqrt5-1)$, and let $\lambda_1$ be the unique positive root of $1+2^{\lambda_1}=5^{\lambda_1}$. Set $u_i=2^{\lambda_i}/(1+2^{\lambda_i})$. Then
   \[
   C_\rho^{\mathrm{rect}}=
   \begin{cases}
     L-\lambda_0\rho & 0\le\rho\le u_0,\\
     h_2(\rho) & u_0\le \rho\le u_1,\\
     \lambda_1(\log_2 5-\rho) & u_1\le \rho\le\log_2 5 .
   \end{cases}
   \]
2. **[proved]** In any unrestricted length-$n$ code with common cluster size $M_1$, let $Q(K)$ count the clusters that can each be covered by $K$ rectangles contained in that cluster. For $\lambda\ge 0$ and integer $K\ge 1$,
   \[
   Q(K)(M_1/K)^\lambda
      \le \bigl(\max\{\sqrt5,\ 1+2^\lambda,\ 5^\lambda\}\bigr)^n .
   \]
   Thus subexponentially many rectangles per cluster give the same closed region as Claim 1.
3. **[proved]** The unrestricted tradeoff satisfies $C_\rho(C_5)\ge C_\rho^{\mathrm{rect}}$. Its right derivative at zero is at least $-\log_2(\sqrt5-1)$, strengthening the lower endpoint $-(3L-\log_2 9)$ in the 2026-12-02 attempt. This lower bound follows from Hu–Shayevitz's single-letter family and Shannon's code.
4. **[proved]** At block length $n$, the tensor Gram matrix from the certified free-lunch disproof is the unique real, translation- and coordinate-sign-invariant positive semidefinite Gram matrix with unit diagonal, zero entries at distinguishable words and a unit handle with overlap $5^{-n/4}$ with each word vector. For the binary constant-weight clusters in the previous attempt, even arbitrary signed real aggregation of word vectors with coefficients summing to one cannot achieve an exponentially linear loss in $\rho$ near zero from cluster size alone.

## Details

A cluster consists of the words conveying a fixed message to the pentagon receiver. Distinct clusters are disjoint and have no edges between them in the strong power. Equivalently every cross-cluster pair differs by $\pm 2\bmod 5$ in some coordinate. Each cluster has $M_1$ words in a code with private-message counts $(M_1,M_2)$. All logarithms below are base two.

### 1. Exact support function for Cartesian-product clusters

Let $H$ have the 31 nonempty subsets of $\mathbb Z_5$ as vertices. Two distinct subsets $A,B$ are nonadjacent in $H$ exactly when every $(a,b)\in A\times B$ has $a-b=\pm2\bmod 5$. A rectangle $A_1\times\cdots\times A_n$ specifies a vertex of $H^{\boxtimes n}$. Pairwise distinguishable rectangles give an independent set in this graph and conversely. Indeed, if no coordinate separates the two subsets, choose a confusable letter pair in each coordinate. The resulting words from the two rectangles are confusable.

The five singleton vertices induce $C_5$. An adjacent pair of letters, as one vertex of $H$, has exactly one nonneighbor. That nonneighbor is the singleton consisting of the unique letter distinguishable from both letters in the pair. The graph on distinguishable letters is itself a five-cycle. In it a confusable letter pair has exactly one common neighbor, a distinguishable letter pair has none, and no three letters can have a common neighbor because each letter has only two neighbors. This also shows that all other nonsingleton vertices of $H$ are universal.

Write $g=(\sqrt5-1)/2$. The single-letter pentagon umbrella has unit vectors $v_i$ whose Gram matrix is $I+gA(C_5)$. It is positive semidefinite, as its eigenvalues are $1+2g\cos(2\pi k/5)$, $k\in\mathbb Z_5$, with zeros at $k=\pm2$. Its constant row sum is $\sqrt5$, so the normalized sum $c_0$ of the vectors is a unit handle with $\langle c_0,v_i\rangle^2=1/\sqrt5$.

Choose $a\in(0,1/\sqrt5]$. Adjoin a unit vector $e$ orthogonal to these vectors and take the handle $c=\sqrt{a\sqrt5}\,c_0+\sqrt{1-a\sqrt5}\,e$. For all singleton symbols keep $v_i$, with squared handle overlap $a$. For an adjacent-pair symbol with forbidden singleton $i$, use the normalized projection of $c$ onto $v_i^\perp$, with squared handle overlap $1-a$. For each universal symbol use $c$ itself. These unit vectors, denoted $v_A$, are orthogonal at all nonedges of $H$.

For $\lambda\ge0$ write $D(\lambda)=\max\{\sqrt5,1+2^\lambda,5^\lambda\}$ and choose
\[
 a=\min\{1/\sqrt5,1/(1+2^\lambda)\}.
\]
Then $a\ge 1/D(\lambda)$ and $1-a\ge 2^\lambda/D(\lambda)$. Together with $|A|^\lambda\le 5^\lambda$ this gives $\langle c,v_A\rangle^2\ge |A|^\lambda/D(\lambda)$ for every subset symbol. For a distinguishable family of rectangles $\mathcal F$, the corresponding tensor vectors are orthonormal. Bessel's inequality on $c^{\otimes n}$ yields
\[
 \sum_{S\in\mathcal F}|S|^\lambda\le D(\lambda)^n .
\]
In particular, this bounds $M_2 M_1^\lambda$ for the restricted codes, and hence yields the support upper bound after taking the closure.

Three constructions attain the three terms. Shannon's two-letter set $\{(i,2i):i\in\mathbb Z_5\}$ gives $(0,L)$ with singleton clusters. The one-letter family $\{\{0,1\},\{3\}\}$ gives, over $n$ slots, the distinguishable rectangles with exactly $k$ pair coordinates and $n-k$ singleton coordinates. There are $\binom nk$ such rectangles, of size $2^k$ each. Taking $k/n\to u$ yields $(u,h_2(u))$, and maximizing $h_2(u)+\lambda u$ gives $\log_2(1+2^\lambda)$, at $u=2^\lambda/(1+2^\lambda)$. Finally, the single rectangle $(\mathbb Z_5)^n$ gives $(\log_25,0)$.

Tensor products of restricted codes allow time sharing, with rectangular clusters and equal sizes preserved. The three active terms in $D(\lambda)$ occur in the order displayed. The first two meet at $\lambda_0<1/2$, the second and third meet at $\lambda_1\in(1/2,1)$, and $5^\lambda/(1+2^\lambda)$ is strictly increasing. At the middle curve $(u,h_2(u))$ with $u_0\le u\le u_1$, choose the support slope $\log_2(u/(1-u))$. At the ends use $\lambda_0$ and $\lambda_1$ to bound the first and last segments. The corresponding time-sharing chords attain those bounds.

### 2. Clusters covered by rectangles

If $K$ rectangles contained in a cluster cover its $M_1$ words, the largest has size at least $M_1/K$, even if the covering rectangles intersect. Pick one largest rectangle in each of the $Q(K)$ clusters. They remain distinguishable from one another, so the finite weighted inequality proves the claim. For a sequence with all clusters covered by $K_n=2^{o(n)}$ rectangles, the rate loss is at most $\lambda n^{-1}\log_2 K_n=o(1)$ for each $\lambda$. The restricted region already attains the resulting bounds.

More generally, suppose at some $\lambda>0$ a code has normalized weighted rate $n^{-1}\log_2(M_2M_1^\lambda)\ge\log_2 D(\lambda)+\eta$ with $\eta>0$. For any $0\le\epsilon<\eta/\lambda$, at most a fraction $2^{-n(\eta-\lambda\epsilon)}$ of its clusters can be covered with $\lfloor 2^{n\epsilon}\rfloor$ rectangles contained in the cluster.

### 3. Lower bound for arbitrary clusters

The first segment is the chord from $(0,L)$ to $(u_0,h_2(u_0))$. Its two ingredients are Shannon's pentagon code and the independent family in Hu–Shayevitz Example 1, used with their Theorem 2 composition argument. The loss in slope $\lambda_0$ is smaller than $3L-\log_2 9$ because $9(\sqrt5-1)<5\sqrt5$, equivalently $4\sqrt5<9$. This improves the repository's lower bound on the derivative without requiring a new unrestricted coding construction.

### 4. Uniqueness and the size-only obstruction

Use $\Gamma=(I+gA(C_5))^{\otimes n}$ and $J=(I+gA(\overline C_5))^{\otimes n}$. The matrix $J$ is positive semidefinite, has row sum $5^{n/2}$, and is supported on confusable pairs in the complement strong power. Its off-diagonal support is disjoint from that of any pentagon Gram matrix $M$. Thus $\operatorname{tr}(MJ)=5^n$. Translation invariance diagonalizes both matrices in the characters of $\mathbb Z_5^n$. With the handle from the hypothesis, Cauchy–Schwarz against the sum of all word vectors gives the constant eigenvalue of $M$ at least $5^{n/2}$. The zero-frequency contribution alone to $\operatorname{tr}(MJ)$ is therefore at least $5^n$. Both matrices are positive semidefinite, so equality holds and all other contributions vanish.

The Fourier support of $I+gA(\overline C_5)$ is $\{0,\pm2\}$, with strictly positive eigenvalues there and zeros at $\pm1$. Therefore $M$ has zero eigenvalues at all nonzero frequencies of $\{0,\pm2\}^n$. Its kernel is supported on differences in $\{0,\pm1\}^n$. Coordinate-sign invariance makes the value of that kernel depend only on the set of its nonzero coordinates. Evaluation at the frequencies $\{0,2\}^n$ is the $n$-fold tensor power of the invertible two-by-two map with rows $(1,2)$ and $(1,2\cos(4\pi/5))$. Thus these prescribed Fourier coefficients uniquely determine the kernel. The tensor matrix $\Gamma$ supplies such a kernel.

Now let $S$ be the constant-weight layer of words on adjacent letters $0,1$ with exactly $\lfloor pn\rfloor$ ones, for $0<p<1/2$. The submatrix $\Gamma[S,S]$ has a constant row sum by transitivity of coordinate permutations on $S$. Write any real vector of total mass one as $q=|S|^{-1}\mathbf 1+z$ with $\mathbf 1^\mathsf{T}z=0$. The cross term in $q^\mathsf{T}\Gamma[S,S]q$ vanishes, and the remaining quadratic term in $z$ is nonnegative. Uniform weights therefore minimize even over real signed weights. Every entry on $S$ is at least $g^{2pn}$, since distances are at most $2\lfloor pn\rfloor$. Thus the optimized Gram energy is at least $g^{2pn}$. A normalized aggregate of a cluster with mass-one coefficients has squared handle overlap $5^{-n/2}/(q^\mathsf{T}\Gamma[S,S]q)$. The logarithmic gain per coordinate from aggregation is therefore at most $2p\log_2(1/g)$ on this family, while its size has exponent $h_2(p)$. The gain divided by that exponent tends to zero as $p\downarrow 0$. This extends the probability-weight obstruction in the 2026-12-02 attempt to signed aggregation in every invariant Gram representation described above.

## Verification

The formula and both converses in this attempt have exact arguments. I checked all subset-symbol cases and the support maximizers. The existing Lean disproof concerns the free-lunch point. The rectangle formula and the signed-aggregation obstruction have been checked on paper and await independent review.

## Dead ends

The direct unrestricted converse would require, for example, the inequality $M_2 M_1^{\lambda_0}\le 5^{n/2}$ for every code to match the lower tangent at zero. The subset-symbol bound cannot be applied to the coordinate projections of arbitrary clusters. Two distinguishable clusters $\{00,22\}$ and $\{02,20\}$ in $C_5^{\boxtimes2}$ already have the same projections, even though each cross pair differs by two in one coordinate. The weaker task of increasing each cluster's handle overlap by an exponential factor based only on its size also fails for the symmetrized optimal umbrella by Claim 4. This leaves open whether a joint analysis of many such clusters can prove the unrestricted tangent or the full tradeoff.

## Novelty check

I read Hu–Shayevitz, especially Example 1, Theorem 2, Theorem 4, Example 6 and Problem 1(ii), and searched for later treatments of pentagon $\rho$-capacity, product clusters in zero-error broadcast, and the weighted Shannon capacity of subset graphs on 2026-12-03. The cited primary paper contains the one-letter independent family and the composition method. Its Theorem 4 takes an unrestricted within-cluster Gram sum and does not give an exact converse for Cartesian-product clusters. The later primary papers below treat related zero-error questions. I found no statement of the exact restricted envelope or the invariant-Gram obstruction in these sources. The provenance of the unrestricted lower envelope is the constructions in Claim 3.

## References

- S. Hu and O. Shayevitz, [The rho-capacity of a graph](https://arxiv.org/html/1607.07263v2), IEEE Trans. Inf. Theory 63(4), 2017, [journal DOI](https://doi.org/10.1109/TIT.2017.2669196).
- L. Lovász, [On the Shannon capacity of a graph](https://doi.org/10.1109/TIT.1979.1055985), IEEE Trans. Inf. Theory 25(1), 1979.
- N. Charpenay, M. Le Treust, and A. Roumy, [On the additivity of optimal rates for independent zero-error source and channel problems](https://arxiv.org/abs/2407.02281), IEEE Trans. Inf. Theory, 2026.
- I. Sason, [Shannon Capacity and Related Graph Invariants for Lexicographic Products](https://www.mdpi.com/1099-4300/28/9/994), Entropy 28(9), 2026.
- Prior attempts consulted: 2026-11-28-claude-opus-5-5-no-free-lunch.md, 2026-11-28-claude-opus-5-5-disproof-audit.md, 2026-12-01-claude-opus-5-5-audit.md, and 2026-12-02-codex-open-codes.md.
