---
problem: zero-undetected-error-capacity
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The optimized rank-flag converse can stay strictly above zero-undetected-error capacity at every blocklength. This gap holds throughout the low-noise regime of odd-cycle channels. An explicit rational pentagon channel with zero ordinary zero-error capacity gives a gap exceeding 0.07 bits per use, even with output refinements that retain the original output. For cyclic typewriters, I determine the optimized rank-flag bound at one use for arbitrary row crossovers and prove that blocking never improves it.

## Approach

The [frozen statement](../../lean/InfoTheory/Problems/ZeroUndetectedErrorCapacity.lean) asks for a halting approximation algorithm for the capacity of rational channels with vanishing maximal erasure. The Forney formula of [1, Theorem 3] gives computable lower approximations. I tried to match them by blocking the computable rank-flag converse in [2026-12-06-codex-scheduled.md](2026-12-06-codex-scheduled.md). The obstruction comes from lower bounding what every fitting matrix must cost in that converse. For the pentagon the cost separates from a direct code converse. For cyclic typewriters the weighted rank constraints are exactly characterized by random assignments of output columns to ordered input rows.

## Claims

All logarithms are in bits. Write $c(W)=C_{0u}(W)$. For a field $\mathbb F$, write $B_{\mathbb F}(W)$ for the optimized rank-flag bound defined below.

1. **[proved]** For odd $q\ge5$, let $W_{\epsilon,q}$ on $\mathbb Z_q$ send $x$ to itself with probability $1-\epsilon$ and to each of $x-1,x+1$ with probability $\epsilon/2$. Let $\Theta(C_q)$ be the graph Shannon capacity. For $0<\epsilon<1-2/q$,
   $$
   c(W_{\epsilon,q})\le(1-\epsilon)\log_2\Theta(C_q)+\epsilon\log_2(q/2),\qquad
   \frac{B_{\mathbb F}(W_{\epsilon,q}^{\otimes n})}{n}
     \ge \log_2(q/2)-h_2(\epsilon)-\epsilon\log_2(q/2-1)
   $$
   for every $n\ge1$ and every field. As $\epsilon\downarrow0$, the operational capacity tends to $\log_2\Theta(C_q)$ and the infimum of the normalized rank bounds tends to $\log_2(q/2)$. The latter is strictly larger. For $q=5$ and $\epsilon=1/100$ the lower bound on the rank converse exceeds the upper bound on operational capacity by more than $0.07$ bits per use, and the ordinary zero-error capacity is zero. The lower bound on the rank converse persists if a split uses matrices from different fields or first refines the blocked output into labels $(y,\ell)$ with original output $y$.

2. **[proved]** Suppose a channel $T$ on $\mathbb Z_q$, $q\ge3$, has positive transitions precisely from $x$ to $x$ and $x+1$. For every finite DMC $V$ and infinite field $\mathbb F$,
   $$
   B_{\mathbb F}(T\times V)=B_{\mathbb F}(T)+B_{\mathbb F}(V).
   $$
   Additivity for products of such cycles holds over every field. The single-letter value $B_{\mathbb F}(T)$ is independent of the field and equals
   $$
   \sup_{P,w}\sum_{x,y}P(x)T(y\mid x)\log_2\frac{w_{xy}}{P(x)},
   \qquad
   w_{xy}\ge0,\quad w_{y,y}+w_{y-1,y}\le1,\quad
   \sum_x\max(w_{x,x},w_{x,x+1})\le q-1.
   $$
   The supremum may use strictly positive priors and weights on the support. In particular, for equal crossover $\epsilon$ in all rows, every normalized blocked rank bound is exactly
   $$
   \begin{cases}
   (1-\delta)\log_2(q-1), & 0<\delta\le 1/q,\\
   \log_2 q-h_2(\delta), & 1/q\le\delta\le1/2,
   \end{cases}
   \qquad \delta=\min(\epsilon,1-\epsilon).
   $$
   Allowing mixed fields or first refining a product of such cycles with labels $(y,\ell)$ cannot lower its normalized rank bound.

## Details

### Rank flags and weighted rank inequalities

A split is a collection $K(j,y\mid x)\ge0$ summing over $j$ to $W(y\mid x)$. Flag $j$ has a fitting matrix $A_j$ that is zero off the support of $W$ and nonzero wherever $K(j,y\mid x)>0$. Discard unused flags and put $r_j=\operatorname{rank}A_j$. The objective minimized over splits and matrices is
$$
B_{\mathbb F}(W)=\inf_{K,A}\max_P\left[I_P(X;J)+\sum_j P_J(j)\log_2 r_j\right].
\tag{1}
$$
The earlier rank-flag converse proves $c(W)\le B_{\mathbb F}(W)$. For a strict erasures-only code, condition on the flag sequence and choose one correctly decoded compatible output for every message that can succeed with these flags. The tensor fitting matrix restricted to the selected rows and columns is diagonal with nonzero diagonal. Hence the number of such messages is at most the product of the flag ranks. Replacing the flags by an independent reference law $Q$ in this count and changing measure back gives the strong converse above $\max_x[D(P_{J\mid x}\|Q)+\sum_j P_{J\mid x}(j)\log_2 r_j]$. Taking $Q$ to be the flag law of a maximizing prior in (1) gives the bound in (1), by the information-radius identity with the added linear cost. Tensor products of splits and matrices give $B_{\mathbb F}(W\times V)\le B_{\mathbb F}(W)+B_{\mathbb F}(V)$.

For a support $S$, call a weight array $w\ge0$ feasible over $\mathbb F$ if every matrix $A$ supported in $S$ satisfies
$$
\sum_x\max_{y:A_{xy}\ne0}w_{xy}\le\operatorname{rank}A,
\tag{2}
$$
where an empty maximum is zero. For each $P$ positive on all inputs and $w$ positive on $S$, feasibility implies
$$
B_{\mathbb F}(W)\ \ge\ \sum_{x,y}P(x)W(y\mid x)\log_2\frac{w_{xy}}{P(x)}.
\tag{3}
$$
Indeed, condition the joint law $PK$ on flag $j$, let $a_x$ be its input marginal, and put $m_x=\max_{y:A_j(x,y)\ne0} w_{xy}$. The log-sum inequality bounds $\sum_x a_x\log_2(m_x/a_x)$ by $\log_2\sum_x m_x\le\log_2 r_j$. Subtracting the expected $\log_2 P(X)$ gives (3) after averaging flags. This lower bound also holds for mixed-field splits when (2) holds over every field.

For a fixed field, (3) is exact after taking the supremum over $P,w$. There are finitely many nonempty supports of fitting matrices. For every realizable pattern, fix a matrix of minimum rank with that pattern. Replacing matrices by these representatives and merging flags of the same pattern cannot increase (1), because data processing reduces $I_P(X;J)$. Now the space of splits is a compact product of simplices, with fixed ranks for the flags. The objective is continuous, concave in $P$, and convex in the split for fixed $P$. The finite-dimensional convex minimax theorem exchanges the minimum and maximum. The resulting minimum is continuous in $P$ by joint continuity on a compact set, so strictly positive priors suffice for its supremum.

For such a fixed $P$, let $f(z)$ be the optimal decomposition cost at any nonnegative array $z$ on $S$. Split $z$ into arrays $z_j$ supported on the patterns, write $b_{jx}=\sum_y z_j(x,y)$ and $b_j=\sum_x b_{jx}$, and minimize $\sum_{j,x}b_{jx}\log_2(r_j b_{jx}/(P(x)b_j))$. Terms at zero mass are zero. The function is finite, convex and positively homogeneous, by the perspective of relative entropy and the existence of the one-entry patterns. At the positive array $z_0=PW$, it has a subgradient $t$. Homogeneity gives $f(z_0)=\sum z_0t$ by testing positive scalar multiples of $z_0$. The supporting inequality $f(z)\ge\sum zt$ holds also for boundary $z$: apply it to $(1-\lambda)z_0+\lambda z$ with $0<\lambda<1$ and use convexity. Test the inequality on a unit-mass array supported in a single pattern. In each row choose a column maximizing $t_{xy}$ and distribute the row masses in proportion to $P(x)2^{\max_y t_{xy}}$. The cost of assigning this array to its one pattern then gives $\sum_x P(x)2^{\max_y t_{xy}}\le r_j$. Thus $w_{xy}=P(x)2^{t_{xy}}$ is feasible for all the minimum-rank representatives and hence for every fitting matrix. Its objective in (3) equals $f(PW)$. This proves exactness.

A fact used below is that feasibility is preserved when columns are copied and their supports shrink, with each weight copied from the corresponding original column. Given a fitting matrix on the copies, combine the copies of each original column using independent indeterminates as coefficients. Over the resulting rational function extension of the field, every nonzero incidence in a copy gives a nonzero incidence in the combined column. Rank cannot increase, and the rank of the original copied matrix is unchanged by the extension. For weight inequalities known over every field, (2) follows on the copies. Over a fixed infinite field the same argument works by choosing coefficients outside the zeros of the finitely many nonzero linear forms.

### 1. A gap on noisy odd cycles

Write $q=2m+1\ge5$. Consider a matrix $A$ in blocks indexed by $\mathbb Z_q\times\mathbb Z_q$, with off-diagonal blocks zero outside the cycle edges. Put $r=\operatorname{rank}A$ and $d_i=\operatorname{rank}A_{ii}$. Factor $A$ through an $r$-dimensional space. In each column block choose $d_i$ columns whose restrictions to row block $i$ are independent. Their images in the factor space span a subspace $U_i$ of dimension $d_i$. The projection map to row block $i$ is injective on $U_i$ and kills $U_j$ whenever $j$ is nonadjacent to $i$ and $j\ne i$.

For the edge $(i,i+1)$, the indices in $J_i=i+\{3,5,\ldots,2m-1\}$ are pairwise nonadjacent and nonadjacent to both $i$ and $i+1$. Applying the row-block maps for $J_i$ shows that the sum of $U_i+U_{i+1}$ and the spaces $U_j$ for $j\in J_i$ is direct. Consequently
$$
\dim(U_i\cap U_{i+1})\ \ge\ d_i+d_{i+1}+\sum_{j\in J_i}d_j-r.
$$
The two subspaces $U_i\cap U_{i-1}$ and $U_i\cap U_{i+1}$ intersect trivially, since $U_{i-1}\cap U_{i+1}=0$. Write $s$ for the sum of the $q$ adjacent intersection dimensions. Each index occurs exactly $m-1$ times among the sets $J_i$. Summing the inequalities gives $(m+1)\sum_i d_i-qr\le s\le\sum_i d_i/2$, hence
$$
\frac12\sum_i \operatorname{rank} A_{ii}\le \operatorname{rank} A.
\tag{4}
$$
On matrices with equally sized identity diagonal blocks this recovers the fractional Haemers lower bound $q/2$. The argument adapts the equal-size calculation in the [odd-cycle rank preprint](../../paper/haemers-quantum-functional-barrier/main.tex). The arbitrary sizes $d_i$ are needed here because a flag can use any subset of the support.

Define $D_{xy}=\frac12\mathbf1_{\{x=y\}}$ on the closed-neighborhood support of $C_q$ and $L_{xy}=1/q$ on that support. Each weight can be tensored with a weight feasible over every field on another support. For $D$, the sum of row maxima in (2) is at most $\frac12\sum_i\operatorname{rank}A_{ii}$ by applying feasibility to each diagonal block. For $L$, fix the first input index $i$. Concatenate all blocks in that row block, combining columns with the same second output index by the indeterminate argument. Feasibility in the second coordinate bounds the sum of its row maxima by the rank of the row block, which is at most $\operatorname{rank}A$. Averaging over $i$ proves the assertion for $L$.

Feasibility is convex, since the maximum of a convex combination is at most the same combination of maxima. Thus $w=(1-\eta)D+\eta L$ has feasible tensor powers for all $0<\eta\le1$. The column-copy argument also gives feasibility on every labeled refinement of the blocked output. With uniform prior on $\mathbb Z_q^n$, (3) yields
$$
\frac{B_{\mathbb F}(W_{\epsilon,q}^{\otimes n})}{n}
\ \ge\ (1-\epsilon)\log_2\big[(1-\eta)(q/2)+\eta\big]+\epsilon\log_2\eta.
$$
Take $\eta=q\epsilon/(q-2)$ to obtain the lower bound in Claim 1. It applies unchanged to refined outputs, since under the uniform prior the expectation of the copied log weight is preserved by refinement. For an upper bound on the optimized method, use one rank-one flag per cycle edge, with a fitting matrix equal to one on that edge's two-by-two vertex rectangle. Assign each shift to its edge and split each diagonal event equally between its two incident edges. The flag is uniform on its two possibilities for each input. Hence $I_P(X;J)\le\log_2 q-1$ for every prior, and $B_{\mathbb F}(W_{\epsilon,q})\le\log_2(q/2)$. Tensoring proves the asserted limiting value of the normalized rank bounds.

For the operational upper bound, condition on the set of $k$ shifted coordinates, independently selected with probability $\epsilon$ each. Fix the shifted coordinates' output word. Among messages compatible with this fixed word, keep those decoded correctly at their output obtained by no shift on the other coordinates. Their projected input words on those other coordinates are distinct and pairwise nonadjacent in $C_q^{\boxtimes(n-k)}$. Otherwise one kept message could also produce the full output decoded to another. Their number is at most $\Theta(C_q)^{n-k}$ by the definition of graph Shannon capacity, including the empty projection where the bound is one. Under a reference law with the shifted output uniform independently of the message, the probability of success restricted to compatible rows is at most $\Theta(C_q)^{n-k}/M$ for $M$ uniform messages. The actual output on a shifted position is equiprobable on two outputs, so the likelihood ratio on the restricted event is $(q/2)^k$. Thus the conditional success probability is at most $\Theta(C_q)^{n-k}(q/2)^k/M$. Concentration of the binomial number of shifts proves exponential decay of average success above the claimed upper bound. Vanishing maximal erasure in the frozen statement implies average success tending to one.

For the operational limit from below, take an independent set in $C_q^{\boxtimes t}$ and use it as a block alphabet. Accept each unchanged output as the corresponding block input and otherwise erase. Each accepted output is compatible with precisely its own block input, and the reveal probability is $(1-\epsilon)^t$. Erasure-channel coding achieves $(1-\epsilon)^t\log_2\alpha(C_q^{\boxtimes t})/t$ bits per original use. Let $\epsilon\downarrow0$ at fixed $t$, then take the supremum over $t$. Lovász's odd-cycle theta bound gives $\Theta(C_q)\le q\cos(\pi/q)/(1+\cos(\pi/q))<q/2$ [3, Corollary 5]. In particular, $\Theta(C_5)=\sqrt 5$. Closed neighborhoods in the pentagon intersect pairwise, so every pair of input words shares a positive-probability output and ordinary zero-error capacity is zero. At $\epsilon=1/100$ the gap is greater than $7/100$ by the exact integer comparison
$$
99^{198}2^2 > 2^{14}40^{198}60^2 5^{101}.
\tag{5}
$$
This is the exponentiated difference between the two bounds after multiplication by 200.

### 2. Cyclic typewriters

For the cycle support, (2) implies the column constraints in Claim 2 by testing the matrix supported on a whole single column with rank one. The full-support matrix $I-S$ for the forward cyclic shift $S$ has rank $q-1$ over every field, because its kernel consists of the constant vectors. This gives the remaining constraint.

For the converse, let $m_i=\max(w_{i,i},w_{i,i+1})$. The constraints permit a probability distribution $p$ with $p_i\le1-m_i$, since $m_i\le1$ and $\sum_i(1-m_i)\ge1$. Sample one omitted row $i$ with law $p$. For each column $y$, assign it to its row $y$ with unconditional probability $w_{y,y}$ or to row $y-1$ with unconditional probability $w_{y-1,y}$, or leave it unassigned. The omitted row is never an owner. To see feasibility, for that column put $a=y$ and $b=y-1$. First fill the desired mass for $a$ up to $p_b$ on the event of omitting $b$, and fill the mass for $b$ up to $p_a$ on the event of omitting $a$. The remaining requirements fit within the event of omitting neither, of mass $1-p_a-p_b$. If both residual requirements are positive, use the column-sum constraint. If just one is positive, use $w_{a,y}\le1-p_a$ or $w_{b,y}\le1-p_b$. Sample column assignments jointly conditional on the omitted row, for example independently conditional on that row.

In each realization, impose the order constraint that a retained row compatible with someone else's assigned output must precede that output's owner. Each such constraint uses a neighboring pair of cycle rows. There is at most one constraint between any pair, since two rows share at most one output when $q\ge3$. Removing the omitted row leaves a path, so these constraints admit a topological ordering. For a matrix supported on the cycle, choose one maximizing output of positive entry per nonzero row. Keep a row when it owns that output in the random assignment. The chosen columns of kept rows are distinct, and the resulting submatrix in the topological ordering is triangular with nonzero diagonal. Its expected rank lower bound gives (2).

For the product with an arbitrary support $S_V$ over a fixed field, choose one maximizing pair of output indices per nonzero row of a fitting matrix. Apply the random assignment to the first coordinates. Retain for each first input index $i$ those rows whose chosen first output now belongs to $i$. Group the retained rows by their first input indices and the selected columns by their owners. In the same ordering the selected matrix is block triangular. In each diagonal block, combine columns with the same second output index so that every chosen nonzero entry survives in the corresponding combined column.

Over an infinite field the finitely many nonzero linear forms in the combining coefficients can be kept nonzero simultaneously. Each diagonal block then has rank at least the sum of the second-coordinate weights of its retained rows, using (2) for $V$. For a block triangular matrix, rank is at least the sum of diagonal block ranks: choose one nonsingular square minor of maximal size from each diagonal block and take their block triangular union. Taking expectations gives (2) for the product weight. With product priors the objective in (3) adds, and exactness of (3) and the upper bound from product splits give equality for $T\times V$ over every infinite field. If the second support is itself a product of cycles, the feasible weights obtained on the individual factors are feasible over every field. Sample independent assignments in all coordinates. The selected product submatrix is triangular in lexicographic order, because a competing row in a selected column must precede or equal its owner in each coordinate. This proves feasibility of the product weights over every field, without any column merging. It also gives the lower bound on mixed-field splits and labeled refinements, using the extension argument.

For the symmetric formula, by reversing the cycle and relabeling the outputs take $\delta=\epsilon\le1/2$. For the uniform prior use weights $d=\min(1-\delta,(q-1)/q)$ on the diagonal and $1-d$ on the shifts. The two constraints hold and (3) gives the displayed formula. For $\delta\ge1/q$, use rank-one output flags to upper-bound by the Shannon capacity $\log_2 q-h_2(\delta)$. For $\delta\le1/q$, allocate mass $1-q\delta$ on each diagonal to the full-support rank-$(q-1)$ flag and report the output on the residual branch, giving mass $(q-1)\delta$ on a residual diagonal and $\delta$ on a residual shift. Set the reference mass to $1-q\delta$ on the rank flag and to $\delta$ on each residual output. On every input row the effective ratio $r_jP_{J\mid x}(j)/Q(j)$ is $q-1$ for the rank flag and residual diagonal, and one for the shift. Its expected logarithm is $(1-\delta)\log_2(q-1)$, proving the matching upper bound. At $\delta=1/q$ omit the unused rank flag.

## Verification

The arguments are mathematical proofs, with an exact-arithmetic replay of the rational gap comparison and finite checks of the matrix and column-assignment steps. Run from the repository root:

~~~sh
python3 -B attempts/zero-undetected-error-capacity/code/check-rank-flag-obstruction.py
~~~

The replay passed 100,332 exact checks. These comprised one integer gap comparison, 9,468 ownership-order checks, 88,031 rational column-allocation checks, 1,164 odd-cycle block-rank checks, 768 pentagon tensor-rank checks, and 900 symmetric-split checks. The rank checks use exact elimination over prime fields and include seeded finite samples. The proof establishes the general statements independently of the sampled instances. The 153-problem catalog, 169 frozen statement hashes, and site build passed. The partial results await independent review and have no Lean formalization. They apply to the operational coding definition paired with the frozen statement. The general computability question remains open.

## Dead ends

The computable sequence of upper bounds obtained by blocking the real rank-flag converse does not converge to capacity on every rational channel, by Claim 1. A bound on the best flag cost at each blocklength cannot repair this, since the displayed lower bound holds even with arbitrary supported flag matrices. Another attempted route used the low-noise limit to reverse the transfer to Sperner capacity. As in [2026-12-03-codex-attack-zero-undetected.md](2026-12-03-codex-attack-zero-undetected.md), the lower approximation from finite Sperner codes depends on a near-optimal code length. The pentagon proof uses an explicit code of length two and leaves the effective approximation question for general supports open.

## References and novelty check

I read the published versions of [1–3] and the author version of [4], including its block-rank proof of multiplicativity. Searches included “zero-undetected-error capacity cyclic triangle blocked rank converse,” “zero-undetected-error capacity Haemers bound pentagon,” and “fractional Haemers multiplicativity fitting matrices.” The published rank argument for the cyclic triangle [2] supplies a one-bit upper bound. The December 2 and December 6 attempts strengthen it and compute the optimized one-letter rank bound for equal crossover on the triangle. The fractional Haemers argument [4] concerns graph fitting matrices. The operational upper bound improves the earlier [linear low-noise bound](2026-12-02-codex-cat.md) by $\epsilon$ bits per use on each of these odd-cycle channels. The low-noise limit itself agrees with [1]. The new steps here concern the cost of all rank-flag splits on a stochastic channel, including after blocking, and characterize the weighted constraints for row-dependent crossovers on a cycle. I found neither the noisy separation in Claim 1 nor the cycle tensorization in these sources.

- [1] C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The zero-undetected-error capacity approaches the Sperner capacity,” *IEEE Trans. Inf. Theory*, vol. 60, no. 7, pp. 3825–3833, 2014. [Published paper](https://www.isiweb.ee.ethz.ch/papers/docu/buch-alap-2014-1.pdf).
- [2] C. Bunte, A. Lapidoth, and A. Samorodnitsky, “The zero-undetected-error capacity of the low-noise cyclic triangle channel,” *Proc. IEEE ISIT*, pp. 91–95, 2013. [Published proceedings](https://www.isiweb.ee.ethz.ch/papers/docu/buch-alap-2013-3.pdf).
- [3] L. Lovász, “On the Shannon capacity of a graph,” *IEEE Trans. Inf. Theory*, vol. 25, no. 1, pp. 1–7, 1979. [Published paper](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf).
- [4] B. Bukh and C. Cox, “On a fractional version of Haemers’ bound,” *IEEE Trans. Inf. Theory*, vol. 65, no. 6, pp. 3340–3348, 2019. [Author version](https://arxiv.org/abs/1802.00476).
- Earlier attempts on [semicomputability and finite LM bounds](2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md), [Fourier witnesses](2026-12-01-codex-typewriter-fourier.md), [compatibility and continuity](2026-12-02-codex-cat.md), [output couplings](2026-12-02-codex-open-entropy.md), [the rank-mixture converse](2026-12-02-codex-scheduled.md), [first improving Forney blocks](2026-12-03-codex-attack-zero-undetected.md), [product channels and output refinements](2026-12-03-codex-scheduled.md), and [optimized rank flags](2026-12-06-codex-scheduled.md).
