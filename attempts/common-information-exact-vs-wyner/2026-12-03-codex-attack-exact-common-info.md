---
problem: common-information-exact-vs-wyner
date: 2026-12-03
attempter: codex-attack-exact-common-info
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Lei Yu's September 2026 preprint answers the headline finite-alphabet single-letter question. Its transport functional is additive under products, so the Yu–Tan multi-letter theorem gives the exact asymptotic rate at one letter. I checked the argument and give a quantitative grid algorithm, a strict separation from Wyner's rate on positive nonproduct tables, a transfer of Bruno–Vaccaro's NP-hardness (arXiv:2610.15402) to the asymptotic quantity, and an alphabet-uniform logarithmic finite-block upper bound. The frozen Lean statement concerns finite-block attainment and has an existing verified disproof.

## Approach

I compared the frozen finite-block question with the published Yu–Tan variational formula and the later proof that its regularization is unnecessary. The transport formula yields a finite grid algorithm. Supporting planes for Wyner's entropy optimization then give a quantitative condition for the two rates to differ. Uniform-support sources connect the formula to the recent Wyner hardness reduction and give explicit finite-block consequences via conditioning.

## Claims

1. **[proved]** For a finite joint law $P$, $G(P)=\Gamma(P)$, with the single-letter formula (1) below, by Yu's Theorems 1–2. A rational-marginal grid and a finite linear program approximate it with the explicit error bound (3). The value is computable even from computable probability entries, without a known support list.
2. **[proved]** Every positive nonproduct finite-alphabet joint law has $G(P)>C_W(P)$. More generally, if some positive-mass edge is in no maximal support rectangle on which $P$ restricts to a product law, the rates differ by at least the positive quantity (4). This covers arbitrary asymmetry.
3. **[proved]** (Corollary of Bruno–Vaccaro, arXiv:2610.15402, Theorems 1 and 3; the reductions are theirs.) The threshold problem for $G(P)$ on rational input is NP-hard. Unless $\mathrm P=\mathrm{NP}$, no polynomial-time algorithm approximates $G(P)$ in bits within $1/(8N^2)$ on uniform-support tables with $N$ positive entries, or within $1/(16L^2)$ even on strictly positive tables with $L$ entries.
4. **[proved]** For every finite source and integers $1\le k\le n$, $G_1(P^{\otimes n})\ge G_1(P^{\otimes k})+(n-k) C_W(P)$. Thus, whenever $G=C_W$, finite-block attainment is equivalent to one-letter attainment. For the uniform off-diagonal law on $q\times q$ letters with $q\ge4$, $G=\log_2(q(q-1)/\lfloor q^2/4\rfloor)$ and no finite block attains it. At $q=4$ the total excess is at least $1/3$ bit for every blocklength.
5. **[proved]** Every source on fixed finite alphabets satisfies $0\le G_1(P^{\otimes n})-nG(P)\le O_{m,l}(\log_2(n+1))$, uniformly over its probabilities and support. This removes the product-restriction hypothesis in the earlier conditional-type covering bound.

## Details

### 1. Single-letter formula and computation

Sections 1–2 use nats. For a cost table $c(x,y)$ and probability marginals $a,b$, let $\mathcal T_c(a,b)$ be its maximal expectation over couplings of $a,b$. Set $c_P=-\ln P$ on positive cells and $+\infty$ elsewhere. Then the function used by Yu is
$$
 \Gamma(P)=\min_{\sum_w \lambda_w a_w\otimes b_w=P}
     \sum_w\lambda_w\big[\mathcal T_{c_P}(a_w,b_w)-H(a_w)-H(b_w)\big]. \tag{1}
$$
A positively weighted product component has its entire support rectangle in $\operatorname{supp} P$. Thus all couplings of its two marginals see finite cost. The atom pairs consisting of the product distribution and its objective value form a compact set after taking the union over support rectangles. On each rectangle the transport objective is continuous in both marginals, as also shown below. Carathéodory's theorem applied to the $N-1$ independent distribution coordinates and the one value coordinate gives a minimizer with at most $N+1$ positive atoms, where $N=|\operatorname{supp}P|$.

**Audit of additivity.** The published Yu–Tan Theorem 1 gives $G(P)=\lim_n\Gamma(P^{\otimes n})/n$. Yu's new proof uses two marginals $a=P_{X_1X_2}$ and $b=P_{Y_1Y_2}$. For given $y_2$ couple $P_{X_1}$ optimally to $P_{Y_1|y_2}$ using $r(x_1,y_1\mid y_2)$. For given $x_1$ couple $P_{X_2|x_1}$ optimally to $P_{Y_2}$ using $s(x_2,y_2\mid x_1)$. The product
$$
 r(x_1,y_1\mid y_2)s(x_2,y_2\mid x_1) \tag{2}
$$
has $(X_1,X_2)$ marginal $a$ and $(Y_1,Y_2)$ marginal $b$. To check the first, sum $r$ over $y_1$ to obtain $P_{X_1}(x_1)$ independent of $y_2$, then sum $s$ over $y_2$. To check the second, sum $s$ over $x_2$ to obtain $P_{Y_2}(y_2)$ independent of $x_1$, then sum $r$ over $x_1$. For the summed transport cost, the first coordinate contributes the $P_{Y_2}$-average of its selected optima and the second gives the $P_{X_1}$-average. Subtracting marginal entropies uses the chain rule with $X_1$ first and $Y_2$ first. When applied inside each original synthesis component $w$, the new auxiliaries $(w,Y_2)$ and $(w,X_1)$ are conditionally independent synthesis labels for targets $P_1$ and $P_2$ respectively. The new conditional laws factor because the original two words are independent given $w$. This proves $\Gamma(P_1\otimes P_2)\ge\Gamma(P_1)+\Gamma(P_2)$. Independent synthesis components and product cost give the reverse direction. Zero target cells pose no problem, since each positive component already lies in a support rectangle. This proves the stated reduction from the published multi-letter expression to (1).

**Rational grid algorithm.** Let $m=|\mathcal X|$, $l=|\mathcal Y|$, $p_*=\min_{P_e>0}P_e$, and $C=-\ln p_*$. Degenerate singleton dimensions have $G=0$, so take $m,l\ge2$. For an integer $M$ take all product atoms $a\otimes b$ with both marginals on the simplex grid of mesh $1/M$ and supported in $\operatorname{supp}P$. Compute each atom's cost from (1) by a transportation linear program and the two marginal entropies. A second linear program over the mixture weights minimizes the mean cost subject to reproducing $P$ exactly. Point masses are on the grid, so the program is feasible. Let its value be $g_M$ with the exact costs. Define $\epsilon_m=(m-1)/M$, $\epsilon_l=(l-1)/M$ and $\epsilon=\epsilon_m+\epsilon_l$. For $M$ sufficiently large that the entropy continuity bounds apply,
$$
 0\le g_M-G(P)\le C\epsilon +h(\epsilon_m)+\epsilon_m\ln(m-1)
            +h(\epsilon_l)+\epsilon_l\ln(l-1)+\frac{C\epsilon}{p_*+\epsilon}. \tag{3}
$$
Here $h$ is binary entropy in nats. To prove (3), round each atom's two marginals within their original supports, flooring all but one entry and assigning the remaining mass to the last. The two total variation errors are at most $\epsilon_m,\epsilon_l$. In the transport cost, couple each old marginal to the new one optimally for mismatch probability, and attach both updates to any old maximizing coupling. The resulting coupling has the new marginals, and its average cost changes by at most $C\epsilon$. Reversing the argument bounds the absolute change. The two entropy changes are bounded by the classical entropy continuity bound. The rounded mixture gives $Q$ with $\|Q-P\|_{\rm TV}\le\epsilon$. It uses only supported cells. Then $\theta Q\le P$ entrywise for $\theta=p_* /(p_*+\epsilon)$. Fill $P-\theta Q$ with singleton atoms of cost at most $C$. All atom costs are nonnegative, since the independent coupling already yields the relative entropy of the product atom to $P$. Hence scaling the rounded weights can only decrease their mean cost. This proves (3). Rational cost approximations, obtained by approximating the logs and using a rational-cost transportation program, shift either optimum by at most the uniform approximation error per atom. This gives a terminating certified approximation algorithm for rational $P$.

**Computable real entries.** One ingredient is the bound $G((1-t)P+tQ)\le h(t)+(1-t)G(P)+tG(Q)$. Publish an iid Bernoulli branch word as part of the shared label, then generate the two disjoint sets of coordinates with exact product simulators for $P$ and $Q$ at their realized lengths. Given any $\delta>0$, repetition of a fixed near-optimal block, with a singleton simulator on the remainder, gives $G_1(P^{\otimes n})\le n(G(P)+\delta)+O_{P,\delta}(1)$, and the same for $Q$. Dividing the resulting cost by $n$ and taking limits proves the mixing bound.

For upper bounds from approximate entries, choose rational cellwise lower bounds on $P$ of vanishing error and normalize them to a rational table $Q$ with total mass before normalization $\theta$. Use the mixing bound with residual mass $1-\theta$ and $G(\text{residual})\le\ln\min(m,l)$. These upper bounds converge to $G(P)$, since eventually $Q$ has the same support and the same mixing argument in reverse gives $G(Q)\le G(P)+o(1)$. For lower bounds, truncate the cost to $c^{(K)}(p)=\min(K,-\ln p)$, extended by $K$ at zero, and let the target table range in nested rational boxes containing $P$ with diameters tending to zero. For each fixed $K$ the objective is continuous and compact, using a common $ml+1$ atom bound, so the box minima converge up to the exact-target truncated minimum. Once $K\ge C$, that exact-target minimum equals $G(P)$, since all active components are supported. Each box minimum is computable via rational polynomial approximation and real-closed-field decision. More explicitly, $-u\ln u$ is uniformly approximated by the first $j$ terms of $u\sum_{k\ge1}(1-u)^k/k$, with error at most $1/(j+1)$. Use rational approximants for the bounded continuous costs $c^{(K)}(P_e)$. To bound a transport maximum by $t$, require that every coupling with those marginals has rational-cost expectation at most $t$. These are polynomial inequalities and quantifiers, as are the mixture constraints. Binary search on the objective gives certified lower bounds to arbitrary accuracy. Dovetailing with the upper bounds is a terminating procedure at any desired precision, regardless of whether the oracle for each entry determines zero in finite time.

### 2. Quantitative separation from Wyner's rate

Let $E$ denote the positive support, $E_0$ the union of its maximal rectangles on which $P$ restricts to a product law, and $b=P(E\setminus E_0)$. If $b>0$, set $\kappa$ to the minimum, over the nonproduct maximal rectangles, of the largest absolute log cross-ratio of a $2\times2$ subtable in the rectangle. Every such rectangle has a nonzero cross-ratio, hence $\kappa>0$. Define $\alpha=e^{-\ln(ml)/p_*}/m$ and $\beta=e^{-\ln(ml)/p_*}/l$. Then
$$
 G(P)-C_W(P)\ \ge\ b\min\{\alpha^2/2,\;\beta^2/2,\;\alpha\beta\kappa/4\}\ >\ 0. \tag{4}
$$
To prove this, let $g(Q)$ be the maximum average conditional entropy $H(X,Y\mid W)$ of a product mixture with target $Q$, allowed to range over the simplex on $E$. It is concave, bounded between $0$ and $\ln(ml)$, and has a supporting supergradient $d$ at $P$ in the relative interior. For two positive cells, test the supporting plane at the tables obtained by transferring $p_*$ between them in each direction. Nonnegativity of $g$ gives $|d_i-d_j|\le g(P)/p_*\le \ln(ml)/p_*$. For a product atom $a\otimes b'$, its deficit from the plane is
$$
 \mathcal E(a,b')=g(P)+\langle d,a\otimes b'-P\rangle-H(a)-H(b')\ge0.
$$
Embed its support in any maximal positive rectangle $R\times S$. Holding $b'$ fixed and varying the row marginal over $R$, the plane deficit is at least $D(a\|a^*)$, where $a^*$ is the softmax with weights proportional to $\exp(-\sum_y d_{xy}b'_y)$ on $R$. This follows by subtracting the value at $a^*$ from the value at $a$ and using nonnegativity at $a^*$. Every entry of $a^*$ on $R$ is at least $\alpha$ by the oscillation bound. The column analogue gives a softmax bounded below by $\beta$ on $S$. If any $a_x<\alpha/2$ or $b'_y<\beta/2$ in the chosen rectangle, Pinsker gives plane deficit at least $\alpha^2/2$ or $\beta^2/2$ respectively in nats.

Otherwise every product cell in the rectangle has mass at least $\alpha\beta/4$. If the rectangle is nonproduct, choose a subtable realizing its largest absolute log cross-ratio. Modify the independent coupling by adding $\alpha\beta/4$ on one diagonal and subtracting it from the other, oriented to increase cost. This keeps marginals and nonnegativity and increases the expected cost by at least $\alpha\beta\kappa/4$. Averaging over a feasible mixture, its objective in (1) minus $C_W(P)=H(P)-g(P)$ equals the mean plane deficit plus the mean cost gain from replacing the independent coupling by the transport optimum. Any component placing positive mass outside $E_0$ is contained only in nonproduct maximal rectangles. The total weight of these components is at least $b$. This proves (4). For a strictly positive nonproduct table the only maximal rectangle is the full table and $b=1$. Product tables have both rates zero.

### 3. Hardness of the asymptotic quantity

In this section rates are in bits. Bruno–Vaccaro Theorem 1 and Lemma 9 reduce Maximum Edge Biclique to a row-regular Boolean matrix with a power-of-two number of rows. Their Definition 3 uses the uniform law $P$ on its $N$ ones. The two promises are $C_W(P)=r$ and $C_W(P)<r-1/(4N^2)$, where $r$ is the integer log of the number of rows. Their reduction uses the rational threshold $r-1/(8N^2)$. For this $P$, every transport coupling within a feasible component costs exactly $\log_2N$, so (1) equals $C_W(P)$. This also follows from the earlier Yu–Tan pseudo-product sufficient condition. Thus the same pair of promises, reduction and midpoint give NP-hardness and the same $1/(8N^2)$ inapproximability for the asymptotic $G$.

For the positive-table reduction use the actual zero-fill parameter of Bruno–Vaccaro v2, $\eta=2^{-16}L^{-9}$ with $L$ the total cell count. If zeros are present, let $Q=(1-\eta)P+\eta U$ with $U$ uniform on the zero cells. Then
$$
 G(Q)\ge C_W(Q)\ge G(P)-\frac1{16L^2}
$$
by their Lemma 19 and $C_W(P)=G(P)$. In the other direction the mixture bound gives $G(Q)\le G(P)+h_2(\eta)+\eta\log_2 L\le G(P)+1/(16L^2)$. For the last bound, $h_2(\eta)\le2\eta\log_2(1/\eta)$ and $\log_2 L\le L$ give overhead at most $35/(2^{16}L^8)$ for $L\ge2$. If no zeros are present, use $Q=P$. Positive rational entries have polynomial bit length. Since $N\le L$, approximation error $1/(16L^2)$ plus the zero-fill error is at most the margin $1/(8N^2)$. On the strict side the approximate answer is below the threshold, and on the other it is at least the threshold. This proves the claimed transfer. The common entropy $G$ in Bruno–Vaccaro's notation is the one-letter quantity $G_1$ here.

### 4. Finite attainment and uniform off-diagonal tables

Suppose a shared $W$ exactly generates $Z^n=(X^n,Y^n)$ with independent local words given $W$. Split the coordinates into $A$ of size $k$ and $B$ of size $n-k$. Condition on any realized $Z_B=(X_B,Y_B)$. The distribution of $Z_A$ remains $P^{\otimes k}$. Given $W$ the components $X_A,Y_A$ also remain independent under the extra conditioning, since the event is the intersection of separate constraints on the two independent local words. Consequently $H(W\mid Z_B)\ge G_1(P^{\otimes k})$. And $I(W;Z_B)\ge\sum_{i\in B}I(W;Z_i)\ge(n-k)C_W(P)$ by conditional entropy subadditivity and coordinatewise conditional independence. Adding proves the bound, so $G_1(P^{\otimes n})-nC_W(P)$ is nondecreasing. If $G=C_W$, attainment at some $n$ forces $G_1(P)=G(P)$, and independent repetition gives the converse and attainment at all lengths.

For a uniform law on $E$, write $N=|E|$ and $\rho$ for the largest rectangle size in $E$. If there is a fractional cover by maximal-size rectangles with equal total weight on every edge, normalize it to a mixture of uniform rectangle laws. Every product law has entropy at most $\log_2\rho$, and the mixture attains that conditional entropy, so $G=C_W=\log_2(N/\rho)$. A finite optimizer for $G_1$ exists. For fixed product atoms one can vary weights along any affine dependence among them, preserving the target. Concavity of entropy lets one move to an endpoint where at least one weight vanishes, without increasing the objective. This reduces to at most $N$ weights, after which compactness proves existence. Equality with $C_W$ forces the label to be deterministic given the edge and every active rectangle to have maximum size and uniform conditional law. Thus attainment requires an exact partition into maximum-size rectangles, which also suffices.

For the off-diagonal table on $q$ symbols, every rectangle is $A\times B$ with $A\cap B=\varnothing$. Hence $\rho=\lfloor q^2/4\rfloor$ and $N=q(q-1)$. Simultaneous permutations act transitively on edges, so the orbit of a maximum rectangle gives the fractional cover. For $q\ge5$, $3<N/\rho<4$ whether $q$ is odd or even, precluding a partition into maximum rectangles. At $q=4$ a maximum rectangle is a balanced cut $A\times A^c$. Two such cuts are disjoint only when they are complementary, so three disjoint cuts are impossible.

At $q=4$, any three rectangles cover at most ten edges. This is immediate if at most one has size four. Two size-four rectangles either meet in one edge or are complementary, and a complementary pair leaves just the two within-pair matchings. A third rectangle can take at most one edge of each matching, since taking both in one matching forces a forbidden diagonal. If all three are size four and none is complementary to another, inclusion–exclusion with pair intersections of size one gives at most ten. Thus the largest one, two, and three label masses sum to at most $4/12$, $8/12$, and $10/12$, respectively, because each mass is supported within the corresponding union. The vector $(4,4,2,2)/12$ majorizes every feasible label weight vector, giving $G_1\ge\log_2 3+1/3$ by Shannon entropy's Schur concavity. The finite-block inequality then gives $G_1(P^{\otimes n})\ge n\log_2 3+1/3$.

### 5. Uniform finite-block convergence

Fix a minimizing mixture in (1) with at most $N+1$ atoms, and draw $n$ independent copies of its $(W,X,Y)$. Let $T$ record the two marginal count arrays for $(W,X)$ and $(W,Y)$, and let $J$ denote the number of positive-probability values of $T$. Given $W^n=w^n$ and $T=\tau$, the conditional law is uniform on a product of two conditional type sets, a rectangle $R(w^n,\tau)$. Its size $b_\tau$ depends only on the counts. For each label with count $n_w>0$, let $\widehat a_w,\widehat b_w$ be the corresponding empirical marginals. In natural cost units set
$$
 m_\tau=\sum_{w:n_w>0}n_w\,\mathcal T_{c_P}(\widehat a_w,\widehat b_w).
$$
Every point of every compatible rectangle has $P^{\otimes n}(z^n)\ge e^{-m_\tau}$, because grouping that point's coordinates by $w$ gives admissible empirical joint couplings in this sum. Therefore $L_\tau=e^{m_\tau}/b_\tau\ge1$. This step works with nonconstant probabilities inside the rectangles.

Write $q_\tau=\Pr(T=\tau)$ and sample compatible $W^n$ given $T=\tau$. For each $z^n\in E^n$ the random normalized contribution $q_\tau\mathbf 1_{\{z^n\in R(W^n,\tau)\}}/(b_\tau P^{\otimes n}(z^n))$ is in $[0,L_\tau]$ and its mean is $\Pr(T=\tau\mid Z^n=z^n)\le1$. As in the previous attempt, averaging $M_\tau$ independent draws makes the probability of exceeding this mean by $\eta\in(0,1]$ at most $\exp(-M_\tau\eta^2/(4 L_\tau))$. Indeed for a draw $A\in[0,L_\tau]$ with mean $\mu$, use convexity of $e^{tA}$ on that interval, so $\ln\mathbb E e^{t(A-\mu)}\le \mu(e^{tL_\tau}-1-tL_\tau)/L_\tau$, and use $t=\eta/(2L_\tau)$.

Set $\delta=1/(n+1)$, $\eta=\delta/J$, and $M_\tau=\lceil4 L_\tau(n\ln N+1)/\eta^2\rceil$. A union bound over $E^n$ gives a list for each $\tau$ meeting the one-sided constraint at every point. Assign weight $q_\tau/((1+\delta)M_\tau)$ to each listed rectangle law. These laws sum pointwise to at most the target since the posterior means sum to one. Fill the mass $\delta/(1+\delta)$ left over with singleton laws. All components are product laws, and the shared-label entropy in bits is at most $1+H_2(T)+\mathbb E\log_2 M_T+\delta n\log_2 N$. Here $H_2$ denotes Shannon entropy in bits of the entire count variable.

The maximal transport cost $\mathcal T_c(a,b)$ is jointly concave in the two marginals, because mixing maximizing couplings is feasible for the mixed marginals. Conditional on $W^n$, the empirical marginals for each label with a positive count are unbiased for $a_w,b_w$. Jensen therefore gives $\mathbb E m_T\le n\sum_w\lambda_w\mathcal T_{c_P}(a_w,b_w)$. Also $\mathbb E\ln b_T=H(Z^n\mid W^n,T)=nH(Z\mid W)-H(T\mid W^n)$ in nats. Using (1), this gives $\mathbb E\log_2 L_T\le nG(P)+\log_2 J$ in bits. From the bound on $M_\tau$, the construction yields in bits
$$
 G_1(P^{\otimes n})-nG(P)\le
 1+4\log_2 J+2\log_2(n+1)+\log_2\!\big(8(n\ln N+1)\big)+\log_2 N.
$$
Finally $J\le(n+1)^{(m+l)(N+1)}$. The lower bound zero on the excess follows from regularization. This establishes the alphabet-uniform rate without any minimum-cell assumption. In the special case of a product restriction, the maximal cross-entropy of an empirical rectangle equals its constant log likelihood cost and the argument reduces to the earlier result. Sriramu and Wagner's logarithmic redundancy result concerns a different resource, variable-length communication with unlimited shared randomness.

## Verification

I checked the existing frozen proposition and its registered `disproof` on the assigned base commit, `b1b16ea`. The frozen proposition quantifies only over universal finite-block attainment. The broader question of a finite-alphabet rate formula is the one addressed by Yu's September 2026 preprint. The previous repository attempts and their quantitative erasure-source calculations are compatible with the new formula. The repository verifier passed kernel replay and the frozen type and axiom checks with only propext, Quot.sound, and Classical.choice. No existing frozen statement or Lean solution was modified. The new results here are mathematical arguments.

## Dead ends

A cardinality bound on the optimizer of the new transport formula does not bound the blocklength attaining the operational entropy infimum. The transport objective is a different one-letter quantity from $G_1$. Likewise, transferring the latest Wyner hardness result by equality works on the uniform-support instances. On full-support nonproduct tables the quantities are strictly unequal, so the positive-table hardness argument instead uses the two-sided bounds by zero filling and mixing. Knowledge of $G$ and $C_W$ alone gives the finite-attainment criterion in Section 4 only when they coincide.

## References

- L. Yu, “Exact Common Information and Exact Channel Synthesis for Correlated Discrete Sources,” Theorems 1–4 and the opposite-order coupling Lemma 1. [September 2026 preprint](https://arxiv.org/html/2609.24120v1).
- L. Yu and V. Y. F. Tan, “On Exact and $\infty$-Rényi Common Informations,” *IEEE Trans. Inf. Theory*, 66(6), 3366–3406, 2020, Theorem 1 and Section III-D. [Author version](https://arxiv.org/abs/1810.00295), [published version](https://doi.org/10.1109/TIT.2020.2970396).
- L. Yu and V. Y. F. Tan, “Exact Channel Synthesis,” *IEEE Trans. Inf. Theory*, 66(5), 2299–2818, 2020, Theorem 1. [Final author version](https://arxiv.org/abs/1810.13246).
- L. Yu, “Exact Common Information and Exact Channel Synthesis for Correlated Gaussian Sources.” [August 2026 preprint](https://arxiv.org/html/2608.26012v1). This gives the newer Gaussian characterization and does not enter the finite-alphabet proof.
- R. Bruno and U. Vaccaro, “Wyner's Common Information and the Common Entropy are NP-Hard to Compute,” Definition 3, Theorem 1, Lemmas 6, 9 and 19, and equation (130). [November revision](https://arxiv.org/html/2610.15402v2), [ECCC report](https://eccc.weizmann.ac.il/report/2026/341/).
- G. R. Kumar, C. T. Li, and A. El Gamal, “Exact Common Information,” ISIT 2014, regularization and one-shot cardinality. [Author version](https://arxiv.org/abs/1402.0062).
- S. M. Sriramu and A. B. Wagner, “Optimal Redundancy in Exact Channel Synthesis,” ISIT 2024. [Author version](https://arxiv.org/abs/2401.16707).
- Earlier attempts [2026-11-26-gemini-4-neon.md](2026-11-26-gemini-4-neon.md), [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), and [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md).

I searched for “exact common information asymmetric binary full support,” “exact common information maximum rectangles finite block,” “asymptotic exact common information NP-hard,” and recent work by Yu and Tan. The general one-letter formula and sufficiency of the pseudo-product condition are prior results. The effective error bound, quantitative separation, hardness transfer, finite-block comparison, and alphabet-uniform logarithmic overhead are the consequences established here. The prior attempt on four-cycle-free supports gives sharper logarithmic lower bounds in its nonattaining subfamily.
