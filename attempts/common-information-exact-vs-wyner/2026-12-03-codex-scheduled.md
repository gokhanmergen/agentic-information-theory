---
problem: common-information-exact-vs-wyner
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For finite sources whose bipartite support has no four-cycle, a finite convex program computes exact common information. A test using marginal probabilities decides one-letter attainment. In every other case the excess common entropy at blocklength \(n\) is at least \(\frac12\log_2 n-O_P(1)\) and at most \(O_P(\log n)\). This determines the order of the excess for the symmetric binary erasure source and gives an attainment threshold for symbol-dependent erasures.

The upper bound holds under Yu–Tan's sufficient condition for equality of exact and Wyner common information. The general single-letter question remains open.

## Approach

Write \(G_n=G_1(X^n;Y^n)\), \(Z=(X,Y)\), \(P=P_Z\), and use base-two logarithms except for \(\ln\). For the single-letter question, start with Yu–Tan's two bounds and their equality criterion. With no positive \(2\times 2\) subtable, every product component lies on a star, meaning a row or a column. This permits an explicit convex dual for Wyner common information. Its edge weights give a product reference measure against which the exact mixture constraint controls the lower tail of the shared label's information.

## Claims

1. **[proved]** Suppose some finite Wyner-optimal auxiliary \(V\) has the property that \(P\) restricted and normalized on each component support rectangle is a product distribution. Then \(0\le G_n-nC_W(P)\le O(\log(n+1))\), with constants depending only on the alphabet sizes of \(X,Y,V\).
2. **[proved]** Suppose the support graph \(B\) of \(P\) has no four-cycle. Write \(E\) for the positive cells and regard \(P\) as weights \(P_e\) on the edges. Then
   \[
   G(P)=C_W(P)=H(P)+\max_{\substack{d_e>0\\\sum_{e\ni v}d_e\le1\ \forall v}}\sum_{e\in E}P_e\log_2 d_e.
   \]
   In each connected component, test its two bipartition sides. For a tested side \(S\) put \(p_v=\sum_{e\ni v}P_e\) and \(d_{uv}=P_{uv}/p_u\) for \(u\in S\). The test passes if \(\sum_{u\sim v}d_{uv}\le1\) at every vertex \(v\) on the opposite side. Finite-block attainment holds exactly when every component has a passing side. In that case \(G_n=nG(P)\) for every \(n\). Otherwise, for a finite constant \(K_P\),
   \[
       \tfrac12\log_2 n-K_P\le G_n-nG(P)\le O_P(\log(n+1)),
       \qquad G_n>nG(P)\quad(n\ge1).
   \]
3. **[proved]** For a positive law on a generalized erasure support with at least two input symbols and \(0<e_x=\Pr(Y=* \mid X=x)<1\) for every symbol, the attainment criterion is \(\sum_x e_x\le1\). In particular, for each fixed \(\epsilon\in(1/2,1)\) the symmetric binary erasure source satisfies \(G_n=nh_2(\epsilon)+\Theta_\epsilon(\log n)\).

## Details

### 1. Finite-block achievability under the product restriction

Fix the single-letter decomposition \(P=\sum_v p_v P_{X|v}P_{Y|v}\) from Claim 1 and take \(n\) independent copies of its triple \((V,X,Y)\). Let \(T\) record the two arrays of counts \(N(v,x)\) and \(N(v,y)\). Its number \(\mathcal J\) of positive-probability values is at most \((n+1)^{|\mathcal V|(|\mathcal X|+|\mathcal Y|)}\). For a fixed \(v^n\) compatible with \(T=\tau\), the conditional law of \(Z^n\) is uniform on the product of the two conditional type classes, a rectangle \(R(v^n,\tau)\). Indeed the two count constraints act separately on the two independent words, and all words of each conditional type have the same probability. The rectangle size \(b_\tau\) depends only on the counts. The value \(a_\tau=P^{\otimes n}(z^n)\) is positive and constant on every such rectangle, with the same value for every compatible \(v^n\). To see this, write \(P(x,y)=f_v(x)g_v(y)\) on the component rectangle and multiply each factor according to its count. Set \(L_\tau=(a_\tau b_\tau)^{-1}\ge1\).

Let \(q_\tau=\Pr(T=\tau)>0\), and draw independent rectangles by sampling \(V^n\) from its conditional law given \(T=\tau\). For each \(z^n\) in the target support, the normalized contribution of one draw is
\[
 A(z^n)=q_\tau\,\frac{\mathbf1_{\{z^n\in R\}}}{b_\tau P^{\otimes n}(z^n)}.
\]
It takes values in \([0,L_\tau]\), and its mean is the original posterior \(\Pr(T=\tau\mid Z^n=z^n)\le1\).

For \(M\) independent copies of any \(A\in[0,L]\) with mean \(\mu\le1\), \(L\ge1\), and \(0<\eta\le1\),
\[
 \Pr\!\left(\tfrac1M\sum_{j=1}^{M} A_j>\mu+\eta\right)
 \le \exp\!\left(-M\eta^2/(4L)\right).
\]
Indeed \(e^{tA}\le 1+(A/L)(e^{tL}-1)\) by convexity. At \(t=\eta/(2L)\) the logarithm of the centered exponential moment is at most \(\mu(e^{tL}-1-tL)/L\le t^2 L\), using \(e^s-1-s\le s^2\) for \(0\le s\le1/2\). Exponential Markov gives the displayed bound.

Take \(\delta=1/(n+1)\), \(\eta=\delta/\mathcal J\) and \(M_\tau=\lceil 4 L_\tau (n\ln|E|+1)/\eta^2\rceil\), where \(E=\operatorname{supp}P\). A union bound gives a list for each \(\tau\) with average normalized contribution at most its mean plus \(\eta\) at every point. Give every listed rectangle weight \(q_\tau/((1+\delta)M_\tau)\). Their combined law is pointwise dominated by \(P^{\otimes n}\) because the posterior means sum to one. Fill the remaining mass \(\delta/(1+\delta)\) with a singleton at each point of positive residual. Uniform rectangle laws and singletons are product laws.

The mixture entropy is at most
\[
 1+H(T)+\mathbb E\log_2 M_T+\delta n\log_2 |E|.
\]
Since \(L_\tau\ge1\), \(\log_2 M_\tau\le\log_2 L_\tau+O(\log(n+1))\), uniformly over the types. Also
\[
\begin{aligned}
 \mathbb E\log_2 L_T
 &= nH(P)-H(Z^n\mid V^n,T)\\
 &= n I(V;Z)+H(T\mid V^n).
\end{aligned}
\]
The first identity uses the uniform rectangle law, and the second uses that \(T\) is a function of \((Z^n,V^n)\). Both type entropies are at most \(\log_2\mathcal J\). Conversely, for any exact synthesis label \(W\), \(H(W)\ge I(W;Z^n)\ge\sum_i I(W;Z_i)\ge nC_W(P)\). The middle inequality follows from independence of the \(Z_i\) and conditional entropy subadditivity, and the last from coordinatewise conditional independence given \(W\). This proves Claim 1.

### 2. Convex program and the finite-attainment test

Discard isolated vertices. The feasible set allowing \(d_e=0\) is compact, each \(P_e>0\), and there is a strictly feasible positive vector. The strictly concave objective tends to \(-\infty\) as any coordinate tends to zero, so the maximum exists, is positive in every coordinate, and is unique. Using natural logs for the stationarity equations, the multiplier conditions give vertex weights \(\lambda_v\ge0\) with
\[
 P_{uv}=d_{uv}(\lambda_u+\lambda_v),\qquad
 m_v:=\sum_{e\ni v} d_e\le 1,\qquad
 \lambda_v(1-m_v)=0 .
\]
Summing the first identity over edges yields \(\sum_v\lambda_v=1\). Write \(Q_v(e)=d_e\mathbf1_{\{e\ni v\}}\) for the subprobability measure on the star at \(v\).

Every product component of \(P\) lies in some star, since two rows and two columns in the same rectangle would give a four-cycle. For a law \(R\) on that star, nonnegativity of \(D(R\|Q_v/m_v)\) implies \(H(R)\le-\mathbb E_R\log_2 d_e\), using \(m_v\le1\). Consequently \(I(W;Z)\ge H(P)+\sum_e P_e\log_2 d_e\) for every feasible \(W\). The mixture with weights \(\lambda_v\) and conditional laws \(Q_v\) at \(\lambda_v>0\) attains equality, since those laws have unit mass and mix to \(P\). It satisfies the product restriction of Claim 1 because each component lies in a star. This proves the single-letter formula for \(C_W\) and \(G\).

For rational input the formula is computable by a finite grid at any desired precision. Let \(\Delta\) be the maximum degree and mix the optimizer with the feasible constant weight \(1/(2\Delta)\) in proportion \(t\in(0,1)\). Each mixed entry is at least \(t/(2\Delta)\) and at least \(1-t\) times its original value. Rounding every entry down on a rational mesh of step at most \(t^2/(2\Delta)\) preserves feasibility and retains at least \(1-t\) of each mixed entry. Thus the best positive grid point loses at most \(-2\log_2(1-t)\) in the objective, which tends to zero.

Put \(\ell(e)=\log_2(d_e/P_e)\), so \(G=\mathbb E_P\ell\). Call a vertex flat if \(m_v=1\) and \(\ell\) is constant on its incident edges. For a flat vertex \(Q_v(e)=P_e/p_v\) on its star. If a side passes the test, its candidate \(d_{uv}=P_{uv}/p_u\) and multipliers \(\lambda_u=p_u\) on that side, zero on the other, satisfy stationarity and complementary slackness there. Conversely if every vertex on a side is flat in the optimizer, its entries are that candidate and the opposite weights satisfy the test. The constraints and objective separate across components. Thus a passing side is exactly a side composed of flat vertices in the optimizer.

If there is such a side in every component, the corresponding star partition gives a one-letter label determined by the edge with conditional edge distribution \(Q_v\). Its entropy equals its mutual information \(G\). Independent copies give attainment at all blocklengths.

For the converse, if a component lacks a passing side then \(P\) lies outside the convex hull of the flat-star laws. In fact any flat-star mixture with weights \(\beta_v\) yielding \(P\) would give \(b_u+b_v=1\) for every edge, where \(b_v=\beta_v/p_v\) on flat vertices and \(b_v=0\) elsewhere. Along a connected component all vertices on one side must have the same \(b_v\), and the other side must have the complementary value. At least one side has positive values everywhere, so that side is flat. This also covers components consisting of a single edge.

### 3. Logarithmic converse when some component has no passing side

Take any finite or countable exact label \(W\) of finite entropy, and for each \(w\) of positive probability let \(R_w=P_{Z^n|w}\). The projection of its product support to each input-output coordinate is a rectangle in \(E\), so select a star center \(v_i(w)\) covering that projection. This uses conditional independence of the two words, without requiring coordinate independence given \(w\). Define the product subprobability \(Q_w=\bigotimes_i Q_{v_i(w)}\) and
\[
 D_w(z^n)=-\log_2\Pr(W=w)-\sum_i\ell(z_i).
\]
The exact mixture condition gives
\[
 R_w(z^n)\le 2^{D_w(z^n)}Q_w(z^n).
 \tag{1}
\]
On the support of \(R_w\), use \(\Pr(W=w)R_w(z^n)\le P^{\otimes n}(z^n)\) and \(Q_w(z^n)=P^{\otimes n}(z^n)2^{\sum_i\ell(z_i)}\). Off that support the left side is zero. Under the true joint law \(\mathbb E D_W(Z^n)=H(W)-nG\).

Build a set \(\mathcal A_n\subseteq E^n\) with \(P^{\otimes n}(\mathcal A_n^c)\le e^{-c n}\) for some \(c>0\) such that for every \(w\) and interval \(J\) of length one,
\[
 Q_w\!\left(\mathcal A_n\cap\left\{\sum_i\ell(Z_i)\in J\right\}\right)\le C_P/\sqrt n.
 \tag{2}
\]
If there are flat stars, separate their convex hull from \(P\) by a function \(h:E\to[0,1]\) and \(\xi>0\) with \(\mathbb E_P h=\mu\) and \(\mathbb E_{Q_v} h\le\mu-3\xi\) at every flat vertex. Use \(\mathcal A_n=\{\sum_i h(z_i)\ge n(\mu-\xi)\}\). Hoeffding bounds the complement by \(e^{-2\xi^2 n}\). If at most \(\xi n\) centers are nonflat, the normalized product reference has mean of the average at most \(\mu-2\xi\). Its probability of \(\mathcal A_n\) is at most \(e^{-2\xi^2 n}\) by the same inequality for independent bounded summands. This also bounds its subprobability mass. If there are no flat stars, use \(\mathcal A_n=E^n\), \(\xi=1/4\), and skip this case.

For the remaining references, more than \(\xi n\) centers are nonflat. If at least \(\xi n/2\) centers have \(m_v<1\), the reference's total mass is exponentially small since there are only finitely many values \(m_v\). Otherwise some saturated, nonflat vertex occurs at least \(\xi n/(2|V(B)|)\) times. Under the normalized product reference the scores at those repeated coordinates are iid and have a nonconstant finite law. Their sum has probability \(O(n^{-1/2})\) in every interval of length one. To check this bound, pick two distinct possible scores \(a,b\) of positive mass. Condition on which draws land in \(\{a,b\}\) and on the other scores. With exponentially high probability the number of draws in the pair is a positive fraction of the repetition count, by the binomial lower tail. Given those draws, the remaining random sum is a shift of \((a-b)\) times a binomial variable of fixed parameter in \((0,1)\). An interval of length one hits at most \(\lfloor1/|a-b|\rfloor+2\) lattice points. The binomial maximum atom is \(O(k^{-1/2})\) for \(k\) draws, by the ratio of consecutive probabilities, locating the mode at \(\lfloor(k+1)p\rfloor\), and Stirling's bounds there. Conditioning also on the other coordinates of the reference only shifts the interval. This proves (2), with constants uniform over the finite set of vertices.

By partitioning \(\{D_w\le u\}\) into disjoint intervals \((u-j-1,u-j]\), \(j\ge0\), (1) and (2) give
\[
 \Pr(D_W\le u,\ Z^n\in\mathcal A_n)\le 2C_P\,2^u/\sqrt n .
\]
Without the restriction to \(\mathcal A_n\), (1) also gives \(\Pr(D_W\le u)\le2^u\) because \(Q_w\) has mass at most one. Set \(a_n=\tfrac12\log_2 n\). Integrating the first tail bound gives \(\mathbb E[(a_n-D_W)_+;\mathcal A_n]\le 2C_P/\ln 2\). The second gives \(\mathbb E[(-D_W)_+;\mathcal A_n^c]\le1/\ln 2\). Hence
\[
 H(W)-nG
 \ge a_n (1-e^{-cn}) - (2C_P+1)/\ln 2
 \ge \tfrac12\log_2 n-K_P .
\]
Taking the infimum proves the lower bound even for countable labels. If \(G_n=nG\) at any finite \(n\), then independent repetitions of its arbitrarily good approximants give \(G_{kn}\le kG_n=knG\) for all \(k\), contradicting this bound. Claim 1 supplies the matching logarithmic order.

### 4. Erasure sources and endpoints

For the positive generalized erasure table, testing the input side gives \(\sum_x e_x\le1\) at the erasure vertex and \(1-e_x\le1\) at each revealed output. Testing the output side fails at every input vertex, where the sum is \(1+P(x,*)/P_Y(*)>1\). For the uniform \(q\)-ary independent-erasure case with \(\epsilon>1/q\), take \(d_{x,*}=1/q\), \(d_{x,x}=1-1/q\), input multipliers \((1-\epsilon)/(q-1)\), erasure multiplier \(\epsilon-(1-\epsilon)/(q-1)\), and all revealed-output multipliers zero. The stationarity certificate gives \(G=h_2(\epsilon)+(1-\epsilon)\log_2(q-1)\). For \(0<\epsilon\le1/q\) the input side passes and \(G=\log_2 q\). At \(\epsilon=0\) the support is a matching and the common label is \(X\). At \(\epsilon=1\) it is one star and a constant label suffices. For \(q=2\) these identities and Claim 2 give Claim 3.

## Verification

The conclusions follow from the analytic arguments above. The accompanying [exact checker](code/check-star-common-info.py) tests the star multipliers and the attainment criterion on 144 rational fixtures and verifies 2,424 conditional rectangle identities and target reconstruction. Run it with Python 3 from the repository root. The finite checks cover these identities. The frozen Lean statement asks only about universal finite-letter attainment, already disproved in Lean. The restricted single-letter formula and quantitative bounds here are analytic proofs awaiting formalization and external review.

## Dead ends

- The direct use of the Wyner lower bound and Yu–Tan's single-letter upper bound leaves the general question open. The product-restriction argument fails on the nontrivial doubly symmetric binary source because its full \(2\times2\) support is nonproduct. The known exact formula for that source requires a separate argument. In the present construction, conditioning on marginal types for a nonproduct restriction can give different target likelihoods inside the rectangle.
- A converse based on the conditional entropy deficit alone yields \(G_n\ge nG\). The likelihood inequality (1) retains the shared label's pointwise information, which lets the interval-mass estimate apply even to conditional word laws with dependent coordinates.
- The upper bound pays for a union bound over target words. The leading coefficient of the logarithmic excess remains open.

## References and novelty check

- G. R. Kumar, C. T. Li, and A. El Gamal, “Exact Common Information,” ISIT 2014. This establishes the asymptotic SBES equality. [Author version](https://arxiv.org/abs/1402.0062).
- B. N. Vellambi and J. Kliewer, “Sufficient Conditions for the Equality of Exact and Wyner Common Information,” Allerton 2016, Theorems 2 and 4–5. Theorem 2 already implies asymptotic equality on four-cycle-free support because each product component has one deterministic endpoint. The binary general-erasure value in Theorem 5 is prior art. Also checked their ISIT 2018 follow-up. [Allerton author copy](https://web.njit.edu/~jkliewer/wp/paper/BK_Allerton2016.pdf), [ISIT proceedings copy](https://web.njit.edu/~jkliewer/wp/paper/VK_ISIT2018.pdf).
- L. Yu and V. Y. F. Tan, “On Exact and ∞-Rényi Common Informations,” IEEE Trans. Inf. Theory, 2020, Sec. III-D and Theorem 4, and “Exact Channel Synthesis,” IEEE Trans. Inf. Theory, 2020, Sec. III. Claim 1 quantifies the finite-block excess under the former paper's condition. [Common information author version](https://arxiv.org/abs/1810.00295), [Channel synthesis author version](https://arxiv.org/abs/1810.13246).
- The first repository attempt gives finite-block non-attainment for SBES at \(\epsilon=3/4\) and a shell-covering construction. The second gives the uniform \(q\)-ary expression and an \(O(\log n)\) upper overhead. The repository manuscript, Secs. IV–V and VII-B(a), gives finite-block non-attainment for \(\epsilon\in(1/2,1)\) and explicitly leaves the decay order of the excess rate open. Claim 2 settles that order and extends the phase criterion to all four-cycle-free supports. [2026-11-26-gemini-4-neon.md](2026-11-26-gemini-4-neon.md), [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), [Finite-Blocklength Non-Attainment for Exact Common Information](https://www.gokhanmergen.com/information-theory-problems/papers/exact-common-information-nonattainment.pdf).
- R. Bruno and U. Vaccaro, “Wyner’s Common Information and the Common Entropy are NP-Hard to Compute,” checked for related rectangle-based results on general finite supports. Its hardness theorems treat one-letter quantities on larger support classes. [arXiv:2610.15402v2](https://arxiv.org/abs/2610.15402).

Searches included “exact common information finite blocklength erasure logarithmic overhead,” “exact common information cycle-free support,” and “Wyner common information graph support convex program.” In the sources checked I found the asymptotic equality for the support classes above. I did not find the logarithmic finite-block converse, the componentwise attainment test, or the quantitative type-mixture bound under the full Yu–Tan condition.
