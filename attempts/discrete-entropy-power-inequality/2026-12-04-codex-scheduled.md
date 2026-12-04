---
problem: discrete-entropy-power-inequality
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For any prescribed order $k\ge2$, there are sparse integer laws whose sums first acquire a Gaussian entropy profile at order $k$. The input entropy has the smallest possible leading coefficient, $1/k$ times the output entropy at that order. Below order $k$, the sum almost determines the unordered tuple in conditional entropy. At every fixed order from $k$ onward, the scaled and uniformly jittered sums converge to a Gaussian in relative entropy, yielding the sharp increments in Tao's question.

## Approach

Liu's preprint Theorem 1.2 gives the target lower bound for finitely supported laws, and the [earlier scheduled attempt](2026-12-02-codex-scheduled.md) passes from finite support to the countable laws of the frozen statement. The structural inverse theorem and mixed real–discrete monotonicity in that route still lack a kernel proof here. For the sharpness question, I extend the random retention construction in [the December 3 attempt](2026-12-03-codex-attack-discrete-epi.md). The main change is to control the squared density error after rescaling, with a variance term for each tuple overlap size. Entropy then follows from the density error and moment estimates, allowing the retention factor above the critical scale to diverge arbitrarily slowly.

## Claims

Fix $k\ge2$ and any sequence $a_m\to\infty$ such that $1\le a_m\le\ln m$ for sufficiently large integers $m$. There is a single sequence of finitely supported PMFs $p_m$ on $\mathbb Z$ with the following properties. Here $S_{m,j}$ denotes the sum of $j$ independent draws from $p_m$, $U$ is independent and uniform on $[0,1)$, and $\gamma_j=N(0,j)$.

1. **[proved]** The input obeys
   $$
   H(p_m)=\frac1k\ln m+\ln a_m+\frac12\ln(2\pi e)+o(1),
   \qquad
   \inf_{r\in\mathbb Z\setminus\{0\}}\mathrm{TV}(p_m,p_m(\,\cdot-r))\longrightarrow1.
   $$
2. **[proved]** For each $1\le j<k$, conditional entropy of the unordered sample given $S_{m,j}$ is $o(1)$, and
   $$
   H(S_{m,j})=jH(p_m)-\ln(j!)+o(1).
   $$
   For the same orders, $D(\mathcal L((S_{m,j}+U)/m)\|\gamma_j)=(1-j/k)\ln m-j\ln a_m+O_j(1)$.
3. **[proved]** For each fixed $j\ge k$, $D(\mathcal L((S_{m,j}+U)/m)\|\gamma_j)\to0$ and
   $$
   H(S_{m,j})=\ln m+\frac12\ln(2\pi e j)+o(1).
   $$
   Consequently the Gaussian increment is attained asymptotically at every fixed order $n\ge k$. The leading coefficient $1/k$ in Claim 1 is optimal for $H(S_{m,k})=\ln m+O(1)$, by $H(S_{m,k})\le kH(p_m)$.

## Details

### 1. Retention, moments and shifts

Take $L=\lceil m\ln m\rceil$, $I=[-L,L]\cap\mathbb Z$, and $g(x)=C_m^{-1}e^{-x^2/(2m^2)}1_I(x)$. Riemann sums give $C_m/m\to\sqrt{2\pi}$, $\sum_x(x/m) g(x)=0$, and $\sum_x(x/m)^2g(x)\to1$. Set $q=m^{-1+1/k}a_m$. Independently retain each point with probability $q$, writing $A_x\in\{0,1\}$ for its indicator. Use weights $w_x=g(x)A_x/q$, total weight $Z=\sum_x w_x$, and $p=w/Z$ on $Z>0$.

For $d=0,1,2$, the variance of $\sum_x(x/m)^d w_x$ is at most $q^{-1}\sum_x(x/m)^{2d}g(x)^2=O((mq)^{-1})$, by Gaussian Riemann sums. The three quantities therefore converge in probability to $1,0,1$, respectively. In particular $Z\to1$, $E_p[X/m]\to0$, and $E_p[(X/m)^2]\to1$ in probability. On the retained support,
$$
H(p)=\ln(qZC_m)+\frac12 E_p[(X/m)^2].
$$
This gives the entropy formula. Also $\|p\|_\infty\le C/(mqZ)$ for an absolute constant $C$.

Fix a nonzero shift $r$ with $|r|\le2L$. The edges $\{x,x-r\}$ with both ends in $I$ form disjoint paths and split into two matchings. For either matching, the number $B_r$ of edges with both endpoints retained is a sum of at most $|I|$ independent Bernoulli indicators of mean $q^2$. Thus $E[e^{B_r}]\le\exp((e-1)|I|q^2)$. Exponential Markov and a union bound over both matchings and all $r$ show that every matching count is at most $(e-1)|I|q^2+4\ln m$ with probability tending to one. The probability bound for the union is $8L m^{-4}$. The common mass of $p$ and its translate is at most $C/(mqZ)$ times the sum of the two counts. This tends to zero uniformly, since $q\ln m\to0$ and $(\ln m)/(mq)\to0$. Shifts of magnitude greater than $2L$ have disjoint supports.

### 2. Entropy below the smoothing order

For a fixed $j<k$, consider an ordered distinct tuple $\mathbf x$. Given that its $j$ entries are retained, call it ambiguous if its sum is also the sum of a different retained $j$-multiset $M'$. If $M'$ uses $d\ge1$ new distinct values, choose which original values it uses and all multiplicities, with $O_j(1)$ choices for each $d$. Of the $d$ new values, $d-1$ can be assigned freely in $I$, after which the sum with specified positive coefficients forces at most one value of the last. The probability of retaining those $d$ distinct new values, conditional on retaining $\mathbf x$, is $q^d$. The conditional probability of this type of ambiguity is thus at most $C_j\sum_{d=1}^j |I|^{d-1}q^d$.

If $M'$ uses only the original values, its multiplicities $(b_i)_{i=1}^j$ satisfy $\sum_i b_i=j$ and differ from $(1,\ldots,1)$. Each such choice gives a nontrivial equation $\sum_i(b_i-1)x_i=0$. Under independent $g$-weights on the $x_i$, each equation has probability at most $\|g\|_\infty=O(1/m)$ by conditioning on all but one entry with a nonzero coefficient.

For distinct tuples the expected product of the $w$-weights equals the product of the $g$-weights. Combining the two ambiguity bounds, the expected total $w^{\otimes j}$-weight of the distinct ambiguous tuples is at most
$$
C_j\left(m^{-1}+\sum_{d=1}^j |I|^{d-1}q^d\right).
$$
Using $a_m\le\ln m$, this is $O_j(m^{-1+j/k}(\ln m)^{2j})$. For $j<k$ it tends to zero polynomially, so by Markov the weight is $o(1/\ln m)$ with probability tending to one. Dividing by $Z^j$ gives the same in probability for the mass under $p^{\otimes j}$. Repeated entries have probability at most $\binom j2\|p\|_\infty$, also $o(1/\ln m)$ in probability.

Write $M$ for the unordered sample and let $B$ indicate a repeat or ambiguity. Given $S_{m,j}$ and $B=0$, $M$ is determined. In the bad branch there are at most $|I|^j$ possibilities. Hence
$$
H(M\mid S_{m,j})\le h_2(\Pr(B=1))+\Pr(B=1)j\ln |I|=o(1)
$$
in probability over the retained set. Here $h_2$ is binary entropy in nats and the inner probability is for the $p$-sample with the set fixed. Conditional on $M$, all orderings have equal probability. On distinct samples the ordering entropy is exactly $\ln(j!)$, and on repeated samples it lies between zero and that value. Therefore $jH(p)-H(M)=\ln(j!)+o(1)$. As the sum is a function of $M$, this gives the claimed entropy formula. The argument for $j=1$ also follows directly from $M=S_{m,1}$.

### 3. Squared density error and entropy at higher orders

For fixed $j\ge k$, put
$$
T_j(s)=
\sum_{\substack{x_1+\cdots+x_j=s\\x_1,\ldots,x_j\ \mathrm{distinct}}}
\prod_{i=1}^j w_{x_i}.
$$
Two ordered distinct tuples with $\ell$ common entries contribute the product of their $g$-weights times $q^{-\ell}-1$ to the variance at that sum. When $\ell=0$ the covariance is zero. For $1\le\ell<j$, fix the pattern identifying the shared indices, with at most a constant depending on $j$ many choices. After summing over $s$, the equality of the two sums determines one unshared coordinate given the others. Its weight is at most $\|g\|_\infty$. Each shared coordinate contributes at most $\sum_x g(x)^2$ and every remaining free unshared coordinate contributes at most one, by dropping distinctness restrictions. For $\ell=j$, the tuples are permutations of each other, and the total weight is bounded by $j!(\sum_x g(x)^2)^j$, without the extra factor $\|g\|_\infty$. Since both $\|g\|_\infty$ and $\sum_x g(x)^2$ are $O(1/m)$, these estimates give
$$
 m\,E\|T_j-E T_j\|_{\ell^2(\mathbb Z)}^2
 \le C_j\left(\sum_{\ell=1}^{j-1}(mq)^{-\ell}
                     +\frac{m}{(mq)^j}\right)=o(1).
$$
For the last term, $m/(mq)^j\le a_m^{-k}$ for $j\ge k$. The bias $g^{*j}-E T_j$ is a nonnegative vector of mass at most $\binom j2 \|g\|_\infty$ and supremum at most $\|g\|_\infty$, since convolution by a PMF contracts the supremum. This gives $m\|g^{*j}-E T_j\|_2^2=O_j(1/m)$.

For a PMF or finite measure $v$, use the density $t\mapsto m v(\lfloor mt\rfloor)$, whose squared $L^2$ norm is $m\|v\|_2^2$. The density associated with $g^{*j}$ converges in $L^2$ to the density of $\gamma_j$. To see this, removing the input truncation changes $g^{*j}$ by $o(1)$ in $\ell^1$ by telescoping, and both PMFs have supremum $O(1/m)$. This gives $o(1)$ squared density error. For the unrestricted lattice Gaussian $G_b(x)\propto e^{-x^2/(2b^2)}$, completing the square shows
$$
(G_{m\sqrt i}*G_m)(s)=G_{m\sqrt{i+1}}(s)\bigl(1+O_i(m^{-1})\bigr)
$$
uniformly in $s$. The residual sum of shifted Gaussian weights of width $m\sqrt{i/(i+1)}$ differs from its integral by at most $2$, uniformly in the shift, by summing the variation over unit intervals. The same integral comparison bounds the normalizing constants. Induction gives the uniform multiplicative approximation by $G_{m\sqrt j}$. Its density converges in $L^2$ by pointwise convergence and Gaussian domination.

The mass of $T_j$ equals $Z^j\Pr_p(\text{all entries distinct})\to1$ in probability. Its normalized density therefore converges in $L^2$ in probability to the Gaussian density by the variance and bias estimates. This is the jittered, rescaled sum conditional on distinct entries. Its second moment stays bounded along any realization with $E_p[(X/m)^2]\to1$, since the unconditioned second moment is bounded by $2j^2 E_p[(X/m)^2]+2/m^2$, and the conditioning event has probability tending to one.

For clarity, $L^2$ convergence of probability densities with a uniform second-moment bound implies convergence of differential entropy here. On compact intervals the map $x\mapsto x\ln x$ is continuous, including at zero. The integral converges there by truncating large values, using $|x\ln x|/x^2\to0$ as $x\to\infty$ and the uniform $L^2$ bound. On tails $|t|>R$, the positive part for a density $f$ is at most $f^2$, which is uniformly small for large $R$ by the $L^2$ convergence. For the negative part use $f\ln(1/f)\le |t|f+e^{-|t|}/e$ where $f\le1$. This inequality follows from $u\ln(1/u)\le1/e$ at $u=f e^{|t|}$. The first term integrates to at most $E_f[t^2]/R$ on the tails.

The entropy of a jittered, rescaled integer law is its discrete entropy minus $\ln m$, by integration over the cells. To remove distinctness conditioning, let $\epsilon$ be the probability of a repeat. Both branches of the sum have at most $2jL+1$ possible values, so the unconditional discrete entropy differs from the distinct-branch entropy by at most $h_2(\epsilon)+\epsilon\ln(2jL+1)$. This tends to zero since $\epsilon\le\binom j2 C/(mqZ)$. The resulting unconditioned jittered density has differential entropy tending to $\tfrac12\ln(2\pi e j)$. Its second moment tends to $j$ by independence, the mean and second-moment limits for $X/m$, and the $O(1/m)$ jitter. Integrating the Gaussian log density now gives $D\to0$. For $j<k$ the same second-moment computation gives the same Gaussian cross-entropy limit. Subtracting the differential entropy $H(S_{m,j})-\ln m$ and inserting Claims 1 and 2 gives the stated relative entropy below order $k$.

All finite collections of the required moment, shift, ambiguity and density errors converge in probability for the same random retained set. Choose increasing cutoffs $m_N$ so for every $m\ge m_N$ the first $N$ errors in this countable collection are simultaneously less than $1/N$ with positive probability. For the ambiguity and repeat errors one includes their products with $\ln m$, and for the density errors one can use the unnormalized $T_j$ density. For $m_N\le m<m_{N+1}$ choose such a realization. This gives all claims on one sequence independent of the order tested.

## Verification

The covariance calculation uses common entries of two distinct tuples, including the full-overlap permutation case. The ambiguity calculation also includes competing multisets with repeats and those with no new values. The resulting entropy bounds are analytical. The frozen statement asks for a uniform lower bound over input laws, while these claims concern sharpness and stability along a constructed sequence. There is no Lean certificate for this attempt.

I checked Liu v1, Theorems 1.2 and 8.5, and the countable-support argument in `2026-12-02-codex-scheduled.md`. Gavalakis's published theorem and the Gavalakis–Kontoyiannis stability theorem treat log-concave laws. The entropy local limit theorem of Gavalakis–Kontoyiannis takes growing convolution order at fixed input, whereas here the law varies and the order stays fixed. I searched for sparse discrete EPI near-extremizers, fixed-order entropic local limits under random support thinning, and random $k$-sum representation thresholds. Godbole–Lim–Lyzinski–Triantafillou study coverage in random additive bases through representation counts. I found no matching weighted entropy transition in these sources. Compared with `2026-12-03-codex-attack-discrete-epi.md`, the result allows any first Gaussian order $k$, reaches the optimal leading input entropy there, and determines the entropy below that order.

## Dead ends

Applying finite-alphabet entropy continuity directly to the full convolution and the Gaussian approximation needs the variation error times $\ln m$ to vanish. The squared-density variance at order $k$ gives convergence with arbitrarily slow $a_m\to\infty$, without supplying that rate. The moment argument above handles this case, using finite-alphabet continuity only to remove the repeated-tuple branch. These examples concern the sharpness of the conjectured increment. The uniform lower-bound rate and a kernel proof of the catalog statement remain unresolved here.

## References

- T. Tao, [Sumset and inverse sumset theory for Shannon entropy](https://arxiv.org/abs/0906.4387), *Combin. Probab. Comput.*, 2010, display (21).
- Z. Liu, [Shannon's problem on the monotonicity of entropy and a Conjecture of Tao](https://arxiv.org/html/2609.00399v1), arXiv:2609.00399v1, 2026.
- L. Gavalakis, [Approximate discrete entropy monotonicity for log-concave sums](https://doi.org/10.1017/S0963548323000408), *Combin. Probab. Comput.*, 2024.
- L. Gavalakis and I. Kontoyiannis, [Conditions for equality and stability in Shannon's and Tao's entropy power inequalities](https://arxiv.org/abs/2509.14021v2), arXiv:2509.14021v2.
- L. Gavalakis and I. Kontoyiannis, [Entropy and the discrete central limit theorem](https://arxiv.org/abs/2106.00514), *Stochastic Process. Appl.*, 2024.
- A. Godbole, C. M. Lim, V. Lyzinski, and N. G. Triantafillou, [Sharp threshold asymptotics for the emergence of additive bases](https://math.colgate.edu/~integers/n14/n14.pdf), *Integers*, 2013.
- Earlier attempts. [Uniform jitter and translation overlap](2026-12-02-codex-open-entropy.md), [quantitative approximate periods](2026-12-02-codex-scheduled.md), and [sparse Gaussian extremizers](2026-12-03-codex-attack-discrete-epi.md).
