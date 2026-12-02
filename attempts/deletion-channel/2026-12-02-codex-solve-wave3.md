---
problem: deletion-channel
date: 2026-12-02
attempter: codex-solve-wave3
model: gpt-6
type: partial-result
status: unverified
---

## Summary

At every interior deletion probability the normalized finite-block maximum is strictly above capacity. A separate converse shows that stationary sources with summable one-bit conditional dependence have rate $O((1-d)^2)$. In the symmetric first-order Markov class the optimal high-deletion coefficient equals the maximum information rate of a continuous-time two-state Markov input sampled at unobserved Poisson times. I also give a uniform finite comparison with one exact survivor count. The exact unrestricted capacity in the prose statement and the convexity question in the frozen Lean statement remain open.

## Approach

I tried to extract exact capacity from the block characterization and to use fragmentation or fixed-survivor comparisons for convexity. Strict cut loss rules out finite attainment. A second-moment converse on sparsely sampled blocks restricts the sources that can approach capacity. In the first-order Markov class this restriction and a continuum limit characterize the restricted high-deletion coefficient.

## Claims

Write $p=1-d$, $J_n(p)=\max_P I(X^n;Y)$ in bits, and $C(d)=\inf_{n\ge1}J_n(p)/n$.

1. **[proved]** For all $0<p<1$ and positive $m,n$, $J_{m+n}(p)<J_m(p)+J_n(p)$, with positive deficit in (2). Consequently $C(1-p)<J_n(p)/n$ at each finite $n$.
2. **[proved]** A stationary binary input $\mu$ with marginal $\pi$ and expected conditional one-bit biases $\beta(j)$ as defined below satisfies
   $$R_\mu(p)\le K_\pi p^2\left(1+2\sum_{j=1}^{\lfloor 1/p\rfloor-1}\beta(j)\right),\qquad 0<p\le1/2.$$
   Here $R_\mu(p)$ is the information rate per input bit and $K_\pi$ is explicit. Any family with $R_\mu(p)\ge cp$ for a fixed $c>0$ has $\beta(\lfloor b_1/p\rfloor)\ge b_2$ for all sufficiently small $p$, with positive $b_1,b_2$ depending only on $c$.
3. **[proved]** Let $R_\gamma(p)$ be the rate of the stationary symmetric Markov input with flip probability $\gamma$. If $\liminf_{p\downarrow0}R_{\gamma_p}(p)/p>0$ then $\gamma_p=\Theta(p)$. For $a>0$, let $r(a)$ be the information rate of a stationary fair binary signal switching at Poisson rate $a$ and read at independent rate-one Poisson times, with only ordered labels and their count received. Then
   $$
   \gamma_p/p\to a\in(0,\infty)\ \Longrightarrow\ R_{\gamma_p}(p)/p\to r(a),
   \qquad
   \lim_{p\downarrow0}\sup_{\gamma\in[0,1]}\frac{R_\gamma(p)}p=\max_{a>0} r(a).
   $$
   The maximum is positive and admits two-sided finite-window estimates.
4. **[proved]** For the block capacity $D_{n,k}$ keeping a uniformly random $k$-subset,
   $$
   \left|\frac{D_{n,k}}k-\frac{C(1-k/n)}{k/n}\right|
    =O\!\left(\frac{\log(k+1)}{\sqrt k}\right)
   $$
   uniformly over $n\ge k\ge1$. Equation (9) is an explicit asymmetric version. Thus $D_{n,k}/k$ tends to the high-deletion coefficient along every sequence $k\to\infty$ with $k/n\to0$.

## Details

### 1. Strict loss at an unmarked cut

The survivor count is observed and independent of the input. The objective contains $p^nH(P)$ from full survival and concave terms from the other counts. It has a unique maximizer $P_n^*$. Mixing a missing word into a law with weight $\varepsilon$ gains at least $p^nh_2(\varepsilon)-\varepsilon J_n$ at an optimizing law, by concavity on the other counts. This proves full support, as also shown in Khodaiemehr–Feng. For the induced output law $Q_n$, stationarity on the simplex gives $D(W_n(\cdot\mid x)\Vert Q_n)=J_n$ for every input word.

Cut the input of lengths $m,n$, let $Z$ be the pair of marked outputs, $Y$ the concatenated trace, and $L$ the first output's length. Put $s=p^{m+n}$ and $P^*=P_m^*\otimes P_n^*$. The row-divergence identity against $Q_m\otimes Q_n$ gives, for any input law $P$,
$$
J_m+J_n-I(X;Y)=D(P_Z\Vert Q_m\otimes Q_n)+I(X;L\mid Y).
\tag{1}
$$
The first term is at least $sD(P\Vert P^*)$ by conditioning on the output lengths: these have the same law under both distributions, and when both blocks fully survive the two marked outputs equal the input.

The words $u=(0^m,1^n)$ and $v=(1^m,0^n)$ give the single-symbol trace $Y=0$ with probabilities $b_m=mpd^{m+n-1}$ and $b_n=npd^{m+n-1}$ and respective first lengths 1 and 0. Their two conditional divergence terms in $I(X;L\mid Y)$ sum to at least $(w_u+w_v)h_2(w_u/(w_u+w_v))\ge2\min(w_u,w_v)$, where $w_u=b_mP(u)$ and $w_v=b_nP(v)$. This follows by minimizing the two-point cross entropy against the conditional law of $L$ given $Y=0$. Use continuity at zero weights.

For each $x$, the infimum of $sD(P\Vert P^*)+cP(x)$ is $-s\log_2(1-P^*(x)(1-2^{-c/s}))$ by exponential tilting at $x$. Taking the lesser of the two tilted infima yields
$$
J_{m+n}\le J_m+J_n-
\min_{(x,b)\in\{(u,b_m),(v,b_n)\}}
\left[-s\log_2\!\big(1-P^*(x)(1-2^{-2b/s})\big)\right].
\tag{2}
$$
Both terms are positive. For an optimizer-independent bound, $P_\ell^*(x)\ge 2^{-\ell p^{1-\ell}}$: the count-$\ell$ part of its row divergence is $p^\ell\log_2(1/P_\ell^*(x))\le J_\ell\le \ell p$, with the last inequality obtained by revealing the mask. Taking $m=n$ proves strict nonattainment of $C$ at every finite block length.

### 2. A converse for stationary inputs with short dependence

For a stationary source $\mu$, the length-$N$ information is subadditive in $N$. Marking a cut bounds the joint information by the sum of the marginal block informations because their outputs are independent given the input. By stationarity, $R_\mu(p)=\lim_N I(X^N;Y)/N$ exists and is at most $I(X^n;Y)/n$ for every $n$.

Assume the marginal $\pi$ has full support and write
$$
\beta(j)=\mathbb E\left\|{\cal L}(X_j\mid X_{-\infty}^0)-\pi\right\|_{\rm TV},
\quad B_{n-1}=\sum_{j=1}^{n-1}\beta(j),\quad M=1/\min_x\pi(x).
$$
Stationarity and conditional Jensen make $\beta$ nonincreasing. Deterministic marginals have zero rate.

For the trace $Y_k$ of a uniform $k$-subset, write $W_x$ for its row at input $x$. The information-radius identity and $\ln z\le z-1$ give $I(X^n;Y_k)\le\mathbb E\chi^2(W_{X^n},\pi^{\otimes k})/\ln2$. If $A=(a_i)$ and $B=(b_i)$ are independent ordered uniform $k$-subsets, then
$$
1+\mathbb E\chi^2(W_{X^n},\pi^{\otimes k})
=\mathbb E_{A,B,X}\prod_{i=1}^k
   \frac{{\bf1}_{\{X_{a_i}=X_{b_i}\}}}{\pi(X_{a_i})}.
\tag{3}
$$
For fixed $A,B$, independently assigning labels of law $\pi$ to all $2k$ slots, even at duplicate indices, gives product expectation 1. The product ranges over $[0,M^k]$. Sort the true sample indices with multiplicity. Chain-rule coupling bounds the total variation from the independent label law by the sum of $\beta(j)$ over successive positive gaps $j$ plus 1 per zero gap. Conditioning on previous sampled values is coarser than conditioning on the full past through the preceding index. Bound the successive-gap sum by the same sum over all unordered slot pairs.

Averaged over the unordered pairs within a subset, the gap penalty is at most $2B_{n-1}/n$, by uniformity over distinct index pairs. Averaged over all $k^2$ cross pairs, it is at most $(1+2B_{n-1})/n$, by uniformity of two independent indices. Consequently (3) gives
$$
I(X^n;Y_k)\le\frac{M^k k(2k-1)(1+2B_{n-1})}{n\ln2}.
$$
Average over $K\sim{\rm Bin}(n,p)$ and divide by $n$. The binomial generating function gives
$$
\mathbb E[K(2K-1)M^K]
 =2n(n-1)(pM)^2(1-p+pM)^{n-2}+npM(1-p+pM)^{n-1}.
$$
Take $n=\lfloor1/p\rfloor$, so $np\le1$ and $1/n\le2p$. This proves Claim 2 with $K_\pi=e^{M-1}(2M^2+2M)/\ln2$.

Also $R_\mu(p)\le p\,h_2(\pi(1))$ by the output entropy conditional on its count. Thus $R_\mu(p)\ge cp$ bounds $M$ from above by $1/h_2^{-1}(c)$, using the inverse on $[0,1/2]$. Claim 2 now forces $B_{n-1}\ge b/p$ for a fixed $0<b<1$ and all small $p$. If $\beta(\lfloor b/(2p)\rfloor)<b/2$, monotonicity and $\beta\le1$ would give $B_{n-1}<b/p$. This necessity applies to a source family attaining a positive fraction of capacity by Rubinstein–Con's linear lower bound. Fixed stationary hidden Markov sources with a finite irreducible aperiodic latent chain have summable $\beta$ by geometric convergence of the latent transition matrix.

### 3. High-deletion limit of the symmetric Markov family

For a fair first-order Markov chain, $\beta(j)=|1-2\gamma|^j/2$. A positive normalized rate thus forces $\min(\gamma,1-\gamma)=O(p)$ by Claim 2. At count 1 on a pair of input bits the information is $1-\gamma$, since the output is fair and conditioning on opposite input bits leaves it fair. At count 2 the information is $1+h_2(\gamma)$. The marked two-bit upper bound is
$$
R_\gamma(p)\le p(1-p)(1-\gamma)+\tfrac12p^2(1+h_2(\gamma)).
\tag{4}
$$
So rates of order $p$ exclude the near-alternating case $\gamma=1-O(p)$. For the other endpoint, a trace has at most as many transitions as its input. Given length $K$, encode the trace by its first bit if nonempty and its $K-1$ transition indicators. In a length-$N$ input the expected number of trace indicators is $\mathbb E(K-1)_+$, and their expected sum is at most $(N-1)\gamma$. Subadditivity of entropy and concavity of the binary entropy perspective bound the conditional entropy of the indicators by
$$
\mathbb E(K-1)_+\,h_2\!\left(\min\left\{\frac{(N-1)\gamma}{\mathbb E(K-1)_+},\frac12\right\}\right).
$$
After dividing by $N$ and letting $N\to\infty$, this gives $R_\gamma(p)/p\le h_2(\min\{\gamma/p,1/2\})$, since $K$ is independent of the input. This excludes $\gamma=o(p)$ along any subsequence with a rate bounded below by a fixed multiple of $p$.

For a window of duration $t$, let $F_a$ be the two-state input path and $V_t(a)=I(F_a;Y_t)$ the information about that path from the Poisson trace. Marking the output cut gives subadditivity in time, since point processes on disjoint windows are independent. With $0\le V_t(a)\le t$ this gives $r(a)=\inf_{t>0}V_t(a)/t=\lim_{t\to\infty}V_t(a)/t$. Conversely, in $m$ windows of duration $t$, each marked output's dependence on previous outputs is mediated by the binary boundary state. Their total correlation is at most $m-1$ bits by the chain rule. Unmarking costs at most $mH(\mathrm{Pois}(t))$. The analogous argument for the discrete Markov source uses its binary state at the input cut. These bounds give
$$
\frac{V_t(a)-H(\mathrm{Pois}(t))-1}{t}
 \le r(a)\le\frac{V_t(a)}t,\qquad
\frac{I_\gamma(X^n;Y)-H(\mathrm{Bin}(n,p))-1}{n}
 \le R_\gamma(p)\le\frac{I_\gamma(X^n;Y)}n.
\tag{5}
$$
Here marked outputs are conditionally independent given the input path or word, so the total correlation is precisely the loss from the sum of individual marked-window informations.

Fix $t>0$, choose $n=\lceil t/p\rceil$ and cell width $\Delta=t/n$, and consider $\gamma_p/p\to a>0$. Set $a_p=-\ln(1-2\gamma_p)/(2\Delta)$ for small $p$, so that the left endpoints of the cells under a rate-$a_p$ switch process have exactly the flip law $\gamma_p$ and $a_p\to a$. Couple the input paths at rates $a_p,a$ by a common initial bit and a common Poisson switch process at the lower rate, adding independent switches to the higher rate. The two paths coincide with probability tending to 1. Independently generate the rate-one sampling process. Its occupied cells are independent Bernoulli$(1-e^{-\Delta})$ flags. Couple these to Bernoulli$(p)$ retention flags, with total mismatch probability at most $n|1-e^{-\Delta}-p|=o(1)$. The discrete trace reads the left endpoint labels of the rate-$a_p$ path at those flags. The probability of any Poisson sample collision or of a switch and a sample in the same cell is $O(n\Delta^2)=o(1)$. The output words therefore agree with probability tending to one.

The two word lengths have bounded second moments for fixed $t$. For either word, its entropy on a mismatch of probability $\varepsilon$ is at most the entropy of its conditional length plus its conditional expected length. Multiplying by $\varepsilon$ makes the first term vanish by $H(K)\le\log_2(e(1+\mathbb EK))$ for integer $K\ge0$ and the second by Cauchy–Schwarz. Including $h_2(\varepsilon)$ thus bounds both conditional entropies of one word given the other by $o(1)$. On the common input space given by the coupled path pair, each observation depends only on the relevant path or grid word. Their mutual informations consequently differ by $o(1)$. Also $H(\mathrm{Bin}(n,p))\to H(\mathrm{Pois}(t))$ by pointwise convergence and the summable entropy tail from $\Pr(K=j)\le(np)^j/j!$. Insert these facts in (5), divide the discrete rate by $p$, and let $t\to\infty$ to obtain the scaling limit.

The same finite-window coupling proves continuity of $V_t(a)$ in $a$. Equation (5) gives uniform convergence of $V_t(a)/t$ to $r(a)$, so $r$ is continuous. The output-transition bound gives $r(a)\to0$ at $a\downarrow0$. Claim 2 with $\gamma_p=ap$ and $\sum_{j\ge1}\beta(j)\le1/(4ap)$ gives $r(a)\le K_{(1/2,1/2)}/(2a)$ and hence $r(a)\to0$ as $a\to\infty$. For the optimized discrete rates, any sequence with positive lower bound has $\gamma_p/p$ bounded away from 0 and infinity. Extracting a subsequence with a limit gives the limsup bound by $\sup_a r(a)$. The liminf bound follows by taking $\gamma_p=ap$ for each fixed $a$.

For positivity, take $a=2/t$ and large $t$. Given $j$ switches the run-length fractions are uniform on the simplex. Given also $k$ sample points, the output counts per input run are uniform on the $\binom{k+j}{j}$ weak compositions, by integrating the multinomial mass against uniform simplex density. Given the path, their joint entropy is at most the sum of the first $j$ binomial marginal entropies, at most $\tfrac j2\log_2(2\pi e(k/4+1/12))$. This follows by adding uniform noise of width 1 to an integer variable and using the Gaussian entropy bound. When all run counts are positive the trace reveals the count vector. A zero count is detected by at most $j$ output runs and has probability at most $(j+1)j/(k+j)$ under the uniform-composition law for $k>0$. Its remaining conditional entropy cost is at most this probability times $\log_2\binom{k+j}{j}$. Thus at fixed $j\ge1$, the information conditional on both counts is at least $(j/2)\log_2 k-O_j(1)$ as $k\to\infty$. The switch count $J\sim\mathrm{Pois}(2)$ is a function of the input path, and the sample count $K\sim\mathrm{Pois}(t)$ is independent of it. Retaining $1\le j\le4$ and $t/2\le k\le2t$ gives
$$
V_t(2/t)\ge
\left(\tfrac12\mathbb E[J{\bf1}_{\{1\le J\le4\}}]-o(1)\right)\log_2 t-O(1).
$$
The expectation is $2\Pr(\mathrm{Pois}(2)\le3)>1$. Since $H(\mathrm{Pois}(t))\le\tfrac12\log_2(2\pi e(t+1/12))$, (5) gives a positive rate for sufficiently large fixed $t$ at $a=2/t$. Positivity, continuity, and the two endpoint limits prove attainment of the maximum over $a>0$.

For a finite-window evaluation of $V_t(a)$, truncate both the Poisson sample and switch counts. The sample tail contributes at most its expected length. On the bounded sample-count range, the switch tail contributes at most its probability times the length bound plus its binary event entropy. At each fixed switch count the trace probabilities are polynomials of the uniformly distributed run-length fractions. Their entropy integrals admit finite mesh enclosures by continuity of $-x\log_2 x$ on $[0,1]$. The count tails can be bounded uniformly in $a$ on compact intervals. Together with the explicit endpoint bounds and (5), this is a one-parameter approximation of the class optimum. Equality with the unrestricted high-deletion coefficient has not been established.

### 4. A uniform exact-survivor comparison

Couple the length-$\ell$ and length-$j$ exact-survivor channels, $j\le\ell$, by uniformly thinning the longer output. Given the shorter word, the longer word has at most $2^{\ell-j}\binom{\ell}{j}$ possibilities. Therefore at each common input law,
$$
0\le I(X;Y_\ell)-I(X;Y_j)\le(\ell-j)+\log_2\binom{\ell}{j}.
\tag{6}
$$
Let $p=k/n$, $K\sim{\rm Bin}(n,p)$, and set
$$
b=\mathbb E(K-k)_+=\mathbb E(k-K)_+,\qquad
L_+=\mathbb E[K{\bf1}_{K>k}],\qquad L_-=k\Pr(K<k),\qquad
U_\pm=b+L_\pm h_2(b/L_\pm).
\tag{7}
$$
Use zero for a vanishing perspective term. Apply (6) to $K$ and $k$, average on each positive-gap event, and apply Jensen to the entropy perspective bound on the log binomial. Taking maxima over inputs yields
$$
D_{n,k}-U_-\le J_n(p)\le D_{n,k}+U_+.
\tag{8}
$$
The standard finite-block comparison $J_n(p)-H(K)\le nC(1-p)\le J_n(p)$ now gives
$$
\frac{D_{n,k}-U_- -H(K)}{k}\le
\frac{C(1-k/n)}{k/n}\le\frac{D_{n,k}+U_+}{k}.
\tag{9}
$$
At $k=n$ all three quantities coincide. For the other cases, $b\le\sqrt{k(1-p)}/2$ by Cauchy–Schwarz and $L_\pm\le k+b$. The perspective $Lh_2(b/L)$ is nondecreasing in $L\ge b$, so $U_\pm=O(\sqrt{k}\log(k+1))$. The geometric entropy bound gives $H(K)\le\log_2(e(k+1))$. Dalai's high-deletion limit proves the sequential conclusion. His Lemma 6 controls absolute convergence per input bit, while (9) gives uniform convergence per survivor without invoking an unknown continuity modulus.

## Dead ends

- **Finite attainment of unrestricted capacity.** The known two-sided characterization computes $C(d)$ to arbitrary precision. Equation (1) shows why no finite normalized block optimization can terminate with the exact answer.
- **Convexity from the binomial mixture.** For a fixed input law with exact-survivor informations $I_j$, the second derivative of its binomial mixture is $n(n-1)\mathbb E[\Delta^2 I_K]$ with $K\sim\mathrm{Bin}(n-2,p)$. The equal mixture of the two constant words has $I_0=0$ and $I_j=1$ for $j\ge1$, giving a negative derivative. The previous curvature attempt proves even the optimized function is strictly concave near complete deletion at each fixed block length. The uniform comparison (9) controls values but gives no sign control for second differences of nearly optimal laws. The obstruction could disappear under a much stronger argument uniform in block length.
- **Convexity by random routing to two deletion channels.** The Rahmati–Duman upper bound charges the interleaving of the two surviving traces, at most $p h_2(\lambda p_1/p)$ where $p=\lambda p_1+(1-\lambda)p_2$. This vanishes if one component has no survivors. At equal interior parameters and fixed nontrivial $\lambda$ it remains positive, whereas the desired Jensen defect is zero. Thus this bound alone cannot give a local convexity argument.

## Verification and novelty check

I read the four prior attempts here, the frozen Lean statement, and the two earlier ordered-sampling attempts under the high-deletion limit. The proofs keep inputs and mask randomness independent throughout. In (3), independent reference labels are assigned separately at duplicate slots so that their discrepancy gives the zero-gap contribution. In (5), the entropy penalty covers both the unknown cuts and the dependence between Markov windows.

I searched for deletion-channel finite-block nonattainment, stationary-source mixing upper bounds, unobserved Poisson sampling of two-state continuous-time Markov inputs, and exact-survivor convergence rates. Khodaiemehr–Feng already prove full support and uniqueness. Dalai's absolute comparison, and the exact-survivor auxiliary optimizations of Fertonani–Duman, Rubinstein–Con, and Pinto–Ribeiro are prior art for Claim 4. The finite-block estimates above use one count and normalize the comparison per survivor. Jeong–Pernice obtain sharper asymptotics for fair independent inputs, while the conditional-dependence bound applies to general stationary sources. Classical first-order Markov deletion-channel results give lower bounds for specified decoders or entropy relaxations. Claim 3 concerns the limit of the full information objective in that input class. The earlier high-deletion attempt used unrestricted waveforms. Aghajan–Duman identify a limit for unrestricted Poisson-repeat capacity, while Claim 3 optimizes a particular input class in a continuous-time hidden-sampling model. Soysal's 2026 converse and Papailiopoulos's 2026 enclosure benchmark unrestricted capacity, and the present attempt makes no numerical record claim. An independent read-through checked the cut deficit and the conditional-dependence bound. The cross-check also covered the finite-window coupling, information loss at window cuts, positivity, and signed exact-count comparison. No Lean solution is claimed.

## References

- D. Fertonani and T. M. Duman, “Novel bounds on the capacity of the binary deletion channel,” IEEE Trans. Inf. Theory, 2010. [arXiv:0810.0785](https://arxiv.org/abs/0810.0785).
- M. Dalai, “A new bound on the capacity of the binary deletion channel with high deletion probabilities,” ISIT 2011, Lemmas 3–6. [Author copy](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf).
- M. Rahmati and T. M. Duman, “Upper bounds on the capacity of deletion channels using channel fragmentation,” IEEE Trans. Inf. Theory, 2015. [Author copy](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf).
- M. Cheraghchi, “Capacity upper bounds for deletion-type channels,” J. ACM, 2019. [arXiv:1711.01630](https://arxiv.org/abs/1711.01630).
- I. Rubinstein and R. Con, “Improved upper and lower bounds on the capacity of the binary deletion channel,” 2023. [arXiv:2305.07156](https://arxiv.org/abs/2305.07156).
- R. Jeong and F. Pernice, “The random subsequence model and uniform codes for the deletion channel,” 2026. [arXiv:2604.07234](https://arxiv.org/abs/2604.07234).
- M. Pinto and J. Ribeiro, “Improved capacity upper bounds for the deletion channel using a parallelized Blahut–Arimoto algorithm,” ISIT 2026. [arXiv:2604.05867](https://arxiv.org/abs/2604.05867).
- H. Khodaiemehr and C. Feng, “Orbit reduction and learned run distributions for finite-blocklength binary deletion channels,” 2026, Proposition 1. [arXiv:2609.24889](https://arxiv.org/abs/2609.24889).
- Ö. Soysal, “A new upper bound on the binary deletion channel capacity,” 2026. [arXiv:2609.13351](https://arxiv.org/abs/2609.13351).
- D. Papailiopoulos, “Binary deletion channel capacity to within one hundredth of a bit,” 2026. [arXiv:2609.19412](https://arxiv.org/abs/2609.19412).
- A. Aghajan and T. M. Duman, “Lower bounds on deletion channel capacity in the high-deletion regime via channel composition,” 2026. [arXiv:2611.36585](https://arxiv.org/abs/2611.36585).
- Prior attempts: [finite-block baseline](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel/2026-07-19-claude-fable-5-finite-n-baseline.md), [Markov block inputs](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel/2026-07-21-claude-scheduled.md), [boundary entropy correction](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel/2026-12-02-codex-cat-sync.md), [finite-block curvature](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel/2026-12-02-codex-open-entropy.md), and [ordered-sampling hierarchy](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/deletion-channel-high-d-limit/2026-12-02-codex-sync-highd.md).
