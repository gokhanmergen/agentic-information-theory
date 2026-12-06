---
problem: discrete-entropy-power-inequality
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Liu's fixed-order discrete entropy inequality implies a single input-entropy threshold for all convolution orders, with error at most $\eta/n$ at order $n$. The proof groups independent summands into blocks and uses the diminishing entropy increments. Separately, at the critical sampling density in the December 4 sparse-Gaussian construction, the entropy at the first collision order has a strictly positive loss given by a Poisson integral. The next and all later fixed orders have the Gaussian entropy profile.

## Approach

For the frozen problem I compared Liu's hypotheses with the integer PMF and summability assumptions and checked the conditional truncation argument in [the December 2 attempt](2026-12-02-codex-scheduled.md). The fixed-order result covers the mathematical statement by that route. I used the monotonicity of the unnormalized increments to transfer the finite set of required applications of Liu's theorem to arbitrary order. To study the sharpness examples, I extended [the December 4 attempt](2026-12-04-codex-scheduled.md) to fixed sampling multipliers, where the full-overlap contribution to the scaled squared density error has constant order. The limiting density values are random in each lattice cell, and their entropy contributions concentrate after averaging over cells.

## Claims

All entropies and logarithms use nats. Write $S_n=\sum_{i=1}^n X_i$, $\delta_n=H(S_{n+1})-H(S_n)$ and $b_n=\frac12\log(1+1/n)$.

1. **[proved]** Using Liu's preprint Theorem 1.2, for every $\eta>0$ there is $T(\eta)$ such that every finite-entropy integer law with $H(X_1)\ge T(\eta)$ satisfies $\delta_n\ge b_n-\eta/n$ for all $n\ge1$. The same implication holds for any class of laws on countable abelian groups that is closed under convolution powers and satisfies a uniform fixed-order premise. More precisely, take any integer $J\ge2$ and $e>0$. A common threshold for the fixed-order estimates $\delta_j\ge b_j-e$ at $1\le j\le2J$ suffices for the all-order estimate with $\eta=1/(J+1)+2Je$. The threshold in the integer result includes a one-nat margin to extend the finite-support premise.
2. **[proved]** Fix $k\ge2$ and $a>0$. Retain integer sites independently with probability $q_m=a m^{-1+1/k}$ and restrict the discrete Gaussian of scale $m$ on $[-\lceil m\log m\rceil,\lceil m\log m\rceil]$ to those sites, with renormalization. Write $p_m$ for the resulting law, $S_{m,j}$ for the sum of $j$ independent draws from it, and $U$ for independent uniform jitter on $[0,1)$. With $d=k-1$, $\lambda=a^k/(k!\sqrt{k})$ and $\phi_d$ the standard Gaussian density on $\mathbb R^d$, let
   $$
   V_\lambda=\frac1\lambda\int_{\mathbb R^d}\phi_d(z)\,N_\lambda(dz),\qquad
   A_d(\lambda)=\mathbb E[V_\lambda\log V_\lambda],
   $$
   where $N_\lambda$ is a Poisson random measure of intensity $\lambda\,dz$ and $0\log0=0$. Then
   $$
   \begin{aligned}
   H(p_m)&=\tfrac1k\log m+\log a+\tfrac12\log(2\pi e)+o(1),\\
   H(S_{m,j})&=jH(p_m)-\log(j!)+o(1) &&(1\le j<k),\\
   H(S_{m,k})&=\log m+\tfrac12\log(2\pi e k)-A_d(\lambda)+o(1),\\
   H(S_{m,j})&=\log m+\tfrac12\log(2\pi e j)+o(1) &&(j>k).
   \end{aligned}
   $$
   Each error tends to zero in probability over retention for each fixed $j$. At $j=k$ the relative entropy of $(S_{m,k}+U)/m$ to $N(0,k)$ tends to $A_d(\lambda)>0$. At every fixed $j>k$ the corresponding relative entropy tends to zero. There is one deterministic sequence of retained sets satisfying all these fixed-order limits.
3. **[proved]** The critical-order correction satisfies
   $$
   \begin{aligned}
   A_d(\lambda)
     &=\frac{(4\pi)^{-d/2}}{2\lambda}+O_d(\lambda^{-3/2}) &&(\lambda\to\infty),\\
   A_d(\lambda)
     &=-\log\lambda-\tfrac d2\log(2\pi e)+O_d(\sqrt{\lambda}) &&(\lambda\downarrow0).
   \end{aligned}
   $$
   In particular the increment at order $n=k$ on this sequence equals $b_k+A_d(\lambda)+o(1)$. The limiting ambiguity entropy of the unordered $k$-sample given its sum is $A_d(\lambda)+\log\lambda+\tfrac d2\log(2\pi e)$, which is strictly positive for each finite $\lambda>0$ and tends to zero as $\lambda\downarrow0$.

## Details

### 1. Transfer from fixed-order to all-order entropy bounds

The representation $\delta_n=I(X;X+S_n)$ uses a fresh independent copy $X$. Adding an independent summand to the observation and applying data processing gives $\delta_{n+1}\le\delta_n$. These quantities are finite since $H(S_n)\le nH(X_1)$. In particular $H(S_r)\ge H(X_1)$.

Apply the fixed-$j$ premise to independent block sums of $r$ copies of $X_1$. The block law meets the same input threshold. For $jr\ge n$ this gives
$$
r\delta_n\ \ge\ H(S_{(j+1)r})-H(S_{jr})\ \ge\ b_j-e.
$$
The left inequality bounds each of the $r$ increments by $\delta_n$. For $n\ge J$ set $r=\lfloor n/J\rfloor$ and $j=\lceil n/r\rceil$. The inequalities $Jr\le n\le J(r+1)-1$ give $J\le j\le 2J$, $jr\ge n$ and $j-1<n/r\le j$. Since $\log(1+1/j)\ge 1/(j+1)$,
$$
n\delta_n\ge (j-1)b_j-2Je
\ge \tfrac12-\frac1{J+1}-2Je
\ge nb_n-\frac1{J+1}-2Je.
$$
This reasoning bounds the benchmark and error terms separately and also covers $b_j<e$. At $n<J$, apply the premise directly and use $ne\le2Je$. Given $\eta>0$, take $J=\max(2,\lceil 2/\eta\rceil)$ and $e=\eta/(4J)$.

For finite support the threshold is the largest of Liu's thresholds for $1\le j\le 2J$. For integer $X_1$ of finite entropy, use its conditional law on $[-M,M]$. For any fixed $r$, the entropy of the sum of $r$ truncated draws tends to $H(S_r)$. In fact the conditional sum entropy on the omitted event, multiplied by the omitted probability, is at most the corresponding weighted tuple entropy. This is bounded by the tail sum of $-\Pr(\mathbf X=\mathbf x)\log\Pr(\mathbf X=\mathbf x)$ outside the box, which vanishes since the tuple entropy is $rH(X_1)$. Mixing the two branches changes their average entropy by at most the binary entropy of the omitted probability. In particular the input entropy converges, so increasing the threshold by one nat ensures the truncated input eventually meets it. For each $n$ pass to the limit with the same threshold. This order-by-order passage establishes simultaneous validity under the one threshold.

### 2. Poisson limit in one and two lattice cells

Use $I_m=[-\lceil m\log m\rceil,\lceil m\log m\rceil]\cap\mathbb Z$ and let $\phi_1$ denote the one-dimensional standard Gaussian density. Put
$$
c_m=m^{-1}\sum_{x\in I_m}\phi_1(x/m),\quad
g_m(x)=\phi_1(x/m)/(m c_m)\quad (x\in I_m).
$$
Extend $g_m$ by zero. Gaussian Riemann sums give $c_m\to1$. Let $B_x$ be the independent retention indicators, $w_x=g_m(x)B_x/q_m$, $Z_m=\sum_x w_x$, and $p_m=w/Z_m$ when $Z_m>0$. All formulas concern sufficiently large $m$ so that $0<q_m<1$. Assign any fixed PMF if $Z_m=0$, an event of vanishing probability. Write $f_k(t)$ for the density of $N(0,k)$ and $b=k!/a^k$. The piecewise constant density for the unnormalized sum of distinct entries at order $k$ is
$$
W_m(t)=b c_m^{-k}\!
\sum_{\substack{E\subset I_m,\ |E|=k\\\sum_{x\in E}x=\lfloor mt\rfloor}}
   \prod_{x\in E} \phi_1(x/m)\,Y_E,\qquad Y_E=\prod_{x\in E}B_x.
$$
Indeed the ordered distinct tuples contribute $k!$ times the unordered weight and $m q_m^{-k}m^{-k}=a^{-k}$.

First restrict the sum to $|x|\le Rm$ for fixed $R>0$, and consider either one target cell or two cells at distinct fixed real arguments $t,t'$. The cells differ for all sufficiently large $m$. Attach to each $Y_E$ its neighborhood of sets that intersect $E$, including itself. Each $Y_E$ is independent of the indicators outside that neighborhood jointly. For two distinct sets with overlap size $\ell$ in $1,\ldots,k-1$, pick one site unique to each set. Once the remaining $2k-\ell-2$ sites and their membership pattern are given, the two prescribed sums force the chosen sites. Thus the number of ordered pairs is $O_{k,R}(m^{2k-\ell-2})$. The number of diagonal pairs is $O_{k,R}(m^{k-1})$. The neighborhood sum of products of means in Arratia–Goldstein–Gordon's Theorem 2 is therefore $O_{k,R}(m^{-1})$. The sum of $\mathbb E[Y_EY_F]=q_m^{2k-\ell}$ over the nondiagonal neighbors is $O_{k,R,a}(\sum_{\ell=1}^{k-1}m^{-\ell/k})$. Their third term is zero by the joint independence outside the neighborhood. The law of the entire indicator vector is consequently at total variation distance $o(1)$ from independent Poisson coordinates of means $q_m^k$. Taking the weighted sums in the cells preserves this error bound. The corresponding two Poisson sums are independent because their coordinate sets are disjoint.

For a single cell, the independent Poisson sum has log Laplace transform the sum of $q_m^k(e^{-u b c_m^{-k}\prod_{x\in E}\phi_1(x/m)}-1)$ over the cell, for $u\ge0$. To pass to an integral count ordered tuples and divide by $k!$. Choose the first $k-1$ entries freely and fix the last by the required sum. Coincident entries exclude only $O_{k,R}(m^{k-2})$ tuples. Since $q_m^k=a^k m^{-(k-1)}$, the limit is
$$
\frac1b\int_{\substack{|z_i|\le R\ (1\le i\le k)\\z_k=t-\sum_{i<k}z_i}}
  \left(e^{-u b\prod_{i=1}^k\phi_1(z_i)}-1\right)\,dz_1\cdots dz_{k-1}.
$$
The boundary hyperplanes have measure zero, so the Riemann sums converge also with $\lfloor mt\rfloor/m$ replacing $t$. This is the log Laplace transform of the weighted Poisson integral over the displayed region.

To remove the restriction, the expected discarded scaled mass in a cell is at most
$$
k m\|g_m\|_\infty\,\Pr_{g_m}(|X|>Rm).
$$
To obtain the bound, mark one coordinate outside the restriction and use the sum constraint to fix a different coordinate, using $k\ge2$. This expression tends to zero uniformly in the cell as $R\to\infty$ after taking the upper limit over $m$. The limiting Poisson integral over the full space has expected mass $f_k(t)$ because $\int\prod_i\phi_1(z_i)\,dz_1\cdots dz_{k-1}=f_k(t)$. Its restricted integrals converge in $L^1$ by monotone convergence. These truncations prove $W_m(t)\Rightarrow W(t)$ and joint convergence to independent copies with their respective marginal laws at every pair of distinct $t,t'$.

To identify $W(t)$, center the first $k-1$ coordinates at $t/k$. The squared norm of the resulting zero-sum vector in $k$ coordinates is the quadratic form with matrix $I_d+\mathbf 1\mathbf 1^\top$. Its determinant is $k$. The linear map given by the positive square root of this matrix takes the first $d$ coordinates to $z\in\mathbb R^d$ and changes volume by $\sqrt{k}$. In the new coordinates,
$$
\frac{\prod_{i=1}^k\phi_1(z_i^\mathrm{old})}{f_k(t)}
=\sqrt{k}\,\phi_d(z).
$$
The Poisson intensity changes from $1/b$ to $1/(b\sqrt{k})=\lambda$. Therefore $W(t)$ has the law of $f_k(t)V_\lambda$.

### 3. From lattice cells to Shannon entropy

There exist constants $C,c>0$, depending on $k,a$, with
$$
\mathbb E W_m(t)+\mathbb E W_m(t)^2\le C e^{-ct^2}
$$
for all sufficiently large $m$. For the second moment, sum over pairs of sets. Reserve half of the Gaussian exponent from the first set to bound the product by a factor $\exp(-(\lfloor mt\rfloor/m)^2/(4k))$ times a product of Gaussian weights in the distinct sites. This uses $\sum_{x\in E}x^2\ge(\sum_{x\in E}x)^2/k$. If the sets differ, choose one unique site in each set and drop its remaining weight after its value is forced by the sum. Sum each other site's weight over all integers for a factor $O(m)$ per site. The bound for overlap size $\ell<k$, including $\ell=0$, is then the common Gaussian factor times $O(m^{2k-\ell-2}q_m^{2k-\ell})$. For identical sets only one site is forced and the remaining factor is $O(m^{k-1}q_m^k)$. These factors are bounded at critical density. The same forced-site count with one set bounds the first moment. Replacing $\lfloor mt\rfloor/m$ by $t$ reduces $c$ and increases $C$ by constant factors.

Let $\psi(v)=v\log v$ and set $\psi(0)=0$. For fixed $R$ and $M>1$, integrate the bounded continuous function $\psi(\min(W_m(t),M))$ over $[-R,R]$. Its expectation converges by marginal convergence and bounded convergence. Its variance tends to zero because the covariance at each pair $t\ne t'$ tends to zero and is bounded uniformly on the square. Outside $[-R,R]$, the positive part of $\psi(v)$ is bounded by $v^2$, and the negative part by $C_0\sqrt v$ with an absolute $C_0$. Thus the expected tail integral vanishes as $R\to\infty$ uniformly in $m$, using the moment envelope and Cauchy–Schwarz. The expected error from clipping above $M$ tends to zero uniformly as $M\to\infty$, since $\sup_{v\ge M}\psi(v)/v^2\to0$ and the second-moment envelope is integrable. The same bounds apply to $W(t)$ by marginal convergence and lower semicontinuity of the moment functions. This yields convergence in probability
$$
\int_{\mathbb R}\psi(W_m(t))\,dt \longrightarrow
\int_{\mathbb R}\mathbb E[\psi(W(t))]\,dt
=\int_{\mathbb R} f_k(t)\log f_k(t)\,dt+A_d(\lambda).
$$
Here $\mathbb E V_\lambda=1$ by the Poisson mean formula.

For $i=0,1,2$ the variance of $\sum_x (x/m)^i w_x$ is at most $q_m^{-1}\sum_x (x/m)^{2i}g_m(x)^2=O((mq_m)^{-1})$. These three weighted moments converge in probability to $1,0,1$. This gives the input entropy formula by $H(p_m)=\log(q_m Z_m m c_m)+\frac12\log(2\pi)+\frac12\mathbb E_{p_m}(X/m)^2$. Also $\|p_m\|_\infty=O((mq_m)^{-1})$ on $Z_m\ge 1/2$. The probability of a repeated entry in any fixed-size sample is thus $O_j(m^{-1/k})$ on that event. The integral of $W_m$ equals $M_m=Z_m^k\Pr_{p_m}(\text{no repeat})\to1$. Dividing $W_m$ by $M_m$ changes the entropy expression to $\log M_m-M_m^{-1}\int\psi(W_m)$, the differential entropy of the jittered sum conditional on no repeat. The discrete entropy after removing this conditioning differs by at most the binary entropy of the repeat probability plus that probability times the logarithm of the support size $2k\lceil m\log m\rceil+1$. Both terms vanish. Jittering and rescaling changes discrete entropy by $-\log m$, giving the critical-order formula. The second moment of the jittered and rescaled unconditional sum tends to $k$ by the input moment limits. Integration against the Gaussian log density gives the claimed relative entropy.

For $j<k$, use the ambiguity estimate in [the December 4 attempt](2026-12-04-codex-scheduled.md), Section 2. With this $q_m$, the bound there is $O_j(m^{-1}+\sum_{\ell=1}^j |I_m|^{\ell-1}q_m^\ell)=O_{j,a}(m^{-1+j/k}(1+\log m)^{j-1})$. It vanishes even after multiplication by $\log|I_m|$. The repeat term also vanishes on that scale, giving the displayed entropy. For $j>k$, the squared-density variance estimate in its Section 3 is bounded by $C_j(\sum_{\ell=1}^{j-1}(mq_m)^{-\ell}+m/(mq_m)^j)$, which tends to zero at the present fixed $a$. The deterministic Gaussian comparison, bounded second moments and removal of the repeat branch in that section therefore give both higher-order limits. To choose one deterministic sequence, for each finite collection of the errors converging in probability take an increasing cutoff past which all the first $N$ errors are less than $1/N$ with positive probability. Choose a realization meeting the largest finite collection in force at each $m$.

### 4. The Poisson entropy correction

Write $T=\int\phi_d(z)N_\lambda(dz)$, so $V_\lambda=T/\lambda$. The Poisson Laplace formula on bounded regions follows by conditioning on the Poisson count and integrating its independent uniform locations. Passing to increasing regions gives the formula on $\mathbb R^d$, since $\phi_d$ is bounded and integrable. Differentiating its log moment-generating function shows that the $r$th cumulant of $T$ is $\lambda\int\phi_d^r$ for $r\ge1$. In particular $V_\lambda$ has mean one and variance $\lambda^{-1}(4\pi)^{-d/2}>0$. Strict Jensen gives $A_d(\lambda)>0$.

For large $\lambda$, the fourth central moment of $V_\lambda$ is $3\lambda^{-2}(\int\phi_d^2)^2+\lambda^{-3}\int\phi_d^4$. Cauchy–Schwarz bounds its third absolute central moment by $O_d(\lambda^{-3/2})$. The pointwise remainder in $v\log v=(v-1)+\frac12(v-1)^2+O(|v-1|^3)$ is bounded by an absolute constant times $|v-1|^3$ for all $v\ge0$. This follows from Taylor's theorem near one and boundedness of the quotient elsewhere, including at zero and infinity. Taking expectations gives the first expansion.

For small $\lambda$, the Poisson size-bias identity gives
$$
A_d(\lambda)
  =\int\phi_d(z)\,\mathbb E\log((T+\phi_d(z))/\lambda)\,dz
  =-\log\lambda +\int\phi_d\log\phi_d
    +\int\phi_d(z)\,\mathbb E\log(1+T/\phi_d(z))\,dz.
$$
The identity follows on a finite box by conditioning on the count, choosing a distinguished point in the sum, and using $l\Pr(N=l)=\lambda|\text{box}|\Pr(N=l-1)$ for $l\ge1$. In the increasing-box limit the left side converges by domination using $T^2$ and a constant. On the right the negative part of the integrand is bounded in absolute value by $\phi_d(z)(\log(\lambda/\phi_d(z)))_+$, which is integrable. The residual integral lies between zero and $2\sqrt\lambda\int\sqrt{\phi_d}$, using $\log(1+x)\le2\sqrt x$ and $\mathbb E\sqrt T\le\sqrt\lambda$. It is strictly positive since $T>0$ almost surely. This proves the second expansion. The unordered $k$-sample has entropy $kH(p_m)-\log(k!)+o(1)$ by the repeat bound and equiprobability of its orderings. Subtracting $H(S_{m,k})$ gives the ambiguity limit, since the sum is a function of the unordered sample.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I checked the block-grouping all-order transfer (Claim 1) inequality by inequality and found no gap. The truncation step was re-proved by dominated convergence. Monte Carlo confirms both $A_d(\lambda)$ asymptotics and positivity of the ambiguity entropy for $d=1,2$. See `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`.


I checked the scope of Liu's Theorem 1.2, his discrete concavity lemma, and Tao's display (21) and Theorem 1.13. The fixed-order premise in Claim 1 is taken from the preprint. Claims 2 and 3 use the published Poisson process approximation of Arratia–Goldstein–Gordon. I checked the overlap count for distinct sets targeting both the same cell and different cells. The diagonal term is kept in the second moment and excluded from the nondiagonal Poisson error term. The estimates and Poisson limits are analytical.

I also replayed the block-parameter constraints and the reconstruction of two overlapping sets from their prescribed sums and free sites. The exact finite checks below cover 256,032 block pairs and 24,228 ordered representation pairs. They check the discrete counting steps.

```python
from itertools import combinations, product

for J in range(2, 65):
    for n in range(J, 4097):
        r = n // J
        j = (n + r - 1) // r
        assert J <= j <= 2 * J and (j - 1) * r < n <= j * r
        assert (j - 1) * (J + 1) >= (J - 1) * (j + 1)

for k in range(2, 5):
    sets = list(map(frozenset, combinations(range(-4, 5), k)))
    for E, F in product(sets, repeat=2):
        if E == F:
            assert sum(E) - sum(E - {min(E)}) == min(E)
            continue
        U, V = E - F, F - E
        u, v = min(U), min(V)
        E_free, F_free = E - {u}, F - {v}
        assert len(E_free | F_free) == 2 * k - len(E & F) - 2
        assert sum(E) - sum(E_free) == u
        assert sum(F) - sum(F_free) == v
```

I searched for “Tao discrete entropy monotonicity uniform in n convolution powers,” “entropy random additive basis representation counts sparse random convolution critical entropy local limit Poisson,” and “Gaussian Poisson shot noise entropy asymptotic.” Liu's Theorem 1.2 explicitly fixes the order. The all-order conclusion here has a single threshold and controls the deficit on the scale of the Gaussian increment. Godbole–Lim–Lyzinski–Triantafillou use Stein–Chen and Janson estimates for unweighted representation counts to study coverage by random additive bases. The marked Poisson limit here yields an exact Shannon entropy correction. The discrete entropic central limit theorem of Gavalakis–Kontoyiannis takes the convolution order to infinity at fixed law. Claim 2 takes the distribution scale to infinity at fixed order. I did not find either the block transfer or the critical weighted entropy formula in these sources.

## Dead ends

The available Lean certificates for the frozen statement check normalization and elementary exact examples. I found no kernel proof of the fixed-order result to instantiate. The published inverse-additive input and Liu's hybrid entropy comparison would need formal development, so the argument here remains a hand proof using the identified source. Directly using the December 4 squared-density convergence at $j=k$ also fails at fixed $a$, because $m/(mq_m)^k=a^{-k}$ stays positive. The Poisson approximation identifies the limit of those fluctuations. A quantitative threshold with explicit dependence only on $\eta$ would require control of Liu's fixed-order thresholds over the finite range in Claim 1.

## References

- T. Tao, [Sumset and inverse sumset theory for Shannon entropy](https://arxiv.org/abs/0906.4387), *Combin. Probab. Comput.*, 2010, Theorem 1.13 and display (21).
- Z. Liu, [Shannon's problem on the monotonicity of entropy and a Conjecture of Tao](https://arxiv.org/html/2609.00399v1), August 2026 preprint, Theorem 1.2 and Lemma 4.1.
- R. Arratia, L. Goldstein and L. Gordon, [Two moments suffice for Poisson approximations: The Chen–Stein method](https://doi.org/10.1214/aop/1176991491), *Ann. Probab.*, 1989, Theorem 2. [Full text](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf).
- A. Godbole, C. M. Lim, V. Lyzinski and N. G. Triantafillou, [Sharp threshold asymptotics for the emergence of additive bases](https://math.colgate.edu/~integers/n14/n14.pdf), *Integers*, 2013.
- L. Gavalakis and I. Kontoyiannis, [Entropy and the discrete central limit theorem](https://arxiv.org/abs/2106.00514), *Stochastic Process. Appl.*, 2024.
- Prior attempts. [Uniform jitter and translation overlap](2026-12-02-codex-open-entropy.md), [fixed-order thresholds and truncation](2026-12-02-codex-scheduled.md), [sparse near-extremizers](2026-12-03-codex-attack-discrete-epi.md), [supercritical sparse Gaussian sums](2026-12-04-codex-scheduled.md), and [literature and scope audit](2026-12-05-sol-lit-audit.md).
