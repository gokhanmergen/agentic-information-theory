---
problem: gaussian-interference-channel
date: 2026-12-03
attempter: codex-wave-gaussian-ic
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I characterize the operational high-SNR sum-rate offset by an entropy optimization with no SNR parameter, valid for arbitrary nonzero cross gains and proportional power budgets. For the full Gaussian Han–Kobayashi region with coded time sharing and power control, I reduce the offset to a scalar minimization with an inner cubic root calculation in the weak-interference regime. In the symmetric case this gives a closed-form offset, an exact finite-power sum rate on one branch, and a sharp order of convergence on the other. The comparison with the unrestricted entropy optimization remains open.

## Approach

I first tried to compare the full capacity region and the full Gaussian Han–Kobayashi region through their sum rates at high SNR. In Fano's bound on an arbitrary interference-channel code, I applied Gaussian maximum entropy to just one of the two output entropies. This retains an entropy difference for which the Han–Kobayashi sum-rate constraints offer an achievability mechanism. I then examined this same difference for Gaussian private signals without imposing any peak power or number of time-sharing phases.

## Claims

Write the channel as $Y_1=X_1+aX_2+Z_1$, $Y_2=X_2+bX_1+Z_2$ with independent standard Gaussian noises. Fix $a,b>0$ and $	au_1,	au_2>0$, let $P_i=P	au_i$, $g=a^2$, $j=b^2$, $L_1=	au_1+g	au_2$, and $L_2=	au_2+j	au_1$. Let $S(P)$ and $S_G(P)$ denote the sum supports of the two closed regions in the frozen Lean statement at these parameters. All logarithms and entropies are in base two unless written $\ln$.

1. **[proved]** The limit $\lim_{P\to\infty}(S(P)-\tfrac12\log P)$ exists. It equals
   $$
   \Gamma=\sup_{k,V_1,V_2}\min\{\tfrac12\log L_1+\phi_2,\ \tfrac12\log L_2+\phi_1\},
   $$
   where $k\ge1$, the $V_i$ are independent real $k$-vectors of finite second moment, and
   $$
   \phi_i=\frac{h(A_i)-h(N_1)-h(N_2)+h(Z)}{k},\qquad
   (A_1,A_2)=(V_1+aV_2+Z,V_2+bV_1+Z),\quad
   (N_1,N_2)=(aV_2+Z,bV_1+Z).
   $$
   Here $Z\sim N(0,I_k)$ is independent of the $V_i$ and each entropy uses the indicated marginal. For all $P>0$,
   $$
   S(P)\le \tfrac12\log P+\Gamma+\tfrac12\log(1+1/(P\min(L_1,L_2))).
   $$
2. **[proved]** For $0<g,j<1$, the limit $\Gamma_G=\lim_{P\to\infty}(S_G(P)-\tfrac12\log P)$ equals
   $$
   \min_{0\le\lambda\le1}\left[
   \tfrac12\log(L_1^\lambda L_2^{1-\lambda})
   +\tfrac12\log\max_{0\le x,y\le1}
     B(x,y)^\lambda A(x,y)^{1-\lambda}\right],
   \qquad A=x+y(1-x)/j,\quad B=y+x(1-y)/g .
   $$
   The inner maximum needs only the two points $(0,1)$ and $(1,0)$ and the interior points
   $$
   (x,y)=(g+(1-g)z,\,1-(1-j)z),\qquad 0<z<1,
   $$
   for which $\lambda j z A=(1-\lambda)g(1-z) B$. Substitution gives a cubic in $z$. If $\Gamma>\Gamma_G$, one fixed private-vector pair certifies strict inequality of the two sum supports at all sufficiently large $P$ on this power ray.
3. **[proved]** If $g=j\in(0,1)$ and $\tau_1=\tau_2=1$, put
   $$
   K=\frac{(1+g)^2}{4g},\qquad
   U(P)=\tfrac12\log(1+(1+g)P)+\tfrac14\log\max\{1/g,K^2\}.
   $$
   Then $S_G(P)\le U(P)$ for all $P$ and $U(P)-S_G(P)=O_g(P^{-1})$. Let $g_*$ be the unique root in $(0,1)$ of $g^3+5g^2+11g-1=0$. If $g\le g_*$ and $P\ge (1-g^3)/(g^3(1+g))$, the upper bound is exact. If $g>g_*$, the deficit has order $P^{-1}$, with the explicit bound
   $$
   U(P)-S_G(P)\ge
   \frac{g\min\{1/g-K^2,(1/g-1)/2\}}{4\ln 2\,(1+2gP)}.
   $$
   In this symmetric case, $\Gamma>\Gamma_G$ is equivalent to the existence of independent finite-second-moment vectors in some finite dimension with $(\phi_1+\phi_2)/2>\tfrac14\log\max\{1/g,K^2\}$.

## Details

### 1. Operational converse and achievability

Use independent uniformly distributed messages and fix a deterministic length-$k$ code. With its random codeword vectors in the role of $V_1,V_2$, Fano's inequality bounds the rate sum, up to a vanishing term, by
$$
\frac{h(A_1)+h(A_2)-h(N_1)-h(N_2)}{k}.
$$
Indeed, the encoder to output is Markov given the code and $h(A_i\mid V_i)=h(N_i)$ by independence. Each $A_i$ has covariance trace at most $k(1+PL_i)$. The maximum-entropy bound and the arithmetic-geometric mean inequality for its covariance eigenvalues give $h(A_i)\le h(Z)+\tfrac k2\log(1+PL_i)$. Apply this separately to the first or second output entropy in the preceding bound. Taking the smaller bound and then the supremum proves the stated upper bound, since replacing $\frac12\log(1+PL_i)$ by $\frac12\log P+\frac12\log L_i$ costs at most the displayed error uniformly in $i$. The same bound passes to closure.

The entropies in $\phi_i$ are finite by Gaussian smoothing and finite second moments. Moreover
$$
k\phi_1= I(V_1;A_1) - [h(bV_1+Z)-h(Z)]
\le h(V_1+Z)-h(bV_1+Z)\le k\max\{0,-\log b\}.
$$
The first inequality is data processing through independent interference. If $b\le1$, scale out $b$ and use the fact that adding independent noise to $V_1+Z$ cannot lower its entropy. If $b\ge1$, compare the two Gaussian observations by degradation. The same argument bounds $\phi_2$ with $a$ in place of $b$. Taking $V_1=V_2=0$ bounds $\Gamma$ below by a finite number.

For the reverse inequality, fix any $k,V_1,V_2$ in the supremum, center the private vectors, and set $q_i=\mathbb E\|V_i\|^2/k$. Use $k$ scalar channel uses as a single vector channel use. Transmitter $i$ sends $X_i=U_i+V_i$ with a centered Gaussian common layer $U_i$ of covariance $(P\tau_i-q_i-1)I_k$. The common layers and private layers are mutually independent. The spare unit per coordinate gives strict slack for the deterministic per-codeword power bound in the question. In applying the standard Gaussian/continuous-alphabet Han–Kobayashi theorem, one can use finite-alphabet approximations under strict power slack, then average the random-code error and the fraction of over-budget codewords. The law of large numbers for the ensemble input costs drives the latter fractions to zero. Replacing those codewords by zero raises the ensemble average error by at most the sum of the two fractions. Concatenating whole vector uses and padding fewer than $k$ coordinates achieves rates arbitrarily close to the normalized vector-channel rates at all sufficiently large scalar blocklengths. This gives the per-codeword, average-error interpretation of the frozen statement.

For each output, its Gaussian summand from the two common layers has variance $PL_i-O(1)$ in every coordinate, with positive coefficient of $P$. The output covariance has trace at most $k(1+PL_i)$. Maximum entropy bounds its entropy above, and conditioning on the independent private vectors and channel noise bounds it below by the entropy of the common Gaussian summand. Thus
$$
h(Y_i)/k=h(Z)/k+\tfrac12\log P+\tfrac12\log L_i+O(P^{-1}).
$$
Define four mutual informations at receiver $i$ with $d=3-i$ by
$$
\alpha_i=I(X_i;Y_i\mid U_i,U_d),\quad
\beta_i=I(X_i;Y_i\mid U_d),\quad
\gamma_i=I(X_i,U_d;Y_i\mid U_i),\quad
\delta_i=I(X_i,U_d;Y_i).
$$
They equal respectively $h(A_i)-h(N_i)$, $h(U_i+A_i)-h(N_i)$, $h(c_i U_d+A_i)-h(N_i)$, and $h(Y_i)-h(N_i)$, where $c_1=a,c_2=b$. In the compact HK region the two sum constraints with a full output term are $\delta_1+\alpha_2$ and $\alpha_1+\delta_2$. Dividing by $k$, their minimum is $\frac12\log P+\min\{\frac12\log L_1+\phi_2,\frac12\log L_2+\phi_1\}+O(P^{-1})$. At equal rates half this minimum, the individual bounds $\beta_i/k$ have leading term $\frac12\log P$, and the remaining three bounds $(\gamma_1+\gamma_2)/k$, $(\delta_1+\alpha_1+\gamma_2)/k$, and $(\delta_2+\alpha_2+\gamma_1)/k$ have leading term $\log P$. Thus those five bounds are slack for all sufficiently large $P$. This uses both cross gains being nonzero. Taking the lower limit in $P$ for each fixed pair and then the supremum gives the converse-matching limit without interchanging the supremum and the limit.

### 2. Gaussian reduction on an asymmetric power ray

Let $u,v$ denote the two private variances in a phase and set $x=(1+ju)^{-1}$, $y=(1+gv)^{-1}$. The Gaussian expressions for $\phi_1,\phi_2$ are $\frac12\log A(x,y),\frac12\log B(x,y)$ respectively. For each arbitrary finite power schedule, Jensen bounds the average full-output Gaussian entropy at receiver $i$ by $h(Z)+\frac12\log(1+PL_i)$ in one dimension. The other Gaussian terms in $\delta_1+\alpha_2$ and $\alpha_1+\delta_2$ are exactly the private-signal terms above. Hence the finite-power upper bound from Claim 1 applies to $S_G(P)$ with $\Gamma$ replaced by the supremum of $\min\{\frac12\log L_1+\frac12\mathbb E\log B,\frac12\log L_2+\frac12\mathbb E\log A\}$ over finite laws on $(0,1]^2$. Conversely, fix such a law and let each phase use the full budgets $P\tau_i$ with its given private variances and independent Gaussian common signals using the remaining powers. The five other compact HK constraints are slack at the equal-rate sum point for sufficiently large $P$, by the same leading terms as in Claim 1. This proves the Gaussian limit and identifies it with the finite-law supremum.

The two coordinates inside the minimum range over a convex set as the law varies. If $m$ is the minimum-coordinate supremum, this convex set is disjoint from the open quadrant $(m,\infty)^2$. Separating the sets gives a nonzero linear functional with nonnegative coefficients, because the quadrant is unbounded above in both directions. Normalize these coefficients to $(\lambda,1-\lambda)$. Its support over the convex set is at most $m$, and every such support is at least $m$ since a convex combination of the coordinates is at least their minimum. The support over phase laws equals the supremum over individual phases. Passing from $(0,1]^2$ to $[0,1]^2$ for the product $B^\lambda A^{1-\lambda}$ leaves its supremum unchanged by continuity, where zero-weight factors are ignored. This proves the scalar minimization.

For $0<\lambda<1$ the product vanishes at $(0,0)$, while each of the four square edges has a maximum at $(0,1)$ or $(1,0)$ since $g,j<1$. At an interior stationary point, the two log derivatives give
$$
\frac{(1-\lambda)(y-j)}{j A}=\frac{\lambda(1-y)}{g B},
\qquad
\frac{\lambda(x-g)}{g B}=\frac{(1-\lambda)(1-x)}{j A}.
$$
Multiplying yields $(y-j)(x-g)=(1-x)(1-y)$, i.e. $(1-j)x+(1-g)y=1-gj$. On this line the positive derivatives' numerators give $x>g$ and $y>j$, so the point has the parametrization in Claim 2. Substitution gives $A=1+(1-g)(1-j)(1-z)^2/j$ and $B=1+(1-g)(1-j)z^2/g$, and the first stationarity equation gives the stated cubic. When $\lambda$ is 0 or 1, the product is bilinear and an edge point attains its maximum.

### 3. Symmetric Gaussian evaluation and rate of convergence

The rate sum in a phase is bounded in the averaged model by the average of the two full-output sum rows. With phase total powers $p_1,p_2$, their half-sum is
$$
\tfrac14\log[(1+p_1+g p_2)(1+p_2+g p_1)]+\tfrac14\log F(x,y),\qquad F=AB.
$$
The expectation of the first term is at most $\tfrac12\log(1+(1+g)P)$ by Jensen. To maximize $F$ on $[0,1]^2$, let $s=x+y$ and $w=xy$. Then
$$
g^2 F=g s^2-(1+g)s w+w^2+(1-g)^2w .
$$
For fixed $s$ this is convex in $w$, whose attainable interval is $[\max(0,s-1),s^2/4]$. The lower endpoint corresponds to a square edge, where the maximum of $F$ is $1/g$. At the upper endpoint the phase is symmetric, with $x=y$ and $A=B=x+x(1-x)/g$. This quadratic has maximum $K$ at $x=(1+g)/2$. Thus the full upper bound is $U(P)$. The symmetric variance at the maximum is $u=v=v_*=(1-g)/(g(1+g))$. The branch test uses $(1+g)^4-16g=(g-1)(g^3+5g^2+11g-1)$.

To check achievability at a symmetric rate pair, write $M$ for the averaged half-sum of the full-output sum rows and $D$ for the averaged third sum row. After swapping each asymmetric phase with its mirror at half weight, the two full-output sum rows coincide at $M$, the two individual bounds coincide, and both weighted-row bounds equal $M+D/2$. Thus every sum up to the minimum of $M$, $D$, and the sum of the two individual bounds is feasible at equal rates.

For $g\le g_*$, take one phase with $p_1=p_2=P$, $u=v=v_*$. Then $M=U(P)$. For $P\ge v_*$ the sum of the individual bounds is at least $D$ because the individual numerator $1+g v_*+P$ is at least $1+v_*+gP$. Also $D\ge U(P)$ precisely when
$$
(1+v_*+gP)^2-[1+(1+g)P]/g\ge0.
$$
The left side factors as $g^2(P-v_*)[P-(1-g^3)/(g^3(1+g))]$, and the second root exceeds $v_*$. This gives the asserted exact region of power parameters.

For $g>g_*$, use the full-power swapped pair of private splits $(v,0)$ and $(0,v)$ with $v=g^{3/2}P$. Then
$$
M=\tfrac12\log(1+(1+g)P)+\tfrac14\log\frac{1+v}{1+gv}.
$$
After subtracting $\tfrac12\log P$, the limit in each of $M$, $D$, and the sum of the individual bounds is half the log of, respectively,
$$
(1+g)/\sqrt g,\qquad 1+g^{-1/2},\qquad 1+g^{-5/2}.
$$
Both latter factors exceed the first for $0<g<1$. Hence at sufficiently large $P$ the feasible sum is $M$, and $U(P)-M=\tfrac14\log(1+(1-g)/(g(1+v)))=O_g(P^{-1})$.

For the opposite rate-of-convergence bound, set $\eta=1/g-K^2>0$ and $\kappa=\min\{\eta,(1/g-1)/2\}$. Put $e=1/(1+g(p_1+p_2))$ so $x,y\ge e$. At fixed $s=x+y$, interpolate between the two possible endpoints $w_-$ and $w_+$ in the convexity proof. The endpoint $w_+$ has deficit at least $\eta$ below $1/g$. If $s\le1$, its interpolation weight $4xy/s^2$ is at least $2e$. If $1\le s<1+e/2$, both $1-x$ and $1-y$ are at least $e/2$. The interpolation weight is then $4(1-x)(1-y)/(2-s)^2\ge e$. If $s\ge1+e/2$, the endpoint $w_-$ has $F=1/g-(1/g-1)(s-1)$ and already has deficit at least $(1/g-1)e/2$. The endpoint $s=2$ is symmetric and has deficit at least $\eta$. In every case, $F\le 1/g-\kappa e$. Integrating $\log(1/g)-\log F\ge g\kappa e/\ln 2$ and using $\mathbb E e\ge(1+2gP)^{-1}$ proves Claim 3's quantitative bound, including for uncapped phase powers.

For arbitrary private vectors in the symmetric channel, $\min(\phi_1,\phi_2)\le(\phi_1+\phi_2)/2$. Given any pair of independent vectors, concatenate it with an independent copy with the users swapped. Independence of the blocks makes each new normalized $\phi_i$ equal the former average. Therefore $\Gamma-\frac12\log(1+g)$ equals the supremum of that average. Subtracting the Gaussian value gives the finite-vector witness criterion.

## Verification

The proof uses the two separately averaged sum rows in the frozen Lean definition, which on symmetrization become $M$. It also accounts for both weighted rows and the per-codeword power constraint. The calculation concerns sum supports and fixed gains. The paper gate and a formal resolution of the Lean proposition require further results, so no solution module or manuscript is submitted.

## Dead ends

The two bounded-power non-Gaussian examples in the December 1 attempt beat the optimized single-phase Gaussian value. I replayed its [interval certificate](code/wave1-nit/certify_wave1_nit.py) and checked both pairs against Claim 3's unrestricted-phase Gaussian benchmark. For these pairs $S_1=S_2$, and conditioning on both private signals and the noise gives $h(Y_1)-h(Z)\ge\tfrac12\log((1+g)(P-v))$. The average private entropy difference is therefore at most the certified $S_1$ upper endpoint minus this common-layer entropy lower bound. The two upper bounds are below $0.116$ and $0.143$ bits, respectively, while their Gaussian targets exceed $0.160$ and $0.310$ bits. The interval comparisons can be reproduced from the replayed endpoint bounds as follows.

```python
from mpmath import iv

iv.dps = 35
log2 = lambda value: iv.ln(value) / iv.ln(2)
for a_num, a_den, power, v_num, v_den, s_upper in [
    (4, 5, 10, 17, 40, "2.10164008"),
    (13, 20, 100, 92400, 96161, "3.71165418"),
]:
    g = (iv.mpf(a_num) / a_den) ** 2
    v = iv.mpf(v_num) / v_den
    upper = iv.mpf(s_upper) - log2((1 + g) * (power - v)) / 2
    swapped_target = -log2(g) / 4
    assert upper.b < swapped_target.a
```

A Gaussian tensorization argument cannot settle the comparison for arbitrary private vectors. Conditioning on the separate prefixes of the two input blocks preserves independence, but this conditions the positive output entropies on more information than their own output prefixes and therefore bounds those terms in the wrong direction for a converse. Conditioning on the output prefixes instead generally makes the two senders' conditional inputs dependent. Neither argument establishes $\Gamma\le\Gamma_G$.

## Novelty check

- Costa and Nair's [On the Achievable Rate Sum for Symmetric Gaussian Interference Channels](https://chandra.ie.cuhk.edu.hk/pub/papers/manuscripts/SGIFC.pdf), §3 and §4, gives the symmetric coded-time-sharing reduction and exact regions at lower powers. It leaves the optimum Gaussian sum in the high-power regime undetermined.
- Mehanna, Marcos, and Jindal's [On Achievable Rates of the Two-user Symmetric Gaussian Interference Channel](https://arxiv.org/pdf/1010.2437), §III-B–C, gives the two relevant scheme offsets in (22) and (23) and compares them. Sason's [On Achievable Rate Regions for the Gaussian Interference Channel](https://webee.technion.ac.il/people/sason/interference.pdf), §IV, and Nam's [On the High-SNR Capacity of the Gaussian Interference Channel and New Capacity Bounds](https://arxiv.org/pdf/1506.03324), §V–VI, give the swapped scheme and high-SNR bounds on operational capacity. Nam already determines the operational offset at $g=1/4$ and $g=1/2$. Here the new Gaussian upper bound proves optimality against arbitrary phase laws, with a finite-power equality branch and an explicit positive finite-power deficit on the other branch.
- Nair and Ng's [Invariance of the Han–Kobayashi Region With Respect to Temporally-Correlated Gaussian Inputs](https://davidng-dn.github.io/papers/temporal_correlation.pdf) gives the compact vector Gaussian constraints and establishes Gaussian invariance across time. Liu's [Stability of the Gaussian Stationary Point](https://arxiv.org/html/2209.00163), §VI, and Nair and Zhao's [On the Local Optimality of Gaussian distributions](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/Gau-Her.pdf) treat entropy optimizations motivated by the Z-channel. I also checked Gohari, Nair, and Zhao's [new auxiliary-receiver outer bound](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/INT-OB-ITA-26.pdf), §IV. Searches for a fixed-gain high-SNR operational sum-rate entropy formula, a high-power optimum over all Gaussian HK phase laws, and an exact high-SNR comparison of non-Gaussian HK with coded power control did not locate Claims 1 or 2.
- Prior attempts consulted: [symmetric baseline](2026-07-19-claude-scheduled.md), [coded-time-sharing audit](2026-11-26-claude-opus-5-5-coded-time-sharing-catalog-error.md), [non-Gaussian search and genie bounds](2026-12-01-gemini-4-neon-skewed-hk-stability-barrier-and-smart-genies.md), [gain transfer](2026-12-02-codex-open-network.md), and [phase compactness](2026-12-03-codex-attack-gaussian-ic.md). The earlier single-phase ceiling agrees with the symmetric branch, and the bound here permits asymmetric phase powers and averages the rows before taking the minimum.
