---
problem: mmse-dimension-single-crossing
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Both affine identities for the upper and lower MMSE dimensions in Wu and Verdú's Theorem 14 fail for a finite mixture of disjoint, scaled Cantor laws. The high-SNR error curves of the components average pointwise, which gives concavity of the lower dimension and convexity of the upper dimension.

For graph-directed self-similar laws, a differentiable change of coordinates with a similarity derivative on the support shifts the asymptotic MMSE phase by the logarithm of the local dilation. Averaging these shifts gives an exact limit criterion. It yields a one-dimensional $C^{1+1/8}$ diffeomorphism and a planar real-analytic conformal diffeomorphism that restore convergence for explicit singular laws with oscillating MMSE.

## Approach

The [literature audit](2026-12-05-sol-lit-audit.md) identifies the frozen Lean matrix implication with Reeves–Pfister–Dytso's known comparison. The remaining question in the problem asks for a characterization of singular laws whose normalized Gaussian MMSE converges.

I first tried to derive convergence from invariance of information dimension under changes of coordinates. The obstacle is that the entropy slope integrates the MMSE over log amplitude. The finite-label decomposition from the [2026-12-07 attempt](2026-12-07-codex-scheduled.md) retains the phase. Applying it to mixtures of shifted Cantor curves gives a counterexample to the published affine identities. Applying it to cylinders and comparing the Gaussian Bayes risks of a smooth map and its local affine approximation gives a pointwise transformation rule.

## Claims

For bounded $V$ in $\mathbb R^d$ and independent $Z\sim\mathcal N(0,I_d)$, write
$$
F_V(t)=e^{2t}\mathbb E\|V-\mathbb E[V\mid e^tV+Z]\|^2.
$$
Use natural logarithms. The lower and upper MMSE dimensions $\underline D(V)$ and $\overline D(V)$ are the liminf and limsup of $F_V(t)$ as $t\to\infty$.

1. **[proved]** For every countable mixture $\mu=\sum_j p_j\mu_j$ of laws supported on a common compact set, $F_\mu(t)=\sum_j p_jF_{\mu_j}(t)+o(1)$. In particular,
   $$
   \underline D(\mu)\ge\sum_jp_j\underline D(\mu_j),
   \qquad
   \overline D(\mu)\le\sum_jp_j\overline D(\mu_j).
   $$
   For a finite mixture with continuous component profiles of a common period, equality at either end holds exactly when all positive-weight profiles share an extremizing phase for that end. Both inequalities are strict in an equally weighted mixture of 256 disjoint affine copies of the binary base-256 Cantor law. Every component has lower dimension below $1/40$ and upper dimension above $1/3$, while both dimensions of the mixture lie in $(23/256,41/256)$.
2. **[proved]** Let $X_i$ be the law from vertex $i$ of the finite irreducible graph-directed similarity system of the [2026-12-07 attempt](2026-12-07-codex-scheduled.md). Suppose $f$ is $C^1$ on a neighborhood of the union $K$ of the supports and $Df(x)=\lambda(x)O(x)$ for $x\in K$, with $\lambda(x)>0$ and $O(x)$ orthogonal. In the nonlattice case $F_{f(X_i)}(t)\to d_R(X_i)$. In the lattice case, let $h$ be the span of closed-walk lengths and write the original profiles as $P(t+c_i)$ with $P$ continuous and $h$-periodic. Then
   $$
   F_{f(X_i)}(t)=\mathbb E[P(t+c_i+\log\lambda(X_i))]+o(1).
   $$
   In both cases $d_R(f(X_i))=d_R(X_i)$. In the lattice case the MMSE dimension exists exactly when
   $$
   \widehat P(k)\,\mathbb E[e^{2\pi \mathrm i k\log\lambda(X_i)/h}]=0
   \qquad\text{for every } k\in\mathbb Z\setminus\{0\},
   $$
   where $\widehat P(k)=h^{-1}\int_0^hP(t)e^{-2\pi\mathrm i kt/h}\,dt$.
3. **[proved]** If $X$ is a nonatomic scalar lattice self-similar input with period $h$ and distribution function $G$, the increasing $C^1$ diffeomorphism $f(x)=\int_0^x e^{hG(u)}\,du$ gives $D(f(X))=d_R(X)$. For the binary base-256 Cantor input, $f$ is $C^{1+1/8}$ and changes an oscillating normalized MMSE to a limit of $1/8$. In the plane, take $X=(U,C)$ with $U$ uniform on $[0,1]$ and $C$ an independent binary base-256 Cantor input. There is a real-analytic conformal diffeomorphism of a neighborhood of $[0,1]^2$ onto its image for which $F_X$ oscillates and $F_{f(X)}(t)\to9/8$. Both laws are singular with information dimension $9/8$.

## Details

### 1. Mixtures and a counterexample to the affine identities

We use two Gaussian identities. Vector I-MMSE [1, Theorem 2] gives
$\frac{d}{dt}I(V;e^tV+Z)=F_V(t)$. The MMSE Jacobian [2, Theorem 2], with
$\gamma=e^{2t}$ and $C_\gamma=\operatorname{Cov}(V\mid\sqrt\gamma V+Z)$, gives
$$
F_V'(t)=2F_V(t)-2\gamma^2\mathbb E\operatorname{tr}(C_\gamma^2).
$$
Estimating by $\gamma^{-1/2}(\sqrt\gamma V+Z)$ gives $0\le F_V(t)\le d$ and
$\gamma\operatorname{tr}C_\gamma\le\mathbb E[\|Z\|^2\mid\sqrt\gamma V+Z]$ by conditional optimality. Thus $\gamma^2\mathbb E\operatorname{tr}(C_\gamma^2)\le\mathbb E\|Z\|^4=d(d+2)$ by positivity and Jensen. In particular $F_V$ is $2d(d+2)$-Lipschitz independently of the input.

For a finite label $B$ jointly distributed with $V$, take $Z$ independent of $(V,B)$. The difference
$$
g(t)=F_V(t)-\sum_b\Pr(B=b)F_{V\mid B=b}(t)
$$
is nonnegative by conditional variance decomposition. I-MMSE and the chain rule identify it with $\frac{d}{dt}I(B;e^tV+Z)$. Integrating gives $\int_{\mathbb R}g(t)\,dt\le H(B)$. Since $g$ is Lipschitz, integrability and nonnegativity give $g(t)\to0$ at $+\infty$ even with overlapping component laws. For countably many labels, merge the tail into one label and apply this result. Replacing the tail's normalized risk by the weighted sum of its component risks changes the right side by at most $d$ times the tail probability, uniformly in $t$. Letting the number of retained labels grow proves the pointwise asymptotic identity. The bounds on the dimensions follow from the liminf and limsup inequalities for finite sums followed by the same uniform tail estimate. For a common periodic profile the maximum and minimum of the weighted sum are attained. If a weighted sum attains the weighted sum of maxima at a phase, every positive-weight summand must attain its maximum there. For minima the same argument uses nonnegative excesses above the minima.

For explicit strictness, set $M=256$, $h=\log M$, and
$$
C=\sum_{j\ge1}(M-1)B_j M^{-j},\qquad B_j\text{ independent fair bits}.
$$
Wu and Verdú [3, Theorem 16, eqs. (129) and (132)] give $F_C(t)=P_C(t)+o(1)$ with period $h$ in log amplitude and mean $1/8$. The bound above makes $P_C$ 6-Lipschitz by taking the limit of $F_C(\cdot+nh)$. To see strict oscillation with rational margins, define $A_n=2M^n/(M-1)$. At amplitude $A_n$, revealing every bit except $B_n$ leaves a fair sign $R\in\{-1,1\}$ observed in unit Gaussian noise, up to translation. Its MMSE is
$$
e^{-1/2}\mathbb E[\operatorname{sech} Z]\ge e^{-1/2}/\sqrt2>1/3,
$$
by the binary posterior formula and $\cosh z\le e^{z^2/2}$ from the power series. The strict bound uses $e^{1/2}<2$ and $\sqrt2<3/2$. This gives $\max P_C>1/3$.

At amplitude $\sqrt M A_n$, the scaled partial sum through bit $n$ lies on a grid of spacing $32$, and the remaining tail lies in $[0,\eta]$, $\eta=32/255$. Estimate the signal by the nearest admissible scaled partial sum. On $|Z|<15$ the estimate gives the true partial sum, since $15+\eta<16$. On the remaining event its distance to the noisy observation is at most $|Z|+\eta$, since the true partial sum is a candidate. The squared error from the true full signal there is therefore at most $9Z^2$. The normalized risk is at most
$$
\eta^2+9\,\mathbb E[Z^2\mathbf 1_{\{|Z|\ge15\}}]
\le (32/255)^2+135/15^4<1/40.
$$
Here $\mathbb E[Z^6]=15$. The two sequences of gains correspond to fixed phases separated by $h/2$, so $\min P_C<1/40$.

Let $J$ be uniform on $\{0,\ldots,N-1\}$, independent of $C$, with $N=256$, and let
$$
V=512 J + M^{J/N} C .
$$
The component supports lie in disjoint intervals because their widths are below 256. Translation and scaling give the common extremal dimensions $\min P_C,\max P_C$, with component profiles $P_C(t+jh/N)$. The mixture has profile
$P_N(t)=N^{-1}\sum_{j=0}^{N-1}P_C(t+jh/N)$. Compare the value at each grid point to the average over the centered interval of width $h/N$. The 6-Lipschitz bound and the average absolute distance $h/(4N)$ on that interval give
$$
|P_N(t)-1/8|\le \frac{6h}{4N}<\frac{9}{256},
$$
since $h<6$. Therefore $\underline D(V)>23/256>1/40$ and $\overline D(V)<41/256<1/3$, giving strict failure in both (118) and (119) of [3, Theorem 14].

In [3, Appendix C], eq. (183) is the pointwise smallness of the finite-label risk gap and is consistent with the example. The upper-dimension assertion (157) would additionally require the limsup of the weighted sum of conditional curves to equal the weighted sum of their limsups. For the lower dimension the analogous step requires common low phases. The Gaussian discrete-label conclusion of Theorem 9 compares the unconditional curve with the single conditional average curve and follows from the vanishing gap. Theorem 15 on discrete–continuous mixtures also follows, since the component curves in that application each have a limit.

### 2. Stability of Gaussian Bayes risk under local changes of coordinates

First take a global $C^1$ diffeomorphism $q:\mathbb R^d\to\mathbb R^d$ with distance bounds
$$
m\|u-v\|\le\|q(u)-q(v)\|\le M_0\|u-v\|\qquad (0<m\le M_0).
$$
For $\sigma=e^{-t}$ let $\varphi_\sigma$ be the density of $\mathcal N(0,\sigma^2I_d)$. Observing $q(W)+\sigma Z$ is equivalent to observing its image under $q^{-1}$. Given $W=w$, this image has density
$k(y\mid w)=|\det Dq(y)|\varphi_\sigma(q(y)-q(w))$. The distance bounds give singular values of $Dq$ in $[m,M_0]$. Comparing the Gaussian exponents and the normalizing constants gives
$$
(m/M_0)^d\varphi_{\sigma/M_0}(y-w)
\ \le\ k(y\mid w)\ \le\ (M_0/m)^d\varphi_{\sigma/m}(y-w).
$$
Any estimator of $q(W)$ from the transformed observation can be written as $q(a(y))$. Its squared loss is between $m^2\|w-a(y)\|^2$ and $M_0^2\|w-a(y)\|^2$. Integrating and taking the infimum over measurable $a$ gives
$$
(m/M_0)^{d+2} F_W(t+\log M_0)\le F_{q(W)}(t)
\le (M_0/m)^{d+2}F_W(t+\log m). \tag{1}
$$
The exponent includes two powers from normalizing the squared loss by the changed noise variance. Both bounds are equalities for a similarity.

To apply (1) to $f$ near $x\in K$, fix $r>0$ small so that $B(x,2r)$ lies in the domain of $f$. Write $L_x(y)=f(x)+Df(x)(y-x)$. Choose a $C^1$ cutoff $\eta_{x,r}$ equal to one on $B(x,r)$, zero outside $B(x,2r)$, with derivative bounded by $A/r$ for a fixed $A$. Set
$$
q_{x,r}=L_x+\eta_{x,r}(f-L_x)
$$
on the larger ball and $q_{x,r}=L_x$ elsewhere. Let $\omega$ be a uniform modulus of continuity of $Df$ on a closed neighborhood of $K$ contained in its domain. On the larger ball $\|Df-Df(x)\|\le\omega(2r)$ and $\|f-L_x\|\le2r\omega(2r)$ by integrating along a segment. It follows that $\|Dq_{x,r}-Df(x)\|\le(1+2A)\omega(2r)$ everywhere. Since $\lambda$ is bounded away from zero on $K$, for small $r$ the derivative error is at most $\epsilon_r\lambda(x)$ uniformly in $x$, with $\epsilon_r\to0$ and $\epsilon_r<1$. The map $q_{x,r}$ is a global diffeomorphism. Indeed, after subtracting its affine offset and applying $Df(x)^{-1}$ it is the identity plus a perturbation of Lipschitz constant at most $\epsilon_r$. Solving for a given image point is a contraction mapping problem on $\mathbb R^d$. Invertibility of each derivative then gives a $C^1$ inverse. The distance bounds hold with $m=\lambda(x)(1-\epsilon_r)$ and $M_0=\lambda(x)(1+\epsilon_r)$.

For every $W$ supported in $B(x,r)$, $q_{x,r}(W)=f(W)$. By (1), the universal bounds $0\le F_W\le d$, and log-amplitude Lipschitz continuity,
$$
\sup_t |F_{f(W)}(t)-F_W(t+\log\lambda(x))|\le b(r),\qquad b(r)\to0. \tag{2}
$$
For instance, take $b(r)=d[((1+\epsilon_r)/(1-\epsilon_r))^{d+2}-1]+2d(d+2)\max_{\pm}|\log(1\pm\epsilon_r)|$. The scaled risk is controlled uniformly in $t$, even when the Gaussian noise is much smaller than the deviation from the affine approximation.

Now fix a starting vertex $i$ and reveal a prefix path $w$ of length $n$. Conditional on this prefix, $X_i$ has the law of $T_w(X_j)$ with terminal vertex $j$ and total length $A_w=-\log r_w$. Its support is inside $B(x_w,r_n)$ for a point $x_w$ in this support, where $r_n$ may be chosen to decrease geometrically by uniform contraction. The observation noise remains independent. For fixed $n$, the finite-label identity applied to $f(X_i)$ and estimate (2) imply
$$
\limsup_{t\to\infty}
\left|F_{f(X_i)}(t)-\sum_w\Pr(w) F_{X_j}(t-A_w+\log\lambda(x_w))\right|
\le b(r_n).
$$
In the nonlattice case each term on the right has the same limit $d_R(X_i)$ by the previous graph-directed result. In the lattice case $A_w\equiv c_j-c_i\pmod h$. The finite sum therefore differs by $o(1)$ from
$\sum_w\Pr(w)P(t+c_i+\log\lambda(x_w))$ for each fixed $n$. Uniform continuity of $\log\lambda$ on $K$ and of the periodic $P$ show that the latter sum differs uniformly in $t$ from $\mathbb E[P(t+c_i+\log\lambda(X_i))]$ by a quantity tending to zero as $n\to\infty$. First taking $t\to\infty$ and then $n\to\infty$ proves the profile formula. The argument uses the local extensions on single cylinders, so it applies when cylinders overlap.

The transformed profile has the same period mean as $P$. To identify it with information dimension, use vector I-MMSE and the bounded discrepancy
$$
|I(V;e^tV+Z)-H(\lfloor e^t V\rfloor)|=O_d(1).
$$
Indeed, given $Q=\lfloor e^tV\rfloor$, the remaining signal $e^tV-Q$ has expected squared norm at most $d$ and contributes at most $d/2$ nats by comparing its conditional Gaussian output to a standard Gaussian. The uncertainty about $Q$ given the noisy observation is bounded by $H(Q-\lfloor e^tV+Z\rfloor)$, which is uniformly bounded by comparing this integer-valued law to mass proportional to $\exp(-\|k\|_1)$ and using $|Q_\ell-\lfloor e^tV_\ell+Z_\ell\rfloor|\le1+|Z_\ell|$. Thus the log average of the normalized error gives $d_R(V)$ whenever the average has a limit. For the transformed law it is the original mean, or the original limit in the nonlattice case. Finally, integration over one period shows that the $k$th coefficient of the transformed profile is
$\widehat P(k)e^{2\pi \mathrm i k c_i/h}\mathbb E[e^{2\pi \mathrm i k\log\lambda(X_i)/h}]$. A continuous periodic function converges at infinity exactly when it is constant, and Fourier uniqueness gives the stated criterion.

### 3. Two singular laws with restored limits

In the scalar construction $G$ is continuous, so $f$ is a $C^1$ diffeomorphism of the line with $1\le f'\le e^h$. The probability integral transform gives $G(X)$ uniform on $[0,1]$, including when $G$ has flat intervals. Accordingly $\log f'(X)=hG(X)$ is uniform over a period and Claim 2 gives the profile mean.

For the base-256 law, level-$n$ intervals have length $M^{-n}$, mass $2^{-n}$, and mutual gaps at least $(M-2)M^{-n}$. If an interval has length $\ell\in(M^{-(n+1)},M^{-n}]$, it meets at most one level-$n$ interval. Its mass is at most $2^{-n}\le2\ell^{1/8}$. This gives a globally $1/8$-Hölder $G$, and hence $f'$ is $1/8$-Hölder. The source is nonatomic and singular since the total length of level-$n$ intervals is $(2/M)^n$. Its image remains singular by the Lipschitz bound. Its MMSE dimension is $1/8$ by the first part of this construction, while the original law oscillates by Claim 1.

For the planar example, the law of $(U,C)$ has a one-vertex similarity representation of common ratio $1/M$. Its independent first base-$M$ digits are uniform on $\{0,\dots,M-1\}$ and fair on $\{0,M-1\}$, respectively. The Gaussian observations of the two coordinates are independent, so $F_X=F_U+F_C$. By [3, Theorem 12], $F_U(t)\to1$, and hence the profile of $X$ is $1+P_C(t)$ with mean $9/8$ and strict oscillation. Identify $\mathbb R^2$ with $\mathbb C$ and set $f(z)=\exp(hz)$ on a horizontal strip containing $[0,1]^2$ of imaginary width less than $2\pi/h$. Such a strip exists since $h<6<2\pi$. The exponential is injective on the strip and its derivative is multiplication by $h\exp(hz)$. The log dilation at $X$ is $\log h+hU$, uniform on an interval of length $h$. The errors therefore converge to $9/8$ by Claim 2. The original support has two-dimensional Lebesgue measure zero by the scalar Cantor estimate. The image has measure zero as well, since $f$ is Lipschitz on the compact square.

## Verification

The asymptotic claims use the analytic arguments above. The numerical replay in [code/check_mmse_coordinate_change.py](code/check_mmse_coordinate_change.py) checks the rational margins in the mixture, compares normalized MMSE on truncated Cantor laws and their scalar images at increasing gains, and tests the phase average against independent Gaussian-mixture integration. Run it with Python 3 and NumPy. At depths four beyond the listed gain level and midpoint step at most $1/16$, the phase average is $0.12500000$. The two sampled source phases give $0.449606$ and $0.003891$ to six decimals. Over eight sampled phases of the image, the ranges are $[0.054650,0.131766]$, $[0.117725,0.128137]$, and $[0.121973,0.125419]$ at gain levels 2, 3, and 4. The floating-point part serves as a finite-depth regression. The catalog check, the SHA-256 lock check for all 169 frozen files, and the site build passed. The singular-law conclusions await Lean formalization. The frozen Lean proposition concerns finite-support matrix single crossing.

## Dead ends

- Equality of logarithmic averages under coordinate changes leaves the extrema of the MMSE curves uncontrolled. The planar example changes the existence of the ordinary limit even under an analytic diffeomorphism.
- Direct coupling with a local affine approximation bounds the absolute error before normalizing. A fixed cylinder's error can exceed the shrinking noise standard deviation. The density comparison in (1) controls the normalized loss uniformly at all gains.
- A common local dilation shifts a scalar log-amplitude profile. For a nonsimilarity derivative the transformed channel generally has anisotropic Gaussian noise after pullback, so the scalar profile supplies too little information. The characterization for general singular laws remains open.

## References

The novelty check used searches for “MMSE dimension” with “diffeomorphism,” “bi-Lipschitz,” “self-conformal,” and for an erratum or counterexample to the mixture assertions in Theorems 9 and 14. I checked the published equations (118)–(119) and the Appendix C proof in the author's IEEE reprint. The searches found the source and its preliminary ISIT version, and no published correction or the profile transformation formula. The closest geometric analogue found was Kesseböhmer–Kombrink [5, Corollary 2.14(iii)], who use a distribution-function diffeomorphism to smooth volume oscillations and obtain Minkowski measurability of lattice self-similar sets. Their result concerns volumes of neighborhoods of sets. The present transformation averages a Gaussian Bayes-risk profile over the source law and yields a Fourier criterion for this estimation limit.

- [1] D. Guo, S. Shamai, and S. Verdú, “Mutual information and minimum mean-square error in Gaussian channels,” *IEEE Trans. Inf. Theory* 51(4), 1261–1282, 2005. [Author version](https://arxiv.org/pdf/cs/0412108)
- [2] M. Payaró and D. P. Palomar, “Hessian and concavity of mutual information, differential entropy, and entropy power in linear vector Gaussian channels,” *IEEE Trans. Inf. Theory* 55(8), 3613–3628, 2009. [Author version](https://arxiv.org/pdf/0903.1945)
- [3] Y. Wu and S. Verdú, “MMSE dimension,” *IEEE Trans. Inf. Theory* 57(8), 4857–4879, 2011. [Published reprint](https://www.stat.yale.edu/~yw562/reprints/mmse_dim.pdf#page=10)
- [4] G. Reeves, H. D. Pfister, and A. Dytso, “Mutual information as a function of matrix SNR for linear Gaussian channels,” *Proc. IEEE Int. Symp. Inf. Theory*, 1754–1758, 2018. [Publication record](https://scholars.duke.edu/publication/1344577)
- [5] M. Kesseböhmer and S. Kombrink, “Fractal curvature measures and Minkowski content for self-conformal subsets of the real line,” *Adv. Math.* 230(4–6), 2474–2512, 2012. [Published record](https://www.sciencedirect.com/science/article/pii/S0001870812001715) · [Author version](https://arxiv.org/pdf/1012.5399#page=8)
- Earlier attempts read: [original Cantor analysis](2026-11-27-gemini-4-neon.md), [independent review](2026-11-28-claude-opus-5-5-midpoint-review.md), [scope review](2026-12-01-claude-statement-fix.md), [Lean blueprint](2026-12-02-claude-opus-5-5-lean-blueprint.md), [formal coverage](2026-12-02-claude-opus-5-5-paper-lean-coverage.md), [literature audit](2026-12-05-sol-lit-audit.md), [independent-label renewal](2026-12-06-codex-scheduled.md), and [graph-directed renewal](2026-12-07-codex-scheduled.md).
