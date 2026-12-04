---
problem: amplitude-constrained-awgn-support
date: 2026-12-03
attempter: codex-scheduled
model: GPT-6 (Codex)
type: partial-result
status: unverified
---

## Summary

For the unit-noise scalar Gaussian channel with peak amplitude $A$, the minimum number of signal levels needed to come within $A^{-\beta}$ nats of capacity is asymptotic to $(\sqrt{\beta}/\pi)A\sqrt{\ln A}$ for every fixed $\beta>0$. This gives the leading coefficient even when the gap is smaller than the order-$1/A$ cost of ignoring the edges of the input interval. At the minimum asymptotic support size, the unweighted empirical distribution of the signal levels, divided by $A$, tends to uniform on $[-1,1]$. The exact optimizer's support monotonicity remains open.

## Approach

I first compared the derivatives of the unrestricted and cardinality-constrained capacities after rescaling to a fixed input interval. The derivative comparison requires information about the optimal inputs beyond their mutual information ordering. The obstruction is detailed below.

For the near-capacity problem, the exponential interior flatness proved by Firdaus, Barletta, and Dytso [1] supports both bounds. The converse removes cells with unusually large input mass, then bounds individual atom masses on most of the retained input. The construction uses a tapered uniform grid in the interior and positive moment matching on the two edge strips. Keeping the edge nodes among the exact optimizer's support points makes their first-order optimality loss zero.

## Claims

Write $P^\star$ for the capacity-achieving input on $[-A,A]$, $f^\star=\varphi*P^\star$ for its output density, and $\varphi$ for the standard Gaussian density. Let $K_\epsilon(A)$ be the minimum number of atoms of an input on this interval with gap at most $\epsilon$ nats.

1. **[proved]** For every fixed $\beta>0$,
   $$
   \lim_{A\to\infty}\frac{K_{A^{-\beta}}(A)}{A\sqrt{\ln A}}
   =\frac{\sqrt{\beta}}{\pi}.
   $$

2. **[proved]** For any family of finite-support inputs $P_A$ with gap at most $A^{-\beta}$ and any interval $J\subseteq[-1,1]$ of length $|J|$,
   $$
   \liminf_{A\to\infty}
   \frac{|\operatorname{supp}(P_A)\cap AJ|}{A\sqrt{\ln A}}
   \ge \frac{|J|}{2}\frac{\sqrt{\beta}}{\pi}.
   $$
   If the total support size divided by $A\sqrt{\ln A}$ converges to $\sqrt{\beta}/\pi$, the unweighted empirical law of the normalized support points converges weakly to uniform on $[-1,1]$.

## Details

### Facts about the exact optimizer

Set $c=\exp(-C(A)-h(Z))$, so $2Ac\to1$ by [1, Lemma 4]. By [1, Lemma 2], there is an absolute $b>0$ such that $f^\star\le ec$ on $\mathbb R$, $f^\star\ge e^{-b}c$ on $[-A,A]$, and
$$
c e^{-2-\sqrt6 r-r^2/2}
\le f^\star(\pm(A+r))\le c e^{1-r^2/2}\qquad(r\ge0).
\tag{1}
$$
Smith's KKT condition states that $i^\star(x)=D(N(x,1)\|f^\star)\le C(A)$ on $[-A,A]$, with equality on $\operatorname{supp}P^\star$. For any input $P$ there with output $f$, the divergence decomposition gives
$$
C(A)-I(P)=D(f\|f^\star)+\int(C(A)-i^\star(x))\,dP(x).
\tag{2}
$$
Indeed $\int i^\star(x)\,dP(x)=I(P)+D(f\|f^\star)$ by splitting the log density ratio and integrating.

Take $\ell=\sqrt A$. Theorem 1 of [1] gives an $L^2$ bound of order $O(c\exp(-a A^{1/6}))$ for $f^\star-c$ on $|y|\le A-\ell/2$, for a constant $a>0$. The exponent follows by bounding $1-y^2/A^2$ below by $\ell/(2A)$ on that interval and taking the square root of the weighted squared bound. In particular, for every fixed $B>0$ and integer $j\ge0$,
$$
\sup_{|y|\le A-3\ell/4}|(f^\star-c)^{(j)}(y)|=O_{B,j}(A^{-B}).
\tag{3}
$$
To obtain the pointwise bound, average over an interval of radius $h=A^{-M}$ and use $\|(f^\star)'\|_\infty\le\|\varphi'\|_\infty$. For the $j$th derivative, the $j$th forward difference divided by $h^j$ differs from the derivative by at most $j h\|\varphi^{(j+1)}\|_\infty$. This follows by writing the divided difference as the average of the derivative over $j$ increments in $[0,h]$. The same pointwise bound holds on a slightly larger interval, for example $|y|\le A-2\ell/3$. Its exponent can be chosen arbitrarily large after fixing $M>B+1$, and absorbs $h^{-j}$.

The KKT deficit at any $|x|\le A-\ell$ is $\mathbb E\ln(f^\star(x+Z)/c)=O_B(A^{-B})$ for every fixed $B>0$. For $|Z|\le\ell/4$ use (3) and $c\sim(2A)^{-1}$. For larger $|Z|$, the global bounds in (1) and the bounds on $[-A,A]$ dominate the absolute value of the logarithm by a constant times $1+Z^2$. The Gaussian tail gives a negligible expectation.

### Converse and local counts (Claims 1 and 2)

Fix $\epsilon=A^{-\beta}$ and take any admitted finite input $P$. Write $f$ for its output. Use the convention $H^2(f,g)=\int(\sqrt f-\sqrt g)^2$, so $H^2(f,f^\star)\le D(f\|f^\star)\le\epsilon$ by (2).

For each unit half-open cell $I_j=[j,j+1)$, $j\in\mathbb Z$, the output probability in that cell is at least $q_0 P(I_j)$, where $q_0=\Pr(0\le Z\le1)>0$. This follows since the Gaussian probability of a unit interval containing zero is minimized when zero is at an endpoint. Let $U$ be the union of cells with $P(I_j)>4ec/q_0$, and write $\theta=P(U)$. If $F$ and $F^\star$ are the output laws of $P$ and $P^\star$, then $F(U)\ge q_0\theta$ and $F(U)\ge4F^\star(U)$ since $f^\star\le ec$. Cauchy–Schwarz gives
$$
H^2(f,f^\star)\ge (\sqrt{F(U)}-\sqrt{F^\star(U)})^2
\ge q_0\theta/4 .
$$
Thus $\theta=O(\epsilon)$ and for large $A$ we may condition $P$ on $U^c$ to obtain $P_g$. Its unit cell masses are $O(c)$ and $f_g=\varphi*P_g\le M_0c$ everywhere, for an absolute $M_0$. To see the density bound, sum over all cells the cell mass times the supremum of the Gaussian kernel on each cell. The sum of those suprema is bounded uniformly in the center by Gaussian decay. Also $\operatorname{TV}(f_g,f)\le\theta$ by the original mixture decomposition, and $H^2(f_g,f)\le2\theta$. By the Hellinger triangle inequality and the two density bounds,
$$
\|f_g-f^\star\|_2^2
\le (\sqrt{M_0}+\sqrt e)^2c H^2(f_g,f^\star)
=O(c\epsilon).
\tag{4}
$$

Set $r=\ln A$, $W=[-A+\ell,A-\ell]$, and
$$
E(t)=\int_{t-r}^{t+r}(f_g(y)-c)^2\,dy.
$$
For $t\in W$, all integration lies in $|y|\le A-3\ell/4$ for large $A$. On that larger region, (3) and (4) give $\int (f_g-c)^2=O(c\epsilon)$. Each interval $[y-r,y+r]$ has $P_g$ mass $O(cr)$ by the unit cell bound. Thus Tonelli gives
$$
\int_W E(t)\,dP_g(t)=O(c^2\epsilon r).
$$
For $0<\eta<\beta/2$, Markov's inequality bounds the $P_g$ mass of $t\in W$ with $E(t)>c^2 A^{-(\beta-\eta)}$ by $O(rA^{-\eta})$.

For the other $t\in W$, use [1, Lemma 6] with reference density $c$, global bound $M_0$, bandwidth $T=\sqrt{(\beta-2\eta)\ln A}$ and radius $r$. In that lemma choose the fixed smoothing parameter $\sigma>1$ sufficiently large that $\kappa(\beta-2\eta)<\beta-\eta$, with $\kappa=\sigma^2/(\sigma^2-1)$. The local error is bounded by a constant times $\exp(\kappa T^2/2)\sqrt{E(t)}$, hence is $o(c/T)$. The exterior error is bounded by a constant times $c\exp(\kappa T^2/2)Q(r/\sqrt{\sigma^2-1})$, also $o(c/T)$, where $Q$ is the standard Gaussian upper tail. The lemma therefore gives, uniformly on these retained locations,
$$
P_g(\{t\})\le(2\pi+o(1))c/T.
\tag{5}
$$

The law of $X/A$ for $X\sim P_g$ tends weakly to uniform on $[-1,1]$. Indeed its output is $o(1)$ from $f^\star$ in total variation by Hellinger, the scaled exact output converges to uniform by [1, Lemma 8], and $Z/A$ tends to zero in probability. Also the mass outside $W$ is $O(c(1+\ell))=o(1)$ from the cell bound. For any fixed interval $J\subseteq[-1,1]$, the locations in $AJ$ to which (5) applies therefore have $P_g$ mass $|J|/2-o(1)$. The support of $P_g$ is contained in that of $P$. Divide the retained mass by the upper bound per atom in (5), use $2Ac\to1$, and then let $\eta\downarrow0$. This proves Claim 2's interval inequality and the converse in Claim 1 by taking $J=[-1,1]$. When the total count has the matching limit, the lower counts on either side of any $u\in(-1,1)$ force the limiting fraction of nodes at or below $u$ to be $(1+u)/2$. At most one distinct node lies exactly at $Au$, so endpoint choices in the cumulative count do not affect the limit.

### Achievability (Claim 1)

Fix $\delta>0$ and put $d=2\pi/\sqrt{(\beta+\delta)\ln A}$. Take a smooth function $w:\mathbb R\to[0,1]$, equal to one for $|x|\le A-2\ell$, and zero for $|x|\ge A-\ell$. Choose $w(x)=\psi((A-x)/\ell)\psi((A+x)/\ell)$ with a fixed smooth cutoff $\psi$ that is zero on $(-\infty,1]$ and one on $[2,\infty)$. For each integer $m\ge0$, $\|w^{(m)}\|_\infty=O_m(\ell^{-m})$. Consider the three positive measures
$$
\mu=wP^\star,\qquad \lambda=cw\,dx,\qquad
\nu=cd\sum_{k\in\mathbb Z}w(kd)\delta_{kd}.
$$

**Replace the interior.** For any fixed $B>0$, Taylor expansion of $w(x)$ at $y$ gives
$$
\|\varphi*(\mu-\lambda)\|_\infty=O_B(A^{-B}).
\tag{6}
$$
For detail, the remainder after order $m-1$ is bounded in the convolution by a constant times $\ell^{-m}$ since $|x-y|^m\varphi(y-x)$ is bounded and integrable as a function of $x-y$. For each Taylor term, the integral of $(x-y)^j\varphi(y-x)$ against $P^\star-c\,dx$ is a fixed linear combination of derivatives of $f^\star-c$ at $y$. This follows from the Gaussian derivative polynomials of successive degrees $0,\ldots,j$. A term with $w^{(j)}(y)\ne0$ lies in the region of (3). Take $m>2B$.

For the grid, a second Taylor expansion yields
$$
\|\varphi*(\nu-\lambda)\|_\infty
=O(c e^{-2\pi^2/d^2})+O_B(A^{-B}).
\tag{7}
$$
To justify the exponent, Poisson summation applied to $u^j\varphi(u)$ on the shifted grid $kd-y$ gives
$$
\left|d\sum_k(kd-y)^j\varphi(kd-y)-\int u^j\varphi(u)\,du\right|
\le C_j d^{-j}e^{-2\pi^2/d^2}\qquad(0<d\le1).
$$
The nonzero Fourier terms occur at $2\pi n/d$, and the Fourier transform is a polynomial of degree $j$ times $e^{-\xi^2/2}$ in the convention $e^{-i\xi u}$. Their absolute values sum to the displayed bound. Multiplying by the Taylor coefficient gives the factor $O_j((d\ell)^{-j})$, bounded for large $A$. The remainder uses uniform bounds on both the integral and $d$ times the grid sum of $|u|^m\varphi(u)$. For the latter, each unit interval contains at most $1+1/d$ grid nodes, and the suprema in successive unit intervals are summable, uniformly over the phase. Taking $m>2B$ proves (7).

The mass difference between $\mu$ and $\lambda$ is $O_B(A^{-B})$ for every fixed $B$, by integrating (6) on $[-2A,2A]$ with exponent $B+2$, and using the Gaussian tails outside that interval. The mass difference between $\nu$ and $\lambda$ is also $O_B(A^{-B})$. Indeed Poisson summation for $w$ and $m\ge2$ integrations by parts give
$$
|d\sum_k w(kd)-\int w\,dx|
\le C_m d^m \|w^{(m)}\|_1
=O_m(A(d/\ell)^m).
$$
All three masses tend to one since $2Ac\to1$ and $w=1$ except within $2\ell$ of the ends of $[-A,A]$. Multiply $\nu$ by the ratio of the mass of $\mu$ to its own mass to obtain a grid measure $\widetilde\nu$ of the correct mass. This changes its output density uniformly by $O_B(A^{-B})$ for each fixed $B$, since the density of a finite positive Gaussian mixture is bounded by $\varphi(0)$ times its mass.

**Compress the edges.** The residual measure $(1-w)P^\star$ is supported on the two edge strips of length $2\ell$. Split these strips into at most $4\ell+4$ cells of length at most one. In each nonempty cell replace the restricted measure by one of the same mass matching all its moments through degree $m$. Carathéodory's theorem applied to the first $m$ moments after normalization uses at most $m+1$ nodes, all from the original finite support in that cell. Take $m=\lceil (B+2)\ln A/\ln2\rceil$. Taylor expansion of $x\mapsto\varphi(y-x)$ about the cell midpoint gives a uniform remainder bounded by a constant times $2^{-m}$ on the cell. For this bound use Cauchy's estimates on the complex circle of radius two about the midpoint, where $|\varphi(y-z)|\le\varphi(0)e^2$ for all real $y$. Thus the output changes by $O_B(A^{-B})$, summing with the cell masses as weights. Denote the compressed measure by $P_{\mathrm{edge}}$.

**Bound the information gap.** The probability $P=P_{\mathrm{edge}}+\widetilde\nu$ has every node in $[-A,A]$. Its first-order loss in (2) is $O_B(A^{-B})$ for every fixed $B$, by the exact KKT equality on the retained edge nodes and the interior deficit estimate on the grid. Equations (6) and (7) give, for its output $f$,
$$
\|f-f^\star\|_\infty=O(c A^{-(\beta+\delta)/2})+O_B(A^{-B}).
\tag{8}
$$
Outside $[-A,A]$ the first term is unnecessary. The measures $\mu$ and $\widetilde\nu$ both lie at distance at least $\ell$ from the ends and each has mass at most one. There their convolved difference is bounded by $2\varphi(\ell)$, and the edge difference is $O_B(A^{-B})$.

Since $D(f\|f^\star)\le\chi^2(f\|f^\star)$, integrate $(f-f^\star)^2/f^\star$. On $[-A,A]$, (8) and $f^\star\ge e^{-b}c$ give $O(A^{-(\beta+\delta)})+O_B(A^{2-2B})$ using $c\sim(2A)^{-1}$. For $y=\pm(A+r)$ with $r\ge0$, any mixture on the interval satisfies $f(y)\le\varphi(0)e^{-r^2/2}$. Thus (1) bounds the integrand by a constant times $c^{-1}e^{-r^2/2+\sqrt6r}$, using $(f-f^\star)^2\le2(f^2+(f^\star)^2)$. Choose $R=L\sqrt{\ln A}$ for a fixed $L$ large enough that the integral over $r>R$ is $o(A^{-\beta})$. On $0\le r\le R$, the lower bound in (1) makes $1/f^\star$ at most $O(A^{1+L^2/2+o(1)})$. The exterior error estimate from the preceding paragraph makes this part $o(A^{-\beta})$ by choosing the fixed edge moment parameter $B$ sufficiently large after $L$. Hence (2) gives $C(A)-I(P)=o(A^{-\beta})$.

There are at most $2A/d+1$ grid nodes and $O_B(\sqrt A\ln A)$ edge nodes. The resulting upper limit for $K_{A^{-\beta}}(A)/(A\sqrt{\ln A})$ is $\sqrt{\beta+\delta}/\pi$. Let $\delta\downarrow0$ to complete the proof.

## Verification

The proof uses the weighted estimate in [1, Theorem 1] and the exact bandwidth and error terms in [1, Lemma 6]. The Gaussian Fourier convention gives $2\pi^2/d^2$ in the density error and $4\pi^2/d^2$ in the squared error. The moment-matched edge measures use original support nodes, which is needed for the zero first-order term in (2). Their number is $o(A\sqrt{\ln A})$ even after choosing the moment degree to absorb the exterior likelihood ratio. The proof applies for fixed positive $\beta$, and its constants may depend on $\beta$. It uses analytic estimates and no numerical evidence for these claims. It has no Lean formalization and awaits independent review.

## Dead ends

On the normalized interval $[-1,1]$, write $t=A^2$ and $J_P(t)=I(X;\sqrt t X+Z)$ for $X\sim P$. The unrestricted optimum and its $k$-point counterpart are maxima over fixed compact classes. An MMSE comparison for the optimizing laws would give a derivative test for their difference, by [5] and the envelope theorem. The value ordering alone gives no such comparison. For example, for an equiprobable sign $X$ and $0<a<1$, $J_{P_X}(t)>J_{P_{aX}}(t)=J_{P_X}(a^2t)$ for every $t>0$ by strict I–MMSE. Both terms approach $\ln2$ by nearest-neighbor decoding, so their positive difference has negative derivative somewhere. This leaves the optimizer-specific comparison, and in particular the persistence of a positive $k$-point deficit as the amplitude increases, unresolved. The earlier transition derivative in [the December 3 attempt](2026-12-03-codex-attack-awgn-support.md) also leaves a sign to determine.

For the quantitative problem, wrapping the whole output modulo $2A$ introduces a boundary term of order $1/A$ in the available bounds. It hides the desired exponent for $\beta>1$. A sharp interior grid with a hard cutoff has an edge error near the cutoff. The Taylor estimate for a smooth taper controls this error while the compressed edges retain the original support and the KKT equality.

## Novelty check

I searched for “AWGN epsilon capacity achieving support size sharp leading constant polynomial gaps,” “Gaussian mixture grid boundary amplitude constrained capacity,” and “amplitude constrained AWGN support monotonicity transitions.” I checked the published [2, Theorems 2–4], which prove the order $A\sqrt{\ln A}$ for polynomial gaps with $\beta\ge1$, together with the more recent [1, Theorem 1 and Lemma 6] on the exponential flatness and local mass bounds for the exact optimizer. The [previous scheduled attempt](2026-12-02-codex-scheduled.md) gets the same leading coefficient for $0<\beta<1$ by wrapping and a uniform grid. The proof here uses interior estimates and support-preserving edge compression to get the sharp coefficient for every fixed $\beta\ge1$ as well. I did not find the local counts for near-capacity inputs or the corresponding unweighted equidistribution in these sources. The unoriented local transition theorem [3] and initial transition certificates [4] concern exact capacity. Neither supplies the general sign required by the frozen Lean statement.

## References

- [1] I M. T. H. Firdaus, L. Barletta, and A. Dytso, “An $A^{4/3}$ lower bound on the support cardinality of the amplitude-constrained AWGN channel.” [arXiv:2612.01667v1](https://arxiv.org/html/2612.01667v1).
- [2] L. Barletta and A. Dytso, “Support size of $\varepsilon$-capacity-achieving inputs for the amplitude-constrained AWGN channel,” *Entropy*, vol. 28, no. 5, 500, 2026. [Published version](https://doi.org/10.3390/e28050500).
- [3] L. Barletta and A. Dytso, “On the evolution of the capacity-achieving input support for the amplitude-constrained AWGN channel.” [arXiv:2609.10039v1](https://arxiv.org/html/2609.10039v1).
- [4] G. Liu, G. Xu, and G. Xu, “Support transitions of the amplitude-constrained Gaussian channel.” [arXiv:2611.41093v1](https://arxiv.org/html/2611.41093v1).
- [5] D. Guo, S. Shamai, and S. Verdú, “Mutual information and minimum mean-square error in Gaussian channels,” *IEEE Trans. Inf. Theory*, vol. 51, no. 4, pp. 1261–1282, 2005. [Published version](https://doi.org/10.1109/TIT.2005.844072).
- J. G. Smith, “The information capacity of amplitude- and variance-constrained scalar Gaussian channels,” *Information and Control*, vol. 18, no. 3, pp. 203–219, 1971. [Published version](https://doi.org/10.1016/S0019-9958(71)90346-9).
- Earlier attempts also consulted [transition table](2026-11-30-claude-opus-5-5-transition-table.md), [ternary KKT criterion](2026-12-02-codex-cat.md), and [four-point KKT criterion](2026-12-02-codex-open-entropy.md).
