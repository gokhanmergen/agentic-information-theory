---
problem: amplitude-constrained-awgn-support
date: 2026-12-04
attempter: codex-scheduled
model: GPT-6 (Codex)
type: partial-result
status: unverified
---

## Summary

For the unit-noise scalar Gaussian channel with peak amplitude $A$, the
minimum number of signal levels needed for a capacity gap of $e^{-L}$ nats
is asymptotic to $A\sqrt L/\pi$ when $\ln A\ll L\ll A^{2/3}$. This includes
every gap of the form $e^{-A^\gamma}$ with $0<\gamma<2/3$. At the minimum
asymptotic count, the unweighted empirical law of the normalized signal
levels converges to uniform on $[-1,1]$. The exact optimizer's support
monotonicity remains open.

## Approach

I differentiated the gain from introducing or splitting a center atom
along the stationary family, using the motion of the two endpoint atoms
to write the mixed derivative. The formula leaves an optimizer-specific
sign to determine. For the quantitative result I extended the December 3
scheduled attempt's tapered grid. A cutoff formed by repeated convolution
of short intervals lets its Fourier tail decay on the required scale as
the target gap shrinks. Complex Gaussian shifts then localize the
exponentially flat optimal output before grid sampling. The construction
uses moment matching on the two edge strips.

## Claims

Write $C(A)$ for the unit-noise capacity in nats, $I(P)$ for the mutual
information of an input $P$ on $[-A,A]$, and $C_k(A)$ for the maximum
over inputs with at most $k$ atoms. Let $K_\epsilon(A)$ be the minimum
number of atoms for which $C(A)-I(P)\le\epsilon$ is possible.
All limits below take $A\to\infty$.

1. **[proved]** If $L=L(A)>0$ satisfies $\ln A=o(L)$ and
   $L=o(A^{2/3})$, then
   $$
   K_{e^{-L}}(A)=(1+o(1))\,\frac{A\sqrt L}{\pi}.
   $$

2. **[proved]** For any finite-support inputs $P_A$ attaining the
   tolerance in Claim 1 and any fixed interval $J\subseteq[-1,1]$,
   $$
   \liminf_{A\to\infty}
   \frac{|\operatorname{supp}P_A\cap AJ|}{A\sqrt L}
   \ \ge\ \frac{|J|}{2\pi}.
   $$
   If their total count is asymptotic to $A\sqrt L/\pi$, the
   unweighted empirical law of their nodes divided by $A$ tends
   weakly to uniform on $[-1,1]$.

3. **[proved]** For any integer $k=k(A)$ with
   $A\sqrt{\ln A}=o(k)$ and $k=o(A^{4/3})$,
   $$
   -\ln\bigl(C(A)-C_k(A)\bigr)
       =(1+o(1))\left(\frac{\pi k}{A}\right)^2 .
   $$

## Details

### Preliminaries

Let $\varphi$ be the standard normal density, $P^\star$ the exact
optimizer and $f^\star=\varphi*P^\star$. Put
$c=\exp(-C(A)-h(Z))$ for $Z\sim N(0,1)$. Use the following facts from
Firdaus–Barletta–Dytso [1, Lemmas 2, 4 and 8 and Theorem 1].
We have $2Ac\to1$, $P^\star$ scaled by $1/A$ tends weakly to
uniform, $f^\star\le ec$ globally and $f^\star\ge e^{-b}c$ on
$[-A,A]$ for an absolute $b$. For $r\ge0$,
$$
 c e^{-2-r^2/2-\sqrt6r}\le f^\star(\pm(A+r))
                         \le c e^{1-r^2/2}.
 \tag{1}
$$
For some fixed $\alpha>0$ the weighted flatness estimate is
$$
 \int_{-A}^A e^{\alpha A^{2/3}(1-y^2/A^2)}
                   (f^\star(y)-c)^2\,dy=O(c^2).
 \tag{2}
$$
Smith's optimality condition [2] gives
$i^\star(x)=D(N(x,1)\|f^\star)\le C(A)$ on $[-A,A]$, with equality
on $\operatorname{supp}P^\star$. For any $P$ on the interval with
output density $f$, splitting the log density ratio gives the exact
identity
$$
 C(A)-I(P)=D(f\|f^\star)+\int(C(A)-i^\star(x))\,dP(x).
 \tag{3}
$$

### Converse and local counts

For $P=P_A$ with gap at most $e^{-L}$, (3) yields
$\|f-f^\star\|_2=O(e^{-L/2})$. Indeed $f,f^\star\le\varphi(0)$, and
factoring $f-f^\star$ through the difference of square roots bounds
its squared norm by $4\varphi(0)$ times the squared Hellinger
distance, which is at most $D(f\|f^\star)$.

Fix $\delta,\eta\in(0,1)$. For every $|t|\le(1-\delta)A$ take
$r=\sqrt A$ and $T=\sqrt{(1-\eta)L}$. The flatness estimate (2)
gives $\|f^\star-c\|_{2,[t-r,t+r]}=O(c e^{-a_\delta A^{2/3}})$
for some $a_\delta>0$. The deconvolution inequality in
[1, Lemma 6] bounds the mass at $t$ by
$$
 P_A(\{t\})\le \frac{2\pi c}{T}
   + O_\sigma\!\left(e^{\kappa T^2/2}
        \left(\|f-c\|_{2,[t-r,t+r]}
           +(1+M)c\,Q\!\left(\frac r{\sqrt{\sigma^2-1}}\right)
        \right)\right).
$$
Here $Q$ is the standard normal upper tail, $f\le Mc$, and
$\kappa=\sigma^2/(\sigma^2-1)$ for any $\sigma>1$. Use
$M=\varphi(0)/c$ and choose a fixed $\sigma$ large enough that
$\kappa(1-\eta)<1$. The local norm is $O(e^{-L/2})$, and the
Gaussian tail decays exponentially in $A$. Since $\ln A=o(L)$,
both errors are $o(c/T)$ uniformly in the core. It follows that
$$
 P_A(\{t\})\le (1+o(1))\,\frac{2\pi c}{\sqrt{(1-\eta)L}}
 \qquad (|t|\le (1-\delta)A).
 \tag{4}
$$

Pinsker's inequality in (3) gives convergence in total variation
of the near-optimal output to the exact output. The exact output
scaled by $1/A$ converges weakly to uniform, since $P^\star$ does
and $Z/A$ tends to zero in probability. The same noise correction
shows that $P_A$ scaled by $1/A$ converges weakly to uniform.
The mass of $P_A$ in $A(J\cap[-1+\delta,1-\delta])$ therefore
tends to half its normalized length. Divide by the maximal atom
mass in (4), then send $\eta,\delta$ to zero. This proves the
interval lower bound and the converse in Claim 1. With the
matching total count, apply the interval bound to the two
subintervals on either side of each fixed $u\in(-1,1)$. A
single node at $Au$ contributes a vanishing fraction of
the total, so the limiting empirical distribution function
equals $(1+u)/2$.

### Localizing the exact optimizer

For achievability take $\ell=A^{2/3}\sqrt L$ and $m=\lceil L\rceil$.
Then $\ell=o(A)$, $\ell A^{-1/3}/L\to\infty$, and
$\ell/\sqrt L\to\infty$. In the rest of the proof an error bounded by
$e^{-BL}$ for every fixed $B>0$ and all sufficiently large $A$
will be written as $O_B(e^{-BL})$.

On $|y|\le A-\ell/8$, (2) bounds the $L^2$ error by
$O(c e^{-a\ell A^{-1/3}})$ for some $a>0$. This implies
$$
 \sup_{|y|\le A-\ell/4}|f^\star(y)-c|=O_B(e^{-BL})
 \quad\text{for every fixed } B.
 \tag{5}
$$
For instance, average over an interval of radius $e^{-2BL}$,
use Cauchy–Schwarz with the $L^2$ bound, and use the uniform
derivative bound $\|(f^\star)'\|_\infty\le\|\varphi'\|_\infty$
to control the difference from the average.

The bound (5) holds also at $y+i\xi$ when
$|y|\le A-\ell/2$ and $|\xi|\le\sqrt L$. To see this, write
$H=f^\star-c$ as an entire function and use
$|f^\star(y+i\xi)|\le e^{\xi^2/2}\varphi(0)$ from the
Gaussian formula. Put $R=\sqrt L$ and fix $y_0$ in
$[-A+\ell/2,A-\ell/2]$. In the rectangle
$y_0+x+iv$ with $|x|\le 2R$ and $0\le v\le2R$,
$\ln|H|\le3L$ for large $A$. Its base lies in the range of
(5), where $\ln|H|\le -DL$ for any fixed $D$ and large $A$.
The harmonic function
$$
 U(x,v)=\cos\!\left(\frac{\pi x}{4R}\right)
 \frac{\sinh(\pi(2R-v)/(4R))}{\sinh(\pi/2)}
$$
is zero on the sides and top and lies between zero and one on
the base. The subharmonic maximum principle bounds
$\ln|H|\le 3L-(D+3)LU$ there. On $x=0$ with $v\le R$ the
function $U$ is bounded below by a positive absolute constant.
Choosing $D$ large gives the asserted complex bound on that
vertical segment, uniformly in the center. Reflection yields the
bound for negative $\xi$.

Let $b_m$ be the uniform probability density on
$[-\ell/(2m),\ell/(2m)]$ and set
$$
 w=\mathbf1_{[-A+2\ell,A-2\ell]}* b_m^{*m}.
$$
This cutoff lies in $[0,1]$, equals one on $[-A+3\ell,A-3\ell]$,
and has support in $[-A+\ell,A-\ell]$. With the convention
$\widehat w(\xi)=\int w(x)e^{-i\xi x}\,dx$, the convolution formula
gives
$$
 |\widehat w(\xi)|\le 2A\min\{1,2m/(\ell|\xi|)\}^m .
 \tag{6}
$$
In particular $\|\widehat w\|_1=O(A)$ since $2m/\ell=o(1)$.
For every fixed $q>0$ its $L^1$ tail on $|\xi|>q\sqrt L$ is
$O_B(e^{-BL})$ for every fixed $B$. Integrating the power in
(6) bounds this tail by
$4Aq\sqrt L(2m/(\ell q\sqrt L))^m/(m-1)$.
The base tends to zero, $m/L\to1$, and the prefactor is
$\exp(o(L))$.

Define $\mu=wP^\star$ and $\lambda=cw\,dx$.
Fourier inversion of $w$ and the identity
$\varphi(y+i\xi-x)=e^{\xi^2/2+i\xi(x-y)}\varphi(y-x)$ give
$$
 \big(\varphi*(\mu-\lambda)\big)(y)
  =\frac1{2\pi}\int_{\mathbb R}\widehat w(\xi)\,
             e^{i\xi y-\xi^2/2}\big(f^\star(y+i\xi)-c\big)\,d\xi .
 \tag{7}
$$
For the constant term this follows from
$\int e^{i\xi(x-y)}\varphi(y-x)\,dx=e^{-\xi^2/2}$.
Fourier inversion and Fubini apply because $\widehat w$ is
integrable and the Gaussian kernel has a finite integral
against both $P^\star$ and Lebesgue measure. In $|y|\le A-\ell/2$,
use the complex bound at $|\xi|\le\sqrt L$. At higher
frequencies use $|e^{-\xi^2/2}(f^\star(y+i\xi)-c)|\le\varphi(0)+c$
and the tail of (6). For $|y|>A-\ell/2$, both $\mu$ and
$\lambda$ have bounded mass and their supports lie at least
$\ell/2$ from $y$. This gives
$$
 \|\varphi*(\mu-\lambda)\|_\infty=O_B(e^{-BL})
 \quad\text{for every fixed } B.
 \tag{8}
$$
The masses of $\mu$ and $\lambda$ differ by the same order for
every $B$. Integrate (8) over $[-2A,2A]$ with a larger $B$,
and use the Gaussian tails outside since their supports are in
$[-A,A]$.

### Sampling the interior on a grid

Fix $\eta>0$, write $\Omega=(1+\eta)\sqrt L$,
$d=2\pi/\Omega$ and $\nu=cd\sum_{j\in\mathbb Z}w(jd)\delta_{jd}$.
Take $\eta<1$ for convenience. For a real $y$, apply Poisson
summation to $w(x)\varphi(y-x)$ on the grid. For all sufficiently
large $A$ the product is compactly supported and twice
continuously differentiable, which ensures absolute convergence of
the frequency series. The sum of the terms at nonzero multiples of
$\Omega$ is the error between the sampled sum and the integral.
By the product formula for Fourier transforms this gives
$$
 |(\varphi*(\nu-\lambda))(y)|
  \le \frac{c}{2\pi}\int_{\mathbb R}|\widehat w(\xi)|
        \sum_{n\ne0}e^{-(n\Omega-\xi)^2/2}\,d\xi .
 \tag{9}
$$
For $|\xi|\le(\eta/2)\sqrt L$, each $|n\Omega-\xi|$ is at least
$|n|(1+\eta/2)\sqrt L$, so the sum is
$O(e^{-(1+\eta/2)^2L/2})$. For all $\xi$ the sum is bounded
by an absolute constant, by separating the nearest grid
frequency and summing the Gaussian tail at frequencies spaced
at least one apart. Use (6) to bound the latter contribution
on $|\xi|>(\eta/2)\sqrt L$. Since $cA=O(1)$, (9) gives
$$
 \|\varphi*(\nu-\lambda)\|_\infty
       =O(e^{-(1+\eta/2)^2L/2}).
 \tag{10}
$$
The masses of $\nu$ and $\lambda$ differ by
$c\sum_{n\ne0}\widehat w(n\Omega)$ by Poisson summation for
$w$. Its absolute value is $O_B(e^{-BL})$ for every fixed $B$
by (6) and $\sum_{n\ge1}n^{-m}\le2$ for $m\ge2$. All three
interior masses tend to one because $w=1$ up to the edge
strips and $2Ac\to1$. Rescale $\nu$ by the ratio of the mass
of $\mu$ to that of $\nu$, obtaining $\widetilde\nu$.
The rescaling affects (10) by $O_B(e^{-BL})$ for every fixed $B$
since $\varphi$ is bounded.

### Compressing the edges and estimating the gap

The measure $(1-w)P^\star$ is carried by the two edge strips
of length $3\ell$. Partition each into cells of length at most
$\sqrt L$. In a cell of positive mass, use Carathéodory's theorem
on its normalized moments of degrees $1,\dots,p$, with
$p=\lceil 32L\rceil$. Replace its measure by a measure of the
same mass matching these moments and using at most $p+1$
nodes in its original support. The degree-$p$ Taylor polynomial in $x$
of $\varphi(y-x)$ about the midpoint of the cell has error at
most $O(e^{L/2}2^{-p})$ on the cell, uniformly for real $y$.
Indeed, on the complex circle of radius $\sqrt L$ the kernel
has modulus at most $\varphi(0)e^{L/2}$, and all cell points
lie in the disk of half that radius. Matching the Taylor terms
and summing by mass gives output error $O(e^{-20L})$ on the
whole line. Call the edge measure $P_{\rm edge}$. It has
$O(\ell\sqrt L+L)=o(A\sqrt L)$ nodes.

The probability $P=P_{\rm edge}+\widetilde\nu$ has output
density $f$, with
$$
 \|f-f^\star\|_\infty=O(e^{-(1+\eta/2)^2L/2})
$$
by (8), (10), and the edge error. On $|y|\ge A$ there is the
stronger error $O(e^{-20L})$: the grid and the replaced
$\mu$ both lie at distance at least $\ell$ from those $y$, and
their Gaussian contributions there are $O_B(e^{-BL})$
for every fixed $B$.

For $D(f\|f^\star)\le\chi^2(f\|f^\star)$, integrate
$(f-f^\star)^2/f^\star$. On $[-A,A]$ the lower bound on
$f^\star$ gives $O(A^2 e^{-(1+\eta/2)^2 L})=o(e^{-L})$.
On the two outer strips $y=\pm(A+r)$ with $0\le r\le4\sqrt L$,
(1) bounds $1/f^\star$ by $\exp((8+o(1))L)$, so the stronger
error gives an integral of $o(e^{-L})$. Beyond those strips,
any probability mixture on $[-A,A]$ is bounded by
$\varphi(0)e^{-r^2/2}$. By (1) the integrand is then at most
$O(c^{-1}e^{-r^2/2+\sqrt6r})$, whose integral is also $o(e^{-L})$.
Thus the divergence term in (3) is $o(e^{-L})$.

For the other term in (3), each edge node is an original support
point of $P^\star$, where $i^\star=C(A)$. For every grid node
$x$ with $|x|\le A-\ell$,
$$
 C(A)-i^\star(x)=\mathbb E\ln(f^\star(x+Z)/c)=O_B(e^{-BL})
 \quad\text{for every fixed } B.
$$
On $|Z|\le\ell/2$ use (5), the interior lower bound on
$f^\star$, and $\ln A=o(L)$. On the complement use (1) and the
interior density bounds to dominate the absolute logarithm
by a fixed multiple of $1+Z^2$, since the exterior distance of
$x+Z$ is at most $|Z|$. Its Gaussian tail gives the required
error. So (3) proves that $P$ is feasible for tolerance $e^{-L}$
for all sufficiently large $A$. The grid uses at most
$2A/d+1$ nodes, and the edges use $o(A\sqrt L)$.
This gives the upper limit $(1+\eta)/\pi$ for the normalized
count. Let $\eta\downarrow0$ for Claim 1.

### Inverting the count

Set $L_0=(\pi k/A)^2$ and fix $0<\eta<1$. Both
$(1-\eta)L_0$ and $(1+\eta)L_0$ meet Claim 1's
hypotheses. The minimum count for the first tolerance is
eventually strictly below $k$ and for the second strictly
above $k$. The maximum $C_k(A)$ is attained by continuity,
using the compact parametrization by $k$ locations and
weights, with zero weights allowed. For continuity of output
entropy at fixed $A$, use the uniform bounds
$\varphi(|y|+A)\le f(y)\le\varphi(\operatorname{dist}(y,[-A,A]))$
to dominate $|f\ln f|$ by an integrable envelope. Thus the gap is
positive and lies between $e^{-(1+\eta)L_0}$ and
$e^{-(1-\eta)L_0}$. Letting $\eta\downarrow0$ proves Claim 3.

## Verification

The claims use analytic estimates. The lower bound uses the
$e^{\kappa T^2/2}$ factor in [1, Lemma 6] with fixed slack
$\kappa(1-\eta)<1$. In the grid estimate the first frequency
is $2\pi/d$ and the Gaussian multiplier is
$e^{-\xi^2/2}$. Squaring the density error in (3) accounts
for the leading coefficient $1/\pi$. The edge node count
uses cells of width $\sqrt L$ and $O(L)$ moments per cell,
and positivity and exact support membership are required for
the KKT term. I checked the two outer tail ranges separately
because $f^\star$ has no uniform positive lower bound on the
whole line. The argument has no Lean formalization and awaits
independent review.

## Dead ends

In the analytic local coordinates of
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md),
keep unit noise and vary the physical endpoints. Write $V(A,t)$
for mutual information after profiling the ordinary coordinates
by their stationary equations, with $t$ the central mass or
squared radius. Let $w_A$ be the total endpoint mass, $g_A$ the
equal-weight mixture of the two endpoint rows, and $f$ the
profiled output. The envelope derivative is
$V_A=w_A i_f'(A)$, since at fixed coordinates only the two
endpoint rows move. Differentiating in $t$ at a transition gives
$$
 (V_t)_A=(\partial_t w_A)i_f'(A)
              - w_A\int (\partial_A g_A)\,\frac{\partial_t f}{f}\,dy .
$$
Both $t$ derivatives include the adjustment of the ordinary
coordinates. The strict positivity of $i_f'(A)$ follows from
$A-\mathbb E[\mathbb E(X\mid Y=A+Z)]>0$ for the optimal law.
The KKT inequality controls the first variation at a fixed
amplitude and supplies neither the endpoint mass derivative nor
a sign for the signed integral. This leaves the same orientation
problem as the normalized-noise derivative in
[2026-12-03-codex-attack-awgn-support.md](2026-12-03-codex-attack-awgn-support.md).
The frozen Lean statement requires the global implication
$C_k(A')=C(A')\Rightarrow C_k(A)=C(A)$ for $A\le A'$.

For the gap estimates, a taper with only fixed-order derivative bounds
gives errors of polynomial order, and a hard cutoff gives a local
error at its boundary. At $L$ of order $A^{2/3}$, the width $\ell$
used here is of order $A$, so the edge node count can affect the
leading term. The coefficient at that scale remains undetermined.

## Novelty check

I checked the published near-capacity bounds [3, Theorems 2–3],
the local Gaussian-mixture approximation theorem [4], the flatness
and deconvolution results [1], and the support transition results
[5–7]. Searches included “amplitude constrained AWGN sharp support
size stretched exponential epsilon capacity” and “Gaussian mixture
approximation truncated Fourier localization taper moment matching.”
The published mixture approximation supplies the order
$A\sqrt L$ as an upper bound in this range. The prior attack uses
deconvolution for a lower bound even at $L$ proportional to
$A^{2/3}$, and the previous scheduled attempt matches the grid
constant for fixed polynomial gaps. I found no matching coefficient
for $\ln A\ll L\ll A^{2/3}$ in the sources checked. The main added
step is the positive cutoff with an $L$-dependent Fourier bound,
which allows the grid to attain the coefficient while keeping the
edge approximation supported on exact optimizer nodes.

## References

- [1] I M. T. H. Firdaus, L. Barletta, and A. Dytso, “An $A^{4/3}$
  lower bound on the support cardinality of the amplitude-constrained
  AWGN channel.” [arXiv:2612.01667v1](https://arxiv.org/html/2612.01667v1).
- [2] J. G. Smith, “The information capacity of amplitude- and
  variance-constrained scalar Gaussian channels,” *Inf. Control*
  18 (1971), 203–219. [Publisher record](https://doi.org/10.1016/S0019-9958(71)90346-9).
- [3] L. Barletta and A. Dytso, “Support size of
  $\varepsilon$-capacity-achieving inputs for the amplitude-constrained
  AWGN channel,” *Entropy* 28 (2026), 500. [Published article](https://doi.org/10.3390/e28050500).
- [4] Y. Ma, Y. Wu, and P. Yang, “On the best approximation by finite
  Gaussian mixtures,” *IEEE Trans. Inf. Theory* 71 (2025), 5469–5492.
  [Author manuscript](https://arxiv.org/abs/2404.08913v2).
- [5] N. Sharma and S. Shamai, “Transition points in the capacity-achieving
  distribution for the peak-power limited AWGN and free-space optical
  intensity channels,” *Probl. Inf. Transm.* 46 (2010), 283–299.
  [Journal archive](https://www.mathnet.ru/eng/ppi2024).
- [6] L. Barletta and A. Dytso, “On the evolution of the capacity-achieving
  input support for the amplitude-constrained AWGN channel.”
  [arXiv:2609.10039v1](https://arxiv.org/html/2609.10039v1).
- [7] G. Liu, G. Xu, and G. Xu, “Support transitions of the
  amplitude-constrained Gaussian channel.”
  [arXiv:2611.41093v1](https://arxiv.org/html/2611.41093v1).
- Earlier attempts consulted
  [transition table](2026-11-30-claude-opus-5-5-transition-table.md),
  [ternary KKT criterion](2026-12-02-codex-cat.md),
  [four-point KKT criterion](2026-12-02-codex-open-entropy.md),
  [analytic branches and near-capacity grids](2026-12-02-codex-scheduled.md),
  [flatness and transition slope](2026-12-03-codex-attack-awgn-support.md),
  and [sharp polynomial gaps](2026-12-03-codex-scheduled.md).
