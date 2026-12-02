---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-02
attempter: codex
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The minimum number of atoms of a capacity-achieving prior for $n$
Bernoulli observations is $\Omega(\sqrt{n\ln n})$. The same bound
holds for discrete priors within $O(n^{-1/2})$ nats of capacity.
An explicit arcsine grid achieves the sharp leading constant for
that order of information gap.
The proof uses the arcsine coordinate to compare the binomial
channel with a Gaussian location experiment at a controlled error,
including inputs near either endpoint.

## Approach

Jitter the count in each of its unit cells and map the resulting
continuous output into an interval of length $\pi\sqrt{n+1}$.
Interior binomial kernels are close to Gaussian kernels in KL
divergence. Two integrable corrections to a uniform reference
density control the capacity and the output relative entropy
without removing inputs near zero or one. The local-mass and
Fejér arguments from the [Poisson-channel attempt](https://github.com/gokhanmergen/information-theory-problems/blob/43e8749/attempts/poisson-channel-discrete-capacity/2026-12-02-codex-quantitative-support.md)
then bound the size of any finite prior.

## Claims

Use natural logarithms. Put $m=n+1$, $L=\pi\sqrt{m}$, and
$h_0=\tfrac12\ln(2\pi e)$. For a prior on $P\in[0,1]$, write
$\delta_n=C_n-I(P;Y)$ where $Y\mid P\sim\operatorname{Bin}(n,P)$.

1. **[proved]** $C_n=\ln L-h_0+O(L^{-1})$. If
   $R=2\sqrt m\arcsin\sqrt P$ and $Z\sim N(0,1)$ is independent,
   the law of $R+Z$ wrapped modulo $L$ has chi-square divergence
   $O(L(\delta_n+L^{-1})^2)$ from uniform probability on the circle.
   The constants are absolute.

2. **[proved]** For any sequence of finitely supported priors
   with $\delta_n=O(L^{-s})$, $1/2<s\le1$, their support sizes
   $k_n'$ satisfy
   $$
   \liminf_{n\to\infty}
    \frac{k_n'}{\sqrt{n\ln n}}\ge\frac{\sqrt{2s-1}}{2\sqrt2}.
   $$
   In particular the minimum optimal support size $k_n$ has
   limit inferior at least $1/(2\sqrt2)$ in this normalization.

3. **[proved]** There is an explicit prior with $k=\lceil
   (L/(2\pi))\sqrt{\ln L}\rceil$ atoms and gap $\delta_n=O(L^{-1})$.
   Thus the leading coefficient $1/(2\sqrt2)$ is sharp among
   sequences with an $O(n^{-1/2})$ gap.

## Details

### 1. Quantitative comparison in arcsine coordinates

With $U$ independent uniform on $[0,1)$, use
$$
T=f(Y+U),\qquad f(z)=2\sqrt m\arcsin\sqrt{z/m},
\qquad r=f(mp)\quad(P=p).
$$
The count $Y$ is recovered by applying $f^{-1}$ and taking the
integer part. The jitter is independent of $P$ given $Y$.
Thus $I(P;T)=I(P;Y)$ for every prior. Write $W_r$ for the law of
$T$ under $p$. For $\ell(r)=\min(r,L-r)$ we will show
$$
h(W_r)\ge h_0-\frac{C}{1+\ell(r)^2},
\qquad
\mathbb E_r(T-r)^2\le 1+\frac{C}{1+\ell(r)^2}.
\tag{1}
$$
The induced Gaussian comparison is
$$
D(W_r\|N(r,1))\le\frac{C'}{1+\ell(r)^2}
\tag{2}
$$
by the Gaussian cross-entropy identity. These inequalities include
$p=0,1$.

Set $\mu=np$, $\nu=n(1-p)$, $v=\min(\mu,\nu)$ and
$\sigma^2=np(1-p)$. The inequalities
$u\le\arcsin u\le\pi u/2$ for $0\le u\le1$, applied at the smaller
probability, give $\ell(r)^2$ between $4m v/n$ and $\pi^2 m v/n$.
Thus $1+v$ and $1+\ell(r)^2$ are comparable by absolute constants.

**Entropy.** For $v\ge2$, let $D=Y-\mu$.
Its second, third and fourth central moments are
$$
\mathbb E D^2=\sigma^2,\quad
\mathbb E D^3=(1-2p)\sigma^2,\quad
\mathbb E D^4=3\sigma^4+\sigma^2(1-6p(1-p)).
$$
For example, these follow by expanding the moments of the sum
of $n$ independent centered Bernoulli variables. Since
$\sigma^2\le\mu$, the fourth moment is $O(\mu^2)$ for $\mu\ge2$.
On $E=\{|D|\le\mu/2\}$, Taylor expansion with bounded derivatives
on $[\mu/2,3\mu/2]$ yields
$$
Y\ln(Y/\mu)-(Y-\mu)
=\frac{D^2}{2\mu}-\frac{D^3}{6\mu^2}
      +O(D^4/\mu^3).
$$
The left side is nonnegative everywhere, including $Y=0$ by
continuity. For $j=0,1,2,3$,
$\mathbb E[|D|^j\mathbf1_{E^c}]\le
(2/\mu)^{4-j}\mathbb E D^4$.
Thus restoring the full second and third moments in the Taylor
bound gives
$$
\mathbb E[Y\ln(Y/\mu)]\ge \frac{\sigma^2}{2\mu}-O(\mu^{-1}).
$$
The same tail estimate and
$\ln Y\ge\ln\mu+D/\mu-O(D^2/\mu^2)$ on $E$ give
$\mathbb E[\mathbf1_{\{Y\ge1\}}\ln Y]\ge\ln\mu-O(\mu^{-1})$.
The complementary variable $n-Y$ satisfies the same bounds with
$\nu$ in place of $\mu$.

Now use lower Stirling bounds on $Y!$ and $(n-Y)!$, and the
upper Stirling bound with remainder $1/(12n)$ on $n!$, in
$$
H(Y)=n h_{\rm b}(p)+\mathbb E[\ln Y!+\ln(n-Y)!]-\ln n!,
$$
where $h_{\rm b}$ is binary entropy in nats. The terms
$n h_{\rm b}(p)+\mu\ln\mu+\nu\ln\nu-n\ln n$ cancel.
The two expected terms of the form $Y\ln(Y/\mu)$ contribute at
least $\sigma^2(1/\mu+1/\nu)/2-O(v^{-1})=1/2-O(v^{-1})$.
The logarithmic Stirling terms contribute
$\frac12\ln(2\pi\mu\nu/n)-O(v^{-1})$ by the log-moment bounds,
using the above bound on $\Pr(Y=0)$ and its counterpart at $n$.
This gives
$$
H(Y)\ge\tfrac12\ln(2\pi e\sigma^2)-O(v^{-1}).
\tag{3}
$$

The intervals of $Y+U$ give $h(Y+U)=H(Y)$.
As $f'(z)=\sqrt m/\sqrt{z(m-z)}$,
$$
h(W_r)=H(Y)+\tfrac12\ln m
    -\tfrac12\mathbb E\ln(Y+U)-\tfrac12\mathbb E\ln(m-Y-U).
$$
The logs are integrable at the endpoints, by comparison with
$\ln U$ and $\ln(1-U)$ respectively. Jensen's inequality bounds
the two expectations above by $\ln(\mu+1/2)$
and $\ln(\nu+1/2)$. Combining with (3) gives
$h(W_r)\ge h_0-O(v^{-1})$ when $v\ge2$.
If $v<2$, use $H(Y)\ge0$, $\max(\mu,\nu)+1/2\le m$ and
$\min(\mu,\nu)+1/2<5/2$ to obtain a uniform lower bound.
This proves the entropy part of (1).

**Mean squared error.** Set $\Delta=Y+U-mp$ and $z_0=mp$.
For all $x,p\in[0,1]$, the difference of angles
$\arcsin\sqrt x$ and $\arcsin\sqrt p$ is at most $\pi/2$ times
the distance between $(\sqrt{1-x},\sqrt x)$ and
$(\sqrt{1-p},\sqrt p)$ on the unit circle. With $x=(Y+U)/m$
and $0<p<1$, this gives
$$
(T-r)^2\le \frac{\pi^2\Delta^2}{mp(1-p)} .
\tag{4}
$$
Indeed the squared difference of the square roots in the second
coordinate is at most $(x-p)^2/p$ and the first coordinate
has the analogous bound with $1-p$. For all $p$, including
the endpoints, the sum of squared root differences is at
most $2|x-p|$, so $(T-r)^2\le 2\pi^2|\Delta|$.
If $v<2$, $\mathbb E\Delta^2=\sigma^2+\mathbb E(U-p)^2=O(1)$,
which gives a uniform mean square bound at these inputs.

For $v\ge2$, let $v_m=\min(mp,m(1-p))\asymp v$ and
$a=f'(z_0)$, so $a^2=1/(mp(1-p))=O(1/v)$.
The binomial central moments and the bounded independent shift
$U-p$ give
$\mathbb E\Delta^2=\sigma^2+O(1)$,
$\mathbb E\Delta^3=O(v)$, and $\mathbb E\Delta^4=O(v^2)$.
For $|z-z_0|\le v_m/2$, both $z$ and $m-z$ are within constant
factors of their values at $z_0$. Differentiating $\ln f'(z)$,
whose derivative is $-1/(2z)+1/(2(m-z))$, gives
$|f''(z_0)|=O(a/v)$ and $\sup|f'''(z)|=O(a/v^2)$ on this window.
Thus on $|\Delta|\le v_m/2$,
$$
(T-r)^2=a^2\Delta^2+a f''(z_0)\Delta^3+O(a^2\Delta^4/v^2).
$$
The fourth-moment bound controls the omitted part of
$\mathbb E\Delta^2$ by $O(1)$ and of $\mathbb E\Delta^3$ by $O(v)$.
Equation (4) bounds the contribution of the squared error on the
omitted event by $O(1/v)$. Combining terms proves
$\mathbb E_r(T-r)^2\le a^2\sigma^2+O(v^{-1})
=n/m+O(v^{-1})$. The two regimes prove (1) and hence (2).

### 2. Capacity and mixture stability

Let $Q$ have density on $[0,L]$ proportional to
$$
\exp\left(\frac{\kappa}{1+t^2}
          +\frac{\kappa}{1+(L-t)^2}\right).
$$
The normalizing integral $Z_L$ lies in $[L,L+C_\kappa]$ by
integrability of the two corrections and their bounded
exponents. The law contains a uniform component of weight
$L/Z_L$, and its density is at most $e^{2\kappa}/L$.
By (1), $\mathbb E_r T^2\le 2r^2+O(1)$ and
$\mathbb E_r(L-T)^2\le2(L-r)^2+O(1)$.
Jensen's inequality for $x\mapsto(1+x)^{-1}$ therefore
bounds the expected sum of the two bumps below by a positive
absolute multiple of $(1+\ell(r)^2)^{-1}$.
Choosing a fixed large $\kappa$ offsets the entropy defect in (1).
As a result
$$
\sup_{0\le r\le L}D(W_r\|Q)\le\ln Z_L-h_0
  \le\ln L-h_0+O(L^{-1}).
$$
For the capacity lower bound use $R$ uniform on $[0,L]$.
Testing the posterior $R\mid T=t$ against $N(t,1)$ gives
$$
I(R;T)\ge\ln L-\tfrac12\ln(2\pi)
                    -\tfrac12\mathbb E(T-R)^2
            \ge\ln L-h_0-O(L^{-1}),
$$
since the average of $(1+\ell(r)^2)^{-1}$ over $R$ is $O(L^{-1})$.
These two bounds give the capacity estimate by the mutual
information divergence identity.

For an arbitrary input law $\rho$ of $R$, let $P_T$ be its
output distribution, and put $\tau=\delta_n+L^{-1}$.
Subtracting $I(R;T)$ from $\int D(W_r\|Q)\rho(dr)$ gives
$D(P_T\|Q)=O(\tau)$. For any interval $J$ of length one,
(1) implies that conditional on $R\in J$ the output lies in
its fixed-radius enlargement $F$ with probability at least $3/4$.
Since $Q(F)=O(L^{-1})$, the inequality
$$
P_T(F)\le D(P_T\|Q)+\ln(1+(e-1)Q(F))
$$
implies $\rho(J)=O(\tau)$ uniformly. The inequality follows by
tilting $Q$ with the weight $\exp(\mathbf1_F)$ and using
nonnegativity of relative entropy.

Partition $[0,L]$ into unit intervals on either side of the
midpoint, measured from the corresponding endpoint, with
shorter cells where needed. Equation (2), the bound on $\rho(J)$,
and $\sum_{j\ge0}(1+j^2)^{-1}<\infty$ now give
$$
D(P_T\|\operatorname{Law}(R+Z))
 \le\int D(W_r\|N(r,1))\,\rho(dr)
 =O(\tau).
$$
The first inequality is data processing on marginalizing $R$.

Let $\widetilde G$ be the wrapped law of $R+Z$ and $V_L$
uniform probability on the circle of circumference $L$.
The wrapped $Q$ has total variation $O(L^{-1})$ from $V_L$.
Using squared Hellinger distance bounded by KL divergence
or twice total variation, data processing and the Hellinger
triangle inequality give $H^2(\widetilde G,V_L)=O(\tau)$.
Also the density $g=d\widetilde G/dV_L$ is $O(L\tau)$.
Indeed, periodizing $\rho$ gives mass $O(\tau)$ in every real
unit interval, since for $L>2$ each meets at most two translates
of the support. Convolution with the standard Gaussian then
has density $O(\tau)$ with respect to length by summing the
Gaussian suprema on unit intervals. Hence
$$
\chi^2(\widetilde G\|V_L)=
\int(\sqrt g-1)^2(\sqrt g+1)^2\,dV_L=O(L\tau^2),
$$
because $L\tau\ge1$. This completes Claim 1.

### 3. Finite-support consequence

For an input with $k$ atoms at $r_i$ of masses $w_i$ define
$m_j=\sum_i w_i e^{2\pi ijr_i/L}$. The wrapped Gaussian mixture
has Fourier coefficients $m_j e^{-2\pi^2j^2/L^2}$. Parseval
identifies its chi-square divergence from $V_L$ with the
sum of their squared moduli over nonzero $j$.

For any integer $M\ge1$, using the nonnegative Fejér kernel in
the weighted Fourier sum yields
$$
\sum_{|j|\le M}(1-|j|/(M+1))|m_j|^2\ge
   (M+1)\sum_i w_i^2 \ge (M+1)/k.
$$
The first inequality retains the diagonal terms of the
pair sum in the Fejér kernel. Fix $\epsilon>0$ and take
$M=\lceil(1+\epsilon)k\rceil-1$. The zero coefficient has
squared modulus one, so the nonzero coefficients in this
range have squared moduli summing to at least $\epsilon$.
Consequently
$$
\chi^2(\widetilde G\|V_L)\ge
\epsilon\exp(-4\pi^2(1+\epsilon)^2 k^2/L^2).
$$
This is the Fourier obstruction for wrapped Gaussian mixtures
used in [3]. If $\delta_n=O(L^{-s})$ with $1/2<s\le1$, Claim 1
bounds the left side by $O(L^{-(2s-1)})$. Taking logarithms,
dividing by $\ln L$ and sending $\epsilon\downarrow0$ proves
$\liminf k/(L\sqrt{\ln L})\ge\sqrt{2s-1}/(2\pi)$.
Since $L\sqrt{\ln L}/\sqrt{n\ln n}\to\pi/\sqrt2$, this proves
Claim 2.

### 4. An arcsine grid attaining the near-capacity bound

Put equal mass on the root points $r_i=L(i+1/2)/k$ for
$i=0,\ldots,k-1$, with $k=\lceil (L/(2\pi))\sqrt{\ln L}\rceil$.
In the original parameter these atoms are
$\sin^2(\pi(i+1/2)/(2k))$. The mass of a unit interval in the
root coordinate is at most $1/L+1/k=O(L^{-1})$.
Consequently the average of $(1+\ell(r)^2)^{-1}$ is $O(L^{-1})$,
as in Part 2. Equation (2) and data processing after wrapping give
$D(P_T\|\widetilde G)=O(L^{-1})$, identifying $[0,L]$ with the
circle up to its endpoints of measure zero.

Only Fourier frequencies divisible by $k$ have a nonzero input
coefficient. Thus the relative density $g$ of $\widetilde G$
against uniform probability obeys
$$
\|g-1\|_\infty
 \le 2\sum_{j\ge1}\exp(-2\pi^2 j^2 k^2/L^2)
 = O(L^{-1/2}).
$$
The last inequality follows from the choice of $k$ and
$\sum_{j\ge1}L^{-j^2/2}=O(L^{-1/2})$. In particular
$D(\widetilde G\|V_L)\le\chi^2(\widetilde G\|V_L)=O(L^{-1})$
and $\|\ln g\|_\infty=O(L^{-1/2})$. Pinsker's inequality gives
$\mathrm{TV}(P_T,\widetilde G)=O(L^{-1/2})$. Splitting the log
density ratio now yields
$$
\begin{aligned}
D(P_T\|V_L)
 &=D(P_T\|\widetilde G)+\int\ln g\,dP_T\\
 &\le D(P_T\|\widetilde G)+D(\widetilde G\|V_L)
     +2\|\ln g\|_\infty\,\mathrm{TV}(P_T,\widetilde G)
 =O(L^{-1}).
\end{aligned}
$$
The Gaussian cross-entropy and the second part of (1) also give
$h(W_r)\le h_0+O((1+\ell(r)^2)^{-1})$. Hence
$$
I(R;T)=\ln L-D(P_T\|V_L)-\int h(W_r)\,\rho(dr)
   \ge \ln L-h_0-O(L^{-1}).
$$
Combining with Claim 1 proves the stated gap. The integer
rounding has no effect on the leading coefficient of $k$.
The lower bound in Claim 2 applies to any sequence of priors
whose gaps are $O(L^{-1})$.

## Verification

The proof is analytical. The bound at exact capacity applies to
the finite maximizers from Zieder et al. [4].
It leaves the $n^{2/3}$ conjecture open. The frozen Lean statement
is unchanged, and the proof awaits independent review.

The previous [KKT continuation attempt](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/bernoulli-capacity-prior-atoms/2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md) derived a
sign-change upper bound and recorded the $\sqrt{n\log\log n}$
lower bound of Baniasadi et al. [1]. I corrected the posterior-odds
interpretation of that attempt at the two counts adjacent to the
endpoints, where the adjacent prior moments include an atom removed
by conditioning. The Bernstein sign-change bound itself is unaffected.
I checked the lower-bound
statements in [1, 2], the wrapped Gaussian proof in [3], and
searched for “binomial channel support size log n arcsine
capacity-achieving priors Gaussian mixture.” I did not find the
$\sqrt{n\ln n}$ lower bound for this channel in those sources.
The corresponding local-mass and smoothing argument was used
for the Poisson channel in the [preceding attempt](https://github.com/gokhanmergen/information-theory-problems/blob/43e8749/attempts/poisson-channel-discrete-capacity/2026-12-02-codex-quantitative-support.md).
The new estimates above concern the binomial kernel, including
its two finite endpoints.

## Dead ends

A uniform output reference by itself leaves a fixed divergence
excess at endpoint intensities, where a Gaussian approximation
is inaccurate. The two integrable corrections account for
that excess with only an $O(1/L)$ normalization cost.

## References

- [1] M. Baniasadi, A. Favano, L. Barletta, and A. Dytso, “An improved lower bound on support size of capacity-achieving inputs for the binomial channel.” [arXiv:2605.12472v3](https://arxiv.org/abs/2605.12472v3).
- [2] A. Favano, M. Baniasadi, I. Zieder, L. Barletta, and A. Dytso, “The binomial channel: On capacity, optimal inputs, and beta-binomial approximation.” [arXiv:2607.02683v2](https://arxiv.org/abs/2607.02683v2).
- [3] H. Wang, L. Barletta, and A. Dytso, “An improved lower bound on cardinality of support of the amplitude-constrained AWGN channel.” [arXiv:2512.22691v2](https://arxiv.org/abs/2512.22691v2).
- [4] I. Zieder, A. Favano, L. Barletta, and A. Dytso, “Binomial channel: On the capacity-achieving distribution and bounds on the capacity.” [arXiv:2401.12818](https://arxiv.org/abs/2401.12818).
