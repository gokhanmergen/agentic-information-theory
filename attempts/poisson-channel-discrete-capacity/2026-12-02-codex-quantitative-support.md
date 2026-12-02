---
problem: poisson-channel-discrete-capacity
date: 2026-12-02
attempter: codex
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For each fixed dark current, the capacity-achieving input of the
peak-constrained discrete-time Poisson channel has at least order
$\sqrt{A\ln A}$ mass points as the peak $A$ grows. The same bound
applies to finite inputs within $O(A^{-1/2})$ nats of capacity.
The proof gives a polynomial error bound for the Gaussian mixture
obtained from the input in square-root coordinates.

## Approach

Add independent uniform jitter to the count and take its square root.
A reference density with corrections near both endpoints gives a
capacity estimate and controls the output relative entropy at order
$A^{-1/2}$. This also controls the mass in every unit interval of
square-root input intensities. A quantitative one-input Gaussian
comparison and a Fourier bound then force the support to grow.

## Claims

1. **[proved]** For fixed $\lambda_0\ge0$ and peak $A$, put
   $L=2\sqrt{A+\lambda_0}$ and $h_0=\tfrac12\ln(2\pi e)$.
   In nats per use the peak-only capacity satisfies
   $$
   C_A=\ln L-h_0+O_{\lambda_0}(L^{-1}).
   $$
   For an input with information gap $\delta_A=C_A-I(X;Y)$,
   the law of $2\sqrt{X+\lambda_0}+Z$, with independent
   $Z\sim N(0,1)$, wrapped modulo $L$, has chi-square divergence
   $O_{\lambda_0}(L(\delta_A+L^{-1})^2)$ from uniform measure
   on the circle.

2. **[proved]** Fix $\lambda_0\ge0$ and $K\ge0$. For any
   sequence of finite inputs within $K/L$ nats of capacity as
   $A\to\infty$, with $N_A$ positive-mass atoms,
   $$
   \liminf_{A\to\infty}\frac{N_A}{\sqrt{A\ln A}}
   \ \ge\ \frac{1}{\sqrt{2}\,\pi}.
   $$
   In particular the bound holds for every capacity-achieving
   finite input. More generally, for gaps $\delta_A=O(L^{-s})$
   with $1/2<s\le1$, the same limit inferior is at least
   $\sqrt{2s-1}/(\sqrt2\pi)$. The peaks may be any real
   sequence tending to infinity.

## Details

All logarithms are natural. Write $b=2\sqrt{\lambda_0}$ and
$R=2\sqrt{X+\lambda_0}$, so the admissible root inputs are
$r\in[b,L]$. If $Y\mid R=r\sim\operatorname{Pois}(\theta)$
with $\theta=r^2/4$, take $U$ uniform on $[0,1)$ independent of
everything and set $T=2\sqrt{Y+U}$. The count is recovered as
$Y=\lfloor T^2/4\rfloor$. Since $T$ is generated from $Y$ by
independent randomness, $I(R;T)=I(R;Y)$ for every root input law.
Let $W_r$ be the conditional law of $T$ given $R=r$.

### 1. Quantitative Gaussian comparison at a single input

There is an absolute constant $c_0$ such that for all $r\ge0$,
$$
\begin{aligned}
h(W_r)&\ge h_0-\frac{c_0}{1+r^2},\\
\mathbb E_r[(T-r)^2]&\le 1+\frac{c_0}{1+r^2},\\
\mathbb E_r[(T-r)^4]&\le c_0.
\end{aligned}
\tag{1}
$$
To see the entropy estimate, use for $y\ge1$ the Stirling bound
$\ln(y!)\ge y\ln y-y+\tfrac12\ln(2\pi y)$. It gives
$$
H(\operatorname{Pois}(\theta))\ge
\mathbb E[Y\ln(Y/\theta)]+\tfrac12\ln(2\pi)\Pr(Y\ge1)
  +\tfrac12\mathbb E[\mathbf1_{\{Y\ge1\}}\ln Y].
\tag{2}
$$
For $\theta\ge2$, put $D=Y-\theta$ and
$E=\{|D|\le\theta/2\}$. Its first four central moments are
$0,\theta,\theta,\theta+3\theta^2$, respectively, by the
Poisson moment generating function. In particular,
$$
\mathbb E[|D|^j\mathbf1_{E^c}]\le
 (2/\theta)^{4-j}\mathbb E[D^4]=O(\theta^{j-2})
\quad (0\le j\le 4).
\tag{3}
$$
The function $g(y)=y\ln(y/\theta)-(y-\theta)$ is nonnegative,
with the usual convention at zero. On $E$, Taylor expansion gives
$$
g(Y)=D^2/(2\theta)-D^3/(6\theta^2)+O(D^4/\theta^3).
$$
Using (3) to recover the full second and third moments,
$\mathbb E[Y\ln(Y/\theta)]=\mathbb E[g(Y)]\ge 1/2-O(1/\theta)$.
On $E$, also
$\ln Y\ge\ln\theta+D/\theta-O(D^2/\theta^2)$.
Because $\mathbf1_{\{Y\ge1\}}\ln Y$ is nonnegative elsewhere,
(3) gives
$\mathbb E[\mathbf1_{\{Y\ge1\}}\ln Y]\ge\ln\theta-O(1/\theta)$.
Equation (2) now yields
$H(\operatorname{Pois}(\theta))\ge\tfrac12\ln(2\pi e\theta)-O(1/\theta)$.

The disjoint unit intervals for $Y+U$ give $h(Y+U)=H(Y)$.
The change of variable $t=2\sqrt{y+u}$ has Jacobian
$(y+u)^{-1/2}$. Hence
$$
h(W_r)=H(Y)-\tfrac12\mathbb E\ln(Y+U)
   \ \ge\ H(Y)-\tfrac12\ln(\theta+1/2).
\tag{4}
$$
The logarithm is integrable because it is bounded below by
$\ln U$ and its positive part is integrable. Equations (2)–(4)
give the first estimate of (1) at $\theta\ge2$.
For $0\le\theta\le2$, (4) and $H(Y)\ge0$ give a uniform lower
bound, so the first estimate holds there too after enlarging $c_0$.

For the second moment set $\Delta=Y+U-\theta$. It satisfies
$\mathbb E\Delta^2=\theta+1/3$,
$\mathbb E\Delta^3=(5/2)\theta+1/4$ and
$\mathbb E\Delta^4=O(\theta^2)$ for $\theta\ge2$.
On $|\Delta|\le\theta/2$,
$$
(T-r)^2
 =\frac{\Delta^2}{\theta}
      \frac{4}{(1+\sqrt{1+\Delta/\theta})^2}
 =\frac{\Delta^2}{\theta}
    \left(1-\frac{\Delta}{2\theta}
              +O(\Delta^2/\theta^2)\right).
$$
Outside this event use $(T-r)^2\le4\Delta^2/\theta$ and
$\mathbb E[\Delta^2\mathbf1_{\{|\Delta|>\theta/2\}}]=O(1)$
by the fourth-moment bound. The omitted part of the third moment
is $O(\theta)$ by the same bound. Combining the estimates gives
$\mathbb E_r(T-r)^2\le1+O(1/\theta)$.
The inequality $(T-r)^4\le16\Delta^4/\theta^2$ proves the uniform
fourth-moment bound for $\theta\ge2$. Both moments are uniformly
bounded on $0\le\theta\le2$ because $T^4=16(Y+U)^2$.
Enlarging $c_0$ gives (1) on the full range.

Taking the Gaussian cross-entropy in (1), we have for all $r$
$$
D(W_r\|N(r,1))
 = \tfrac12\ln(2\pi)+\tfrac12\mathbb E_r[(T-r)^2]-h(W_r)
 \le\frac{c_1}{1+r^2}
\tag{5}
$$
for an absolute $c_1$.

### 2. A capacity estimate and an output divergence bound

For a lower bound, use a root input uniform on $[b,L]$.
Testing the conditional law of $R$ given $T=t$ against $N(t,1)$,
nonnegativity of relative entropy gives
$$
I(R;T)\ge\ln(L-b)-\tfrac12\ln(2\pi)
                   -\tfrac12\mathbb E[(T-R)^2].
$$
In fact the conditional divergence decomposes the expected log
ratio to the test Gaussian into the mutual information and the
displayed lower-bound term. Integrating the second line of (1)
over $R$ gives
$\mathbb E[(T-R)^2]\le 1+O((L-b)^{-1})$
because $\int_0^\infty (1+r^2)^{-1}dr<\infty$.
Thus $C_A\ge\ln L-h_0-O_{\lambda_0}(L^{-1})$.
Here capacity is over all input laws, equivalent to the
finite-input supremum by the finite-attainment result [1].

For the upper bound, introduce a reference law $Q_L$ with density
$$
q_L(t)=Z_L^{-1}\mathbf1_{\{t\ge0\}}
  \exp\left(\frac{\kappa_0}{1+t^2}
           +\frac{\kappa_1}{1+(t-L)^2}-(t-L)_+\right),
\tag{6}
$$
where $\kappa_0,\kappa_1$ are nonnegative absolute constants to be
chosen. The normalization satisfies $L\le Z_L\le L+O(1)$.
Indeed on $[0,L]$ the exponent is nonnegative and the excess of
its exponential over 1 is at most an absolute multiple of
$(1+t^2)^{-1}+(1+(t-L)^2)^{-1}$. Beyond $L$ the tail is bounded
by a multiple of $\exp(-(t-L))$. In particular $q_L\le O(1/L)$
pointwise and $Q_L$ contains the uniform law on $[0,L]$ as a
mixture component of weight $L/Z_L$.

Since $\mathbb E_r T^2=r^2+2$, Jensen's inequality gives
$\mathbb E_r[(1+T^2)^{-1}]\ge (3+r^2)^{-1}$.
Choose $\kappa_0$ so this contribution to
$\mathbb E_r\ln(Z_Lq_L(T))$ dominates the entropy defect
$c_0/(1+r^2)$ in (1).
Put $d=L-r\ge0$. By the uniform fourth-moment bound in (1),
$$
\mathbb E_r[(T-L)_+]\le \frac{c_2}{1+d^2}.
$$
For $d\ge1$ use $(z-d)_+\le |z|^4/d^3$ with $z=T-r$,
and for $0\le d\le1$ use the uniform first absolute moment.
Also $\mathbb E_r[(T-L)^2]\le 2\mathbb E_r[(T-r)^2]+2d^2$.
Jensen therefore gives $\mathbb E_r[(1+(T-L)^2)^{-1}]
\ge c_3/(1+d^2)$ for an absolute $c_3>0$.
Take $\kappa_1\ge c_2/c_3$. The right correction in (6)
pays for the tail contribution to the divergence. Now
$$
\sup_{b\le r\le L} D(W_r\|Q_L)
   \le \ln Z_L-h_0
   \le \ln L-h_0+O(L^{-1}).
\tag{7}
$$

Let $\nu$ be the law of $R$, and let $P_T$ be its induced output.
The divergence chain rule yields
$$
\int D(W_r\|Q_L)\,\nu(dr)= I(R;T)+D(P_T\|Q_L).
\tag{8}
$$
This proves the capacity upper bound. Set
$\tau=\delta_A+L^{-1}$, where $\delta_A=C_A-I(R;T)$.
Subtracting the information from the dual bound gives
$$
D(P_T\|Q_L)\le O_{\lambda_0}(\tau)
\tag{9}
$$
for all sufficiently large $A$.

### 3. Unit-interval input bound and wrapping

For a Borel event $F$ and laws $P,Q$, the KL variational inequality
tested against $\mathbf1_F$ gives
$$
P(F)\le D(P\|Q)+\ln(1+(e-1)Q(F)).
\tag{10}
$$
Equivalently, use nonnegativity of the divergence from the
probability law obtained by tilting $Q$ by $\exp(\mathbf1_F)$.
By (1) and Markov's inequality there is an absolute $a>0$
with $\Pr_r(|T-r|\le a)\ge 3/4$ for every $r$.
For any interval $J$ of length 1, take $F$ to be its expansion
by $a$ on both sides. Then $P_T(F)\ge (3/4)\nu(J)$,
whereas $Q_L(F)=O(L^{-1})$ by the density bound in (6).
Equations (9)–(10) imply the uniform estimate
$$
\sup_{|J|=1}\nu(J)=O_{\lambda_0}(\tau).
\tag{11}
$$
This uses the information gap condition alone.

Let $G$ be the law of $R+Z$ for $Z\sim N(0,1)$ independent.
Relative entropy contracts on marginalizing $R$, so (5) and
(11) give
$$
D(P_T\|G)\le\int D(W_r\|N(r,1))\,\nu(dr)
 \le O_{\lambda_0}(\tau).
\tag{12}
$$
For the last bound use the intervals $[j,j+1)$ for $j\ge0$
and $\sum_{j\ge0}(1+j^2)^{-1}<\infty$.

Use a tilde for the pushforward modulo $L$, and let $\mathcal U_L$
be uniform on $[0,L)$ interpreted as a circle. For the Hellinger
distance $H(P,Q)=\|\sqrt{dP}-\sqrt{dQ}\|_2$, we have
$H^2(P,Q)\le D(P\|Q)$ and $H^2(P,Q)\le2\,\mathrm{TV}(P,Q)$.
Equations (9) and (12) also apply after wrapping by data processing.
By the mixture representation following (6),
$\mathrm{TV}(\widetilde Q_L,\mathcal U_L)\le1-L/Z_L=O(L^{-1})$.
The Hellinger triangle inequality through
$\widetilde P_T$ and $\widetilde Q_L$ now yields
$$
H^2(\widetilde G,\mathcal U_L)=O_{\lambda_0}(\tau).
\tag{13}
$$

The density of $\widetilde G$ relative to $\mathcal U_L$ is
at most $O_{\lambda_0}(L\tau)$. To prove this, extend
$\nu$ to the real line by summing all its translates by integer
multiples of $L$. For $L>2$ each unit interval meets at most two
translated support intervals, so (11) bounds its extended mass
by $O_{\lambda_0}(\tau)$. Convolving this periodically extended measure with
the standard Gaussian density produces the wrapped density with
respect to length. Split the integral into unit intervals at
integer displacements from the evaluation point. The sum of the
suprema of the Gaussian density on these intervals is finite,
so the wrapped density with respect to length is at most a constant
times $\tau$. Writing $g=d\widetilde G/d\mathcal U_L$ and using
$g\le M$ with $M=O_{\lambda_0}(L\tau)$,
$$
\chi^2(\widetilde G\|\mathcal U_L)
 =\int(\sqrt g-1)^2(\sqrt g+1)^2\,d\mathcal U_L
 \le(\sqrt M+1)^2 H^2(\widetilde G,\mathcal U_L).
\tag{14}
$$
Since $L\tau\ge1$, this is $O_{\lambda_0}(L\tau^2)$, proving
the quantitative conclusion of Claim 1.

### 4. Fejér bound for finite input mixtures

Suppose the input has $N$ atoms at $r_i$ with probabilities $w_i$.
Define $m_k=\sum_i w_i e^{2\pi i k r_i/L}$.
The wrapped Gaussian has Fourier coefficients
$m_k\exp(-2\pi^2 k^2/L^2)$. Parseval in uniform probability
measure gives
$$
\chi^2(\widetilde G\|\mathcal U_L)
  =\sum_{k\ne0}|m_k|^2 e^{-4\pi^2k^2/L^2}.
$$
For an integer $J\ge1$, nonnegativity of the Fejér kernel
$F_J(s)=|\sum_{j=0}^J e^{ijs}|^2/(J+1)$ gives
$$
\sum_{|k|\le J}\left(1-\frac{|k|}{J+1}\right)|m_k|^2
 = \sum_{i,l} w_iw_l F_J(2\pi(r_i-r_l)/L)
 \ge (J+1)\sum_i w_i^2 \ge (J+1)/N.
$$
This is the circular Gaussian-mixture argument used in [2].
Fix $\varepsilon>0$ and take
$J=\lceil(1+\varepsilon)N\rceil-1\le(1+\varepsilon)N$.
The zero coefficient contributes 1, leaving at least $\varepsilon$
in the weighted sum. Therefore
$$
\varepsilon\exp(-4\pi^2(1+\varepsilon)^2 N^2/L^2)
 \le \chi^2(\widetilde G\|\mathcal U_L)
 \le O_{\lambda_0}(L\tau^2).
$$
When $\delta_A=O(L^{-s})$ and $1/2<s\le1$, the upper bound is
$O(L^{-(2s-1)})$. It follows that
$\liminf N/(L\sqrt{\ln L})\ge \sqrt{2s-1}/[2\pi(1+\varepsilon)]$.
Let $\varepsilon\downarrow0$ and use
$L\sqrt{\ln L}/\sqrt{A\ln A}\to\sqrt2$
for fixed $\lambda_0$. This proves Claim 2.

## Verification

The proof is analytical. It uses the existing finite-attainment
result but does not use a computed optimizer or the frozen Lean
proposition. Fixed dark current is used when replacing $L-b$ by
$L$ in the capacity lower bound. The information gap enters through the local mass bound (11).
The polynomially sublinear upper-bound question remains open.

The earlier [MacEachern attempt](2026-11-27-leonard-maceachern.md)
uses a qualitative Gaussian comparison and exact optimality to
prove divergence of $N/\sqrt A$ along square peaks at zero dark
current. This proof uses the same root coordinate and wrapped
Gaussian obstruction, with quantitative control from (5) and
the reference density (6). I checked the Poisson bounds in [1, 3],
the Gaussian result [2], the high-peak asymptotics [4], and the
earlier attempt text. Its external Lean archive was unavailable
through the browser. Searches for “Poisson capacity-achieving input
support quantitative lower bound,” “Poisson channel support Fejér
lower bound” and “Poisson support size square root log peak” did
not turn up this rate for the Poisson channel. The present proof
awaits independent review.

## Dead ends

A uniform output reference with an exponential tail beyond the peak
has an order-one tail penalty at root inputs near $L$. It also gives
an entropy deficit at small root inputs. Both errors matter in a
supremum over all inputs, even though they are confined to the
ends. The two corrections in (6) offset these penalties and add
only bounded mass to the normalization.

## References

- [1] L. Barletta, A. Dytso, and S. Shamai (Shitz), “Improved bounds on the number of support points of the capacity-achieving input for amplitude constrained Poisson channels.” [arXiv:2401.05045](https://arxiv.org/abs/2401.05045).
- [2] H. Wang, L. Barletta, and A. Dytso, “An improved lower bound on cardinality of support of the amplitude-constrained AWGN channel.” [arXiv:2512.22691v2](https://arxiv.org/abs/2512.22691v2).
- [3] A. Dytso, L. Barletta, and S. Shamai (Shitz), “Properties of the support of the capacity-achieving distribution of the amplitude-constrained Poisson noise channel.” [arXiv:2104.14431](https://arxiv.org/abs/2104.14431).
- [4] A. Lapidoth and S. M. Moser, “On the capacity of the discrete-time Poisson channel,” *IEEE Trans. Inf. Theory*, vol. 55, no. 1, pp. 303–322, 2009. [Author copy](https://moser-isi.ethz.ch/docs/papers/alap-smos-2009-1.pdf).
