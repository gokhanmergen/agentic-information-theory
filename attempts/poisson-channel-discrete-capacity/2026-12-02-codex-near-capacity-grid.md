---
problem: poisson-channel-discrete-capacity
date: 2026-12-02
attempter: codex
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For fixed dark current and peak intensity $A$, put $L=2\sqrt{A+\lambda_0}$.
For every vanishing tolerance $\epsilon_A\ge L^{-1}$, the sharp leading
support size among families within $O(\epsilon_A)$ nats of capacity is
$L\sqrt{\ln(1/\epsilon_A)}/(2\pi)$. An equally weighted grid in
square-root coordinates attains it. The exact optimizer's support
upper bound remains open.

## Approach

The [earlier quantitative attempt](2026-12-02-codex-quantitative-support.md)
compared a jittered count in square-root coordinates with a Gaussian.
Its support lower bound for larger information gaps lost a factor
because the wrapped output could have large density in a few places.
The output divergence bounds the total mass in all such places at
once. Discarding that mass before the Gaussian comparison restores the
sharp coefficient. For achievability, wrap the output of a regularly
spaced grid and use its decaying Fourier coefficients to bound the
entropy loss.

## Claims

1. **[proved]** Fix $\lambda_0\ge0$. Let any family of finite inputs
   with $N_A$ atoms at peaks $A\to\infty$ have gaps
   $\delta_A=C_A-I(X;Y)\to0$, where $C_A$ is peak-only capacity in nats.
   Write $\tau_A=\delta_A+L^{-1}$. Then
   $$
   \liminf_{A\to\infty}\frac{N_A}{L\sqrt{\ln(1/\tau_A)}}\ge\frac1{2\pi}.
   $$

2. **[proved]** For every sequence $\epsilon_A\to0$ with
   $\epsilon_A\ge L^{-1}$, there are explicitly specified finite inputs
   with $\delta_A=O_{\lambda_0}(\epsilon_A)$ and
   $$
   \lim_{A\to\infty}\frac{N_A}{L\sqrt{\ln(1/\epsilon_A)}}=\frac1{2\pi}.
   $$
   Claim 1 gives the matching lower bound on this ratio for any family
   with $\delta_A=O(\epsilon_A)$. In particular, for gaps of order
   $O(L^{-s})$ with $0<s\le1$, the optimal leading coefficient of
   $\sqrt{A\ln A}$ is $\sqrt{s}/(\sqrt{2}\,\pi)$.

## Details

Write $b=2\sqrt{\lambda_0}$ and $R=2\sqrt{X+\lambda_0}$, so
$R\in[b,L]$. Add an independent uniform $U$ on $[0,1)$ to the count
and set $T=2\sqrt{Y+U}$. Since $Y=\lfloor T^2/4\rfloor$, we have
$I(R;T)=I(X;Y)$. Let $W_r$ be the law of $T$ given $R=r$, and put
$h_0=\tfrac12\ln(2\pi e)$. Equations (1), (5), (6), and (9) of the
[quantitative attempt](2026-12-02-codex-quantitative-support.md) give
$$
\begin{gathered}
\mathbb E_r[(T-r)^2]\le 1+\frac{c}{1+r^2},\qquad
D(W_r\|N(r,1))\le\frac{c}{1+r^2},\\
C_A=\ln L-h_0+O_{\lambda_0}(L^{-1}),\qquad
D(P_T\|Q_L)=O_{\lambda_0}(\delta_A+L^{-1}).
\end{gathered}
\tag{1}
$$
Here $Q_L$ has density bounded by $c'/L$ and contains the uniform
law on $[0,L]$ as a mixture component of weight $1-O(L^{-1})$.
The Gaussian cross-entropy identity and the first line of (1) also
give $h(W_r)\le h_0+c/(2(1+r^2))$. All logarithms are natural.

### 1. Lower bound

Let $\nu$ be the law of $R$. Partition the nonnegative real line by
$J_j=[j,j+1)$ for nonnegative integers $j$, so an atom at an integer
endpoint is included in exactly one cell. Fix $a>0$ with
$\Pr_r(|T-r|\le a)\ge3/4$ uniformly in $r$, using (1) and Markov's
inequality. Call a cell heavy if $\nu(J_j)>B/L$ for a fixed constant
$B$. Let $p$ be the total mass of the heavy cells, $m$ their number,
and $F$ the union of those cells expanded by $a$ on each side.
Then
$$
P_T(F)\ge\tfrac34 p,\qquad Q_L(F)\le\frac{c'(1+2a)m}{L}
           \le\frac{c'(1+2a)}{B}p.
$$
By nonnegativity of relative entropy to the tilt of $Q_L$ by
$e^{\mathbf1_F}$, we have
$$
P_T(F)\le D(P_T\|Q_L)+\ln(1+(e-1)Q_L(F)).
$$
Take $B$ large enough that $(e-1)c'(1+2a)/B\le1/4$.
Thus $p\le 2D(P_T\|Q_L)=O_{\lambda_0}(\tau_A)$.

Let $\nu'$ be $\nu$ conditioned on the remaining cells, which have
mass at least $1/2$ for all sufficiently large $A$. Its mass on
any unit interval is $O(1/L)$, since each such interval intersects
at most two of the half-open cells. Write $P'_T$ for its jittered
output and $G'$ for the law of $R'+Z$, with $R'\sim\nu'$ and
$Z\sim N(0,1)$ independent. The joint divergence comparison and
(1) give
$$
D(P'_T\|G')\le\int D(W_r\|N(r,1))\,\nu'(dr)
    \le O(L^{-1})\sum_{j\ge0}(1+j^2)^{-1}=O(L^{-1}).
$$
The original output is a mixture containing $P'_T$ with weight
$1-p$, so $\mathrm{TV}(P'_T,P_T)\le p$. Use a tilde for wrapping
modulo $L$ and $\mathcal U_L$ for the uniform law on that circle.
The squared Hellinger distance, normalized as
$H^2(P,Q)=\int(\sqrt{dP}-\sqrt{dQ})^2$, is bounded by both
$D(P\|Q)$ and $2\mathrm{TV}(P,Q)$. Both bounds still hold with
the original divergence or total variation after wrapping, by
data processing. The Hellinger triangle inequality through
$\widetilde P'_T$, $\widetilde P_T$, and $\widetilde Q_L$ yields
$$
H^2(\widetilde G',\mathcal U_L)=O_{\lambda_0}(\tau_A).
\tag{2}
$$

The periodic extension of $\nu'$ assigns $O(1/L)$ mass to any
unit interval, which can meet at most two translated copies of
$[b,L]$ for $L>2$. Convolving that extension with the normal density
gives the density of $\widetilde G'$ with respect to length.
Summing the supremum of the normal density over unit intervals
relative to the evaluation point bounds this density by $O(1/L)$.
Consequently $g=d\widetilde G'/d\mathcal U_L=O(1)$, and (2) gives
$$
\chi^2(\widetilde G'\|\mathcal U_L)
 =\int(\sqrt g-1)^2(\sqrt g+1)^2\,d\mathcal U_L
 = O_{\lambda_0}(\tau_A).
\tag{3}
$$

For the retained $N'\le N_A$ atoms $r_i$ with weights $w_i$, set
$m_k=\sum_i w_i e^{2\pi i k r_i/L}$. The Fejér kernel
$F_J(t)=|\sum_{j=0}^J e^{ijt}|^2/(J+1)$ is pointwise nonnegative.
Hence
$$
\sum_{|k|\le J}\left(1-\frac{|k|}{J+1}\right)|m_k|^2
 =\sum_{i,l}w_iw_l F_J(2\pi(r_i-r_l)/L)
 \ge(J+1)\sum_i w_i^2\ge\frac{J+1}{N'}.
$$
For any fixed $\eta>0$ choose $J=\lceil(1+\eta)N'\rceil-1$.
The weighted sum away from zero is then at least $\eta$.
The wrapped Gaussian coefficients are
$m_k e^{-2\pi^2 k^2/L^2}$. Parseval and (3) give
$$
\eta e^{-4\pi^2(1+\eta)^2 N_A^2/L^2}
 \le\sum_{k\ne0}|m_k|^2e^{-4\pi^2 k^2/L^2}
 \le O_{\lambda_0}(\tau_A).
$$
Taking logarithms, then letting $A\to\infty$ and $\eta\downarrow0$,
proves Claim 1. The argument also holds if the two endpoints of
the input interval are identified on the circle, since any
off-diagonal Fejér contributions remain nonnegative.

### 2. Grid upper bound

Let $S=L-b$, and for sufficiently large $A$ set
$$
N=\left\lceil\frac{S}{2\pi}\sqrt{\ln(1/\epsilon_A)}\right\rceil,\qquad
r_j=b+\frac{S(j+1/2)}{N},\qquad j=0,\ldots,N-1.
$$
Use equal weights on the intensities $x_j=r_j^2/4-\lambda_0$
in $[0,A]$. Since $N/S\to\infty$, the mass in a unit interval
is at most $S^{-1}+N^{-1}=O(S^{-1})$. By summing against
$(1+r^2)^{-1}$ on unit cells as in Claim 1, (1) gives
$$
\mathbb E_R D(W_R\|N(R,1))=O(S^{-1}),\qquad
\mathbb E_R h(W_R)\le h_0+O(S^{-1}).
\tag{4}
$$

Let $V=(T-b)\bmod S$ and $G_S$ be the law of $(R+Z-b)\bmod S$.
Writing $P_V$ for the law of $V$, (4) and contraction give
$D(P_V\|G_S)=O(S^{-1})$. Let $g_S=dG_S/d\mathcal U_S$.
The discrete Fourier coefficients of the grid vanish at all
nonmultiples of $N$ and have modulus 1 at multiples of $N$.
Thus the Gaussian convolution and uniformly convergent Fourier
series give
$$
\|g_S-1\|_\infty\le 2\sum_{j\ge1}e^{-2\pi^2j^2N^2/S^2}
 \le 2\sum_{j\ge1}\epsilon_A^{j^2/2}=O(\sqrt{\epsilon_A}).
$$
In particular $D(G_S\|\mathcal U_S)\le\chi^2(G_S\|\mathcal U_S)
=O(\epsilon_A)$ and $\|\ln g_S\|_\infty=O(\sqrt{\epsilon_A})$.
By Pinsker's inequality, $\mathrm{TV}(P_V,G_S)=O(S^{-1/2})$.
Decomposing the log density ratio,
$$
\begin{aligned}
D(P_V\|\mathcal U_S)
 &=D(P_V\|G_S)+D(G_S\|\mathcal U_S)
                 +\int\ln g_S\,(dP_V-dG_S)\\
 &\le O(S^{-1})+O(\epsilon_A)+O(\sqrt{\epsilon_A/S})
 =O_{\lambda_0}(\epsilon_A).
\end{aligned}
$$
Here $S/L\to1$ and $\epsilon_A\ge L^{-1}$.

For each $r$, the transformation from $T$ to $(V,K)$, with
$K=\lfloor(T-b)/S\rfloor$, is a translation on each period.
It gives $h(W_r)=h(V\mid R=r)+H(K\mid V,R=r)$. Indeed the
conditional discrete entropy is finite because $K$ has finite first
absolute moment, by $\mathbb E_r T^2=r^2+2$, and comparison to a
two-sided geometric law bounds its entropy. The logarithm for the
density of $V$ is integrable under that density by the wrapped
conditional divergence in (1), since its reference is a wrapped
normal with positive continuous density on the circle. Therefore
$h(V\mid R)\le h_0+O(S^{-1})$ by (4), and data processing gives
$$
I(R;T)\ge I(R;V)
 =\ln S-D(P_V\|\mathcal U_S)-h(V\mid R)
 \ge\ln S-h_0-O_{\lambda_0}(\epsilon_A).
$$
Since $\ln L-\ln S=O_{\lambda_0}(L^{-1})$, (1) gives the claimed
gap. The ceiling and $S/L\to1$ give the support limit. For any
family with $\delta_A=O(\epsilon_A)$,
$\tau_A\le C\epsilon_A$ for some $C$, so Claim 1 gives the lower
bound with $\ln(1/\epsilon_A)$ in the denominator. Finally,
$L\sqrt{\ln L}/\sqrt{A\ln A}\to\sqrt{2}$ yields the coefficient
for $\epsilon_A=L^{-s}$.

## Verification

The argument is analytical and awaits independent review. I checked
the deletion estimate for the union of expanded cells, the treatment
of endpoints on the circle, and the entropy change under wrapping.
The result concerns families with a gap bounded by a constant times
$\epsilon_A$. The case of a prescribed smaller gap at the $L^{-1}$
scale, and an upper bound on the support of an exact optimizer,
remain open here.

I checked the Poisson support and capacity results [1, 2, 5], the
Gaussian support results [3, 4], and the two earlier attempts on
this catalog problem. Searches for “Poisson channel support size
epsilon capacity achieving inputs,” “peak constrained discrete
Poisson channel finite constellation root square grid,” and “Poisson
channel near optimal support size square root intensity Gaussian
grid” found the exact-optimizer support bounds in [1, 2] and a
related near-capacity result for the amplitude-constrained Gaussian
channel in [4]. I found no statement of the sharp Poisson coefficient
in this scope. The regular grid is related to the
[binomial-channel grid](../bernoulli-capacity-prior-atoms/2026-12-02-codex-arcsine-support.md),
which uses arcsine coordinates.

## Dead ends

Using the information-gap bound on each unit interval separately
allows the full wrapped mixture to have relative density of order
$L\tau_A$. The resulting chi-square upper bound of order
$L\tau_A^2$ loses part of the support coefficient for polynomial
gaps and can stop tending to zero altogether. A single divergence
test on the union of expanded heavy cells controls their total mass
by $O(\tau_A)$ and avoids this loss.

## References

- [1] L. Barletta, A. Dytso, and S. Shamai (Shitz), “Improved bounds on the number of support points of the capacity-achieving input for amplitude constrained Poisson channels.” [arXiv:2401.05045](https://arxiv.org/abs/2401.05045).
- [2] A. Dytso, L. Barletta, and S. Shamai (Shitz), “Properties of the support of the capacity-achieving distribution of the amplitude-constrained Poisson noise channel.” [arXiv:2104.14431](https://arxiv.org/abs/2104.14431).
- [3] H. Wang, L. Barletta, and A. Dytso, “An improved lower bound on cardinality of support of the amplitude-constrained AWGN channel.” [arXiv:2512.22691v2](https://arxiv.org/abs/2512.22691v2).
- [4] L. Barletta and A. Dytso, “Support size of $\varepsilon$-capacity-achieving inputs for the amplitude-constrained AWGN channel.” [arXiv:2604.14915v2](https://arxiv.org/abs/2604.14915v2).
- [5] A. Lapidoth and S. M. Moser, “On the capacity of the discrete-time Poisson channel,” *IEEE Trans. Inf. Theory*, vol. 55, no. 1, pp. 303–322, 2009. [Author copy](https://moser-isi.ethz.ch/docs/papers/alap-smos-2009-1.pdf).
