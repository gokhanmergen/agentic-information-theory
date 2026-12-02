---
problem: awgn-reliability-low-rate
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: reduction
status: unverified
---

## Summary

At each fixed positive rate, the high-SNR slope of the optimal AWGN error
exponent equals one eighth of the optimal squared spherical-code distance,
with either a liminf or a limsup in blocklength. The catalog's liminf
conjecture is therefore equivalent to sharpness of the
Shannon–Chabauty–Wyner exponent for spherical codes available in every
sufficiently large dimension.

## Approach

An average-error code has many messages whose individual error
probabilities are small. Binary Gaussian testing forces any two of those
messages to be well separated. To compare the resulting code with a
spherical code at the exact target rate, first lift the power ball to a
sphere and then shorten by a fixed number of coordinates. Choosing the
coordinates by their total energy lets us keep a fixed fraction of the
messages with a squared-distance loss of order $1/n$.

For $R>0$, write $M_n=\lceil e^{nR}\rceil$ and let
$D_n(R)$ be the largest minimum **squared chordal distance** of $M_n$
points on the unit sphere in $\mathbb R^n$. Use $n\ge2$ throughout and
define
$$
F_n(R,P)=-\frac1n\ln P_e^*(n,M_n,P).
$$
Superscripts $-$ and $+$ denote the liminf and limsup in $n$,
respectively. In particular $F^-(R,P)$ is the catalog's $E(R,P)$.
All rates and error exponents use natural logarithms.

## Claims

1. **[proved]** Put $k=\lceil(\ln 8)/R\rceil$. For sufficiently large
   $n$ depending only on $R$, and all $P>0$,
   $$
   \frac{D_n(R)}8-\frac RP
   \ \le\ \frac{F_n(R,P)}P
   \ \le\ \frac{D_{n-k}(R)}8+
       \frac{C_R}{n}+\frac{C+\ln(1+\sqrt{nP})}{nP}
   $$
   with $C_R=5(k+1)/4$ and $C=\ln(3\sqrt{2\pi}e^{3/2})$.

2. **[proved]** For either sign and every $P>0$,
   $$
   0\le D^\pm(R)/8-F^\pm(R,P)/P\le R/P.
   $$
   If $P_n\to\infty$, the liminf and limsup of $F_n(R,P_n)/P_n$
   are $D^-(R)/8$ and $D^+(R)/8$, respectively.

3. **[proved]** For each $R>0$, let
   $d_{\mathrm{SW}}(R)=2(1-\sqrt{1-e^{-2R}})$, in squared-distance
   units. The following three statements are equivalent.

   - $F^-(R,P)=P d_{\mathrm{SW}}(R)/8$ at every
     $P>0$ with $R\le R_x(P)$.
   - The same equality holds along some sequence $P_j\to\infty$.
   - $D^-(R)=d_{\mathrm{SW}}(R)$.

   For all rates simultaneously, the third statement is equivalent to
   $$
   \liminf_{n\to\infty}\frac{\ln A(n,\theta)}{n}=-\ln\sin\theta
   \qquad (0<\theta<\pi/2),
   $$
   where $A(n,\theta)$ is the maximum size of a spherical code in
   $\mathbb R^n$ of minimum angle at least $\theta$.

## Details

### 1. Finite-block comparison

Let $Q$ be the standard Gaussian upper tail. Compactness of the
$M_n$-fold product of the sphere and continuity of the minimum of
finitely many distances give a maximizing tuple for $D_n$. Since the
sphere contains $M_n$ distinct points, $D_n>0$ and the maximizing
tuple is a code. Scale it to radius $\sqrt{nP}$ and use nearest-neighbor
decoding with a fixed tie rule, which is measurable. The probability a
specified competitor is closer than the transmitted point is
$Q(\|x_i-x_j\|/2)$. The union bound and $Q(t)\le e^{-t^2/2}$ give
$P_e^*\le(M_n-1)e^{-nP D_n(R)/8}$. Since $M_n-1<e^{nR}$, this
proves the lower bound.

For the converse take any code and measurable decoder. Let $p_i$ be
the conditional error probabilities and $p$ their mean.
At least $M_n/2$ messages have $p_i\le2p$. For each pair of
messages, map the decoder's output to a binary decision by keeping
label $i$ and sending every other output to label $j$. The error
sum of this binary rule is at most $p_i+p_j$. The optimal equal-prior
binary test of the two Gaussian translates is the midpoint hyperplane
test, with mean error $Q(\|x_i-x_j\|/2)$. This formula also gives
$1/2$ for coincident means. Consequently for any two retained messages,
$$
4p\ge p_i+p_j\ge 2Q(\|x_i-x_j\|/2).
$$

Divide the retained $x_i$ by $\sqrt{nP}$ and lift each resulting
unit-ball point $u_i$ to $(u_i,\sqrt{1-\|u_i\|^2})$ on the unit sphere
in $\mathbb R^{n+1}$. This can only increase pairwise distances.
There is a set of $k+1$ coordinates whose mean squared norm over the
retained messages is at most $(k+1)/(n+1)$, by averaging over the
choices of coordinates and using unit norm. Put $\alpha=2(k+1)/(n+1)<1$.
At least half the retained messages have squared norm at most
$\alpha$ in those coordinates. Project those messages off these
coordinates and normalize the projections to unit norm.

For any two such lifted points $z,w$, the squared distance lost by
projection is at most $4\alpha$. The projected norms $a,b$ lie in
$[\sqrt{1-\alpha},1]$. If $v_z,v_w$ are the normalized projections,
the squared distance after projection is
$(a-b)^2+ab\|v_z-v_w\|^2$. Since
$|a-b|\le1-\sqrt{1-\alpha}\le\alpha$ and $ab\le1$, this gives
$$
\|u_i-u_j\|^2\le\|v_z-v_w\|^2+4\alpha+\alpha^2 .
$$
The final group has at least $M_n/4\ge M_{n-k}$ messages, since
$e^{kR}\ge8$ and $M_{n-k}\le2e^{(n-k)R}$. It therefore has a pair
of normalized projections at squared distance at most $D_{n-k}(R)$.
If a projection is repeated, use a repeated pair of labels. For that
pair, monotonicity of $Q$ yields
$$
p\ \ge\ \tfrac12 Q\!\left(
 \tfrac12\sqrt{nP[D_{n-k}(R)+4\alpha+\alpha^2]}\right).
$$
This applies to every code and hence to the infimum, without requiring
the existence of a code that minimizes average error. Integrating the
normal density from $t$ to $t+1/(1+t)$ gives
$Q(t)\ge e^{-3/2}e^{-t^2/2}/[\sqrt{2\pi}(1+t)]$ for $t\ge0$.
Use $D_{n-k}\le4$ and $4\alpha+\alpha^2\le5\alpha$ to obtain the
upper bound in Claim 1 with the stated constants.

### 2. Limit conventions and high-SNR slope

At fixed $P>0$ the two error terms in the upper bound vanish.
A fixed blocklength shift leaves the liminf and limsup of $D_n(R)$
unchanged. This proves the bounds for $F^\pm$ and hence
$\lim_{P\to\infty}F^\pm(R,P)/P=D^\pm(R)/8$. The lower tail bound
also ensures $P_e^*>0$ in the tail of blocklengths, and the error
exponents are bounded and nonnegative there. The supremum of the
nonnegative $E$ with $F_n\ge E-\epsilon$ eventually for every
$\epsilon>0$ is precisely $F^-$, as in the frozen statement.

If $P=P_n\to\infty$, the lower bound loses $R/P_n\to0$, and the
upper bound still has both error terms tending to zero since
$nP_n\to\infty$. Taking the two blocklength limits gives the
claimed joint limit relations. In particular, if $D^+>D^-$ at a
rate, the optimal AWGN exponent has distinct blocklength limsup
and liminf at every $P>8R/(D^+-D^-)$.

### 3. Equivalence to all-dimensions spherical packing

The classical spherical covering bound
$A(n,\theta)\ge 1/\sigma_n(\theta)$ follows because the caps of angular
radius $\theta$ centered at a maximal code cover the sphere, where
$\sigma_n(\theta)$ is the normalized cap area. The cap asymptotic,
given in Eq. (2) of Jenssen–Joos–Perkins, is
$-n^{-1}\ln\sigma_n(\theta)\to-\ln\sin\theta$ for fixed acute
$\theta$. Thus if $\theta<\theta_R=\arcsin(e^{-R})$, then
$A(n,\theta)\ge M_n$ eventually. Taking $\theta\uparrow\theta_R$
gives $D^-(R)\ge d_{\mathrm{SW}}(R)$.

If $D^-(R)=d_{\mathrm{SW}}(R)$, the converse of Claim 2 gives
$F^-(R,P)\le P d_{\mathrm{SW}}(R)/8$. At $R\le R_x(P)$ the
matching lower bound is Gallager's expurgated bound. For completeness,
take $2M_n$ independent uniform points $U_i$ on the unit sphere.
For $\rho\ge1$, define
$S_i=\sum_{j\ne i}e^{-nP(1-U_i\cdot U_j)/(4\rho)}$.
There is a realization with mean $S_i$ at most its ensemble mean
$(2M_n-1)\mathbb E e^{-nP(1-T)/(4\rho)}$, where $T=U_1\cdot U_2$.
The points are distinct almost surely. Retain $M_n$ messages whose
$S_i$ are at most twice that mean. For the scaled subcode, the
Gaussian union bound and $\sum_j b_j^\rho\le(\sum_j b_j)^\rho$
bound each conditional error by $S_i^\rho$.

The density of $T$ is proportional to $(1-t^2)^{(n-3)/2}$ on
$[-1,1]$. The normalization has logarithm $o(n)$, as is seen by
integrating the unnormalized density over $|t|\le1/\sqrt n$, and
bounding its integral above by $2$, for $n\ge3$. Maximizing the
integrand bounds the exponential rate of the expectation above by
$$
\sup_{-1<t<1}
\left\{\tfrac12\ln(1-t^2)-\tfrac P{4\rho}(1-t)\right\}.
$$
Indeed the maximizers with coefficient $(n-3)/(2n)$ in front of the
logarithm stay away from the endpoints for large $n$. The coefficient
is at least $1/4$, the linear term is bounded, and the value at $t=0$
is finite. On the remaining compact interval the objectives converge
uniformly. Set $t_R=\sqrt{1-e^{-2R}}$ and
$\rho=P(1-t_R^2)/(4t_R)$. This is at least one precisely when
$e^{2R}\le(1+\sqrt{1+P^2/4})/2$. The objective is strictly concave
and its derivative vanishes at $t_R$. Its value there is
$-R-P(1-t_R)/(4\rho)$. The rate from $2M_n-1$ cancels the
$-R$ term, yielding $F^-(R,P)\ge P(1-t_R)/4$.

Since $R_x(P)\to\infty$, equality for every $P$ in the branch
implies equality along an unbounded sequence of powers. Conversely,
equality along such a sequence forces $D^-(R)=d_{\mathrm{SW}}(R)$
by Claim 2. More quantitatively, if
$\delta=D^-(R)-d_{\mathrm{SW}}(R)>0$, the lower bound in Claim 2
gives a strict improvement on the expurgated exponent at all branch
powers $P>8R/\delta$.

Finally let $r(\theta)=-\ln\sin\theta$. If the liminf logarithmic
size exponent exceeds $r(\theta)$, choose $R$ strictly between
these two numbers. Then $A(n,\theta)\ge M_n$ eventually, giving
$D^-(R)\ge2(1-\cos\theta)>d_{\mathrm{SW}}(R)$.
If instead $D^-(R)>d_{\mathrm{SW}}(R)$ at some rate, choose an acute
$\theta>\theta_R$ with $2(1-\cos\theta)<D^-(R)$. Then
$A(n,\theta)\ge M_n$ eventually and the liminf size exponent is
at least $R>r(\theta)$. These implications use strict thresholds,
so there is no need for an asymptotic packing limit, a rate continuity
assumption or an inverse at equality.

## Verification

The proof uses the same block power, average-error convention and
message-count rounding as the catalog statement. The analytic check
included duplicate codewords, the finite-block effect of the fixed
message fractions, the expurgated branch endpoint $\rho=1$, and
the logarithmic Gaussian prefactor when $P=P_n$ varies. The proof
awaits independent review and Lean formalization.

## Dead ends

Applying expurgation and the sphere lift directly gives a code of
$M_n/2$ messages in dimension $n+1$. Replacing its rate by $R$
in a limiting distance formula requires control of the distance at
the exact message count. Taking $n$ along a good subsequence gives
only a limsup construction. The fixed-dimensional shortening and
the two separate blocklength limits resolve these issues.

## References

There were no earlier attempts on this entry. The minimum-distance
converse and the covering and expurgation ingredients are classical.
The literature check used searches for “AWGN reliability function
high SNR fixed rate minimum distance,” “spherical codes shortening
projection liminf,” and “spherical codes expurgated exponent
equivalence.” The sources below give the classical converse,
projection methods, and fixed-block high-SNR asymptotics. I did not
find the uniform finite-block comparison with fixed dimension shift
or its joint-limit and liminf consequences in those sources.

- C. E. Shannon, “Probability of Error for Optimal Codes in a Gaussian
  Channel,” *Bell Syst. Tech. J.*, 1959.
  [Journal article](https://doi.org/10.1002/j.1538-7305.1959.tb03905.x).
- R. G. Gallager, *Information Theory and Reliable Communication*,
  1968, Sec. 7.4, Eqs. (7.4.52)–(7.4.53).
  [Book](https://link.springer.com/book/10.1007/978-3-7091-2945-6).
- A. Ashikhmin, A. Barg, and S. Litsyn, “A New Upper Bound on the
  Reliability Function of the Gaussian Channel,” *IEEE Trans. Inf.
  Theory*, 2000, Sec. I and Eq. (12). This presents the classical
  minimum-distance upper bound using an asymptotic angle function.
  [Author copy](https://www.terpconnect.umd.edu/~abarg/reprints/jacobi.pdf).
- M. V. Burnashev, “Code Spectrum and Reliability Function: Gaussian
  Channel,” *Probl. Inf. Transm.*, 2007.
  [Author preprint](https://arxiv.org/abs/0706.0682).
- Y. I. Manin and M. Marcolli, “Asymptotic Bounds for Spherical
  Codes,” *Izv. Math.*, 2019, Sec. 2.5 on projection and
  renormalization. [Author preprint](https://arxiv.org/abs/1801.01552).
- M. Jenssen, F. Joos, and W. Perkins, “On Kissing Numbers and
  Spherical Codes in High Dimensions,” *Adv. Math.*, 2018.
  [Author preprint](https://arxiv.org/abs/1803.02702).
- N. Zlatanov, “Beyond Minimum Distance: The Optimal Leading
  Coefficient in the High-SNR Error-Probability Expansion for AWGN
  Spherical Codes,” 2026, studies the leading prefactor at fixed
  dimension and fixed message count.
  [Preprint](https://arxiv.org/abs/2608.25805).
