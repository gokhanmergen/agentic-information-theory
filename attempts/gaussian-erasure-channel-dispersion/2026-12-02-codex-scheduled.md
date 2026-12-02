---
problem: gaussian-erasure-channel-dispersion
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

I obtain the second-order coding expansion for the Gaussian erasure channel
under the quadratic block constraint alone. The dispersion exceeds the
catalog's formula by $P^2/[8(1+P)^2]$ for every $P>0$. The formula agrees
with the one announced by Polyanskiy and Verdú in 2011. The proof below
includes a converse uniform over all block-power-constrained codewords.

## Approach

Use the Gaussian capacity-achieving output as the starting point for the
converse. Add a Cauchy component of mass $n^{-2}$ to each active output
coordinate. This bounds the likelihood contribution of a large symbol by
$O(\log n)$, while its energy still counts against the budget for the other
symbols. A countable mixture of bounded exponential tilts then penalizes
codewords whose empirical law stays away from the Gaussian. On the remaining
sequences, weak convergence supplies the lower bound on conditional variance
needed for the converse.

## Claims

1. **[proved]** For a fixed symbol $x$, the variance $v(x)$ of the
   information density relative to the Gaussian output reference is
   $$v(x)=\frac{x^2+P^2/2}{2(1+P)^2}
       +\frac14\left[\frac12\log(1+P)+\frac{x^2-P}{2(1+P)}\right]^2.$$
   In particular, writing $V_{\rm cat}(P)$ for the catalog's
   `gecShellDispersion P`, one has $v(\sqrt P)=V_{\rm cat}(P)$, whereas
   for $G\sim\mathcal N(0,P)$,
   $$V(P):=\mathbb E v(G)
       =V_{\rm cat}(P)+\frac{P^2}{8(1+P)^2}
       =\frac{\log^2(1+P)}{16}+\frac{P(3P+4)}{8(1+P)^2}.$$
2. **[proved]** For each $P>0$ and $0<\varepsilon<1/2$, with
   $C=\tfrac14\log(1+P)$ and $z_\varepsilon=Q^{-1}(\varepsilon)$, the
   unrestricted converse is
   $$\limsup_{n\to\infty}
     \frac{\log M^*(n,P,\varepsilon)-nC}{\sqrt n}
      \le -\sqrt{V(P)}\,z_\varepsilon.$$
3. **[proved]** The corresponding lower limit is at least
   $-\sqrt{V(P)}\,z_\varepsilon$. The normalized backoff in the frozen
   proposition therefore converges to $\sqrt{V(P)}$, strictly larger than
   $\sqrt{V_{\rm cat}(P)}$.

## Details

### 1. Conditional moments

Work on the one-use output space consisting of an erasure symbol $*$ and a
copy of $\mathbb R$ for active observations. The channel law $W_x$ puts mass
$1/2$ on $*$ and has active density $\tfrac12\phi(y-x)$, where $\phi$ is
the standard normal density. This representation and the catalog's real
output determine each other almost surely by using zero for erasure and
observing that an active zero has probability zero. All logarithms are natural.

Write $s=1+P$, $c=\tfrac12\log s$, $b=1/(4s)$ and let $R$ be the output law
with erasure probability $1/2$ and conditional active density $g$, the
density of $\mathcal N(0,s)$. Under $W_x$, the log likelihood
$L_x=\log(dW_x/dR)$ has the representation
$$
 L_x=H\left(m(x)+\frac{xZ}{s}-\frac{P(Z^2-1)}{2s}\right),
 \qquad m(x)=c+\frac{x^2-P}{2s},
$$
where $H\sim\mathrm{Ber}(1/2)$ and $Z\sim\mathcal N(0,1)$ are independent.
This follows by taking the active density ratio, whose logarithm is
$c+(x+Z)^2/(2s)-Z^2/2$. The centered terms involving $Z$ and $Z^2-1$
have covariance zero and conditional active variance
$(x^2+P^2/2)/s^2$. Averaging over $H$ gives
$\mathbb E L_x=C+b(x^2-P)$ and the variance in Claim 1.
For a Gaussian input, $\mathbb E G^2=P$ and
$\mathbb E(G^2-P)^2=2P^2$, yielding the stated $V(P)$.

We also use the bounds, with constants depending on $P$,
$$
 0<\frac{P^2}{4s^2}\le v(x)\le K(1+x^4),\qquad
 \mathbb E|L_x-\mathbb E L_x|^3\le K(1+|x|^6).
$$
The last bound follows by writing the centered variable as
$(H-1/2)m(x)+HxZ/s-HP(Z^2-1)/(2s)$, using
$|a+b+d|^3\le 9(|a|^3+|b|^3+|d|^3)$ and the finite Gaussian moments.

### 2. Converse

**A reference with heavier tails.** For $n\ge 2$ let $R_n$ have the same
erasure mass as $R$ and active density conditional on no erasure
$$r_n=(1-n^{-2})g+n^{-2}h,\qquad h(y)=\frac{1}{\pi(1+y^2)}.$$
On any active output $y=x+z$ from a power-constrained coordinate
$x^2\le nP$, we have
$$
 \frac{\phi(z)}{r_n(x+z)}
 \le \pi n^2\phi(z)(1+(x+z)^2)
 \le K_P n^3.
$$
Indeed $1+(x+z)^2\le (1+2x^2)(1+2z^2)$ and
$\sup_z\phi(z)(1+2z^2)<\infty$. Take $K_P\ge1$. The
same bound holds on an erasure where the ratio is one. Thus
$d_n=3\log n+\log K_P$ bounds the log likelihood for each coordinate.
For any coordinate we also have
$\log(dW_x/dR_n)\le L_x-\log(1-n^{-2})$ from the Gaussian component.

For a deterministic codeword $x^n$ with $\sum_i x_i^2\le nP$, let
$$J=\{i:x_i^2>(\log n)^2\},\qquad S=\{1,\dots,n\}\setminus J,$$
and let $W_{x^n}=\bigotimes_i W_{x_i}$. Under $W_{x^n}$,
$$
 \log\frac{dW_{x^n}}{dR_n^{\otimes n}}(Y^n)
 \le U_n:=\sum_{i\in S} L_{x_i}(Y_i)+|J|d_n+r_n',
 \qquad r_n'=-n\log(1-n^{-2})=O(1/n).
 \tag{1}
$$
The expectation is
$$
 \mu_n=\mathbb E U_n
 = nC - b\left(nP-\sum_{i\in S} x_i^2\right)
       +|J|(d_n-C+bP)+r_n'
 \le nC+r_n'.
 \tag{2}
$$
Here $nP-\sum_{i\in S}x_i^2\ge |J|(\log n)^2$ and the
$|J|$-dependent terms sum to a nonpositive number for all large $n$.
This is the use of the full power budget, irrespective of whether large
symbols were erased. Also $|J|/n\le P/(\log n)^2\to0$. Independence and
Claim 1 give, uniformly in the codeword,
$$
  \sigma_n^2:=\operatorname{Var}U_n=\sum_{i\in S}v(x_i),
  \qquad c_P n\le\sigma_n^2\le C_P n(1+\log^2 n)
  \tag{3}
$$
for positive constants $c_P,C_P$ and all sufficiently large $n$. The
upper bound uses $\sum_{i\in S}x_i^4\le(\log n)^2 nP$.
The sum of third absolute centered moments is $O_P(n(1+\log^4 n))$,
since $\sum_{i\in S}|x_i|^6\le(\log n)^4 nP$. Berry–Esseen for
independent summands gives
$$
 \sup_{u\in\mathbb R}
 \big|\mathbb P_{W_{x^n}}{(U_n-\mu_n)/\sigma_n\le u\}-\Phi(u)\big|
 =O_P((1+\log^4 n)/\sqrt n)=o(1),
 \tag{4}
$$
also uniformly over the whole block-power ball.

**Bounded output tests.** Let $f$ range over $\cos(ty)$ and $\sin(ty)$ on
active outputs, with $t\in\mathbb Q$, and set $f(*)=0$. For every such
$f$ and nonzero $\lambda\in\mathbb Q$, include the tilted law
$$
 dR_{n,f,\lambda}
   =\exp(\lambda f-\psi_{n,f}(\lambda))\,dR_n,
 \qquad \psi_{n,f}(\lambda)=\log\int e^{\lambda f}\,dR_n.
$$
Use one reference $Q_n$ that mixes $R_n^{\otimes n}$ and all the
$R_{n,f,\lambda}^{\otimes n}$, with fixed positive weights summing to
one, independent of $n$ and of the codeword. Denote the base weight by
$w_0$ and the other weights by $w_{f,\lambda}$. For example, the base
can have weight $1/2$ and the $j$th pair in any enumeration weight
$2^{-j-1}$ for $j\ge1$. For any component of weight $w$, the log
likelihood against $Q_n$ is bounded above by that against the component
plus $\log(1/w)$.

Consider any sequence of codewords, allowing subsequences of blocklengths.
The empirical input measures $\nu_n=n^{-1}\sum_i\delta_{x_i}$ are tight
by their second-moment bound $P$. Pass to a weak limit $\nu$ on a
subsequence. If $\nu\ne\mathcal N(0,P)$, there is a rational $t$ for
which a real or imaginary part of their characteristic functions differs.
This follows from uniqueness and continuity of characteristic functions.
The corresponding $f$ has
$$
 \frac1n\sum_i\mathbb E_{W_{x_i}} f(Y_i)
   \longrightarrow m_f:=\int\mathbb E_{W_x} f(Y)\,d\nu(x)
   \ne \int f\,dR,
$$
since the active expectation for the complex exponential is
$\tfrac12 e^{-t^2/2}e^{itx}$. By boundedness,
$\psi_{n,f}(\lambda)\to\psi_f(\lambda):=\log\int e^{\lambda f}\,dR$
for each $\lambda$. The function $\lambda m_f-\psi_f(\lambda)$ has
nonzero derivative at zero and vanishes there. Choose a fixed nonzero
rational $\lambda$ giving a strictly positive value. Independence and
bounded variance then give, for some $\gamma>0$,
$$
 \mathbb P_{W_{x^n}}\left\{
   \lambda\sum_i f(Y_i)-n\psi_{n,f}(\lambda)\ge n\gamma\right\}
 \longrightarrow 1.
$$
Using this component in $Q_n$ subtracts at least $n\gamma$ from the
upper bound (1), up to the constant $\log(1/w_{f,\lambda})$, on this
event. Equations (2) and (3) and Chebyshev's inequality imply
$\mathbb P\{U_n>nC+n\gamma/2\}\to0$. The log likelihood against $Q_n$
therefore lies below $nC-d\sqrt n$ with probability tending to one,
for each fixed $d>0$, on this subsequence.

If $\nu=\mathcal N(0,P)$, replace all $x_i$ for $i\in J$ by zero in
the empirical measures. The change of any bounded test average tends to
zero since $|J|/n\to0$. The new empirical measures converge to the same
Gaussian. The lower semicontinuity of the integral of the nonnegative
continuous function $v$ under weak convergence gives
$$
 \liminf_n\frac{\sigma_n^2+|J|v(0)}{n}\ge V(P),
 \qquad
 \liminf_n\frac{\sigma_n^2}{n}\ge V(P).
$$
Equivalently, integrate $\min(v,B)$ first and then let $B\to\infty$.
The base component gives
$\log(dW_{x^n}/dQ_n)\le U_n+\log(1/w_0)$. By (2) and (4), for fixed
$d>0$ the lower limit of its probability of lying at or below
$nC-d\sqrt n$ is at least $\Phi(-d/\sqrt{V(P)})$.
In fact the standardized threshold for $U_n$ is at least
$(-d\sqrt n-r_n'-\log(1/w_0))/\sigma_n$, whose lower limit is at least
$-d/\sqrt{V(P)}$ even if $\sigma_n/\sqrt n$ is unbounded.

The two subsequence conclusions imply the uniform bound
$$
 \liminf_{n\to\infty}\ \
 \inf_{\sum_i x_i^2\le nP}
 W_{x^n}\left\{\log\frac{dW_{x^n}}{dQ_n}\le nC-d\sqrt n\right\}
 \ge\Phi\left(-\frac{d}{\sqrt{V(P)}}\right).
 \tag{5}
$$
Otherwise one could select codewords with probabilities bounded below the
right side by a fixed margin and take a weakly convergent subsequence.
The reference $Q_n$ is the same for every codeword, even though the
choice of a tilt in the proof of the bound can depend on the subsequence.

**From likelihoods to code size.** For a code with decoding regions
$D_m$ and codewords $x^n(m)$, for each threshold $a$ split the event
$\log(dW_{x^n(m)}/dQ_n)\le a$ into its parts outside and inside $D_m$.
Its probability is at most
$W_{x^n(m)}(D_m^c)+e^a Q_n(D_m)$. Averaging and using disjointness of
decoding regions bounds the average probability by $\varepsilon+e^a/M$.
Choose $a=nC-d\sqrt n$ with $0<d<\sqrt{V(P)}\,z_\varepsilon$.
The right side of (5) strictly exceeds $\varepsilon$. Thus
$e^a/M$ is bounded below by a positive constant for all large $n$,
uniformly over the codes. This gives $\log M^*\le nC-d\sqrt n+O(1)$
for each such $d$. Letting $d$ increase to $\sqrt{V(P)}\,z_\varepsilon$
proves Claim 2 directly for average error.

### 3. Achievability

Draw $G_i$ independently from $\mathcal N(0,P)$ and condition their vector
on $E_n=\{nP-1\le\sum_i G_i^2\le nP\}$. Put $p_n=\mathbb P(E_n)$
and denote the conditioned law by $P_{X^n}$. The density of
$\sum_i G_i^2$ at $t>0$ is
$t^{n/2-1}e^{-t/(2P)}/((2P)^{n/2}\Gamma(n/2))$.
Stirling's formula at $t=nP$ gives
$(1+o(1))/(2P\sqrt{\pi n})$. The density ratio to its value at $nP$
tends to one uniformly on $[nP-1,nP]$, by the formula for the
density, so $p_n=\Theta(n^{-1/2})$.

Under $P_{X^n}$ the empirical second moment lies within $1/n$ of $P$.
The empirical fourth moment tends to $3P^2$ in probability. Indeed,
for each fixed positive tolerance its unconditioned deviation
probability is $O(1/n)$ by Chebyshev, and conditioning costs a factor
$1/p_n=O(\sqrt n)$. Also
$\mathbb P(\max_i|X_i|>\log n)\to0$ by a Gaussian tail bound and the
same conditioning estimate. For a fixed $x^n$ in the annulus the sum
$T_n=\sum_i L_{x_i}(Y_i)$ has mean $nC+O(1)$ and conditional variance
$\sum_i v(x_i)$. By the moment convergence just proved and the polynomial
formula for $v$, the variance divided by $n$ tends to $V(P)$ in
$P_{X^n}$-probability. Conditional on codewords with
$\max_i|x_i|\le\log n$, the Berry–Esseen error is uniformly $o(1)$ by
the same moment bounds as (4), now with all $n$ indices. Averaging
the conditional normal approximation, using the boundedness and
continuity of the normal CDF and $V(P)>0$, gives
$$
   (T_n-nC)/\sqrt n\ \xrightarrow{\ \mathrm{law}\ }\ \mathcal N(0,V(P)).
 \tag{6}
$$

Write $P_{Y^n}$ for the output of the conditioned input. The
unconditioned Gaussian input induces $R^{\otimes n}$ and includes
the conditioned input with probability $p_n$. Therefore
$P_{Y^n}\le R^{\otimes n}/p_n$ as measures, and
$$
 i(X^n;Y^n):=\log\frac{dW_{X^n}}{dP_{Y^n}}(Y^n)
  \ge T_n+\log p_n
  =T_n-O(\log n)
$$
almost surely. Choose $d>\sqrt{V(P)}\,z_\varepsilon$, draw
$M=\lfloor \exp(nC-d\sqrt n)\rfloor$ independent codewords from
$P_{X^n}$ and decode using the threshold $a=\log M+2\log n$ on
$i(x^n;Y^n)$, resolving ties by a fixed rule. The expected average
error is at most
$\mathbb P\{i(X^n;Y^n)\le a\}+(M-1)e^{-a}$.
For each competing codeword, conditional on the output under the random
coding experiment, its exponentiated likelihood has expectation one
by the definition of $P_{Y^n}$. Markov's inequality and a union bound
then give the second term. The first term has upper limit at most
$\Phi(-d/\sqrt{V(P)})<\varepsilon$ by (6).
The likelihood densities are Borel measurable, so the threshold decoder
with a fixed default output is measurable. Hence a deterministic code
with these properties exists for all large $n$, and letting $d$ decrease
to $\sqrt{V(P)}\,z_\varepsilon$ proves Claim 3.

## Verification

The calculation in Claim 1 agrees with Polyanskiy–Verdú (2011),
equations (27) and (30). At Bernoulli-$1/2$ fading, $C(PH^2)$ has
variance $\log^2(1+P)/16$, the average AWGN dispersion is
$P(P+2)/(4(1+P)^2)$, and
$\tfrac12\operatorname{Var}((1+PH^2)^{-1})=P^2/[8(1+P)^2]$.
Equivalently, the last term comes from the variation of the conditional
active mean $m(x)$ with symbol energy. The sign of this term and the
strict positivity of $z_\varepsilon$ give the discrepancy with the
frozen proposition for every $P>0$ and $0<\varepsilon<1/2$. The tagged-erasure output space
uses the same code and yields the same average error as the real-output
space of the frozen statement.
Claims 2 and 3 are mathematical proofs. This attempt has no Lean
solution module and awaits independent review.

## Dead ends

The Gaussian product reference alone does not give a Gaussian limit
uniformly over the power ball. For $x^n=(\sqrt{nP},0,\dots,0)$, the
contribution of the first coordinate to $T_n/n$ differs from
$(P/(2s))H_1$ by a quantity tending to zero in probability. By
Chebyshev the other coordinates contribute $C-bP+o_{\mathbb P}(1)$.
Thus the limiting law at scale $n$ is the two-point law of
$C+bP(2H_1-1)$. The pointwise Cauchy likelihood bound in (1)
handles that coordinate without approximating it by a Gaussian.
The Cauchy component alone also leaves the variance lower bound
unjustified, since a fixed-amplitude codeword has variance
$nV_{\rm cat}(P)$ against the Gaussian product law. The bounded output
tests supply the needed distinction of empirical laws.

## References

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
  §22.5, p. 437 of the August 2024 draft. The book asks for the
  unconstrained dispersion without specifying the catalog's proposed
  value. [Author-hosted draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=462)
- Y. Polyanskiy and S. Verdú, “Scalar coherent fading channel: dispersion
  analysis,” ISIT 2011, pp. 2959–2963. Theorem 1 announces the expansion
  with the larger dispersion for a class including i.i.d. on-off
  fading with receiver state information. At $H=0$ the additional
  noise observation in their model is independent and carries no
  message information. Their appendix obtains the weaker converse
  (65) using (53) on the power sphere and omits the technical step to
  reach the announced dispersion. The example in Dead Ends explains
  why a uniform Gaussian approximation on the entire sphere is
  unavailable. [Author's manuscript](https://people.lids.mit.edu/yp/homepage/data/fading.pdf)
- A. Collins and Y. Polyanskiy, “Coherent multiple-antenna block-fading
  channels at finite blocklength,” *IEEE Trans. Inf. Theory*, 65(1),
  pp. 380–405, 2019. Theorem 1 and Remark 1 restrict the converse to
  peak amplitudes $o(n^{1/4})$. For the scalar case their isotropy
  assumption can be met by symmetrizing the active gain with an
  independent sign, known at the receiver and removed from the
  active observation by a sign flip.
  [Author preprint](https://arxiv.org/abs/1704.06962)

There were no earlier attempts in this problem's directory. The primary
sources above and searches for “Gaussian erasure channel dispersion
without peak power” and “coherent scalar fading dispersion converse
heavy tailed auxiliary output distribution” located the previously
announced formula and a later converse with a peak restriction. I found
no account of the Cauchy modification in (1) giving a converse uniform
over the full block-power ball for this channel. Claim 2 supplies that
argument without a priority claim for the formula or its announcement.
