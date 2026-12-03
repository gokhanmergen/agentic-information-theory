---
problem: gaussian-erasure-channel-dispersion
date: 2026-12-03
attempter: codex-attack-gaussian-erasure
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The earlier mathematical disproof holds under the block-power
and average-error definitions in the frozen statement. Here a
finite family of auxiliary output laws gives a logarithmic
remainder in the normal approximation at every fixed error
probability in $(0,1)$, without a per-symbol power cap. The
converse replaces the previous weak-convergence and tail-test
arguments with a quartic output statistic.

## Approach

The information-density variance for a fixed symbol is a
quadratic polynomial in its energy. Gaussian Hermite
polynomials let the receiver test that variance using the
active output, without observing the input. Small exponential
tilts of a clipped version of this statistic penalize the
variance deviations that can weaken the desired quantile
bound. A Cauchy component handles coordinates with very
large input energy. For achievability, radial independence
in a thin Gaussian shell gives an averaged Berry–Esseen
error of order $n^{-1/2}$.

Let $M^*_{\rm av}(n,P,\varepsilon)$ and
$M^*_{\rm max}(n,P,\varepsilon)$ be the optimal code sizes
under average and maximal error, respectively, always with
per-codeword block power at most $nP$. Work in nats and put
$$
s=1+P,\qquad C=\tfrac14\ln s,\qquad
V=\frac{\ln^2s}{16}+\frac{P(3P+4)}{8s^2},
\qquad z=\Phi^{-1}(\varepsilon).
$$

## Claims

1. **[proved]** At any fixed $P>0$ and $\varepsilon\in(0,1)$,
   the Gaussian erasure channel under block power alone obeys
   $$
   nC+\sqrt{nV}\,z-\ln n-O_{P,\varepsilon}(1)
     \ \le\ \ln M^*_{\rm av}(n,P,\varepsilon)
     \ \le\ nC+\sqrt{nV}\,z+O_{P,\varepsilon}(\ln n).
   $$
   The upper bound also holds for maximal error, and its
   lower bound holds with $\tfrac32\ln n$ in place of $\ln n$.
2. **[proved]** Under the frozen hypotheses $P>0$ and
   $0<\varepsilon<1/2$, the normalized backoff tends to
   $\sqrt{V}>\sqrt{V_{\rm cat}(P)}$. This independently
   rederives the mathematical disproof.

## Details

### Channel model and one-use moments

Use the channel $W_x$ with an erasure symbol and an active
real observation, each selected with probability $1/2$,
the active density being $\phi(y-x)$ for the standard
Gaussian density $\phi$. To compare to the frozen real
output, map erasures to zero. In the reverse direction,
replace an observed zero by the erasure symbol. For each
deterministic input the active Gaussian assigns zero
probability to the singleton zero. These measurable maps
therefore recover each decoder's error event up to a null
set. Independence across coordinates and uniform
averaging over erasure masks are exactly the operations
in the frozen error definition.

Let $R$ have the same erasure mass, with active law
$N(0,s)$. Write $L_x=\ln(dW_x/dR)$, $H$ for the
activity indicator, and $Z\sim N(0,1)$ independent of $H$.
Expanding the Gaussian likelihood gives
$$
L_x=H\left(m(x)+\frac{xZ}{s}
                 -\frac{P}{2s}(Z^2-1)\right),
\qquad m(x)=\tfrac12\ln s+\frac{x^2-P}{2s}.
$$
Hence $\mathbb E L_x=C+b(x^2-P)$ for $b=(4s)^{-1}$, and
$$
v(x)=\operatorname{Var}L_x
 =\frac{x^2+P^2/2}{2s^2}+\frac{m(x)^2}{4}
 =a_0+a_2 x^2+a_4 x^4,\qquad a_4=\frac1{16s^2}>0.
\tag{1}
$$
The coefficients $a_0,a_2$ are positive, since
$m(0)=\tfrac12(\ln s-P/s)>0$ for $P>0$.
Thus $v(x)$ is bounded above and below by positive
$P$-dependent multiples of $1+x^4$. Averaging (1) over
$G\sim N(0,P)$ gives $V$ using $\mathbb E G^4=3P^2$.
At $x^2=P$, (1) equals $V_{\rm cat}(P)$, and
$$
\mathbb E v(G)-v(\sqrt P)=2a_4P^2=\frac{P^2}{8s^2}.
\tag{2}
$$

### A variance statistic and a common finite reference

On the output define the quartic test
$$
F(Y)=a_0+2H(a_2\,\mathrm{He}_2(Y)+a_4\,\mathrm{He}_4(Y)),
\qquad
\mathrm{He}_2(y)=y^2-1,\quad
\mathrm{He}_4(y)=y^4-6y^2+3 .
$$
At an erasure the second term is zero. The shifted Gaussian
expectations of the two Hermite polynomials are $x^2,x^4$.
Thus $\mathbb E_{W_x} F=v(x)$ and $\mathbb E_R F=V$,
because $R$ is the output induced by $N(0,P)$.

Put $d_n=3\ln n+O_P(1)$, with the constant specified by the
likelihood cap below. Choose a fixed constant $K$ large enough
that $bK>4$, put $D_n^2=K\ln n$, and split the codeword indices
into $S=\{i:x_i^2\le D_n^2\}$ and $J=S^{\rm c}$. The block
constraint gives $|J|\le nP/D_n^2$.
For a sufficiently large fixed $B$, put $B_n=B\sqrt{\ln n}$
and clip $F$ to its active value at $B_n$ from above, denoting
the result by $F_n$. For large $n$ the quartic on the active
observations is increasing in $|y|$ for $|y|>B_n$, and its
maximum on $[-B_n,B_n]$ is at the endpoints. The erasure value
is below the clipping threshold. Thus the modification is
only on active outputs of absolute value $>B_n$.
For $|x|\le D_n$, this event requires
$|Z|>(B-\sqrt K)\sqrt{\ln n}$. Gaussian tails absorb any fixed
polynomial moment factor by taking $B$ large enough. In
particular we can and do choose $B$ so that, uniformly on
$S$ and also under $R$, $\|F_n-F\|_2=O(n^{-5})$.
For the reference this is the same tail bound with variance
$s$. The resulting covariance error with $L_x$ under $W_x$
is $O_P(n^{-3})$ by Cauchy–Schwarz and (1). Clipping is
$1$-Lipschitz, so $\operatorname{Var}F_n\le
\operatorname{Var}F$, by the independent-copy variance identity.

For $|\theta|\le\theta_{\max}=\kappa/(1+B_n^2)$ with a
sufficiently small fixed $\kappa>0$, use
$$
dR_{n,\theta}^{\rm tilt}
      =e^{\theta F_n-\psi_n(\theta)}\,dR,\qquad
\psi_n(\theta)=\ln\mathbb E_R e^{\theta F_n}.
$$
The clipped polynomial satisfies both
$|F_n(y)|\le K_P(1+|y|^4)$ and
$|F_n(y)|\le K_P(1+B_n^2 y^2)$ on active outputs.
Reducing $\kappa$ if necessary ensures
$\mathbb E_R[F_n^2 e^{|\theta F_n|}]=O_P(1)$ uniformly,
by Gaussian integrability against $e^{Y^2/(4s)}$ for
the active reference and boundedness on an erasure.
Expanding the exponential and using $\ln u\le u-1$ therefore
gives
$$
\psi_n(\theta)\le \theta V+K_0\theta^2+O_P(|\theta|n^{-5})
\tag{3}
$$
for a fixed $K_0\ge1$.

Let $R^{\rm heavy}$ be the one-use measure with the baseline
erasure mass and active Cauchy density $1/(\pi(1+y^2))$.
For each tilt use the product of
$R_{n,\theta}=(1-n^{-2})R_{n,\theta}^{\rm tilt}
+n^{-2}R^{\rm heavy}$. For any $x^2\le nP$, the log
likelihood against this measure is bounded pointwise by
$d_n$, since the active likelihood is at most
$n^2\pi\phi(Z)(1+(x+Z)^2)\le K_Pn^3$ and the likelihood
on an erasure is at most $n^2$. This is independent of
the tilt. The Gaussian tilt component gives the other
pointwise bound
$L_x-\theta F_n+\psi_n(\theta)-\ln(1-n^{-2})$.

Take $Q_n$ to be the uniform mixture over these product laws
for the finite tilt grid $\{\theta\in n^{-1}\mathbb Z:
|\theta|\le\theta_{\max}\}$, including zero. Mixture
dominance gives the overall likelihood bound $U_\theta+O(\ln n)$
for any grid point, with
$$
U_\theta=\sum_{i\in S}(L_{x_i}-\theta F_n(Y_i))
          +|S|\psi_n(\theta)+|J|d_n-n\ln(1-n^{-2}).
\tag{4}
$$
The constant in the mixture penalty is uniform over the
codeword and the choice of grid point, since the grid has
at most $O(n)$ points. Using the full block power,
the mean of $U_0$ is at most
$nC-|J|\ln n+O_P(n^{-1})$ for all sufficiently large $n$:
subtract $b(nP-\sum_{i\in S}x_i^2)$ and add only
$|J|(d_n-C+bP)$ to $nC$ before the $O(n^{-1})$ term.
The first subtraction is at least $bK|J|\ln n$.
Write $\sigma_0^2=\sum_{i\in S}v(x_i)$ and
$\Delta=\sigma_0^2/n-V$. By (3) and the clipped
test's mean, the mean $\mu_\theta$ of (4) satisfies
$$
\mu_\theta\le nC-n\theta\Delta+K_0 n\theta^2+O_P(n^{-1}).
\tag{5}
$$
Here $-\theta(\sigma_0^2-|S|V)
=-n\theta\Delta-\theta|J|V$, and the last term is absorbed
by $-|J|\ln n$ even for negative tilts.

### Variance and quantile comparison

The covariance with the unclipped statistic can be
calculated from
$\mathrm{He}_2(x+Z)=x^2+2xZ+\mathrm{He}_2(Z)$ and
$\mathrm{He}_4(x+Z)=x^4+4x^3 Z+6x^2\mathrm{He}_2(Z)
+4x\mathrm{He}_3(Z)+\mathrm{He}_4(Z)$.
Orthogonality under the standard Gaussian gives
$$
\operatorname{Cov}_{W_x}(L_x,F)
 =\tfrac12m(x)(a_2x^2+a_4x^4)
   +\frac{x}{s}(2a_2x+4a_4x^3)
   -\frac{P}{s}(a_2+6a_4x^2).
\tag{6}
$$
The first term is the covariance of the conditional means
over the two activity states. The other two terms are
from the linear and quadratic Gaussian noise. In particular
the covariance is a polynomial with positive leading
coefficient on $x^6$. Uniformly on $S$ there exist
$c_1,K_1>0$ with
$$
\operatorname{Cov}(L_x,F_n)\ge c_1x^6-K_1,\qquad
\operatorname{Var}(F_n)\le K_1(1+x^8).
\tag{7}
$$
The second bound uses clipping and the Gaussian moments.

Let $\sigma_\theta^2=\operatorname{Var}(U_\theta)$.
For $\theta\ge0$, use
$\operatorname{Var}(L_x-\theta F_n)
=v(x)-2\theta\operatorname{Cov}(L_x,F_n)
+\theta^2\operatorname{Var}(F_n)$. Since
$\theta x^2\le \theta_{\max}D_n^2$, decreasing $\kappa$
makes the $\theta^2x^8$ term at most $\theta c_1x^6$.
For $\theta\le0$, the quadratic term is
nonnegative and the covariance is bounded below.
Consequently
$$
\sigma_\theta^2\le\sigma_0^2+O_P(n\theta)\quad(\theta\ge0),
\qquad
\sigma_\theta^2\ge\sigma_0^2-O_P(n|\theta|)\quad(\theta\le0).
\tag{8}
$$
For all the signed tilts, a further decrease of $\kappa$
ensures
$|\theta|\sqrt{\operatorname{Var}(F_n)}
\le \tfrac12\sqrt{v(x)}$ on $S$ by (1) and (7).
This gives the two-sided comparability of
$\sigma_\theta^2$ and $\sigma_0^2$ by the triangle and
reverse triangle inequalities in $L^2$. In particular
$c_P n\le\sigma_\theta^2\le K_P n(1+D_n^2)$ and
$\sum_{i\in S}(1+x_i^4)\le K_P\sigma_\theta^2$.
Since $|\theta|x_i^2$ is bounded, the third absolute
centered moment of $L_{x_i}-\theta F_n(Y_i)$ is
$O_P(1+|x_i|^6)$ for $i\in S$. Summing gives
$O_P((1+D_n^2)\sigma_\theta^2)$.
The independent-summand Berry–Esseen bound now reads
$$
\sup_{u\in\mathbb R}
  \big|\mathbb P\{U_\theta\le\mu_\theta+u\sigma_\theta\}
                            -\Phi(u)\big|
      \le K_P(1+D_n^2)/\sigma_\theta .
\tag{9}
$$

**Select the tilt.** If $z\Delta\le0$, take $\theta=0$
to obtain $\mu_\theta+z\sigma_\theta
\le nC+z\sqrt{nV}+O_P(n^{-1})$.
Otherwise take $\theta$ with the sign of $\Delta$.
Using (5), (8), and the positive lower variance bounds,
one has, with $d=|\Delta|$ and $t=|\theta|$,
$$
\mu_\theta+z\sigma_\theta
 \le nC+z\sqrt{nV}
     +O_{P,\varepsilon}(\sqrt n(d+t))
     -ntd+K_0 nt^2+O_P(n^{-1}).
\tag{10}
$$
For example, if $z>0$ then $\Delta>0$ and (8) bounds
the positive shift from $\sigma_0$ to $\sigma_\theta$
by $O_P(\sqrt n t)$. If $z<0$ then $\Delta<0$ and
the lower variance bound in (8) gives the analogous
upper estimate after multiplication by $z$.
The difference from $\sqrt{nV}$ to $\sigma_0$ is
bounded by a constant times $\sqrt n d$.

Choose $t$ by rounding $\min(d/(2K_0),\theta_{\max})$
down to a multiple of $1/n$. Then $K_0t\le d/2$.
If $d\le L/\sqrt n$ for a fixed constant $L$,
the positive error in (10) is bounded. If
$d>L/\sqrt n$, $\theta_{\max}\gg n^{-1/2}$ and
the grid rounding gives $t\ge L/(4K_0\sqrt n)$
for all sufficiently large $n$. Taking $L$ large enough,
$ntd/2$ dominates the term $O_{P,\varepsilon}(\sqrt n(d+t))$,
since $t\le d/(2K_0)$. Thus for every codeword some
grid point yields
$$
\mu_\theta+z\sigma_\theta
       \le nC+z\sqrt{nV}+O_{P,\varepsilon}(1).
\tag{11}
$$

Take the likelihood threshold $a=nC+z\sqrt{nV}+K_2\ln n$
with a large enough constant. Combining (4), (9), and
(11) gives uniformly in the word
$$
W_{x^n}\{\ln(dW_{x^n}/dQ_n)\le a\}
       \ge\varepsilon+c_{P,\varepsilon}
                           \frac{\ln n}{\sqrt{n\ln n}} .
$$
In detail the standardized threshold is at least
$z+K_3(\ln n)/\sigma_\theta$ after subtracting
the mixture penalty. This increment tends to zero
uniformly, and the normal density is positive at fixed
$z$. Choose $K_3$ large enough that the resulting CDF
gain exceeds the Berry–Esseen error in (9) by a fixed
multiple of $(\ln n)/\sigma_\theta$. Use the upper
variance bound to get the displayed lower bound.

For any decoder with disjoint decoding regions the
mean of these lower-tail probabilities is at most
$\varepsilon+e^a/M$, by splitting each event into the
part outside the correct region and the part inside it.
Inside the region the likelihood is at most $e^a$,
and the sum of the regions' $Q_n$ probabilities is one.
Hence $\ln M\le a+\tfrac12\ln n+O_{P,\varepsilon}(1)$.
This proves the claimed upper bound under either error
criterion.

### Achievability with a logarithmic loss

Condition an i.i.d. $N(0,P)$ vector on the energy annulus
$[nP-1,nP]$. Its mass $p_n$ is $\Theta_P(n^{-1/2})$
by the chi-square density and Stirling's formula, as
in the [prior proof](2026-12-02-codex-scheduled.md).
Write $X^n=R_0 Z^n/\|Z^n\|_2$, where $Z^n$ is an
independent standard Gaussian vector and $R_0$ is the
conditioned radius. This uses independence of direction
and radius of the Gaussian. For $S_j=n^{-1}\sum_i Z_i^j$,
$$
n^{-1}\sum_i X_i^4=(R_0^2/n)^2 S_4/S_2^2,\qquad
n^{-1}\sum_i X_i^6=(R_0^2/n)^3 S_6/S_2^3 .
$$
On $S_2\ge1/2$, use the $O(n^{-1/2})$ mean absolute
deviations of $S_2,S_4$ from $1,3$ and the bounded
derivative of $r\mapsto r^{-2}$ there. The ratio
$S_4/S_2^2$ is at most $n$ everywhere, and
$S_6/S_2^3$ is at most $n^2$. A chi-square Chernoff
bound gives $\mathbb P(S_2<1/2)=O(e^{-cn})$.
On $S_2\ge1/2$ the sixth-moment ratio is at most $8S_6$.
Therefore
$$
\mathbb E\!\left|n^{-1}\sum_i X_i^4-3P^2\right|
       =O_P(n^{-1/2}),\qquad
\mathbb E\sum_i |X_i|^6=O_P(n).
$$
The conditioned second moment differs from $P$ by at
most $1/n$. Conditional on $X^n=x^n$, the sum $T_n$
of baseline likelihoods $L_{x_i}$ has mean $nC+O_P(1)$
and variance $\sum_i v(x_i)\ge c_P n$. Its conditional
third absolute centered moments sum to
$O_P(n+\sum_i |x_i|^6)$. Average Berry–Esseen using
the displayed moment bounds to get an $O_P(n^{-1/2})$
error. Also $\mathbb E|\sum_i v(X_i)/n-V|=O_P(n^{-1/2})$
by (1), so replacing the conditional means and variances
by $nC,nV$ changes the Gaussian CDF by $O_{P,U}(n^{-1/2})$
at thresholds $nC+u\sqrt n$ with $|u|\le U$.
This follows from the bounded derivatives of $\Phi$ as a
function of its centered mean and positive variance per
coordinate on variance at least $c_P$. Thus
$$
\mathbb P(T_n\le nC+u\sqrt n)=\Phi(u/\sqrt V)+O_{P,U}(n^{-1/2})
\qquad(|u|\le U).
\tag{12}
$$

The conditioned output is dominated by $R^{\otimes n}/p_n$
as measures. Therefore the log likelihood of the channel
row against the conditioned output is at least $T_n+\ln p_n$.
Draw independent codewords from the conditional input
law and decode against this output law with threshold
$\ln M+\tfrac12\ln n$ and a fixed measurable default
and tie rule. Each competing codeword conditional on
the output has expected exponentiated information density
one, giving total false-alarm probability at most $n^{-1/2}$.
Take $M=\lfloor\exp(nC+\sqrt{nV}z-\ln n-K_4)\rfloor$.
The true-codeword miss probability is bounded by the
probability in (12) at threshold
$nC+\sqrt{nV}z-K_4+O_P(1)$, using
$\ln p_n=-\tfrac12\ln n+O_P(1)$. A large enough fixed
$K_4$ makes the expected average error at most
$\varepsilon-c/\sqrt n$ for some $c>0$, since
the normal density at $z$ is positive. A deterministic
code attains this average-error bound. Its fraction
of messages with error at most $\varepsilon$ is at
least $c/(\varepsilon\sqrt n)$. Keeping these messages
and mapping discarded outputs to any retained label
therefore costs at most $\tfrac12\ln n+O(1)$ and proves
the maximal-error bound.

Finally, the logarithmic remainder is $o(\sqrt n)$.
Equation (2) and positivity of the inverse Gaussian
tail on the frozen error interval prove Claim 2.

## Verification

I independently checked the mean, variance, and likelihood
cap in the earlier [Gaussian-erasure attempt](2026-12-02-codex-scheduled.md)
and its uses of a common reference, subsequence compactness,
and conditional shell sampling. In particular, the limit
of an empirical law selects a component in the proof and
does not select a new reference for the code. I found no
gap in that argument in the frozen range. I also checked
the later [scalar fading expansion](2026-12-02-codex-cat.md),
[extension above one-half error](2026-12-02-codex-open-entropy.md),
and [general-gain argument and Lean support lemmas](2026-12-02-codex-solve-wave2.md).
In this proof the support-size inequality is valid for
the exact operational model, including average error with
a measurable deterministic decoder and all words in the
closed power ball.

The formula agrees with Polyanskiy–Verdú [1, (27), (30)].
Their Theorem 1 states an $o(\sqrt n)$ expansion, and
the Appendix omits the final strengthening of the
converse after (65). Collins–Polyanskiy [2] impose
a peak constraint on their converse. The Polyanskiy–Wu
draft [3] asks about the unconstrained Gaussian erasure
dispersion without asserting $V_{\rm cat}$. Searches for
“Gaussian erasure channel logarithmic remainder,”
“coherent scalar fading third-order coding rate,” and
“Gaussian fading dispersion quartic Hermite statistic”
did not locate the logarithmic-remainder bound for the
channel under block power alone. There is no Lean
formalization of the resulting asymptotic disproof.

## Dead ends

The Gaussian product reference alone has neither an
appropriate uniform normal approximation over the power
ball nor the correct variance on every codeword. In
particular, constant-energy symbols remove the last
term in (2), whereas large individual symbols can
produce likelihood fluctuations of order $n$. The
quartic output statistic deals with the former and the
Cauchy mixture controls the latter. Positive exponential
tilting of the untruncated quartic statistic has infinite
Gaussian normalizer. Clipping restores a finite
normalizer and preserves its first moment to polynomially
small error on the retained coordinates.

For a kernel proof, the finite tilt grid and explicit
quartic test remove the need to formalize weak empirical
compactness or characteristic-function uniqueness from
the prior converse. The independent non-identically
distributed Berry–Esseen bound and the measurable
Gaussian reference-law construction are still needed
to connect the support lemmas to the frozen proposition.

A smaller formal disproof would fix $P=1$ and
$\varepsilon=\Phi(-1)$ and choose $d$ strictly between
$\sqrt{V_{\rm cat}(1)}$ and $\sqrt{V(1)}$. Only a
converse at threshold $nC-d\sqrt n$ is needed. A single
fixed negative quartic tilt suffices for words whose
truncated likelihood variance is below a fixed intermediate
value between $nd^2$ and $nV(1)$, since the linear mean loss
then dominates the fluctuation. For the remaining words,
a smooth lower approximation to the CDF and a
third-order Taylor replacement of summands by
variance-matched Gaussian summands would suffice for the
strict tail gap. That route avoids formalizing the sharp
logarithmic rate and the coding achievability. The Cauchy
component can also be replaced by a broad Gaussian:
if $v=1+nP$, the active likelihood ratio between
$N(x,1)$ and $N(0,v)$ at $x+z$ is at most
$\sqrt v \exp(x^2/(2(v-1)))\le\sqrt{ev}$ by completing
the square. Mixing in this Gaussian with weight $n^{-2}$
still caps the per-coordinate log likelihood by $O(\ln n)$.

## References

- [1] Y. Polyanskiy and S. Verdú, “Scalar coherent fading
  channel: dispersion analysis,” *Proc. IEEE ISIT*,
  pp. 2959–2963, 2011. [Author copy](https://people.lids.mit.edu/yp/homepage/data/fading.pdf).
- [2] A. Collins and Y. Polyanskiy, “Coherent multiple-antenna
  block-fading channels at finite blocklength,”
  *IEEE Trans. Inf. Theory*, vol. 65, no. 1, pp. 380–405,
  2019. [Author copy](https://people.lids.mit.edu/yp/homepage/data/mimobf_journal.pdf).
- [3] Y. Polyanskiy and Y. Wu,
  *Information Theory: From Coding to Learning*, §22.5.
  [Author-hosted August 2024 draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=462).
