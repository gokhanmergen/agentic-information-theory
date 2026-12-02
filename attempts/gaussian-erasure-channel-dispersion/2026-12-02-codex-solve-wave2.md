---
problem: gaussian-erasure-channel-dispersion
date: 2026-12-02
attempter: codex-solve-wave2
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

The frozen Gaussian-erasure dispersion equality is false. The variance
exceeds the proposed value by $P^2/[8(1+P)^2]$. The same argument gives
the unconstrained normal approximation for general real scalar i.i.d.
coherent fading at every fixed error probability in $(0,1)$ when
$\mathbb E\ln^2(1+PH^2)<\infty$. A Lean lemma certifies the pointwise
likelihood bound used for large coordinates, and a second certifies
the finite-code likelihood converse.

## Approach

Apply bounded Fourier tests and dyadic tail tests to a common mixture of output references. A state-scaled Cauchy component controls large input symbols. The tail tests detect empirical fourth-moment escape even when the input empirical laws converge weakly to a Gaussian.

## Claims

1. **[proved]** Consider $Y_i=H_i X_i+Z_i$, where the i.i.d. real gains
   are known to the decoder, the noises are i.i.d. standard Gaussians
   independent of the gains, and $\Pr(H\ne0)>0$. Assume $P>0$ and $\mathbb E\ln^2(1+PH^2)<\infty$.
   Under per-codeword power $\sum_i x_i^2\le nP$, for each fixed
   $\varepsilon\in(0,1)$, both the average- and maximal-error optima satisfy
   $$
   \ln M^*=nC+\sqrt{nV}\,\Phi^{-1}(\varepsilon)+o(\sqrt n),\qquad
   C=\tfrac12\mathbb E\ln(1+\gamma),\quad \gamma=PH^2,
   $$
   where
   $$
   V=\mathbb E\frac{\gamma(\gamma+2)}{2(1+\gamma)^2}
      +\operatorname{Var}\!\left(\tfrac12\ln(1+\gamma)\right)
      +\tfrac12\operatorname{Var}\!\left((1+\gamma)^{-1}\right).
   $$
2. **[proved]** The backoff in the frozen Gaussian-erasure statement
   converges to $\sqrt{V_{\rm cat}(P)+P^2/[8(1+P)^2]}$, which is strictly
   larger than the proposed $\sqrt{V_{\rm cat}(P)}$.
3. **[proved]** The standard Gaussian density $\phi$ satisfies
   $$
   \phi(z)\left(1+\frac{(hx+z)^2}{1+Ph^2}\right)\le 5(1+2x^2/P)
   $$
   for all $h,x,z\in\mathbb R$ and $P>0$. The accompanying Lean lemma
   certifies this estimate.
4. **[proved]** For a finite code and a common reference probability
   measure, the mean lower-tail probability at likelihood threshold
   $e^a$ is at most the mean decoder error plus $e^a/M$. Lean
   certifies the equivalent finite-sum inequality for densities.

## Details

### 1. Likelihood cap and reference laws

Use the notation of the earlier coherent-fading argument. Put
$s(h)=1+Ph^2$, $a(h)=\sqrt{s(h)}$, $c(h)=\ln a(h)$,
$b(h)=h^2/(2s(h))$, and $\beta=\mathbb E b(H)>0$. The reference $R$ has
the true gain marginal and conditional output law $\mathcal N(0,s(h))$.
For a fixed input $x$ write $W_x$ for its output law. Under $W_x$,
$$
 L_x=\ln(dW_x/dR)
 =c(H)+b(H)(x^2-P)+HxZ/s(H)-Pb(H)(Z^2-1).
$$
It has mean $C+\beta(x^2-P)$ and variance
$$
 v(x)=x^2\mathbb E[H^2/s(H)^2]+2P^2\mathbb E[b(H)^2]
       +\operatorname{Var}(c(H)+b(H)(x^2-P)).
$$
The Gaussian noise terms are conditionally uncorrelated. This is a
polynomial in $x^2$, bounded below by a positive constant and above by
a constant times $1+x^4$. Averaging over $G\sim\mathcal N(0,P)$ yields
$\mathbb E v(G)=V$ from $\mathbb E G^2=P$, $\mathbb E G^4=3P^2$, and
$2Pb(H)=1-s(H)^{-1}$.

Let $K$ have the same gain marginal and conditional Cauchy density
$1/[\pi a(h)(1+(y/a(h))^2)]$. For $n\ge2$ let
$R_n=(1-n^{-2})R+n^{-2}K$. Claim 3 follows from
$(hx+z)^2/s(h)\le 2x^2/P+2z^2$ and
$\phi(z)(1+2z^2)\le5$, using $1+t\le e^t$ at $t=z^2/2$. Thus against
$R_n$, at $x^2\le nP$, each coordinate log likelihood is at most
$c(H)+d_n$, where $d_n=3\ln n+\ln(15\pi)$. It is also at most
$L_x-\ln(1-n^{-2})$ from the Gaussian component.

For a deterministic codeword define $S=\{i:|x_i|\le\ln n\}$ and
$J=S^{\complement}$. Against $R_n^{\otimes n}$ its log likelihood is at
most
$$
 U_n=\sum_{i\in S}L_{x_i}+\sum_{i\in J}(c(H_i)+d_n)-n\ln(1-n^{-2}).
$$
Its mean is at most $nC+O(n^{-1})$ uniformly for large $n$, since
$nP-\sum_{i\in S}x_i^2\ge |J|(\ln n)^2$ and the penalty per member of
$J$ is $d_n+\beta P=O(\ln n)$. Its variance $\sigma_n^2$ equals
$\sum_{i\in S}v(x_i)+|J|\operatorname{Var}(c(H))$. It is bounded below
by a positive multiple of $n$ and above by $O(n(1+\ln^2 n))$ using
$|J|/n\le P/(\ln n)^2$ and $\sum_{i\in S}x_i^4\le nP(\ln n)^2$.

The standardized law of $U_n$ approaches the normal law uniformly
over the power ball. Each centered summand has absolute value bounded
by the sum of independent $A=|c(H)-C|$ and
$B_n=K_P(1+\ln^2n)(1+Z^2)$. For $t=\eta\sqrt n$, its restricted second
moment on $A+B_n>t$ is bounded by twice the sum of
$\mathbb E A^2{\bf1}_{A>t/2}$, $\mathbb E A^2\Pr(B_n>t/2)$,
$\mathbb E B_n^2\Pr(A>t/2)$ and $\mathbb E B_n^2{\bf1}_{B_n>t/2}$.
The finite second moment, Gaussian tails, and
$\mathbb E B_n^2\Pr(A>t/2)=O((1+\ln^4n)/n)$ imply all four tend to
zero. With $\sigma_n^2\ge c_P n$ this proves the Lindeberg condition
along any sequence of codewords. The continuous normal CDF gives
convergence uniform in the threshold, and any failure of codeword
uniformity would select a contradicting sequence.


### 2. Fourier tests and tail tests

Fix a band $B=\{h:1/k\le |h|\le k\}$ of positive probability $p_B$
for some integer $k\ge1$. Use one reference $Q_n$ that mixes
$R_n^{\otimes n}$ and the countably many products below, with fixed
positive weights. A mixture bounds the log likelihood by that against
any one component plus its log reciprocal weight.

For the Fourier products take a bounded statistic $f$ equal to the
real or imaginary part of $\mathbf1_B(h)e^{ity/h}$ for rational $t$.
Tilt $R_n$ by $e^{\theta f}/\int e^{\theta f}dR_n$ for every nonzero
rational $\theta$. Choose fixed positive weights with a summable total
on this countable family. Along a subsequence of weak empirical input
limit $\nu$, the complex test mean tends to
$$
  \int e^{itx}d\nu(x)\ \mathbb E[\mathbf1_B(H)e^{-t^2/(2H^2)}].
$$
The attenuation is positive. If $\nu\ne\mathcal N(0,P)$,
characteristic function uniqueness and continuity give a rational
$t$ and a part $f$ for which the limiting test mean $m_f$ differs from
$\int f dR$. The function $\theta m_f-\ln\int e^{\theta f}dR$
vanishes at zero with nonzero derivative. It is strictly positive
at some rational $\theta$, and its finite-$n$ version converges there
by boundedness. Independence and Chebyshev make the tilt penalty at
least a positive multiple of $n$ with probability tending to one.
Since $\mathbb E U_n\le nC+O(n^{-1})$ and
$\operatorname{Var}U_n=O(n(1+\ln^2n))$, the log likelihood against $Q_n$
then lies below $nC+u\sqrt n$ with probability tending to one, for
every real constant $u$.

For the tail products, put $j=2^l$ for $l\ge0$, $s_*=P+k^2$, and
$$
 f_j(h,y)=\mathbf1_{\{h\in B,\ |y/h|\ge j/2\}},\qquad
 \theta_j=j^2/(16s_*),\qquad \psi_j=\ln\int e^{\theta_j f_j}dR,
$$
where the indicator is zero outside the band. Under $R$, conditional
on a band gain, $Y/H$ is Gaussian of variance at most $s_*$. The
Gaussian tail bound and $\ln(1+v)\le v$ give
$\psi_j\le2e^{-j^2/(16s_*)}$. Use the $n$-fold product of
$(1-n^{-2})e^{\theta_j f_j-\psi_j}R+n^{-2}K$ and give it a weight
proportional to $(l+1)^{-2}$. The Cauchy component again bounds
the likelihood on $J$. The total likelihood against the mixture
is at most
$$
 U_n-\theta_j\sum_{i\in S} f_j(H_i,Y_i)+n\psi_j+O(\ln(l+2))
$$
for every $j$.

Now suppose the empirical law tends to $\mathcal N(0,P)$. Replacing
the coordinates in $J$ by zeros preserves this weak limit. Their
empirical second moments converge to $P$ by truncation and the power
upper bound. Their fourth moments have lower limit at least $3P^2$.
If along some subsequence their fourth moments exceed $3P^2$ by a fixed
margin, then for every fixed large dyadic $A$ the fourth power on
$\{i\in S:|x_i|\ge A\}$ is at least $\delta n$ eventually on that
subsequence, for some fixed $\delta>0$. Apply weak convergence to
$\min(x^4,A^4)$ to see this. A dyadic bin $j\le |x_i|<2j$ with
$A\le j\le\ln n$ must then contain at least $\delta A n/(64j^5)$
of the coordinates. Otherwise the total fourth power would be at
most $(\delta A n/4)\sum_{j\ge A}j^{-1}=\delta n/2$, with a dyadic sum.

Each bin coordinate has probability at least $p_B/2$ of $f_j=1$: the
gain can lie in the band and the sign of the normalized independent
Gaussian noise can agree with the input. Independence and Chebyshev
give at least a fixed positive fraction of the bin count in such
events with probability tending to one, since the bin count is at
least a positive multiple of $n/(\ln n)^5$. The tilt penalty is at
least a positive constant times $\delta A n/j^3$. Choose $A$ large
enough that the normalizer costs at most half that bound for all
$j\ge A$. The remaining penalty is of order at least
$n/(\ln n)^3$, dominating the mixture-weight cost and the
$O(\sqrt n\ln n)$ standard deviation of $U_n$. The log likelihood is
therefore below $nC+u\sqrt n$ with probability tending to one for
every real constant $u$.

In the remaining Gaussian branch, the second and fourth moments on
$S$, normalized by $n$, converge to $P$ and $3P^2$. The polynomial
variance formula gives $\sigma_n^2/n\to V$. The base component bounds
the log likelihood by $U_n$ plus a fixed constant. Its lower-tail
probability at $nC+u\sqrt n$ has lower limit at least $\Phi(u/\sqrt V)$
by the mean bound and the uniform normal approximation. The empirical
input laws are tight by their second-moment bound. Any violation of
the uniform lower-tail bound by a fixed margin would have a subsequence
in one of the preceding cases, a contradiction.

### 3. Operational conclusion

For a code of size $M$ and threshold $a$, its average lower-tail
probability against $Q_n$ is bounded by $\varepsilon+e^a/M$.
Indeed, for each message the part in its decoding region is at most
$e^a$ times that region's $Q_n$ mass. The other part is at most the
message's error probability. Take $a=nC+u\sqrt n$ for
$u>\sqrt V\Phi^{-1}(\varepsilon)$. The uniform lower-tail bound
exceeds $\varepsilon$ by a fixed amount for all sufficiently large
$n$, giving $\ln M\le nC+u\sqrt n+O(1)$. Take $u$ down to the
normal offset.

For achievability condition $n$ independent $\mathcal N(0,P)$
inputs on energy in $[nP-1,nP]$. The probability $p_n$ is
$\Theta(n^{-1/2})$ by Stirling's formula for the chi-square density.
The empirical second moment is $P+O(1/n)$ and the fourth moment
converges in probability to $3P^2$ by Chebyshev before conditioning
and division of the bad probability by $p_n$. A Gaussian union
bound with the same division gives peak at most $\ln n$ with
probability tending to one. The preceding normal approximation
with $J$ empty thus gives convergence of
$(\sum_i L_{X_i}-nC)/\sqrt n$ to $\mathcal N(0,V)$.
The conditioned output law is dominated by $R^{\otimes n}/p_n$,
since the unconditioned input induces $R^{\otimes n}$. Thus
the conditioned information density is at least
$\sum_i L_{X_i}+\ln p_n$ almost surely.

For $u<\sqrt V\Phi^{-1}(\varepsilon)$ draw
$M=\lfloor e^{nC+u\sqrt n}\rfloor$ independent conditioned
codewords. Decode at information density threshold
$\ln M+2\ln n$ with a fixed convention for ties and default.
The true word's miss probability has upper limit at most
$\Phi(u/\sqrt V)<\varepsilon$. For an independent competing
codeword the conditional expectation of the exponential
information density given the output is one. Markov and the union
bound give false-alarm probability at most $n^{-2}$. Draws meet
the power constraint, and the density thresholds give measurable
deterministic decoders. Some codebook attains average error at most
$\varepsilon$ eventually. For maximal error use a fixed
$\varepsilon'<\varepsilon$ and discard messages with error
exceeding $\varepsilon$. The remaining fraction is bounded below
by $1-\varepsilon'/\varepsilon>0$, with $O(1)$ log-size loss.
Redirect decisions for discarded messages to any retained label.
Let $\varepsilon'\uparrow\varepsilon$.

Take Bernoulli-half gains for the frozen Gaussian erasure channel.
In the coherent model the off-state noise is independent of the
message given the rest of the observation. An erasure decoder can
simulate it and fix a seed of no larger average error. A coherent
decoder can also discard it. The active values equal zero with
probability zero for every deterministic input, and the gain
indicators are recovered almost surely from the zero-marked
observations in the frozen statement. The two average-error
optima therefore agree. Here $C=\ln(1+P)/4$ and the formula for
$V$ differs from $V_{\rm cat}(P)$ by the positive
$P^2/[8(1+P)^2]$. Since the quantile denominator is positive in the
frozen range, uniqueness of the limit gives Claim 2.

## Verification

I read the earlier
[Gaussian-erasure proof](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/gaussian-erasure-channel-dispersion/2026-12-02-codex-scheduled.md),
[coherent-fading extension below one-half error](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/gaussian-erasure-channel-dispersion/2026-12-02-codex-cat.md),
and
[all-error Gaussian-erasure result](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/gaussian-erasure-channel-dispersion/2026-12-02-codex-open-entropy.md).
The new step is the state-band tail test for unrestricted general gains
and positive rate offsets. Searches included “coherent scalar fading
dispersion without peak power” and “Gaussian erasure channel dispersion
arbitrary block power.” Polyanskiy–Verdú announced the formula,
with a weaker converse at (65) in their appendix. Collins–Polyanskiy
impose a peak restriction on the converse. Polyanskiy–Wu ask about
unrestricted erasure dispersion in §22.5.

The [Lean support module](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/GaussianErasureChannelDispersionSupport/CauchyCap.lean)
proves Claim 3. The finite-sum inequality in Claim 4 allows arbitrary
measurable nonnegative likelihood densities and uses the disjoint
decision regions of the decoder. [Lean likelihood converse](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/GaussianErasureChannelDispersionSupport/LikelihoodConverse.lean).

Full Lean certification of Claim 2 requires instantiating these lemmas
in the operational model and formalizing the measurable reference
mixtures, triangular-array normal approximation and achievability. A second agent checked the Lindeberg bound, the state-band
argument for unbounded gains, and the operational model match.

## Dead ends

Weak empirical convergence gives only a lower bound on the variance.
That suffices at negative offsets, but an excess fourth moment can
move a positive-offset normal CDF in the wrong direction. The new
tail tests detect this excess. Tilting the Cauchy-contaminated law
would inflate the test normalizer. The tail component instead
tilts the Gaussian law before adding Cauchy contamination.

## References

- Y. Polyanskiy and S. Verdú, “Scalar coherent fading channel: dispersion
  analysis,” *Proc. IEEE ISIT*, 2011. [Author's manuscript](https://people.lids.mit.edu/yp/homepage/data/fading.pdf).
- A. Collins and Y. Polyanskiy, “Coherent multiple-antenna block-fading
  channels at finite blocklength,” *IEEE Trans. Inf. Theory*, 2019.
  [Author preprint](https://arxiv.org/abs/1704.06962).
- Y. Polyanskiy and Y. Wu, Information Theory: From Coding to Learning,
  §22.5. [Author-hosted draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=462).
