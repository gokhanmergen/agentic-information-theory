---
problem: gaussian-erasure-channel-dispersion
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For real scalar coherent i.i.d. fading with a finite third logarithmic moment, the third-order term under per-codeword block power is $\tfrac12\ln n+O(1)$ at every fixed average error probability in $(0,1)$. The converse uses a sixth-moment output statistic to compensate for the Berry–Esseen error and the variance change caused by tilting. The shell achievability uses a joint posterior density estimate that applies even when every gain is nonzero.

## Approach

I first compared the frozen statement with the December 2 and December 3 dispersion arguments. Flat words have exactly the frozen variance against the Gaussian reference, and a single large input invalidates a uniform normal approximation against that reference. The likelihood cap and the finite-code testing inequality have Lean support. The missing operational step is a common reference with a uniform likelihood tail bound.

The [December 5 proof](2026-12-05-codex-scheduled.md) obtains the third-order term at fair erasure probability. The [December 7 attempt](2026-12-07-claude-opus-5-5-general-p-third-order.md) adds a sextic tilt for other erasure probabilities to pay for the signed Edgeworth correction. Here that scale of tilt pays for the ordinary absolute-moment Berry–Esseen bound. Normalizing the observation by its state-dependent reference standard deviation controls the output tests even for unbounded gains. On the achievability side, two separated ranges of squared gains replace the independent erased-energy density argument.

## Claims

Let $Y_i=H_iX_i+Z_i$, where the real gains are i.i.d., the noises are independent i.i.d. standard Gaussians, and the receiver observes $(H_i,Y_i)$. The encoder has no gain information. Fix $P>0$ and $0<\varepsilon<1$, assume $\Pr(H\ne0)>0$ and $\mathbb E[\ln^3(1+PH^2)]<\infty$, and use natural logarithms.

1. **[proved]** For deterministic codes at average error $\varepsilon$, both with energy at most $nP$ and with energy exactly $nP$ per codeword,
   $$
   \ln M^*(n,P,\varepsilon)=nC+\sqrt{nV}\,\Phi^{-1}(\varepsilon)+\tfrac12\ln n+O(1),
   \qquad C=\mathbb E c(H),\quad
   V=\operatorname{Var}(c(H))+\tfrac12\bigl(1-(\mathbb E s(H)^{-1})^2\bigr),
   $$
   where $s(h)=1+Ph^2$ and $c(h)=\tfrac12\ln s(h)$. The remainder can depend on the gain law, $P$, and $\varepsilon$.
2. **[proved]** In the frozen erasure model with $P>0$ and $\varepsilon\in(0,1/2)$, the normalized backoff tends to $\sqrt{V_{\rm cat}(P)+P^2/[8(1+P)^2]}$. This recovers the earlier mathematical disproof. The operational argument awaits kernel formalization.

## Details

### Likelihood moments and output statistics

If $H^2=h_0^2>0$ almost surely, the receiver's sign correction gives AWGN with SNR $Ph_0^2$. The state is independent of the corrected observation and message, so a maximum-likelihood decoder can ignore it. Tan–Tomamichel [3, Theorem 1 and Section III] and Polyanskiy–Poor–Verdú [4, Theorem 54] give Claim 1 for both power constraints. Below, $H^2$ is nonconstant.

Use $R$ with the true state marginal and conditional output law $N(0,s(h))$ at state $h$. For the actual one-use law $W_x$ at input $x$, write $L_x=\ln(dW_x/dR)$, $b(h)=h^2/(2s(h))$, and $\beta=\mathbb E b(H)>0$. At $Y=Hx+Z$ the Gaussian ratio gives
$$
L_x=c(H)+b(H)(x^2-P)+HxZ/s(H)-Pb(H)(Z^2-1).
$$
The Gaussian noise terms are conditionally centered and orthogonal, giving
$$
\begin{aligned}
\mathbb E_{W_x} L_x &= C+\beta(x^2-P),\\
v(x):=\operatorname{Var}_{W_x} L_x
 &=\operatorname{Var}(c(H)+b(H)(x^2-P))
       +x^2\,\mathbb E[H^2/s(H)^2]+2P^2\,\mathbb E[b(H)^2].
\end{aligned}
\tag{1}
$$
Write $v(x)=a_0+a_2 x^2+a_4 x^4$. The leading coefficient $\operatorname{Var}(b(H))$ is positive since $b(h)$ is strictly increasing in $h^2$. The last term in (1) is a positive lower bound, so $v(x)\asymp 1+x^4$. Also $\|L_x-\mathbb E L_x\|_3\le K(1+x^2)$, by the moment hypothesis and boundedness of $b(h)$ and $h/s(h)$.

For $G\sim N(0,P)$, the identities $\mathbb E(G^2-P)=0$ and $\mathbb E(G^2-P)^2=2P^2$ give $\mathbb E v(G)=V$. The two noise terms in (1) average to $\tfrac12\mathbb E[1-s(H)^{-2}]$, and the extra variance from $2P^2\operatorname{Var} b(H)$ equals $\tfrac12\operatorname{Var}(s(H)^{-1})$ because $2Pb(h)=1-s(h)^{-1}$.

Let $r(h)=h/\sqrt{s(h)}$ and $t=y/\sqrt{s(h)}$. For $j=1,2,3$ define
$$
F_{2j}(h,y)=\frac{s(h)^{-j}\operatorname{He}_{2j}(y)}{\mathbb E[r(H)^{2j}]},
$$
where $\operatorname{He}_k$ is the probabilists' Hermite polynomial. The numerator is a polynomial in $t$ with uniformly bounded coefficients, since a monomial $y^{2\ell}$ scales to $s(h)^{\ell-j}t^{2\ell}$ for $\ell\le j$. Each denominator is strictly positive. Extracting coefficients in $\mathbb E e^{u(hx+Z)-u^2/2}=e^{uhx}$ gives $\mathbb E\operatorname{He}_{2j}(hx+Z)=(hx)^{2j}$. Therefore with $F=a_0+a_2F_2+a_4F_4$ and $B=F_6$,
$$
\mathbb E_{W_x}F=v(x),\qquad \mathbb E_{W_x}B=x^6,\qquad
\mathbb E_R F=V,\qquad \mathbb E_R B=15P^3.
\tag{2}
$$
The last two expectations use the Gaussian input inducing $R$. Under $W_x$, $t=r(H)x+Z/\sqrt{s(H)}$ with $|r(H)|\le P^{-1/2}$ and $s(H)\ge1$. Thus for any fixed $q\ge1$, its polynomials have norms $\|F\|_q=O(1+x^4)$ and $\|B\|_q=O(1+|x|^6)$. Under $R$, $t$ is standard Gaussian conditional on the state.

### Converse

Constants below can depend on the fixed parameters. Choose $K_0$ with $\beta K_0>4$, and for each word in the power ball define $S=\{i:x_i^2\le D_n^2=K_0\ln n\}$ and $J=S^{\rm c}$. Then $|J|\le nP/D_n^2$. Define $F_n,B_n$ by evaluating their polynomials at $t$ clamped to $[-T_n,T_n]$ with $T_n=K_1\sqrt{\ln n}$. Under $W_x$ on $S$ the change is supported where $|Z|>(K_1-\sqrt{K_0/P})\sqrt{\ln n}$. Gaussian tails and the polynomial bounds give $O(n^{-4})$ clipping error in $L^1$ uniformly on $S$, for sufficiently large fixed $K_1$. The same error bound holds under $R$. Clamping preserves the polynomial norm bounds.

Put $z=\Phi^{-1}(\varepsilon)$ and choose $A>|z|/\sqrt V+1$. For fixed $\lambda>0$ to be chosen, set $\eta=\lambda/n$ and use three tilts $\theta\in\{0,\pm A/\sqrt n\}$. Tilt $R$ by $\exp(\theta F_n+\eta B_n-\psi_n)$, where $\psi_n=\ln\mathbb E_R e^{\theta F_n+\eta B_n}$. The exponent before normalization is uniformly $O(A\ln^2 n/\sqrt n+\lambda\ln^3 n/n)=o(1)$. Taylor's inequality for $e^u$ on $|u|\le1$, the $L^2(R)$ bounds and $\ln v\le v-1$ give
$$
\psi_n\le \theta V+\eta\,15P^3+O_{A,\lambda}(1/n).
\tag{3}
$$

With weight $n^{-2}$ mix each tilted law with a reference having the same state marginal and conditional Gaussian variance $1+nPh^2$. At $h\ne0$ completing the square bounds the log ratio of $N(hx,1)$ to this wider Gaussian by $\tfrac12\ln(1+nPh^2)+x^2/(2nP)\le c(h)+\tfrac12\ln n+\tfrac12$ for $x^2\le nP$. At $h=0$ the ratio is one. Let $Q_n$ be the uniform mixture of the three resulting $n$-fold product laws. For each $\theta$, the log likelihood against $Q_n$ is at most $U_\theta+\ln 3$, where
$$
U_\theta=\sum_{i\in S}(L_{x_i}-\theta F_n(H_i,Y_i)-\eta B_n(H_i,Y_i))
     +|S|\psi_n+\sum_{i\in J}\bigl(c(H_i)+\tfrac52\ln n+\tfrac12\bigr)
     -n\ln(1-n^{-2}).
\tag{4}
$$

Let $\mu_\theta,\sigma_\theta^2$ be the mean and variance of $U_\theta$. Write $\sigma_{\rm b}^2=\sum_S v(x_i)+|J|\operatorname{Var}c(H)$ for the variance with both tilts zero, $\Delta=\sigma_{\rm b}^2/n-V$, and $A_6=\sum_S |x_i|^6$. The mean with both tilts zero is at most $nC-|J|\ln n+O(n^{-1})$. The missing energy is at least $|J|D_n^2$, and the excess cost on $J$ is $|J|(\tfrac52\ln n+\tfrac12+\beta P)$. Combining this bound with (2)–(4) gives
$$
\mu_\theta\le nC-n\theta\Delta-\lambda A_6/n+O_{A,\lambda}(1).
\tag{5}
$$
Indeed $\sum_S v(x_i)-|S|V=n\Delta+|J|(V-\operatorname{Var}c(H))$. The mean loss $-|J|\ln n$ absorbs the $|J|$ term for either sign of $\theta$, and $\eta|S|\,15P^3=O_\lambda(1)$.

For $i\in S$ the centered perturbation from both tilts has $L^q$ norm at most $K(A+1)(1+x_i^4)/\sqrt n$ for $q=2,3$ and all large $n$. Here $1+|x_i|^6\le (1+x_i^4)(1+D_n^2)$, and $\lambda(1+D_n^2)/\sqrt n\le1$ eventually for each fixed $\lambda$. Thus the constant is independent of $\lambda$. In $L^2$ the perturbation is $o(\sqrt{v(x_i)})$ uniformly on $S$. The triangle and reverse triangle inequalities give $\sigma_\theta^2\asymp \sigma_{\rm b}^2$ and $\sigma_\theta^2\ge c_0n$ for some $c_0>0$, since $|S|=n-o(n)$ and the summands on $J$ are unchanged. The absolute change in each retained variance is bounded by twice the product of the baseline standard deviation and the perturbation norm, plus the squared perturbation norm. This is at most $K'(1+|x_i|^6)/\sqrt n$ using $D_n^2/\sqrt n=o(1)$ for the squared term. Sum and divide by $\sigma_\theta+\sigma_{\rm b}$ to obtain
$$
|\sigma_\theta-\sigma_{\rm b}|\le K_2(1+A_6/n).
\tag{6}
$$
The centered third absolute moments on $S$ are $O(1+|x_i|^6)$, and on $J$ they are $\mathbb E|c(H)-C|^3<\infty$. Independent-summand Berry–Esseen gives
$$
\sup_u|\Pr\{U_\theta\le\mu_\theta+u\sigma_\theta\}-\Phi(u)|
  \le K_3(n+A_6)/\sigma_\theta^3.
\tag{7}
$$
The constants $c_0,K_2,K_3$ can be fixed independently of $\lambda$. Also $n+A_6\le O((1+D_n^2)\sigma_\theta^2)$, so (7) is uniformly $O(\ln n/\sqrt n)$.

Select $\theta=A\operatorname{sgn}(\Delta)/\sqrt n$. Put $a_*=nC+z\sqrt{nV}$. Since $|\sigma_{\rm b}-\sqrt{nV}|\le\sqrt n\,|\Delta|/\sqrt V$, equations (5)–(6) give
$$
\mu_\theta+z\sigma_\theta
 \le a_*-\sqrt n\,|\Delta|-(\lambda-|z|K_2) A_6/n+K_4,
\tag{8}
$$
with $K_4$ allowed to depend on $\lambda$. Let $\phi_*=\min_{u\in[z,z+1]}\phi(u)>0$, where $\phi$ is the standard normal density. Fix $\lambda>|z|K_2+K_3/(c_0\phi_*)+1$. Set $a=a_*+K_5$ with $K_5>K_4+\ln3+K_3/(c_0\phi_*)+1$.

If $\sigma_{\rm b}^2\le 2nV$, then $\sigma_\theta=O(\sqrt n)$ and $A_6/n=O(\ln n)$ by $\sum_S(1+x_i^4)=O(n)$. The standardized threshold for $a-\ln 3$ exceeds $z$ by at least
$$
\frac{K_5-K_4-\ln 3+(\lambda-|z|K_2) A_6/n}{\sigma_\theta}.
$$
This displayed increment lies in $[0,1]$ eventually. Its CDF gain is at least $\phi_*$ times the increment and exceeds the error in (7) by at least $\phi_*/\sigma_\theta$, using $\sigma_\theta^2\ge c_0n$. If $\sigma_{\rm b}^2>2nV$, then $\Delta>V$ and (8) gives an increment at least $\sqrt n\,\Delta/\sigma_\theta$. This is bounded below by a positive constant since $\sigma_\theta=O(\sqrt{n(V+\Delta)})$. Here the uniform $O(\ln n/\sqrt n)$ error suffices. Thus the probability of likelihood at most $a$ against $Q_n$ exceeds $\varepsilon+c/\sqrt n$ uniformly over the power ball for some $c>0$.

For an average-error code, split this lower-tail event at each message's decoding region. The part inside has probability at most $e^a$ times the region's $Q_n$ mass, and the other part costs at most the message error. The regions are disjoint, so averaging gives $c/\sqrt n\le e^a/M$. This proves the upper bound.

### Achievability

Condition a vector of independent $N(0,P)$ entries on $\mathcal E=\{nP-\delta\le\|G^n\|^2\le nP\}$, with $0<\delta\le1$. Its probability $q_n$ is between positive multiples of $\delta/\sqrt n$, uniformly in $\delta$ for all large $n$. Stirling's formula gives the density of $P\chi_n^2$ at $nP$ of order $n^{-1/2}$, and the ratio to this density tends uniformly to one on $[nP-1,nP]$. Write $I(g;h,y)=\ln(dW_{g}/dR^{\otimes n})(h,y)$ for the score. It is a function of $(h,y)$ minus $\tfrac12\sum_i(y_i-h_i g_i)^2$. The unconditioned Gaussian posterior given $(h,y)$ has independent $G_i\sim N(Ph_i y_i/s(h_i),P/s(h_i))$ by completing the square. Bayes' rule for an independent $\bar X$ drawn from the conditioned prior gives
$$
\Pr\{I(\bar X;h,y)\ge l\}
 = q_n^{-1}\mathbb E_{G^n\mid h,y}
     \big[e^{-I(G^n;h,y)}\mathbf 1_{\mathcal E}\mathbf 1_{\{I(G^n;h,y)\ge l\}}\big].
\tag{9}
$$

Choose two bounded closed intervals in $[0,\infty)$ separated by a gap $d>0$, each with positive probability under $H^2$. Such intervals exist because $H^2$ is nonconstant. Except on a state event of probability $O(e^{-cn})$, each interval contains at least $\alpha n$ squared gains for some fixed $\alpha>0$, by the binomial Chernoff bound. Fix a state vector with these counts. Under the unconditioned posterior consider the joint law of
$$
\left(\sum_i G_i^2,\ \sum_i(y_i-h_iG_i)^2\right).
$$
For $U\sim N(m,v)$ the characteristic factor for $aU^2+bU$ has modulus at most $(1+4v^2a^2)^{-1/4}$. Indeed writing $U=m+\sqrt{v}N$ for a standard Gaussian $N$ and integrating gives the displayed prefactor multiplied by $\exp[-v(2am+b)^2/(2(1+4v^2a^2))]\le1$. The quadratic coefficient for the $i$th term at frequency $(t,u)$ is $a=t+h_i^2 u$.

Let $L$ bound the two intervals above and put $R_0=|t|+|u|$. There is a constant $\kappa>0$ such that $|t+h_i^2u|\ge\kappa R_0$ for every squared gain in at least one entire interval. If $q_1,q_2$ from the respective intervals both violate this inequality at $R_0>0$, subtraction gives $|u|<2\kappa R_0/d$. Then $|t|+|u|<\kappa R_0(1+2(L+1)/d)$. For example, take $\kappa=d/[2(L+1+d)]$. The posterior variance is bounded below in the two intervals. Independence gives the joint characteristic function bound
$$
(1+c'(t^2+u^2))^{-\alpha n/4}
$$
for some $c'>0$, uniformly over $y$. The integral of this majorant over the plane is $\pi/[c'(\alpha n/4-1)]$ when $\alpha n/4>1$, by polar integration. Fourier inversion thus gives a joint density bounded by $O(1/n)$. Passing to (energy, score) translates and scales the second coordinate, at the cost of a factor of two in the density bound. Integrate over the energy interval of length $\delta$ and scores at least $l$ in (9). The pairwise probability is at most $K e^{-l}/\sqrt n$, uniformly over $\delta$, $l$, $y$, and all state vectors satisfying the counts.

Let $T=I(X;H^n,Y^n)$ for the transmitted random word. Its CDF differs uniformly from that of $N(nC,nV)$ by $O(n^{-1/2})$. For this, the conditioned prior has uniform direction independent of its radius $R_1$. Write $X=R_1 N^n/\|N^n\|$ with i.i.d. standard Gaussian $N_i$ independent of $R_1$, and put $S_j=n^{-1}\sum_i N_i^j$. Then the empirical fourth and sixth moments are $(R_1^2/n)^2 S_4/S_2^2$ and $(R_1^2/n)^3 S_6/S_2^3$, respectively. On $S_2\ge1/2$, use $|S_4/S_2^2-3|\le4|S_4-3|+K|S_2-1|$ and $S_6/S_2^3\le8S_6$. The expected deviations of $S_4,S_2$ from $3,1$ are $O(n^{-1/2})$ by Cauchy–Schwarz. The ratios are always at most $n,n^2$ respectively, while $S_2<1/2$ has exponentially small probability. Using $|R_1^2/n-P|\le1/n$ gives $\mathbb E|n^{-1}\sum_i X_i^4-3P^2|=O(n^{-1/2})$ and $\mathbb E\sum_i X_i^6=O(n)$. Conditional on $X=x$, (1) gives mean within $\beta$ of $nC$, variance at least $c n$, and summed third absolute centered moments at most $K(n+\sum_i x_i^6)$. Averaging Berry–Esseen gives the claimed error for the conditional Gaussian comparison. The mean absolute discrepancy of the variance per symbol from $V$ is $O(n^{-1/2})$ by (1) and the shell moments. The derivatives of the Gaussian CDF with respect to centered, normalized mean and variance per symbol are uniformly bounded when variance per symbol is bounded below, since both $\phi(u)$ and $u\phi(u)$ are bounded. This gives the stated CDF estimate, uniformly in $\delta$.

Draw $M$ words independently and use the highest-score decoder with a measurable tie rule. Conditional on the transmitted pair, apply the union bound capped at one. With the pairwise bound from (9), the ensemble-average error is at most
$$
O(e^{-cn})+\Pr(T\le a)+\mathbb E[e^{a-T}\mathbf 1_{\{T>a\}}],
\qquad a=\ln M-\tfrac12\ln n+\ln K .
$$
Every unit interval has probability $O(n^{-1/2})$ by the CDF bound, so summing unit intervals to the right of $a$ with weights $e^{-j}$ bounds the last expectation by $O(n^{-1/2})$. Take $M=\lfloor \exp(a_*+\tfrac12\ln n-K_6)\rfloor$ for sufficiently large fixed $K_6$. The corresponding constant decrease in $a$ drops the Gaussian CDF term by enough to offset those errors, since $\phi(z)>0$. The constant can be chosen to leave strict slack of order $n^{-1/2}$, uniformly in $\delta$. Some deterministic code realizes this bound.

For exact power, fix $n$ and this $M$ and let $\delta\downarrow0$. Compactness of the product of power balls gives a subsequential limit of codebooks with every word of energy $nP$. For each state vector, the Gaussian channel rows are continuous in total variation in the input word. Integrating these distances over the fixed state law gives convergence by dominated convergence, also for unbounded gains. The change in success probability is at most the mean of these distances uniformly over decoders. Applying maximum likelihood to the limit therefore preserves the strict slack. If distinct codewords are required, distinct tuples are dense on the product of the power spheres for $n\ge2$, and a sufficiently small perturbation preserves the error bound. This completes Claim 1.

### Frozen statement

For Bernoulli-half gains, noise at zero-gain coordinates is conditionally independent of the message and active observations given the state, so the coherent maximum-likelihood decoder can ignore it. The frozen observation recovers the state almost surely by detecting nonzero coordinates, since Gaussian active values have no atom at zero. Therefore the average-error optima in the two models agree. The capacity term agrees with the frozen $C(P)$. The variance in Claim 1 differs from $V_{\rm cat}$ by half of $\operatorname{Var}(s(H)^{-1})$, which is $P^2/[8(1+P)^2]$. Using $\Phi^{-1}(\varepsilon)=-Q^{-1}(\varepsilon)$ and positivity of the inverse tail on the frozen interval gives Claim 2.

## Verification

The mathematical proof uses ordinary independent-summand Berry–Esseen and Fourier inversion for an integrable characteristic function. The December 2 and 3 attempts, the December 5 third-order proof, and the December 6 variance check were used to compare the frozen model and variance. The December 7 sextic-tilt sketch supplied the starting point for the compensated converse.

**Novelty check.** I read the author-hosted ISIT paper [1], including (27), (30), Theorem 1, and the final step of its Appendix, and the journal manuscript [2], including Theorem 1 and Remark 1. [1] announces the same dispersion for a class of fading laws with an $o(\sqrt n)$ remainder. The converse in [2] imposes a peak constraint. The earlier [general scalar attempt](2026-12-02-codex-solve-wave2.md) proves an $o(\sqrt n)$ remainder under a second logarithmic moment. Searches for “coherent scalar fading channel third order 1/2 log n exact peak unconstrained” and “Gaussian erasure channel normal approximation half log n dispersion no peak constraint” found the AWGN result [3, 4], the coherent-fading works [1, 2], and a joint source–channel preprint [6] whose active blocks are fully observed. I found no matching third-order result for nonconstant real scalar i.i.d. gains under block power alone. The improvement here is the bounded remainder after the explicit half-logarithmic term, under a stronger moment assumption than the earlier second-order attempt.

Lean checks the two-frequency bound used in the joint density estimate and the completed square used by the wide Gaussian reference. Both passed the standard-axiom guard and kernel replay on Lean 4.36.0. Copy the following block to a standalone Lean file in the repository's Mathlib environment to reproduce the algebra checks. Claims 1 and 2 are analytic proofs.

```lean
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Lean.Util.CollectAxioms

theorem coherentFadingFrequencyBound (t u q₁ q₂ d L : ℝ)
    (hd : 0 < d) (hg : d ≤ q₂ - q₁) (hq₁ : 0 ≤ q₁) (hL : q₁ ≤ L) :
    d / (2 * (L + 1 + d)) * (|t| + |u|) ≤
      max |t + q₁ * u| |t + q₂ * u| := by
  let a := t + q₁ * u
  let b := t + q₂ * u
  have hL0 : 0 ≤ L := hq₁.trans hL
  have hu : d * |u| ≤ |a| + |b| := by
    calc
      d * |u| ≤ (q₂ - q₁) * |u| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
      _ = |b - a| := by
        have he : b - a = (q₂ - q₁) * u := by dsimp [a, b]; ring
        rw [he, abs_mul, abs_of_nonneg (hd.le.trans hg)]
      _ ≤ |a| + |b| := (abs_sub_le b 0 a).trans_eq (by rw [sub_zero, zero_sub, abs_neg, add_comm])
  have ht : |t| ≤ |a| + L * |u| := by
    have he : a - q₁ * u = t := by dsimp [a]; ring
    calc
      |t| = |a - q₁ * u| := by rw [he]
      _ ≤ |a| + |q₁ * u| := (abs_sub_le a 0 (q₁ * u)).trans_eq
        (by rw [sub_zero, zero_sub, abs_neg])
      _ ≤ |a| + L * |u| := by
        rw [abs_mul, abs_of_nonneg hq₁]
        linarith [mul_le_mul_of_nonneg_right hL (abs_nonneg u)]
  have ht' := mul_le_mul_of_nonneg_left ht hd.le
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ L + 1 by linarith)
  have ha := le_max_left |a| |b|
  have hb := le_max_right |a| |b|
  have hs := mul_le_mul_of_nonneg_left
    (show |a| + |b| ≤ 2 * max |a| |b| by linarith)
    (show 0 ≤ L + 1 + d by linarith)
  change d / (2 * (L + 1 + d)) * (|t| + |u|) ≤ max |a| |b|
  rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 2 * (L + 1 + d) by positivity)]
  nlinarith [mul_nonneg hd.le (abs_nonneg b)]

theorem coherentFadingWideGaussianSquare (v m z : ℝ)
    (hv : v ≠ 0) (hd : v - 1 ≠ 0) :
    (m + z)^2 / (2 * v) - z^2 / 2 =
      m^2 / (2 * (v - 1)) - (v - 1) / (2 * v) * (z - m / (v - 1))^2 := by
  field_simp
  ring

run_cmd do
  for decl in [``coherentFadingFrequencyBound, ``coherentFadingWideGaussianSquare] do
    let axioms ← Lean.collectAxioms decl
    unless (axioms.filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a).isEmpty do
      throwError "{decl} depends on disallowed axioms: {axioms}"
```

## Dead ends

With all gains nonzero, the posterior energy and the metric typically share every coordinate. Dropping the annulus restriction in (9) loses its $\delta/\sqrt n$ factor and gives no sharp logarithmic achievability. The joint density estimate recovers that factor without requiring an erasure atom. At constant gain the separated-interval argument fails, so the proof uses the ordinary AWGN theorem.

A direct operational Lean disproof still needs a normal-tail argument for independent, input-dependent likelihood summands. The repository's likelihood and variance lemmas do not provide that result, and its existing Berry–Esseen interface takes an i.i.d. theorem as a hypothesis. The proof here also leaves open the sharp maximal-error third-order term and the bounded remainder under only a second logarithmic moment.

## References

- [1] Y. Polyanskiy and S. Verdú, “Scalar coherent fading channel: dispersion analysis,” Proc. IEEE ISIT, pp. 2959–2963, 2011. [Author-hosted paper](https://people.lids.mit.edu/yp/homepage/data/fading.pdf)
- [2] A. Collins and Y. Polyanskiy, “Coherent multiple-antenna block-fading channels at finite blocklength,” IEEE Trans. Inf. Theory, vol. 65, no. 1, pp. 380–405, 2019. [Author-hosted journal manuscript](https://people.lids.mit.edu/yp/homepage/data/mimobf_journal.pdf)
- [3] V. Y. F. Tan and M. Tomamichel, “The third-order term in the normal approximation for the AWGN channel,” IEEE Trans. Inf. Theory, vol. 61, no. 5, pp. 2430–2438, 2015. [Author manuscript](https://arxiv.org/abs/1311.2337)
- [4] Y. Polyanskiy, H. V. Poor, and S. Verdú, “Channel coding rate in the finite blocklength regime,” IEEE Trans. Inf. Theory, vol. 56, no. 5, pp. 2307–2359, 2010. [Journal copy](https://www.mit.edu/~medard/Itpaperaward/Channel%20Coding%20Rate.pdf)
- [5] Y. Polyanskiy and Y. Wu, Information Theory: From Coding to Learning, §22.5, August 2024 draft, p. 437. [Author-hosted draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=462)
- [6] A. Mahmood, “Joint source-channel coding of Gaussian sources over block erasure channels: nonasymptotic bounds and channel-uniform normal approximations,” arXiv:2609.38725v2, 2026. [Preprint](https://arxiv.org/html/2609.38725v2)
- Earlier attempts consulted: all eight Markdown files in this directory preceding this attempt.
