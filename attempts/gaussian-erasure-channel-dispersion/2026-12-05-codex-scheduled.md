---
problem: gaussian-erasure-channel-dispersion
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For the Gaussian channel with independent erasure probability one half and a per-codeword power budget, the third-order term in the average-error log code size is exactly $\tfrac12\ln n$, up to a bounded remainder. This sharpens both sides of [the earlier logarithmic-remainder estimate](2026-12-03-codex-attack-gaussian-erasure.md) and retains the corrected dispersion.

## Approach

For the converse, use three output references built from the previous clipped quartic test. Their tilt parameters have order $n^{-1/2}$, enough to compensate the quantile shift from a codeword's variance. Symmetry of the centered erasure indicator cancels the degree-six term in each likelihood's signed third moment. A characteristic-function comparison uses this cancellation to remove the logarithmic loss in a uniform normal approximation for the codewords with bounded variance per coordinate.

For achievability, split the unconditioned Gaussian posterior into active and erased coordinates. The erased coordinates bound the posterior probability of the energy annulus. The active coordinates bound the density of the competitor's score. The two bounds recover the $n^{-1/2}$ prefactor in the random-coding union bound.

## Claims

1. **[proved]** For fixed $P>0$ and $0<\varepsilon<1$, the Gaussian erasure channel with independent erasure probability $1/2$ has
   $$
   \ln M^*(n,P,\varepsilon)=nC+\sqrt{nV}\,\Phi^{-1}(\varepsilon)
                              +\tfrac12\ln n+O_{P,\varepsilon}(1),
   \qquad
   C=\tfrac14\ln(1+P),\qquad
   V=\frac{\ln^2(1+P)}{16}+\frac{P(3P+4)}{8(1+P)^2}.
   $$
   This holds for deterministic codes under average error, both with energy at most $nP$ for each codeword and with energy exactly $nP$.

## Details

All logarithms are natural. Write $s=1+P$, $b=1/(4s)$ and $z=\Phi^{-1}(\varepsilon)$. Use an output with a tagged erasure and a real value at an active coordinate. The tag equals the indicator that the real output in the frozen model is nonzero almost surely for each codeword. Thus measurable decoding regions and their error probabilities transfer in both directions.

Write $W_x$ for the one-use output law at input $x$ and $R$ for the output law at a Gaussian input $N(0,P)$. The likelihood $L_x=\ln(dW_x/dR)$ under $W_x$ is
$$
L_x=H(m(x)+B_x),\qquad
m(x)=\tfrac12\ln s+\frac{x^2-P}{2s},\qquad
B_x=\frac{xZ}{s}-\frac{P}{2s}(Z^2-1),
$$
where $H\sim\mathrm{Ber}(1/2)$ and $Z\sim N(0,1)$ are independent. Its mean is $C+b(x^2-P)$ and its variance is
$$
v(x)=\frac{x^2+P^2/2}{2s^2}+\frac{m(x)^2}{4}
    =a_0+a_2x^2+a_4x^4,\qquad a_4=\frac1{16s^2}.
\tag{1}
$$
Here $a_0,a_2>0$, since $\ln s>P/s$. Thus $v(x)$ is bounded above and below by positive multiples of $1+x^4$. Gaussian averaging gives $\mathbb E_{G\sim N(0,P)}v(G)=V$. Also $v(\sqrt P)=V_{\rm cat}(P)$ and $V-V_{\rm cat}(P)=2a_4P^2$, as in [the earlier variance proof](2026-12-02-codex-scheduled.md).

### Converse references and their moments

In the quartic output test
$$
F(y)=a_0+2H\{a_2\mathrm{He}_2(y)+a_4\mathrm{He}_4(y)\},
$$
the Hermite polynomials are $\mathrm{He}_2(y)=y^2-1$ and $\mathrm{He}_4(y)=y^4-6y^2+3$. On an erasure set $F=a_0$. Then $\mathbb E_{W_x}F=v(x)$ and $\mathbb E_R F=V$.

Choose $K>0$ so that $bK>4$. Put $D_n^2=K\ln n$ and, for each codeword in the power ball, let $S=\{i:x_i^2\le D_n^2\}$, $J=S^{\mathrm c}$. In particular $|J|\le nP/D_n^2$. Clip $F$ from above to its active value at $T_n=B\sqrt{\ln n}$, where $B>\sqrt K$ is a sufficiently large fixed constant, and denote the result by $F_n$. For large $n$ the clipping changes $F$ only on active outputs of absolute value greater than $T_n$. Under $W_x$ for $x^2\le D_n^2$, this requires $|Z|>(B-\sqrt K)\sqrt{\ln n}$. Under $R$ the active law has variance $s$. Gaussian tails, with $B$ chosen large enough, give $\|F_n-F\|_2=O_P(n^{-5})$ under all these laws. Indeed the squared difference is bounded on that event by a constant times $1+|Y|^8+T_n^8$, and the corresponding Gaussian tail integrals are polynomial in $\ln n$ times an arbitrarily high negative power of $n$ as $B$ increases.

Fix $A> |z|/\sqrt V+1$, and use only $\theta=0,\pm A/\sqrt n$. The tilt $R^{\rm tilt}_{n,\theta}$ has density $e^{\theta F_n-\psi_n(\theta)}$ relative to $R$, where $\psi_n(\theta)=\ln\mathbb E_R e^{\theta F_n}$. The clipping ensures both $|F_n(y)|\le c_P(1+|y|^4)$ and $|F_n(y)|\le c_P(1+T_n^2 y^2)$ on active outputs, with a constant value on erasures. Since $|\theta|T_n^2\to0$, Gaussian integrability gives $\mathbb E_R[F_n^2 e^{|\theta F_n|}]=O_{P,A}(1)$. Expanding the exponential and using $\ln u\le u-1$ yields
$$
\psi_n(\theta)\le \theta V+O_{P,A}(\theta^2+|\theta|n^{-5}).
\tag{2}
$$

Let $R_n^{\rm wide}$ have the same erasure mass and active law $N(0,1+nP)$. Against this active law the likelihood ratio of $N(x,1)$ is bounded everywhere by $\sqrt{1+nP}\exp(x^2/(2nP))$, obtained by maximizing the quadratic log ratio over the output. Mix $R^{\rm tilt}_{n,\theta}$ with $R_n^{\rm wide}$, giving the latter weight $n^{-2}$, and denote the resulting one-use law by $R_{n,\theta}$. For every $x^2\le nP$, the log likelihood $\ln(dW_x/dR_{n,\theta})$ is bounded above by $d_n=\tfrac52\ln n+O_P(1)$ on active outputs and erasures. Use as common reference $Q_n$ the uniform mixture of the three products $R_{n,\theta}^{\otimes n}$. For each choice of $\theta$, the likelihood against $Q_n$ is bounded above by $U_\theta+\ln 3$, where
$$
U_\theta=\sum_{i\in S}(L_{x_i}-\theta F_n(Y_i))
         +|S|\psi_n(\theta)+|J|d_n-n\ln(1-n^{-2}).
\tag{3}
$$
This uses the wide Gaussian bound on $J$ and the tilted component on $S$.

Let $\mu_\theta,\sigma_\theta^2$ be the mean and variance of $U_\theta$, and let $\Delta=\sigma_0^2/n-V$, so $\sigma_0^2=\sum_{i\in S}v(x_i)$. By the power budget, $nP-\sum_{i\in S}x_i^2\ge |J|D_n^2$, and
$$
\mu_0\le nC-|J|\ln n+O_P(n^{-1}).
$$
Indeed the contribution per member of $J$ is at most $d_n-C+bP-bD_n^2$. Equations (2)–(3) imply
$$
\mu_\theta\le nC-n\theta\Delta+O_{P,A}(1).
\tag{4}
$$
Here the exact linear tilt term, apart from the negligible clipping error, is $-\theta(n\Delta+|J|V)$, and the mean loss $-|J|\ln n$ absorbs the second part even when $\theta<0$.

For variances, the covariance before clipping is
$$
\operatorname{Cov}_{W_x}(L_x,F)
 =\frac{m(x)}2(a_2x^2+a_4x^4)
   +\frac{x}{s}(2a_2x+4a_4x^3)-\frac{P}{s}(a_2+6a_4x^2).
\tag{5}
$$
To obtain it, write the two shifted Hermite polynomials as
$\mathrm{He}_2(x+Z)=x^2+2xZ+\mathrm{He}_2(Z)$ and
$\mathrm{He}_4(x+Z)=x^4+4x^3Z+6x^2\mathrm{He}_2(Z)+4x\mathrm{He}_3(Z)+\mathrm{He}_4(Z)$, with $\mathrm{He}_3(z)=z^3-3z$. Conditional on activity, $B_x$ selects the linear and quadratic components by Gaussian orthogonality. The covariance of the two state-dependent means supplies the first term in (5). The coefficient of $x^6$ is $a_4/(4s)>0$, so the covariance is bounded below by $c_P x^6-C_P$. Clipping perturbs this lower bound by $O_P(n^{-5}(1+D_n^2))$ by Cauchy–Schwarz. Also $\operatorname{Var}(F_n)\le \operatorname{Var}(F)=O_P(1+x^8)$ under $W_x$, since upper clipping contracts pairwise differences. Consequently, for all large $n$,
$$
\sigma_\theta^2\le \sigma_0^2+O_{P,A}(\sqrt n)\quad(\theta\ge0),
\qquad
\sigma_\theta^2\ge \sigma_0^2-O_{P,A}(\sqrt n)\quad(\theta\le0).
\tag{6}
$$
For the upper bound use $\theta x^2=o(1)$ uniformly on $S$, so the $O_P(\theta^2 x^8)$ term is absorbed by the negative covariance term of degree six. For the lower bound use the covariance lower bound and the nonnegative squared-tilt term. Moreover,
$|\theta|\sqrt{\operatorname{Var}(F_n)}=o(\sqrt{v(x)})$ uniformly on $S$ by (1), as $|\theta|(1+D_n^2)\to0$. The triangle and reverse triangle inequalities for centered variables give uniform comparability of $\sigma_\theta^2,\sigma_0^2$, both at least $c_Pn$ since $|S|=n-o(n)$.

### Normal approximation for the converse

For $i\in S$ let $E_i$ be $L_{x_i}-\theta F_n$ centered at its $W_{x_i}$-mean. Uniformly for fixed moment order $r\ge1$ its $L^r$ norm is $O_{P,A,r}(1+x_i^2)$. This follows from the Gaussian moments of $L_x,F_n$, the bound $|F_n(y)|\le c_P(1+|y|^4)$, and $|\theta|(1+x^2)=o(1)$. Hence $\sum_{i\in S}\mathbb E|E_i|^3\le C_{P,A}(1+D_n^2)\sigma_\theta^2$. Ordinary Berry–Esseen gives a centered, standardized CDF error $O_{P,A}(\ln n/\sqrt n)$, uniformly over the power ball.

For the stronger estimate assume $\sigma_0^2\le 2nV$. The key identity for $D_x=L_x-\mathbb E_{W_x}L_x=(H-\tfrac12)m(x)+HB_x$ is
$$
\mathbb E D_x^3=\tfrac34 m(x)\mathbb E B_x^2+\tfrac12\mathbb E B_x^3.
\tag{7}
$$
The state-only cubic vanishes because $\mathbb E(H-\tfrac12)^3=0$. The term linear in $B_x$ vanishes because $\mathbb E B_x=0$. The remaining coefficients follow by evaluating at $H=0,1$. In particular $|\mathbb E D_x^3|=O_P(1+x^4)$, using $\mathbb E B_x^2=O_P(1+x^2)$ and $\mathbb E |B_x|^3=O_P(1+|x|^3)$.

To account for the tilt, let $\widehat F_n=F_n-\mathbb E_{W_x}F_n$. The estimates $\|D_x\|_3=O_P(1+x^2)$ and $\|\widehat F_n\|_3=O_P(1+x^4)$ give by expansion and Hölder
$$
\big|\mathbb E(D_x-\theta\widehat F_n)^3-\mathbb E D_x^3\big|
\le C_{P,A}|\theta|(1+x^8).
$$
The terms quadratic and cubic in $\theta$ are absorbed since $|\theta|(1+x^2)\le1$ on $S$ eventually. By (1), $\sum_{i\in S}(1+x_i^4)=O_P(n)$ in this branch. Also $\sum_{i\in S}(1+x_i^8)=O_P(n(1+D_n^4))$. Thus
$$
\sum_{i\in S}|\mathbb E E_i^3|=O_{P,A}(n),\qquad
\sum_{i\in S}\mathbb E E_i^4=O_{P,A}(n\ln^2 n).
\tag{8}
$$

Here are the details of the signed-moment normal approximation. At least $n/2$ coordinates have $x_i^2\le 2P$ and are in $S$ for large $n$. Their centered $E_i$ have variance bounded below and third absolute moment bounded above uniformly. If $E_i'$ is an independent copy, Taylor expansion of $\mathbb E\cos(t(E_i-E_i'))$ shows that $|\mathbb E e^{itE_i}|^2\le1-\operatorname{Var}(E_i)t^2+O_{P,A}(|t|^3)$. Hence on $|t|\le t_0$ for some fixed $t_0>0$, the modulus is bounded by $e^{-c t^2}$ for a fixed $c>0$. The centered Gaussian $N_i$ of matching variance obeys the same bound after decreasing $c$.

In the product of characteristic functions of the $E_i$, replace each factor by that of $N_i$ in turn. The unreplaced and replaced factors outside the current coordinate include at least $n/2-1$ whose moduli satisfy the preceding bound. Taylor expansion at the current coordinate, using equal means and variances and $\mathbb E N_i^4=3(\mathbb E E_i^2)^2\le3\mathbb E E_i^4$, gives
$$
\left|\prod_{i\in S}\mathbb E e^{itE_i}-e^{-\sigma_\theta^2t^2/2}\right|
 \le C_{P,A} e^{-c'nt^2}\big(n|t|^3+n\ln^2 n\,|t|^4\big)
 \qquad(|t|\le t_0).
$$
Apply Esseen's smoothing inequality [5] with cutoff $t_0$ in the unnormalized scale. The Gaussian density supremum is $O_P(n^{-1/2})$. The integral of the displayed bound divided by $|t|$ is $O_{P,A}(n^{-1/2}+n^{-1}\ln^2 n)$, by rescaling $t$ by $\sqrt n$. Thus the standardized CDF error in this branch is uniformly $O_{P,A}(n^{-1/2})$.

### Quantile and code-size converse

Set $a_*=nC+z\sqrt{nV}$. In the branch $\sigma_0^2\le2nV$, if $z\Delta\le0$, use $\theta=0$ to obtain $\mu_0+z\sigma_0\le a_*+O_P(n^{-1})$. If $z\Delta>0$, use $\theta=\operatorname{sgn}(\Delta)A/\sqrt n$. By (6) and the lower bounds on the standard deviations, $z(\sigma_\theta-\sigma_0)\le O_{P,A,z}(1)$. Since $|\sigma_0-\sqrt{nV}|\le\sqrt n|\Delta|/\sqrt V$, (4) gives $\mu_\theta+z\sigma_\theta\le a_*+O_{P,A,z}(1)$. Also $\sigma_\theta=O_{P,A}(\sqrt n)$ throughout this branch. Thus for $a=a_*+K_0$ with a sufficiently large fixed $K_0$, the probability that $U_\theta\le a-\ln3$ is at least $\varepsilon+c/\sqrt n$, for some $c>0$. The constant displacement from the mean-plus-$z$-standard-deviation point raises the normal CDF by a multiple of $1/\sqrt n$ that can be made larger than the CDF error.

If $\sigma_0^2>2nV$, then $\Delta>V$. For $z<0$, take $\theta=0$; the standardized threshold $(a-\ln3-\mu_0)/\sigma_0$ is at least $z/\sqrt 2-o(1)>z$ for all large $n$. For $z\ge0$, take $\theta=A/\sqrt n$. Equations (4), (6) and $A>|z|/\sqrt V+1$ yield $\mu_\theta+z\sigma_\theta\le a_*-\sqrt n\Delta+O_{P,A,z}(1)$. The ratio $\sqrt n\Delta/\sigma_\theta$ is bounded away from zero, since $\sigma_\theta^2=O_{P,A}(n(V+\Delta))$ and $\Delta>V$. Both cases give a strictly positive uniform margin above $\varepsilon$ by the ordinary Berry–Esseen bound.

Therefore every codeword in the ball satisfies $W_{x^n}\{\ln(dW_{x^n}/dQ_n)\le a\}\ge\varepsilon+c/\sqrt n$ for all large $n$, with a common $Q_n$. On the decoding region of a message the probability of this event is at most $e^a$ times the region's $Q_n$-probability. Outside it the event costs at most the error probability of the message. Sum over disjoint decoding regions and divide by $M$, giving $c/\sqrt n\le e^a/M$ for any code with average error at most $\varepsilon$. This proves the upper bound.

### Achievability

Draw codewords from an i.i.d. $N(0,P)$ vector $G$ conditioned on the event $\mathcal E=\{nP-\eta\le\|G\|^2\le nP\}$, for $0<\eta\le1$. Write $q=\mathbb P(\mathcal E)$; the gamma density and Stirling's formula give $q\asymp_P\eta/\sqrt n$ uniformly in $\eta$ for large $n$. For an input $g$, write $I(g;y)=\ln(dW_{g}/dR^{\otimes n})(y)$, where $W_g$ is the product channel row. For received output $y$ with active set $J_y$ of size $k$, this score equals
$$
I(g;y)=\frac{k}{2}\ln s+\sum_{i\in J_y}\frac{y_i^2}{2s}
                      -\frac12\sum_{i\in J_y}(y_i-g_i)^2.
\tag{9}
$$
Under the *unconditioned* Gaussian prior, Bayes' formula multiplies the prior by $e^{I(g;y)}$ to obtain the posterior given $y$. That posterior has independent coordinates $N(Py_i/s,P/s)$ at active locations and $N(0,P)$ at erasures. Thus for an independent competitor $\bar X$ drawn from the conditioned prior, and any threshold $l$,
$$
\mathbb P\{I(\bar X;y)\ge l\}
 =q^{-1}\mathbb E_{G\mid y}[e^{-I(G;y)}\mathbf 1_{\mathcal E}\mathbf 1_{\{I(G;y)\ge l\}}].
\tag{10}
$$

For $n/4\le k\le 3n/4$, the posterior energy on the erased coordinates has density bounded by $C_P/\sqrt n$. It is independent of the active coordinates, so given those coordinates the indicator of the energy annulus has posterior mean at most $C_P\eta/\sqrt n$. Also the posterior law of $I(G;y)$ has a density bounded by $C_P/\sqrt n$, uniformly in the active received values. Indeed $(G_i-y_i)_{i\in J_y}$ is Gaussian with covariance $(P/s)I_k$. Rotate its mean to the first coordinate. The squared norm is the sum of one independent nonnegative random variable and $(P/s)\chi^2_{k-1}$. A gamma density with shape $d/2$ and fixed scale has supremum $O(d^{-1/2})$ by Stirling's formula at its mode for $d\ge3$. Convolution with a probability law preserves the upper bound, and the factor $1/2$ in (9) costs just a constant. Using both density bounds in (10) and integrating $e^{-u}$ over $u\ge l$ gives
$$
\mathbb P\{I(\bar X;y)\ge l\}\le C_P n^{-1/2} e^{-l}
  \qquad (n/4\le k\le3n/4).
\tag{11}
$$
The cancellation of $\eta$ makes this bound uniform as the annulus shrinks.

For the transmitted pair $(X,Y)$ from the conditioned prior, let $T=I(X;Y)$. We need the uniform estimate
$$
\sup_{t\in\mathbb R}
\left|\mathbb P(T\le t)-\Phi\left(\frac{t-nC}{\sqrt{nV}}\right)\right|
\le C_P n^{-1/2}.
\tag{12}
$$
For completeness, conditional on $X=x$ the mean differs from $nC$ by at most $b$, and the variance is $\sum_i v(x_i)\ge c_P n$. The conditional third absolute moments sum to $O_P(n+\sum_i |x_i|^6)$. By independence of direction and radius, $X=rZ^n/\|Z^n\|$ with independent radius $r$ of squared size in $[nP-\eta,nP]$ and independent standard normal coordinates $Z_i$. With $S_j=n^{-1}\sum_i Z_i^j$, the empirical fourth and sixth moments are $(r^2/n)^2 S_4/S_2^2$ and $(r^2/n)^3 S_6/S_2^3$. On $S_2\ge1/2$, $|S_4/S_2^2-3|\le 4|S_4-3|+C|S_2-1|$, and $S_6/S_2^3\le8S_6$. On the complementary event the ratios are bounded by $n,n^2$, respectively, and the event has exponentially small probability by the chi-square Chernoff bound. Hence $\mathbb E|n^{-1}\sum_i X_i^4-3P^2|=O_P(n^{-1/2})$ and $\mathbb E\sum_i|X_i|^6=O_P(n)$, uniformly in $\eta$. Averaged Berry–Esseen yields (12), using (1) to replace the conditional variance per coordinate by $V$ with mean absolute error $O_P(n^{-1/2})$. The change in the Gaussian CDF is uniform in $t$ because the derivatives with respect to standardized mean and variance per coordinate are bounded when variance per coordinate is bounded below. These derivative bounds use $\sup_u \phi(u)<\infty$ and $\sup_u |u|\phi(u)<\infty$, where $\phi$ is the standard normal density.

Decode by maximizing $I(x;y)$ with a fixed tie rule, which gives a measurable maximum-likelihood decoder. Conditional on the true pair, the union bound capped at one bounds the ensemble-average error [4]. Outside the range $n/4\le k\le3n/4$, the probability is exponentially small by the binomial Chernoff bound. Inside the range, (11) yields
$$
\mathbb E P_e\le e^{-c n}+\mathbb P(T\le a)
                 +\mathbb E[e^{a-T}\mathbf 1_{\{T>a\}}],
\qquad a=\ln M-\tfrac12\ln n+\ln C_P .
$$
By (12), every interval of length one has probability at most $C'_P/\sqrt n$. Partition the last expectation into intervals $(a+j,a+j+1]$ for integers $j\ge0$ and sum the geometric weights $e^{-j}$. Taking $M=\lfloor e^{a_*+\frac12\ln n-K_1}\rfloor$ with sufficiently large fixed $K_1$ lowers the normal CDF at $a$ by enough to give error at most $\varepsilon$, since $\phi(z)>0$. The bound holds uniformly in $0<\eta\le1$. Some deterministic code realizes the ensemble-average error bound.

For the exact energy constraint, at each fixed sufficiently large $n$ keep this same $M$ and send $\eta$ to zero through a sequence. The tuples of codewords have a convergent subsequence by compactness of the product of power balls. All of the limiting words have energy $nP$. For each fixed erasure pattern, translated Gaussian channel rows are continuous in total variation in the active input vector. The finite mixture over patterns preserves that continuity. The success probability for any decoder varies by at most the average total variation change of the rows, uniformly in the decoder. Since the maximum-likelihood decoder attains the optimal success probability, the limiting codebook still meets the error bound. This completes the lower bound with exact energy and proves Claim 1.

## Verification

The result is an analytic proof under average error. Its converse also bounds maximal-error code sizes. The achievability argument uses ensemble-average error and gives no corresponding sharp third-order maximal-error lower bound.

The prior attempts consulted were [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md), [2026-12-02-codex-cat.md](2026-12-02-codex-cat.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-02-codex-solve-wave2.md](2026-12-02-codex-solve-wave2.md), and [2026-12-03-codex-attack-gaussian-erasure.md](2026-12-03-codex-attack-gaussian-erasure.md). Polyanskiy–Verdú [1, (27), (30)] already give the dispersion expression, while the argument after (65) leaves the final unrestricted converse step open. Collins–Polyanskiy [2, Theorem 1 and Remark 1] give a converse with a peak restriction. Tan–Tomamichel [6, Theorem 1 and Section IV] give the same logarithmic coefficient for ordinary AWGN by a different conditional density bound that uses the angle on a full sphere. Mahmood [7] studies Gaussian source coding over block erasures with a joint excess-distortion criterion. The searches “Gaussian erasure channel block power third order dispersion,” “coherent fading channel third order shell code Gaussian erasure,” and “fast fading third order term 1/2 log n short term power” did not locate the sharp logarithmic term for the present channel.

In the frozen error range, the expansion gives the limiting normalized backoff $\sqrt V>\sqrt{V_{\rm cat}(P)}$, so the mathematical disagreement with the frozen formula persists. The operational argument has no kernel verification and awaits independent review.

Lean checked the cubic expansion before taking expectations in (7), the Gaussian posterior completion of the square in (10), and the wide Gaussian likelihood cap used in (3). The following standalone algebra check can be run with `lake env lean` in the repository's Lean environment. Its axiom guard passed. The catalog, frozen statement lock, and site build also passed.

```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

theorem fairErasureCubic (m B : ℝ) :
    ((-m / 2) ^ 3 + (m / 2 + B) ^ 3) / 2 =
      3 * m ^ 2 * B / 8 + 3 * m * B ^ 2 / 4 + B ^ 3 / 2 := by
  ring

theorem gaussianPosteriorSquare (P g y : ℝ) (hP : P ≠ 0) (hs : 1 + P ≠ 0) :
    -g ^ 2 / (2 * P) - (y - g) ^ 2 / 2 =
      -(g - P * y / (1 + P)) ^ 2 / (2 * (P / (1 + P))) -
        y ^ 2 / (2 * (1 + P)) := by
  field_simp
  ring

theorem wideGaussianSquare (v x w : ℝ) (hv : v ≠ 0) (hd : v - 1 ≠ 0) :
    (x + w) ^ 2 / (2 * v) - w ^ 2 / 2 =
      x ^ 2 / (2 * (v - 1)) - (v - 1) / (2 * v) * (w - x / (v - 1)) ^ 2 := by
  field_simp
  ring

run_cmd do
  for decl in [``fairErasureCubic, ``gaussianPosteriorSquare, ``wideGaussianSquare] do
    let axioms ← Lean.collectAxioms decl
    unless (axioms.filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a).isEmpty do
      throwError "{decl} depends on disallowed axioms: {axioms}"
```

## Dead ends

For a direct kernel disproof, the strict variance gap and finite-code testing argument already have Lean support. The remaining step is a uniform lower tail for power-constrained likelihoods. I checked the existing Berry–Esseen interface in `ActiveTestingSwitchingDualitySupport/BerryEsseen.lean`, which takes an i.i.d. theorem as a hypothesis. The truncated likelihood array here has coordinate-dependent inputs and needs an independent, nonidentically distributed argument as well as the reference-measure construction. A fixed-$P,\varepsilon$ formal disproof would need only a weak normal limit and a strict constant tail gap, as described in the December 3 attempt. I left the frozen statement and its formal status alone.

The absolute-third-moment estimate alone incurs a logarithmic error in the rate. A word with order $n/(\ln n)^2$ coordinates of squared size $\ln n$ can have average fourth moment bounded while its average sixth moment grows logarithmically. The cancellation in (7) addresses exactly this obstruction for fair erasures. With activity probability $p\ne1/2$, the centered indicator instead contributes $p(1-p)(1-2p)m(x)^3$, so (8) does not follow from the same fourth-moment bound.

## References

- [1] Y. Polyanskiy and S. Verdú, “Scalar coherent fading channel: dispersion analysis,” Proc. IEEE ISIT, pp. 2959–2963, 2011. [Author copy](https://people.lids.mit.edu/yp/homepage/data/fading.pdf).
- [2] A. Collins and Y. Polyanskiy, “Coherent multiple-antenna block-fading channels at finite blocklength,” IEEE Trans. Inf. Theory, vol. 65, no. 1, pp. 380–405, 2019. [Author copy](https://people.lids.mit.edu/yp/homepage/data/mimobf_journal.pdf).
- [3] Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, §22.5, p. 437 of the August 2024 draft, for the unconstrained dispersion question. [Author-hosted draft](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=462).
- [4] Y. Polyanskiy, H. V. Poor, and S. Verdú, “Channel coding rate in the finite blocklength regime,” IEEE Trans. Inf. Theory, vol. 56, no. 5, pp. 2307–2359, 2010, Theorem 16. [Journal copy](https://www.mit.edu/~medard/Itpaperaward/Channel%20Coding%20Rate.pdf).
- [5] C.-G. Esseen, “Fourier analysis of distribution functions. A mathematical study of the Laplace–Gaussian law,” Acta Math., vol. 77, pp. 1–125, 1945. [Published paper](https://doi.org/10.1007/BF02392223).
- [6] V. Y. F. Tan and M. Tomamichel, “The third-order term in the normal approximation for the AWGN channel,” IEEE Trans. Inf. Theory, vol. 61, no. 5, pp. 2430–2438, 2015. [Author preprint](https://arxiv.org/abs/1311.2337).
- [7] A. Mahmood, “Joint source-channel coding of Gaussian sources over block erasure channels: nonasymptotic bounds and channel-uniform normal approximations,” arXiv:2609.38725v2, 2026. [Preprint](https://arxiv.org/abs/2609.38725v2).
