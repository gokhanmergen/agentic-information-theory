---
problem: conditional-entropy-power-conjecture
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For each non-Gaussian common summand, the strong entropy power inequality holds
when both outer summands are Gaussian and either outer covariance is sufficiently
small in operator norm. The same radius works for every covariance of the other
outer summand. The common summand can have infinite Fisher information.
Separately, sufficiently large Gaussian smoothing of the common summand gives the
strong inequality under finite second moments whenever the covariance coefficient
strictly exceeds the product of the two outer entropy powers. This covers arbitrary
finite-entropy outer laws of finite variance if either outer law is non-Gaussian.

## Approach

I tried to prove the whole Gaussian-outer case by following one Gaussian covariance
ray with the other covariance fixed. Factoring the Fisher-information loss as a
product of the endpoint Fisher matrices and their inverse difference gives a sharp
bound at the origin. Integrating before bounding the Fisher information by its
endpoint value gives a neighborhood that is uniform over the other covariance. For general outer laws I used conditional
mutual information to isolate the cancellation between the four smoothed entropies.
This allows the large-smoothing proof to use second moments of the outer laws directly.

## Claims

Write $G_A$ for an independent centered Gaussian of covariance $A$,
$n(U)=N(U)$ in the catalog normalization, and
$$
L(X,Y,W)=n(X+W)n(Y+W)-n(X+Y+W)n(W).
$$
All laws used in entropy powers have finite differential entropy and second moments.

1. **[proved]** For every non-Gaussian $W$ there exists a radius $\delta(W)>0$
   such that the strict strong EPI holds for $X=G_A$, $Y=G_B$ whenever $A\succ0$
   and $0\prec B\preceq\delta(W)I$. The radius depends only on $W$. For a fixed
   $A,B\succ0$ and finite Fisher matrix $J(W)$, put
   $p(U)=n(U)(\det J(U))^{1/d}$. Then
   $$
   \lim_{t\downarrow0}\frac{L(G_A,G_{tB},W)}{t(\det A\det B)^{1/d}}
   \ \ge\ p(W)p(W+G_A)\ \ge\ 1.
   $$
   The limit is $+\infty$ when $W$ has infinite Fisher information. With finite
   Fisher information the infimum of the limit over $B\succ0$ is exactly
   $n(W)n(W+G_A)\det(J(W)-J(W+G_A))^{1/d}/(\det A)^{1/d}$.
   For Gaussian $W$, this infimum is one.
2. **[proved]** Let $X,Y,W_0$ be independent with finite second moments. Let $X,Y$
   have finite differential entropy. The base law $W_0$ can be singular. For
   $\Gamma\succ0$, put $W_t=W_0+G_{t\Gamma}$, and write $\Sigma_X,\Sigma_Y$ for the
   outer covariances. Then
   $$
   \liminf_{t\to\infty}L(X,Y,W_t)
   \ \ge\ \frac{(\det\Gamma)^{2/d}}{d}
     \operatorname{Tr}(\Gamma^{-1}\Sigma_X\Gamma^{-1}\Sigma_Y)
   \ \ge\ n(X)n(Y). \tag{1}
   $$
   The first lower bound is attained as a limit for Gaussian $X,Y,W_0$.
   The second comparison is strict if either outer law is non-Gaussian, or if
   the product of the two whitened covariances is nonscalar. In either case the
   frozen inequality holds strictly for all sufficiently large $t$.

## Details

### 1. The anisotropic Fisher boundary

For finite Fisher information, use the weak score of the density. Finite second
moments and the matrix Cramér–Rao inequality give $J(U)\succ0$. The scalar sharp
Stam inequality applied to $J(U)^{1/2}U$ gives $p(U)\ge1$, with equality precisely
for Gaussians. The transformed Fisher matrix is the identity, and the transformed
entropy power is $n(U)(\det J(U))^{1/d}$.

Let $J_0=J(W)$ and $J_A=J(W+G_A)$. The matrix convolution Fisher inequality gives
$R=J_A^{-1}-J_0^{-1}\succeq A$. In particular $J_0-J_A\succ0$. The exact matrix
identity $J_0-J_A=J_0 R J_A$ gives
$$
n(W)n(W+G_A)\det(J_0-J_A)^{1/d}
   =p(W)p(W+G_A)(\det R)^{1/d}
   \ \ge\ p(W)p(W+G_A)(\det A)^{1/d}. \tag{2}
$$
The factors in the identity need not commute. Determinant monotonicity applies
to the symmetric positive-definite comparison $R\succeq A$.

De Bruijn's identity along a Gaussian ray reads
$$
\frac{d}{dt}n(U+G_{tB})=\frac{n(U+G_{tB})}{d}
                        \operatorname{Tr}(B J(U+G_{tB})).
$$
The formula holds from the right at $t=0$, with an extended value if needed.
Indeed, entropy converges to $h(U)$ as $t\downarrow0$ by monotonicity under
independent convolution and upper semicontinuity under convergence of the second
moment and weak convergence. The latter follows by expressing entropy using KL
to a fixed standard Gaussian. The directional Fisher trace under smoothing
converges to its initial value by lower semicontinuity and score contraction.
For lower semicontinuity one can use the variational expression for
$\operatorname{Tr}(BJ(U))$ as the supremum of
$\int(2\operatorname{div}(B^{1/2}v)-|v|^2)\,dP_U$ over smooth compactly supported
vector fields $v$. Score contraction for finite Fisher information follows from
the conditional-expectation formula for the convolved score. Integrating the
positive-time de Bruijn identity and taking the right difference quotient gives
the derivative formula, including $+\infty$. For $B\succ0$, infinite Fisher
information implies that the initial $B$-trace is infinite.

Differentiate $L(G_A,G_{tB},W)$ at zero. It is zero at zero by continuity, and
its right derivative for finite Fisher information is
$$
\frac{n(W)n(W+G_A)}{d}\operatorname{Tr}(B(J_0-J_A)).
$$
AM–GM on $B^{1/2}(J_0-J_A)B^{1/2}$ and (2) give Claim 1. The trace-to-determinant
bound is exact when $B$ is proportional to $(J_0-J_A)^{-1}$. For Gaussian $W$,
$R=A$ and both $p$ factors equal one. For non-Gaussian $W$ with finite Fisher
information, $p(W)>1$. If $W$ has infinite Fisher information, the derivative of
$n(W+G_{tB})$ is infinite, whereas the other differentiated term starts from
$W+G_A$, whose Fisher matrix is at most $A^{-1}$ by the Gaussian score formula.
Thus in both non-Gaussian cases the slope eventually exceeds
$(\det A\det B)^{1/d}$.

The same argument with $W$ replaced by $W+G_{sB}$ at each $s>0$ gives a
finite-scale bound. Set $u_s=n(W+G_{sB})$, $v_s=n(W+G_{A+sB})$,
$a=(\det A)^{1/d}$, $b=(\det B)^{1/d}$. Differentiating $v_s/u_s$, using
(2) and trace AM–GM, and integrating to $t$ gives
$$
 L(G_A,G_{tB},W)\ \ge\ ab\,u_0u_t
   \int_0^t\frac{p(W+G_{sB})p(W+G_{A+sB})}{u_s^2}\,ds. \tag{3}
$$
Integrate first from $\eta>0$ and then let $\eta\downarrow0$ using continuity
of the ratio and monotone convergence of the positive integral.

For $0<sle t$, Fisher information decreases under convolution, so
$J(W+G_{sB})succeq J(W+G_{tB})$. Also $u_sle u_t$ and
$p(W+G_{A+sB})ge1$. Thus $u_t$ times the integrand in (3) is bounded below by
$(det J(W+G_{tB}))^{1/d}$. In particular, taking $t=1$ and using symmetry gives
the finite-scale estimate
$$
rac{L(G_A,G_B,W)}{(det Adet B)^{1/d}}
  ge n(W)max!left{(det J(W+G_A))^{1/d},
                         (det J(W+G_B))^{1/d}
ight}.
$$
If $Bpreceqdelta I$, its contribution to the maximum is at least
$(det J(W+G_{delta I}))^{1/d}$. As $deltadownarrow0$, the product of this
quantity with $n(W)$ tends to $p(W)>1$ for non-Gaussian $W$ with finite Fisher
information. The convergence of the directional traces above gives matrix
convergence in this case. With infinite Fisher information, the trace tends to
infinity and all eigenvalues stay bounded away from zero by the Cramér–Rao
bound and the bounded covariance of $W+G_{delta I}$. The determinant then
tends to infinity. This proves that a single sufficiently small $delta(W)$ works
for every positive-definite $A$ and every $0prec Bpreceqdelta(W)I$.

### 2. Large smoothing with only second moments

Whiten $\Gamma$ to the identity. A common invertible linear map $M$ multiplies
$L$ by $|\det M|^{4/d}$, so reversing this change of variables gives the coefficient
in (1). Write $Z\sim\mathcal N(0,I)$, $\epsilon=t^{-1/2}$ and
$V_\epsilon=Z+\epsilon(W_0+X+Y)$. For arbitrary independent inputs of finite
second moment we prove the stronger information estimate
$$
\liminf_{\epsilon\downarrow0}\epsilon^{-4}
      I(X;Y\mid V_\epsilon)\ \ge\ \tfrac12\operatorname{Tr}(\Sigma_X\Sigma_Y).
\tag{4}
$$
No moment assumption on $W_0$ is needed for (4).

First suppose $X,Y$ are bounded and centered. Let $f_\epsilon$ be the density of
$Z+\epsilon W_0$ and $\varphi$ the standard Gaussian density. Each of the first
three derivatives, and the density itself, converge uniformly on compact sets
to the corresponding derivatives of $\varphi$. In fact each is an expectation
of Gaussian derivatives translated by $\epsilon W_0$. Boundedness and uniform
continuity of the Gaussian derivatives and dominated convergence give uniform
convergence even on all of $\mathbb R^d$. In particular the density is bounded
away from zero on any given compact for small $\epsilon$.

At observation $v$, use $P_X\otimes P_Y$ as reference measure. Put
$$
 g(x,y)=\frac{f_\epsilon(v-\epsilon(x+y))}{f_\epsilon(v)},\qquad
 g_X(x)=\mathbb E_Y g(x,Y),\quad
 g_Y(y)=\mathbb E_X g(X,y),\quad m=\mathbb E g(X,Y).
$$
The posterior joint density is $g/m$, and the product of the posterior marginal
densities is $q=g_Xg_Y/m^2$. Define $r=gm/(g_Xg_Y)$, their density ratio.
Uniformly for $v$ in a compact and for bounded $x,y$, Taylor expansion gives
$$
g(x,y)=1-\epsilon s^{\mathsf T}(x+y)
   +\tfrac12\epsilon^2 (x+y)^{\mathsf T}T(x+y)+O(\epsilon^3),
\qquad s=\frac{\nabla f_\epsilon}{f_\epsilon}(v),\quad
T=\frac{\nabla^2f_\epsilon}{f_\epsilon}(v).
$$
The linear terms cancel in $gm-g_Xg_Y$. At second order the terms involving
only one input also cancel, because $X,Y$ are centered; the joint term is
$x^{\mathsf T}(T-ss^{\mathsf T})y$. The denominator of $r$ tends uniformly to one.
The matrix $T-ss^{\mathsf T}$ tends to $-I$ on compact observation sets. Consequently
$$
\frac{r-1}{\epsilon^2}\to -x^{\mathsf T}y,\qquad q\to1
$$
uniformly there. The posterior KL is $\int q(r\ln r-r+1)\,d(P_X\otimes P_Y)$.
Uniform Taylor expansion therefore gives the posterior KL divided by
$\epsilon^4$ tending to $\tfrac12\mathbb E(X^{\mathsf T}Y)^2$. The output density
also tends uniformly on compact sets to $\varphi$. Restrict the conditional
mutual information integral to an arbitrary compact observation ball, using
nonnegativity of KL outside. Integration on the ball followed by exhaustion
of $\mathbb R^d$ gives (4) for bounded inputs. Translating $X,Y$ merely translates
the observation and permits arbitrary means.

For general $X,Y$, use the two binary labels $E_X=\mathbf 1_{\{|X|\le M\}}$ and
$E_Y=\mathbf 1_{\{|Y|\le M\}}$. Expanding $I((X,E_X);(Y,E_Y)\mid V_\epsilon)$
by the chain rule leaves the nonnegative term
$I(X;Y\mid V_\epsilon,E_X,E_Y)$, which is at least the conditional information
on the joint truncation event times its probability. Conditional on that event,
the two truncated laws are independent, and $W_0,Z$ keep their original laws
and independence. Apply the bounded-input result for each fixed large $M$.
As $M\to\infty$ the event probability tends to one and both truncated covariance
matrices converge by the second moment assumption. This proves (4).

Now use the entropy identity
$$
I(X;Y\mid V_\epsilon)
 = h(X+W_t)+h(Y+W_t)-h(X+Y+W_t)-h(W_t).
$$
Indeed, independence gives
$I(X;Y\mid X+Y+W_t)=I(X;X+Y+W_t\mid Y)-I(X;X+Y+W_t)$,
and scaling the observation does not change conditional mutual information.
The entropies are finite by Gaussian smoothing and finite second moments. For
each finite-second-moment random vector $U$, independent of $Z$,
$$
1\le n(Z+t^{-1/2}U)\le (\det(I+t^{-1}\operatorname{Cov}U))^{1/d}\longrightarrow1,
$$
by monotonicity under independent addition and Gaussian maximum entropy.
In particular $n(W_t)n(X+Y+W_t)/t^2\to1$. The identity above writes $L$ as
$n(W_t)n(X+Y+W_t)(\exp(2I(X;Y\mid V_\epsilon)/d)-1)$. Use $e^u-1\ge u$ and (4).
For the last comparison in (1), use AM–GM on the eigenvalues of the product of
the whitened covariances (similar to a positive-definite symmetric matrix),
then Gaussian maximum entropy for each outer law. The covariances are
positive definite because the outer laws have densities.

For sharpness of the first bound, take Gaussian laws and $\Gamma=I$. For any
fixed covariance offset $K$, the expansion
$$
\log\det(tI+K)=d\ln t+t^{-1}\operatorname{Tr}K
                -\tfrac12t^{-2}\operatorname{Tr}(K^2)+O(t^{-3})
$$
shows the four-term entropy difference is
$\operatorname{Tr}(\Sigma_X\Sigma_Y)/(2t^2)+O(t^{-3})$.
This yields the asserted limit in (1) and transforms back to arbitrary $\Gamma$.
As an example beyond the fourth-moment regime, a scalar Student $t$ law with
three degrees of freedom and an independent nondegenerate Gaussian give strict
eventual positivity. The Student law has finite entropy and variance, infinite
fourth moment, and entropy power strictly below its variance.

## Verification

The proofs are analytic. The companion
[exact-rational check](code/check_fisher_and_posterior.py) checks the determinant
factorization on noncommuting matrices and the second-order posterior coefficient
on discrete product laws. It passes 2,920 matrix cases and 13,824 coefficient
comparisons when run with

```sh
python3 attempts/conditional-entropy-power-conjecture/code/check_fisher_and_posterior.py
```

These checks corroborate the algebra in (2) and (4). The limit and eventual
strictness follow from the proofs.

The results cover subcases of the frozen statement. No formal resolution is
claimed. The general independent additive case remains open, as does the
all-scale Gaussian-outer case with arbitrary non-proportional covariances.

## Dead ends

The sharp first-order lower bound cannot simply be integrated after replacing the
matrix trace bound by its determinant and the inverse Fisher increment by $A$.
For example, let $W=G_I$, $A=B=\operatorname{diag}(1,4)$ in dimension two.
In (3) the $p$ factors are one, and
$u_s=\sqrt{(1+s)(1+4s)}$ is strictly concave. Its graph lies above the chord
from $0$ to $t$, so $\int_0^t u_s^{-2}\,ds<t/(u_0u_t)$ for every $t>0$.
The lower bound in (3) falls short of $abt$ even though this triple is within
the known proportional case. A proof by integration would need to use the
anisotropic trace term or a stronger bound.

I also tried to compare the four large-noise entropy powers through their
separate Gaussian entropy deficits. This repeats the fourth-moment obstruction
recorded in the December 5 attempt. The proof of (4) needs only a lower limit
and can discard the contribution of tail events before expanding. It gives no
upper limit for general finite-second-moment inputs and no sign conclusion when
the covariance and entropy comparisons in (1) are both tight.

## References and novelty check

- T. A. Courtade, “A strong entropy power inequality,” *IEEE Trans. Inf. Theory*,
  64(4), 2173–2192, 2018. Theorem 3 and (10)–(12).
  [Published author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/Courtade_StrongEPI_2018.pdf).
- R. Zamir, “A proof of the Fisher information inequality via a data processing
  argument,” *IEEE Trans. Inf. Theory*, 44(3), 1246–1250, 1998.
  [Published issue copy](https://web.ntpu.edu.tw/~yshan/it982_performance.pdf#page=14).
- M. Madiman, “On the entropy of sums,” *Proc. IEEE Inf. Theory Workshop*,
  303–307, 2008. Theorem I gives entropy submodularity.
  [Published author copy](https://www.stat.yale.edu/~mm888/Pubs/2008/ITW-sums08.pdf).
- T. A. Courtade, G. Han, and Y. Wu, “A counterexample to the vector generalization
  of Costa’s entropy power inequality, and partial resolution,” *IEEE Trans. Inf.
  Theory*, 64(7), 5453–5454, 2018. Theorem 1 treats one intermediate covariance.
  [Published author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeHanWu_May2018.pdf).
- V. V. Prelov and S. Verdú, “Second-order asymptotics of mutual information,”
  *IEEE Trans. Inf. Theory*, 50(8), 1567–1580, 2004.
  [Journal abstract](https://doi.org/10.1109/TIT.2004.831784). This is related
  low-SNR work on input-output mutual information. Equation (4) uses a posterior
  dependence lower bound independently of their expansion.

I checked all earlier attempt notes in this directory and searched for “strong
entropy power inequality Gaussian outer summands anisotropic Fisher determinant,”
“Courtade unconstrained common summand Gaussian smoothing,” and “conditional mutual
information low SNR independent Gaussian sums second order finite second moment.”
I found neither the explicit boundary bound (2) in this setting nor the
second-moment conditional argument (4) in these results. I make no novelty claim
for the two Fisher inequalities or the entropy submodularity identity.

The boundary criterion in
`2026-12-05-gemini-4-neon-equality-manifold-and-smoothing.md` and
`2026-12-07-claude-opus-5-5-gaussian-outer-small-common.md` was necessary and had
been tested numerically for anisotropic Gaussian $X$. Claim 1 proves it whenever
$X$ is Gaussian, with a strict margin for non-Gaussian $W$. The finite-scale estimate gives a
small-covariance region for one Gaussian outer law, uniformly over the covariance
of the other. The result of `2026-12-03-codex-attack-conditional-epi.md` shrinks both
outer laws with smooth mixture hypotheses. Claim 2 weakens the fourth moments in the December 5
one-sided smoothing result to second moments for the lower bound and eventual
strictness. It also permits a singular base $W_0$ and anisotropic smoothing.
