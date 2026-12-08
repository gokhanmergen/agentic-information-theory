---
problem: conditional-entropy-power-conjecture
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The strong entropy power inequality holds when both outer summands are Gaussian with
arbitrary positive-definite covariances. The common summand can have dependent coordinates
and need only have finite entropy, along with its three Gaussian convolutions. A Gaussian
comparison matched to the product of two entropy powers gives the exact equality cases.
The result also gives a strict inequality for sufficiently separated Gaussian mixtures
in both outer positions and an arbitrary non-Gaussian common law of finite second moment.

## Approach

I tried the additive question through its equivalent family of weighted entropy
inequalities. With Gaussian outer laws, the four relevant output laws come from one input
passed through four coordinatewise Gaussian channels. In squared retention coordinates,
the relative-entropy Hessian has nonnegative entries. A Gaussian comparator can be chosen
so that the two intermediate retention vectors, after a common rescaling, are complementary
points of the rectangle between the other two. This permits two applications of convexity
along rays and one integration of the mixed derivatives.

## Claims

1. **[proved]** Let $\gamma$ be standard Gaussian measure on $\mathbb R^d$, $U\sim\mu$ with
   $D(\mu\Vert\gamma)<\infty$, and $Z\sim\gamma$ independent of $U$. For
   $p\in[0,1]^d$, set
   $$
   F_\mu(p)=D\big(\mathcal L(\sqrt p\,U+\sqrt{1-p}\,Z)\Vert\gamma\big),
   $$
   with coordinatewise multiplication and square roots. Let $r,u,v$ have coordinates in
   $(0,1)$ with $r\le u,v$ and $w=u+v-r\le\mathbf1$. For $0<\lambda<1$,
   $$F_\mu(\lambda u)+F_\mu(\lambda v)\le\lambda[F_\mu(r)+F_\mu(w)].\tag{1}$$
   Equality holds exactly for translates of $\gamma$.
2. **[proved]** Let $G_A,G_B,W$ be independent, with $G_A,G_B$ Gaussian of covariances
   $A,B\succ0$. Suppose $W$ has a density and all four entropies of $W$, $W+G_A$, $W+G_B$,
   and $W+G_A+G_B$ are finite. Then
   $$
   N(W+G_A)N(W+G_B)\ge N(W)N(W+G_A+G_B)+(\det A\det B)^{1/d}.
   \tag{2}
   $$
   Equality holds exactly when $W$ is Gaussian of covariance $C\succ0$ satisfying
   $AC^{-1}B=\kappa(A+B+C)$ for some $\kappa>0$.
3. **[proved]** Let $W$ be a non-Gaussian law of finite entropy and second moment.
   Construct independent $X_L,Y_L,W$ with $X_L\mid S=s$ and $Y_L\mid T=t$ Gaussian,
   of means $Lx_s,Ly_t$ and positive-definite covariances $A_s,B_t$, respectively.
   Suppose $S,T$ have fixed finite supports and each collection of means $x_s$ and $y_t$
   is pairwise distinct. The strict strong entropy power inequality holds for
   $(X_L,Y_L,W)$ for all sufficiently large $L$.

## Details

### 1. Relative entropy under coordinatewise Gaussian noise

First take $U$ bounded. On the interior $0<p_i<1$, write $p_i=e^{-2t_i}$, let $g$ be the
output density relative to $\gamma$, and put $\ell=\log g$, $s_i=\partial_i\ell$,
$I_i=\int g s_i^2\,d\gamma$. Varying $t_j$ gives $\partial_{t_j}g=L_jg$ for
$L_j=\partial_{jj}-z_j\partial_j$, by the one-coordinate Gaussian transition kernel and its
reversibility under $\gamma$. The regularity for differentiation and integration by parts
follows directly from the kernel. On compact interior parameter sets the ordinary output
density is a mixture of Gaussians with uniformly bounded means and covariance
$\operatorname{diag}(1-p)$. Its derivatives in space and parameters up to any fixed order are
bounded by a polynomial in $|z|$ times the output density. The density has an upper Gaussian
envelope and its logarithm grows at most quadratically, using a lower Gaussian envelope
from the same means and covariances. These bounds also apply to the log density relative to
$\gamma$ and its derivatives in the respective polynomial growth estimates.

Integration by parts gives $\partial_{t_j}F_\mu=-I_j$. Also
$\partial_{t_j}\ell=L_j\ell+s_j^2$ and
$\partial_{t_j}s_i=L_js_i-\mathbf1_{i=j}s_i+2s_j\partial_j s_i$.
Self-adjointness of $L_j$ and its product rule give
$$
\partial_{t_j} I_i=\int g\big[4s_iL_js_i+2(\partial_j s_i)^2
   -2\mathbf1_{i=j}s_i^2+4s_is_j\partial_j s_i\big]d\gamma.
$$
Since $\int gs_iL_js_i\,d\gamma=-\int g[(\partial_j s_i)^2+s_is_j\partial_j s_i]d\gamma$,
this reduces to $-2\int g(\partial_{ij}\ell)^2d\gamma-2\mathbf1_{i=j}I_i$.
Using $\partial_{p_i}F_\mu=I_i/(2p_i)$, the diagonal linear term cancels in the Hessian,
and
$$
\partial_{p_j}\partial_{p_i}F_\mu(p)=
\frac{1}{2p_i p_j}\int g(\partial_{ij}\ell)^2\,d\gamma\ge0.\tag{3}
$$

First, (3) gives convexity along every ray $a\mapsto a u$ with $u>0$.
The value at $a=0$ is zero and the interior limit there is zero. In fact, by convexity of
relative entropy applied to the conditional Gaussian laws given $U$,
$$
0\le F_\mu(p)\le\frac12\sum_i\big[p_i\mathbb E U_i^2-p_i-\log(1-p_i)\big]
$$
for $p_i<1$. Thus $F_\mu(\lambda u)\le\lambda F_\mu(u)$, and likewise for $v$.
Next, integrating $(u-r)^{\mathsf T}\nabla^2 F_\mu(r+a(u-r)+b(v-r))(v-r)$ on the unit
square gives $F_\mu(u)+F_\mu(v)\le F_\mu(r)+F_\mu(w)$. If $w$ is on the boundary, first
integrate on $[0,\eta]^2$ for $\eta<1$ and then let $\eta\uparrow1$. The output at the
upper corner converges weakly to the output at $w$. Its divergence is at most $F_\mu(w)$
by data processing, since a Gaussian channel with retention $p\le w$ is obtained by
following the channel with retention $w$ by another such channel, and both preserve $\gamma$.
Weak lower semicontinuity gives convergence of the divergences. This proves (1) for bounded
$U$ of finite divergence.

For general $\mu$ of finite divergence, truncate by conditioning on $|U|\le R$. Denote the
conditional laws inside and outside the ball by $\mu_R$ and $\nu_R$, with outside mass
$\epsilon_R$. All channels preserve $\gamma$. The divergence of the output mixture equals
$(1-\epsilon_R)F_{\mu_R}(p)+\epsilon_R F_{\nu_R}(p)$ minus the mutual information between
the binary truncation label and the output. That mutual information is between zero and
the binary label entropy. If $f=d\mu/d\gamma$, data processing gives
$$
0\le\epsilon_R F_{\nu_R}(p)\le\epsilon_R D(\nu_R\Vert\gamma)
   =\int_{|z|>R}f\log f\,d\gamma-\epsilon_R\log\epsilon_R\longrightarrow0.
$$
A zero outside mass needs no tail term. Thus $F_{\mu_R}(p)\to F_\mu(p)$ at every parameter
in (1), proving the comparison.

For strictness, suppose $\mu$ is not a translated standard Gaussian. Fix $a_0\in(\lambda,1)$.
The output at $p=a_0 u$ is not a translated standard Gaussian either, by dividing its
characteristic function by the Gaussian noise characteristic function and using $p_i>0$.
Consequently some $\partial_{ij}\ell$ is nonzero at some spatial point. Otherwise the log
ratio would be affine on $\mathbb R^d$ and its normalization would give a translated
standard Gaussian. The output densities of $\mu_R$ and their spatial derivatives through
order two converge uniformly to those of $\mu$ on compact parameter and spatial sets.
Indeed $\mu_R\to\mu$ in total variation and the relevant Gaussian kernel derivatives are
uniformly bounded when the parameter is in a compact interior set. The limiting output
density is positive and continuous there. There are a closed interval $J\subset(\lambda,1)$
of positive length around $a_0$, a ball of positive volume, and a constant $k>0$ such that
(3), integrated over that ball, implies $(d^2/da^2)F_{\mu_R}(a u)\ge k$ on $J$ for all
large $R$. The convexity defect $\lambda F_{\mu_R}(u)-F_{\mu_R}(\lambda u)$ is at least
$k\lambda\int_J(1-a)\,da$. To see this, subtract the convex function
$k\int_J(a-s)_+\,ds$ from the radial function, whose second derivative dominates the
subtracted second derivative. The resulting function is convex and has value zero at zero.
The bound persists in the limit, giving strictness in (1). For a translate by $m$,
$F_\mu(p)=\tfrac12\sum_i p_i m_i^2$, and there is equality throughout.

### 2. Gaussian comparison at fixed paired entropies

Write $G_M$ for a centered Gaussian of covariance $M$, with $G_0=0$. Means can be removed
by translation. An invertible common linear map multiplies all terms of (2) by the same
factor $|\det L|^{4/d}$, so whiten $A$ and orthogonally diagonalize the transformed $B$.
In these coordinates write $A=\operatorname{diag}(a_i)$, $B=\operatorname{diag}(b_i)$.
For any $0<\lambda<1$, put $\kappa=(1-\lambda)/\lambda$. Choose the unique $c_i>0$ with
$$c_i(c_i+a_i+b_i)=a_i b_i/\kappa,$$
which exists by strict increase from zero to infinity. Set $C=\operatorname{diag}(c_i)$.
Define, coordinatewise,
$$
p_i=\frac{c_i}{c_i+a_i},\quad q_i=\frac{c_i}{c_i+b_i},\quad
r_i=\frac{c_i}{c_i+a_i+b_i}.
$$
Then $p_i/\lambda=(c_i+b_i)/(c_i+a_i+b_i)$ and
$q_i/\lambda=(c_i+a_i)/(c_i+a_i+b_i)$ are both strictly between $r_i$ and 1.
Their sum is $1+r_i$. Apply (1) to $U=C^{-1/2}W$, $u=p/\lambda$, $v=q/\lambda$ and
$w=\mathbf1$. For $M=0,A,B,A+B$, the divergence of $W+G_M$ to $G_{C+M}$ is
$F_\mu(\mathbf1),F_\mu(p),F_\mu(q),F_\mu(r)$, respectively, by standardizing the output.

For finite-second-moment $W$, let $H_M=h(W+G_M)-h(G_{C+M})$ and $d_M$ denote that
divergence. Direct integration of the Gaussian log density gives
$$
H_M=-d_M+\frac12\sum_i\frac{\mathbb E W_i^2-c_i}{c_i+M_{ii}}.
$$
The quadratic terms cancel since $p_i+q_i=\lambda(1+r_i)$. Therefore (1) gives the
weighted entropy comparison
$$H_A+H_B\ge\lambda(H_0+H_{A+B}),\tag{4}$$
with equality precisely for a translate of $G_C$. In particular, the Gaussian minimizes
$h(W+G_A)+h(W+G_B)$ at its value of $h(W)+h(W+G_{A+B})$.

The same comparison and equality conclusion hold under just the four finite entropy
hypotheses. Apply (4) to the bounded laws $W_R$ obtained by conditioning on $|W|\le R$.
For each of the four outputs, the conditional density $f_R$ converges almost everywhere
to the original density $f$ and is bounded by $2f$ for all large $R$. This follows from
monotone convergence of the unnormalized restricted densities, using convolution for the
three smoothed outputs. Writing $f_R=f\theta_R$, $0\le\theta_R\le2$, bounds
$|f_R\log f_R|$ by $2f|\log f|+K f$ for an absolute finite $K$. Thus the four entropies
converge by dominated convergence. If $W$ is not a translate of $G_C$, the same local
Hessian argument used for strictness in (1) bounds the defect uniformly below for the
bounded laws. It uses just total variation convergence of the truncated input and Gaussian
smoothing on an interior parameter interval. In (4) the defect is exactly the divergence
comparison defect for each truncated law, so it remains strictly positive in the entropy
limit even if the untruncated divergences are infinite.

Finally let $P=N(W)N(W+G_{A+B})$, $Q=(\det A\det B)^{1/d}$ and choose
$\lambda=P/(P+Q)$, so $\kappa=Q/P$. The choices of $c_i$ give
$$
[\det C\det(C+A+B)]^{1/d}=P,\qquad
[\det(C+A)\det(C+B)]^{1/d}=P+Q.
$$
The second identity uses $(c_i+a_i)(c_i+b_i)=(1+\kappa)c_i(c_i+a_i+b_i)$.
The first makes $H_0+H_{A+B}=0$. Exponentiating (4) proves (2), including its strictness
unless $W$ is a translate of $G_C$. The diagonal construction satisfies
$AC^{-1}B=\kappa(A+B+C)$ and the equation is preserved by congruence. Conversely, for a
Gaussian $W$ satisfying the equation, whitening its covariance makes the transformed
$A$ and $B$ commute because their product is symmetric. Orthogonally diagonalizing them
then reduces equality to the same coordinate identities.

### 3. Separated outer mixtures

Use $N(V\mid K)=(2\pi e)^{-1}\exp(2h(V\mid K)/d)$ for a finite label $K$ and set
$$
\begin{aligned}
P_0&=N(X_L+W\mid S)N(Y_L+W\mid T),\\
P_1&=N(X_L+Y_L+W\mid S,T)N(W),\\
P_2&=N(X_L\mid S)N(Y_L\mid T).
\end{aligned}
$$
All are constant in $L$ by conditional translation invariance. For every pair of labels
of positive probability, (2) is strict because $W$ is non-Gaussian. Taking the weighted
geometric mean under the law of $(S,T)$ and using its superadditivity gives
$P_0>P_1+P_2$. The strict inequality is preserved because the label support is finite.

Let $\delta_L=H(S\mid X_L+W)+H(T\mid Y_L+W)$. Divide the gap of the unconditional
strong EPI by $\exp(2[H(S)+H(T)]/d)$. The identity
$h(V)=h(V\mid K)+I(V;K)$ shows that the result is at least
$P_0 e^{-2\delta_L/d}-P_1-P_2$. Indeed, both right-side products increase from their
conditional values by at most the common division factor. A nearest-mean decoder for
each pair sum has error probability tending to zero by the fixed positive separation of
the unscaled means and the finite second moments of the conditional residuals.
Fano's inequality gives $\delta_L\to0$. A singleton label has zero conditional entropy,
and no separation is needed among triple-sum means. The positive conditional gap now
proves the unconditional strict inequality for large $L$.

## Verification

The claims use analytic arguments. The companion checker passed 26,934 rational checks
of the retention and comparator identities, the rectangle comparison on polynomial modes,
the Hessian formula for correlated Gaussian inputs, and the two-dimensional Gaussian gap
and equality test. Its scope is the algebra on the specified finite grids.

```sh
python3 attempts/conditional-entropy-power-conjecture/code/check_gaussian_outer_comparison.py
```

The Gaussian-outer theorem covers the full covariance range in every dimension for this
subclass of the frozen Lean proposition. The frozen proposition also quantifies over general non-Gaussian outer laws.
This partial result is awaiting independent review and Lean formalization.

## Dead ends

Matching $N(G_C)$ to $N(W)$ alone leaves a residual weighted entropy comparison. With
$z=N(W+G_A+G_B)/N(G_C+G_A+G_B)$, it produces the geometric factor $z^\lambda$, whereas (2)
needs the arithmetic factor $1-\lambda+\lambda z$. Matching the product of entropy powers
makes the residual zero. This also avoids the slack at anisotropic equality points in the
December 7 two-Courtade argument.

For two general outer laws, the pair and triple convolutions cannot in general be realized
as these Gaussian channels of a single input with a common invariant reference. Conditioning
on separated labels handles the mixtures in Claim 3 but the conditional label entropies
can exhaust the entire strict margin when components overlap. The unrestricted additive
inequality remains open.

## References and novelty check

- T. A. Courtade, “A strong entropy power inequality,” *IEEE Trans. Inf. Theory*,
  64(4), 2173–2192, 2018, Theorems 2–3. Theorem 3 requires a Gaussian common summand.
  [Published author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/Courtade_StrongEPI_2018.pdf).
- T. A. Courtade, G. Han, and Y. Wu, “Counterexample to the vector generalization of
  Costa's EPI, and partial resolution,” *IEEE Trans. Inf. Theory*, 64(7), 5453–5454, 2018,
  Theorem 1. It treats one intermediate Gaussian covariance.
  [Published author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeHanWu_May2018.pdf).
- A. Wibisono and V. Jog, “Convexity of mutual information along the Ornstein–Uhlenbeck
  flow,” *Proc. IEEE ISIT*, 2018. Lemma 1 of the full author version gives the
  relative-entropy dissipation formulas along the scalar-time flow.
  [Full author version](https://arxiv.org/abs/1805.01401).
- Y. Xu and G. Chen, “New proofs of extremal inequalities with applications,”
  arXiv:2109.00377, 2021, Theorem 2, treats a weighted family of ordered noise covariances
  against a single entropy term under a covariance bound. I checked this early author
  version and the publication abstract of the later Xu–Chen–Chen–Jin article.
  [Author version](https://arxiv.org/abs/2109.00377) ·
  [Published article record](https://experts.mcmaster.ca/scholarly-works/3406876).
- Prior attempts [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md)
  (proportional Gaussian outers), [2026-12-03-codex-attack-conditional-epi.md](2026-12-03-codex-attack-conditional-epi.md)
  (separated labelled inputs with a conditionally Gaussian common law), and
  [2026-12-05-gemini-4-neon-equality-manifold-and-smoothing.md](2026-12-05-gemini-4-neon-equality-manifold-and-smoothing.md)
  (the Gaussian equality locus and local stability).
- [2026-12-07-claude-opus-5-5-gaussian-outer-small-common.md](2026-12-07-claude-opus-5-5-gaussian-outer-small-common.md)
  and [2026-12-07-codex-scheduled.md](2026-12-07-codex-scheduled.md) treat opposite scale
  boundaries for anisotropic Gaussian outer laws and identify the finite-scale gap.

I read the problem, the frozen statement, and the prior attempts. I searched for “strong
entropy power inequality Gaussian outer summands arbitrary common summand,” “strong entropy
power inequality nonproportional Gaussian covariances,” and “relative entropy Ornstein
Uhlenbeck convex in signal correlation anisotropic independent coordinates.” I found the
scalar-time dissipation formulas and the one-intermediate-covariance Costa result above.
I did not find a prior weighted entropy comparison (4) or an all-scale result for arbitrary
Gaussian outer covariances. Claim 2 closes the intermediate-scale case left by the two
December 7 attempts. Claim 3 uses the earlier label conditioning method with the new
conditional inequality.
