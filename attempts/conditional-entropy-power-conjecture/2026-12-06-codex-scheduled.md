---
problem: conditional-entropy-power-conjecture
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The independent additive strong entropy power inequality holds near a proportional Gaussian
covariance triple when the summed relative entropy to the moment-matched Gaussians is small
and the density ratios have a bounded finite $L^q$ norm. The gap controls the summed relative
entropy. As a consequence, sufficiently large proportional Gaussian noise makes the inequality
hold for every independent sub-Gaussian triple, including inputs whose density ratios to
their moment-matched Gaussians stay unbounded at every finite smoothing time.

## Approach

I tried to propagate the large-noise inequality back to the original inputs by applying
proportional Gaussian heat flow to all three summands. The raw gap can increase under this
flow, as the binary example below shows. I instead extended the earlier local estimate to
allow unbounded density ratios. Interpolation makes their large values negligible in the
sum densities after Gaussian conditional expectation, while those same values contribute
positively to the singleton relative entropies.

## Claims

1. **[proved]** Fix $d\ge1$ and $a_x,a_y,a_w>0$. There exist a neighborhood of the covariance
   triple $(a_xI,a_yI,a_wI)$ and a finite $q_0$ with the following property. For any
   $q>q_0$ and $M<\infty$, there are $\epsilon,\kappa>0$ such that for every independent
   triple with covariances in the neighborhood, write $\gamma_i$ for its moment-matched
   Gaussian laws and $r_i$ for its density ratios relative to $\gamma_i$. If
   $\|r_i\|_{L^q(\gamma_i)}\le M$ and $D=\sum_i D(P_i\|\gamma_i)\le\epsilon$, then
   $$
   \Delta\ \ge\ \Delta_G+\frac{\kappa}{d}D.
   $$
   Here $\Delta$ is the left side of the strong EPI minus the right side, and $\Delta_G$
   is the nonnegative gap for the independent reference Gaussians.
2. **[proved]** Let $U_x,U_y,U_w$ be independent vectors in $\mathbb R^d$ with
   $\mathbb E e^{\lambda_i|U_i|^2}<\infty$ for some $\lambda_i>0$ for each $i$.
   For any $a_i>0$ and $\Sigma\succ0$, put $X_i(t)=U_i+\sqrt t Z_i$, where
   $Z_i\sim\mathcal N(0,a_i\Sigma)$ are mutually independent and independent of the
   $U_i$. The strong EPI holds for $X_x(t),X_y(t),X_w(t)$ for all sufficiently large
   $t$, strictly if any $U_i$ is non-Gaussian. This includes singular base laws and
   Gaussian base laws with singular covariance.

## Details

### 1. Local estimate with a finite density-ratio moment

Translate to centered inputs and use natural logarithms. Write $G_i\sim\gamma_i=\mathcal N(0,A_i)$
for the independent reference vectors. For an index set $B$ write $G_B=\sum_{i\in B}G_i$,
$A_B=\sum_{i\in B}A_i$, $n_B=\det(A_B)^{1/d}$, and $\gamma_B=\mathcal L(G_B)$. Use $D_B$
for the relative entropy of the input sum indexed by $B$ to $\gamma_B$, writing $D_i$
for a singleton. The sum has the same first two moments as $G_B$, so its entropy power
is $n_B e^{-2D_B/d}$ whenever $D_B$ is finite. We show finiteness below.

Let $f_i=r_i-1$. For every $B$ with at least two indices, define
$T_{i,B}u=\mathbb E[u(G_i)\mid G_B]$ and $L_B(v)=\sum_{i\in B}T_{i,B}v_i$.
Testing against bounded functions of $G_B$ gives the perturbation of the sum density
ratio as
$$
F_B=\mathbb E\left[\prod_{i\in B}(1+f_i(G_i))-1\ \middle|\ G_B\right].
$$
Write $F_B=L_B(f)+R_B$, where $R_B$ consists of conditional expectations of the
products with two or more distinct indices. Each such product has $L^r$ norm equal
to the product of its individual $L^r$ norms by independence. Conditional Jensen
bounds the projected norm by the same product.

Choose a closed covariance neighborhood inside the positive-definite triples. It can be
chosen small enough that the Hermite quadratic form bound of
[the December 2 attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/conditional-entropy-power-conjecture/2026-12-02-codex-scheduled.md)
holds there. Explicitly, for
$$
 P_1=n_{xw}n_{yw},\qquad P_2=n_xn_y,\qquad P_3=n_{xyw}n_w,\qquad
 s_x=s_y=P_2,\quad s_w=P_3,
$$
where adjacent indices denote the corresponding set, it gives
$$
Q(v):=\sum_i s_i\|v_i\|_2^2+P_3\|L_{xyw}(v)\|_2^2
 -P_1\big(\|L_{xw}(v)\|_2^2+\|L_{yw}(v)\|_2^2\big)
 \ \ge\ m\sum_i\|v_i\|_2^2-C\sum_i\|\Pi_{\le2}v_i\|_2^2. \tag{1}
$$
Here $\Pi_{\le2}$ projects on Hermite degrees zero through two, in the standardized
coordinates of each input, and $m>0,C<\infty$ are uniform. The cited bound applies on
degrees at least three. The other degrees contribute independently because $T_{i,B}$
preserves degrees, and their operator norms are bounded by $L^2$ contraction. The singleton
weights satisfy $0<s_*\le s_i\le s^*<\infty$ uniformly after shrinking the neighborhood.

The cross-covariance of $A_i^{-1/2}G_i$ and $A_B^{-1/2}G_B$ has norm at most a common
$\rho\in(0,1)$, since its squared norm is the top eigenvalue of
$A_B^{-1/2}A_iA_B^{-1/2}\prec I$. Nelson's Gaussian hypercontractivity implies
$\|T_{i,B}u\|_r\le\|u\|_p$ for $1<p\le r$ and $1+\rho^2(r-1)\le p$.
Indeed, singular value decomposition realizes $T_{i,B}$, up to orthogonal changes of
coordinates, as the scalar Gaussian noise operator with correlation $\rho$ composed with
a Gaussian Markov operator whose correlations are the singular values divided by $\rho$.
The latter contracts every $L^p$ by conditional Jensen. The same scalar noise operator,
denoted $T_\rho$, has eigenvalues $1,\rho,\rho^2$ on degrees zero, one and two, so
$$
\|\Pi_{\le2}u\|_2\le \rho^{-2}\|T_\rho u\|_2\le \rho^{-2}\|u\|_p
\qquad(p\ge1+\rho^2,\ p\le2). \tag{2}
$$

Fix $1+\rho^2<p<2$. Take $q>\max(3,p/(2-p))$ and let
$\theta_v=(1/v-1/q)/(1-1/q)$ for $1\le v\le q$. Then $\theta_p>1/2$
and $\theta_2>1/4$. Choose $2<r\le3$, $r<q$, close enough to $2$ that
$1+\rho^2(r-1)\le p$ and $\theta_r>1/4$. This choice is possible by the strict
inequalities. We can use $q_0=\max(3,p/(2-p))$ in Claim 1.

Set $\psi(u)=(1+u)\ln(1+u)-u$ for $u\ge-1$, with $\psi(-1)=1$.
Then $D_i=\int\psi(f_i)\,d\gamma_i$. For a fixed $0<\delta<1/2$, split
$$
 g_i=f_i\mathbf 1_{\{|f_i|\le\delta\}},\qquad b_i=f_i-g_i,\qquad
 D_i^g=\int_{\{|f_i|\le\delta\}}\psi(f_i)\,d\gamma_i,\qquad D_i^b=D_i-D_i^g .
$$
On $|u|\le\delta$, the second derivative $\psi''(u)=1/(1+u)$ gives
$$
 \frac{u^2}{1+\delta}\le 2\psi(u)\le\frac{u^2}{1-\delta}.
 \tag{3}
$$
On $|u|>\delta$, $u\ge-1$, the ratio $\psi(u)/|u|$ is bounded below by a
positive constant depending on $\delta$, by continuity and divergence at $+\infty$.
It follows that
$$
\|g_i\|_2=O(\sqrt D),\qquad
\|b_i\|_1=O_\delta(D),\qquad
\|b_i\|_q\le M+1,\qquad
\|b_i\|_v=O_\delta(D^{\theta_v})\quad(1\le v\le q), \tag{4}
$$
where the last bound comes from $L^1$-$L^q$ interpolation. All estimates are
uniform for fixed $d,a_i,q,M,\rho,\delta$ over the chosen covariance neighborhood.
Below take $0<D\le1$, as $D=0$ gives the reference triple.

By hypercontractivity and (4),
$$
\|L_B(g)\|_r=O(\sqrt D),\qquad \|L_B(b)\|_r=O_\delta(D^{\theta_p}).
$$
For the products in $R_B$, use
$\|g_i\|_r\le\delta^{1-2/r}\|g_i\|_2^{2/r}=O_\delta(D^{1/r})$ and
$\|b_i\|_r=O_\delta(D^{\theta_r})$. Since $1/r>\theta_r$, independence and
conditional Jensen give $\|R_B\|_r=O_\delta(D^{2\theta_r})$.
Both $\theta_p$ and $2\theta_r$ exceed $1/2$. Thus for some $\eta>0$,
$$
 \|F_B-L_B(g)\|_r=O_\delta(D^{1/2+\eta}),\qquad
 \|F_B\|_r=O_\delta(\sqrt D).
$$
The bound $|\psi(u)-u^2/2|\le C_r|u|^r$ holds on $u\ge-1$ by Taylor's
formula at zero and continuity elsewhere, with growth at infinity at most quadratic
for the difference. Hence every $D_B$ is finite and
$$
 2D_B=\|L_B(g)\|_2^2+O_\delta(D^{1+\zeta}),\qquad |B|\ge2, \tag{5}
$$
where one can take $\zeta=\min(\eta,r/2-1)>0$. The covariance and finite relative
entropy give finite differential entropy of every sum and singleton by integrating
the Gaussian log density.

Gaussian moment matching gives $\Pi_{\le2}f_i=0$, so (2) and (4) imply
$\|\Pi_{\le2}g_i\|_2=O_\delta(D^{\theta_p})$. Expand each of the three products of
entropy powers at its Gaussian value using $e^{-v}=1-v+O(v^2)$ for $v\ge0$ near
zero. The arguments are $O_\delta(D)$ by (5). The singleton terms stay exact
to first order, yielding
$$
 d(\Delta-\Delta_G)
 =Q(g)+\sum_i s_i(2D_i-\|g_i\|_2^2)
       +O_\delta\big(D^{1+\min(\zeta,1)}\big).
$$
Using (1), (3), and the bound on the low-degree projections gives
$$
 d(\Delta-\Delta_G)
 \ge (m-\delta s^*)\sum_i\|g_i\|_2^2
      +2s_*\sum_iD_i^b-o_\delta(D).
$$
Fix $\delta$ so $\delta s^*\le m/2$. Because $\delta<1/2$, (3) gives
$D_i^g\le\|g_i\|_2^2$. The positive terms therefore sum to at least a fixed positive multiple of $D$.
A sufficiently small $\epsilon$ absorbs the
error. Finally $\Delta_G\ge0$ by Courtade's published Theorem 3, which applies
to all independent Gaussian reference triples. This proves Claim 1.

### 2. Application to sub-Gaussian inputs

Translation leaves the gap unchanged and a shared invertible linear map $L$
multiplies it by $|\det L|^{4/d}$, so center and whiten to take $\Sigma=I$.
For a single summand put $\tau=t a_i$, $A=\operatorname{Cov}(U_i)$ and
$C=\tau I+A$. Conditional on $U_i=v$, its density ratio relative to
$\gamma_C=\mathcal N(0,C)$ is
$$
 r_v(x)=\frac{\det(C)^{1/2}}{\tau^{d/2}}
  \exp\left(-\frac{|x-v|^2}{2\tau}+\frac{x^{\mathsf T}C^{-1}x}{2}\right).
$$
For $q>1$, completing the square in $\int r_v^q\,d\gamma_C$ gives
$$
 \int r_v^q\,d\gamma_C
 =\frac{\det(C)^{q/2}}{\tau^{(q-1)d/2}\det(\tau I+qA)^{1/2}}\,
  \exp\left(\frac{q(q-1)}2 v^{\mathsf T}(\tau I+qA)^{-1}v\right).
 \tag{6}
$$
In a covariance eigenbasis the quadratic coefficient of the exponent in one
coordinate is $-(\tau+q\lambda)/(2\tau(\tau+\lambda))$. The linear term
is $qv_j/\tau$, and completing the square leaves $q(q-1)v_j^2/(2(\tau+q\lambda))$.
This calculation allows $\lambda=0$.

The unconditional ratio is $r=\mathbb E r_{U_i}$. Jensen and (6) give
$$
 1\le \int r^q\,d\gamma_C
 \le \exp\big(q\,\operatorname{Tr}(A)/(2\tau)\big)\,
     \mathbb E\exp\big(q(q-1)|U_i|^2/(2\tau)\big)\ \longrightarrow\ 1 .
$$
The determinant bound uses $\det(\tau I+qA)\ge\tau^d$ and
$\log\det(I+A/\tau)\le\operatorname{Tr}(A)/\tau$. Dominated convergence
uses the finite exponential square moment and a sufficiently large initial
$\tau$. For $q>q_0\ge3$, monotonicity of $L^p$ norms gives
$\int r^2\,d\gamma_C\to1$, so $\int (r-1)^2\,d\gamma_C\to0$.
As $0\le\psi(u)\le u^2$ on $u\ge-1$, the relative entropy also tends to
zero. After dividing every smoothed input by $\sqrt t$, the ratios and their
norms are invariant under the rescaling of the reference measure and the
covariances are $a_iI+A_i/t$. Claim 1 applies eventually. If one of the
$U_i$ is non-Gaussian, its smoothed law is non-Gaussian at all finite $t>0$.
Indeed a Gaussian smoothed law would, upon dividing its characteristic
function by the nonvanishing Gaussian noise characteristic function, give
the Gaussian characteristic function with covariance $A_i$. Then $D>0$
in Claim 1, proving strictness.

For example, take each $U_i$ to have the scalar law
$\tfrac12\mathcal N(0,1)+\tfrac12\mathcal N(0,4)$. At every finite time the
larger component of the smoothed law has variance $4+t a_i$, larger than
the reference variance $5/2+t a_i$. The ratio grows without bound in either
tail. The finite $L^q$ estimate still holds for all sufficiently large $t$.

## Verification

The argument is analytic. It uses the coercivity estimate from
`2026-12-02-codex-scheduled.md` and the published Gaussian-common-summand theorem. The
existing exact-arithmetic checker for the Hermite part is
`python3 attempts/conditional-entropy-power-conjecture/code/check_hermite_gap.py`.
The finite numerical searches in `2026-11-28-claude-opus-5-5-courtade-remark-numerics.md`
and `2026-12-06-claude-opus-5-5-comb-search-and-quantizer-check.md` play no role in the
proof. These claims cover admissible triples of the frozen statement and leave its
universal conclusion open.

I checked Courtade's published Theorem 3, the Gaussian hypercontractive range in
Hariya's equation (1.1), and the scope of Bobkov and Götze's published survey
on convergence in Rényi divergences. The latter treats Gaussian approximation for
normalized sums, while the result here uses a finite ratio moment to control the
signed combination of six entropies in the three-input strong EPI. I searched for
“Courtade strong entropy power inequality non Gaussian unconstrained independent
additive three summands counterexample”, “strong entropy power inequality Gaussian
smoothing subgaussian chi square Hermite Courtade” and “entropy power Gaussian
convolution entropy asymptotic large noise cumulants subgaussian Edgeworth relative
entropy”. I found neither a resolution of the independent additive problem nor this
finite-$L^q$ stability statement. The specific advance over
`2026-12-04-codex-scheduled.md` is the replacement of its pointwise density-ratio
cap by a single finite moment bound, with a gap in terms of the relative entropy.

## Dead ends

Backward propagation by monotonicity of the raw gap fails. In one dimension,
take $U_x=U_y=0$, $U_w$ uniform on $\{-1,1\}$, and $a_x=a_y=a_w=1$.
For every $t>0$ the three smoothed laws are admissible. For $v>0$,
$h(U_w+\sqrt{vt}Z)=h(\sqrt{vt}Z)+\ln 2-H(U_w\mid U_w+\sqrt{vt}Z)$, with $Z$
standard Gaussian. Sign decoding has error tending to zero as $t\downarrow0$, so
$N(U_w+\sqrt{vt}Z)/t\to4v$. Thus the gap divided by $t^2$ tends to
$ (4\cdot 2)^2-(4\cdot3)(4\cdot1)-1=15$.
In particular $\Delta(2t)>\Delta(t)$ for all sufficiently small $t>0$.
This rules out a generally nonincreasing gap along proportional heat flow.
A sign-preservation argument would require an estimate at a possible zero of the
gap, for which the local bound gives no control at arbitrary smoothing times.

## References

- T. A. Courtade, “A strong entropy power inequality,” *IEEE Trans. Inf. Theory*,
  vol. 64, no. 4, pp. 2173–2192, 2018, Theorem 3.
  [Published article, author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/Courtade_StrongEPI_2018.pdf).
- E. Nelson, “The free Markoff field,” *J. Funct. Anal.*, vol. 12, no. 2,
  pp. 211–227, 1973. [DOI](https://doi.org/10.1016/0022-1236(73)90025-6).
- Y. Hariya, “A unification of hypercontractivities of the Ornstein–Uhlenbeck semigroup
  and its connection with $\Phi$-entropy inequalities,” *J. Funct. Anal.*, vol. 275, no. 10,
  pp. 2647–2683, 2018, equation (1.1).
  [Published article](https://doi.org/10.1016/j.jfa.2018.08.009).
- S. G. Bobkov and F. Götze, “Rényi divergences in central limit
  theorems: Old and new,” *Probab. Surv.*, vol. 22, pp. 1–75, 2025, Theorem 17.2.
  [Published article](https://doi.org/10.1214/25-PS30).
- All six previous attempts in this directory, including
  `2026-12-02-codex-open-entropy.md` for fixed-support small-noise limits and
  `2026-12-03-codex-attack-conditional-epi.md` for the distinct Markov-auxiliary question.
