---
problem: conditional-entropy-power-conjecture
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The unconstrained strong entropy power inequality holds in a neighborhood of each Gaussian equality
triple with positive proportional covariances. All three summands can be non-Gaussian. A quadratic
lower bound controls bounded density perturbations of any shape, uniformly over the Hermite degrees
and with a dimension-independent bound on the allowable relative density perturbation.

## Approach

A counterexample arbitrarily close to the Gaussian equality case could arise from a negative Hermite
mode in the second variation. The quadratic form for each mode is the difference of weighted
Gaussian conditional-expectation norms. Rescaling the form by the larger pair variance makes its
difference between consecutive degrees positive definite from degree two onward. This yields
stability with a controlled remainder and also permits small changes to the covariance matrices.

## Claims

1. **[proved]** Fix $\Sigma\succ0$ and $a,b,c>0$. Let $X,Y,W$ be independent with densities $1+f_i$
   relative to the Gaussians with the same means and respective covariances
   $a\Sigma,b\Sigma,c\Sigma$. There is an explicit $m>0$, depending only on $a,b,c$, such that if
   $\max_i\|f_i\|_\infty\le\min(1/8,m/176)$, then the strong EPI gap is at least
   $$
   \det(\Sigma)^{2/d}\frac{(a+c)(b+c)m}{2d}\sum_i\|f_i\|_2^2 .
   $$
   The norms use the corresponding Gaussian reference measures. In this class equality requires all
   three laws to be Gaussian.
2. **[proved]** For each fixed dimension and positive proportional covariance triple there is a
   neighborhood of covariance triples and a common positive radius in relative density $L^\infty$ on
   which the strong EPI holds. The reference Gaussians in this neighborhood match the moments of the
   actual laws. The inequality is strict whenever at least one of the three laws is non-Gaussian.

## Details

### Entropy expansion

Translations leave the gap unchanged. A common linear transform $L$ multiplies it by
$|\det L|^{4/d}$, so for Claim 1 take $\Sigma=I$ and center the inputs. Set
$$
T=a+c,\quad U=b+c,\quad S=a+b+c,\quad P=TU,\quad r=ab/P,\quad s=cS/P .
$$
We have $r+s=1$. By exchanging $X,Y$, assume $a\ge b$. Write $(a_x,a_y,a_w)=(a,b,c)$,
$\gamma_i=\mathcal N(0,a_i I)$, and let $G_i$ be independent with laws $\gamma_i$. For a nonempty
subset $B$ of $\{x,y,w\}$, put $G_B=\sum_{i\in B}G_i$ and $a_B=\sum_{i\in B}a_i$. The density
ratio of the actual sum with respect to the law of $G_B$ is $1+F_B$, where
$$
F_B=\mathbb E\left[\prod_{i\in B}(1+f_i(G_i))-1\ \middle|\ G_B\right],
\qquad L_B=\mathbb E\left[\sum_{i\in B} f_i(G_i)\ \middle|\ G_B\right].
$$
This follows by testing both sides against bounded functions of $G_B$.
Let $D_B$ be the relative entropy of this sum law to its reference. Their means and covariances
agree, so the entropy power of the sum is $a_B e^{-2D_B/d}$. The ratios are bounded above and
bounded away from zero for the stated radii, which also gives finite differential entropies and
second moments.

Write $\delta=\max_i\|f_i\|_\infty\le1/8$ and $E=\sum_i\|f_i\|_2^2$. Independence and
$\int f_i\,d\gamma_i=0$ make distinct nonempty products of the $f_i(G_i)$ orthogonal. With
$e_i=\|f_i\|_2^2$, their degree-two squared norms sum to at most $\delta^2 E$, by
$e_i e_j\le\delta^2(e_i+e_j)/2$. The degree-three squared norm is at most $\delta^4 E$.
Contraction under conditional expectation gives $\|F_B\|_2^2\le 2E$, $\|L_B\|_2\le\sqrt E$, and
$\|F_B-L_B\|_2\le2\delta\sqrt E$. Also $\|F_B\|_\infty\le (1+\delta)^3-1\le4\delta$. For
$|t|\le1/2$,
$$
\left|(1+t)\log(1+t)-t-\tfrac12 t^2\right|\le \tfrac23 |t|^3 .
$$
Integrating, using $\int F_B=0$ and the bounds on $F_B-L_B$, gives $0\le D_B\le 2E$ and
$|D_B-\|L_B\|_2^2/2|\le 8\delta E$. For a product of any two entropy powers, divide by the
corresponding Gaussian product. Its resulting factor is $e^{-z}$, with
$z=2(D_{B_1}+D_{B_2})/d\le 8E/d$. By $0\le e^{-z}-1+z\le z^2/2$ and $E\le 3\delta^2$, the factor
differs from $1-(\|L_{B_1}\|_2^2+\|L_{B_2}\|_2^2)/d$ by at most $44\delta E/d$. Define
$$
\Delta=N(X+W)N(Y+W)-N(X+Y+W)N(W)-N(X)N(Y),\qquad
N(V)=(2\pi e)^{-1}e^{2h(V)/d}.
$$
Then
$$
\left|\Delta/P-Q/d\right|\le88\delta E/d,\qquad
Q=r(\|f_x\|_2^2+\|f_y\|_2^2)+s(\|f_w\|_2^2+\|L_{xyw}\|_2^2)
 -\|L_{xw}\|_2^2-\|L_{yw}\|_2^2 .
$$

### Uniform bound for the Hermite modes

In standard Gaussian coordinates the three perturbations have vanishing Hermite coefficients of
degrees $0,1,2$ by moment matching. For the orthonormal multivariate Hermite polynomial of
multi-index $\alpha$ and total degree $k=|\alpha|$, its conditional expectation from
$G_i/\sqrt{a_i}$ given $G_B/\sqrt{a_B}$ is that same polynomial of $G_B/\sqrt{a_B}$ times
$(a_i/a_B)^{k/2}$. Indeed the conditional Gaussian has mean $\sqrt{a_i/a_B}\,G_B/\sqrt{a_B}$ and
covariance $(1-a_i/a_B)I$, so the identity follows by conditioning the Hermite generating function
$\exp(t\cdot z-|t|^2/2)$ and comparing coefficients. Completeness of the Gaussian Hermite basis and
contraction of conditional expectation extend the identity to the $L^2$ expansions. Parseval then
expresses $Q$ as a sum of forms
$$
Q_k(u)=r(u_x^2+u_y^2)+s u_w^2+
s\left(\sum_i (a_i/S)^{k/2}u_i\right)^2
-\left((a/T)^{k/2}u_x+(c/T)^{k/2}u_w\right)^2
-\left((b/U)^{k/2}u_y+(c/U)^{k/2}u_w\right)^2 .
$$
Here $u_i$ is the coefficient for the same multi-index in $f_i$.

Put $d_x=d_y=r$ and $d_w=s$, and change variables to $z_i=(a_i/T)^{k/2}u_i$. The resulting form in
$z$ is
$$
M_k(z)=\sum_i d_i(T/a_i)^k z_i^2+
s(T/S)^k(z_x+z_y+z_w)^2-(z_x+z_w)^2-(T/U)^k(z_y+z_w)^2 .
$$
At degree two, the identity
$$
Q_2(u)=rs\left[u_x+u_y-u_w-\frac{a u_x+b u_y+c u_w}{S}\right]^2
$$
follows by differentiating $\log(TU)-r\log(ab)-s\log(cS)$ twice along the linear variation
$(a,b,c)+t(a u_x,b u_y,c u_w)$, keeping $r,s$ fixed at their values at $t=0$. In fact $TU=ab+cS$
along the variation, and the second derivative of the log of the sum adds $rs$ times the squared
difference of the two logarithmic derivatives. This proves $M_2\ge0$.

For each $k\ge2$, write
$$
D_i=d_i(T/a_i)^k(T/a_i-1),\quad J=s(T/S)^k b/S,\quad
K=(T/U)^k (a-b)/U .
$$
Then $M_{k+1}-M_k$ has diagonal terms $D_i z_i^2$ and two negative terms
$-J(z_x+z_y+z_w)^2-K(z_y+z_w)^2$. Weighted Cauchy–Schwarz bounds the amounts these two terms
subtract from the diagonal by $J S/a_i$ for every $i$, plus $K U/a_i$ for $i=y,w$. Relative to
$D_i$, the amounts are
$$
\begin{aligned}
x:\ & (a/S)^{k-1}\le a/S,\\
y:\ & \frac{cb}{a(T-b)}(b/S)^{k-1}
   +\frac{(a-b)T}{a(T-b)}(b/U)^{k-1}\le b/U,\\
w:\ & \frac ba(c/S)^k+\frac{(a-b)T}{Sa}(c/U)^{k-1}\le c/U .
\end{aligned}
$$
For $y$ the two prefactors sum to one since $T=a+c$. For $w$ they sum to at most one since $T\le S$
. All three upper bounds are strictly below one. Thus the forms $M_k$ are increasing and $M_k\ge0$
for $k\ge2$.

For any $k\ge3$, retain the lower bound from just the increment $M_k-M_{k-1}$, and undo the change
of variables for $M_k$. With $(\theta_x,\theta_y,\theta_w)=(a/S,b/U,c/U)$ this gives
$$
Q_k(u)\ge \sum_i d_i(1-a_i/T)(1-\theta_i)u_i^2,\qquad
m=\min_i d_i(1-a_i/T)(1-\theta_i)>0.
$$
Summing the bound over all multi-indices gives $Q\ge mE$. Combining it with the entropy remainder,
and undoing the common transform, proves Claim 1.

### Covariance triples near proportionality

For general positive definite matrices $A_i$, use $G_i\sim\mathcal N(0,A_i)$ and the same
conditional density ratios. Set $A_B=\sum_{i\in B}A_i$, $n_B=\det(A_B)^{1/d}$, and let
$P_1=n_{xw}n_{yw}$, $P_2=n_x n_y$, $P_3=n_{xyw}n_w$. The expansion has Gaussian gap
$P_1-P_2-P_3\ge0$ by Courtade's published Theorem 3. Its quadratic coefficient before division by
$d$ is obtained from $P Q$ by using $P_2,P_3,P_1$ instead of $P r,P s,P$, respectively, and the
corresponding conditional expectations. The absolute remainder is at most
$44(P_1+P_2+P_3)\delta E/d$ by the preceding density-ratio argument.

For $|B|\ge2$ the cross-covariance of the standardized Gaussians $A_i^{-1/2}G_i$ and $A_B^{-1/2}G_B$
is $R=A_i^{1/2} A_B^{-1/2}$, whose operator norm is strictly less than one because $A_B-A_i\succ0$
. The Hermite generating function shows that conditional expectation preserves degree $k$ and is
represented on that degree by the symmetric $k$ -fold tensor power of the cross-covariance (with
transpose acting on the coefficients or the arguments, according to convention). Equivalently,
orthogonal changes of Gaussian coordinates preserve each degree, and a singular-value decomposition
reduces the action to the scalar conditional formula in each coordinate. This gives continuity for
every fixed degree and a norm bound $\|R\|^k$.

In a sufficiently small closed covariance neighborhood the singleton weights $P_2,P_3$ are bounded
below by a common $p>0$, all weights are bounded above by some $q$, and all the cross-covariance
norms for nonsingleton sums are at most a common $\rho<1$. On degree $k$, the two negative terms
together have magnitude at most $4q\rho^{2k}$ times the sum of squared coefficient norms, by the
two-term Cauchy–Schwarz inequality. All sufficiently high degrees therefore have a uniform positive
bound of $p/2$. The finitely many degrees $k\ge3$ below that cutoff give finite-dimensional forms.
Their positive lower bounds at the proportional triple follow from Claim 1's mode estimate, and
continuity preserves a common positive bound in a smaller neighborhood. Summed over all degrees, the
quadratic coefficient is therefore at least a fixed positive multiple of $E$. Choose the common
$L^\infty$ radius sufficiently small to absorb the uniform remainder. This gives Claim 2, including
strictness for $E>0$.

## Verification

Run the
[exact-arithmetic checker](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/conditional-entropy-power-conjecture/code/check_hermite_gap.py)
from the repository root with
`python3 attempts/conditional-entropy-power-conjecture/code/check_hermite_gap.py` . It checks the
degree-two identity and the uniform diagonal subtraction in the rational rescaled forms for
$1\le b\le a\le 12$, $1\le c\le12$, degrees $3$ through $16$. All 936 degree-two identities and
13,104 increments passed using fractions. The argument above applies to all real positive variances
and all Hermite degrees. The frozen statement requires the inequality for every admissible triple,
so this is a partial result without a Lean formal resolution.

Courtade's published Theorem 3 treats Gaussian $W$ and arbitrary independent $X,Y$. Abbe and Zheng
develop the Gaussian Hermite method. The addition here is a dimension-uniform positive lower bound
on the three-summand quadratic form for all variance ratios and Hermite degrees, permitting $W$ to
vary together with $X,Y$. I checked both published results and searched for “strong entropy power
inequality Hermite local stability Gaussian”, “strong entropy power inequality non-Gaussian
counterexample unconstrained common summand”, and “Courtade entropy power local Hermite Gaussian
triples Hessian perturbations”. I did not find this local bound or a resolution of the unconstrained
inequality in those sources.

## Dead ends

A second-variation counterexample at positive proportional Gaussian covariances along bounded,
moment-matched perturbations is ruled out by the coercive bound above. The nonlinear estimate
depends on an $L^\infty$ bound on the density ratios. Small relative entropy or small $L^2$ error
alone does not supply that bound, so this argument gives no continuation from the neighborhood to
the full space of input laws. For instance, after adding Gaussian noise to a compactly supported
nondegenerate input, the density ratio to its covariance-matched Gaussian can still tend to zero in
the tails, regardless of the noise variance. The unconstrained inequality remains open.

## References

- T. A. Courtade, “A strong entropy power inequality,” *IEEE Trans. Inf. Theory*, vol. 64, no. 4,
  pp. 2173–2192, 2018, Theorem 3.
  [Published article, author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/Courtade_StrongEPI_2018.pdf)
  . The remark after Theorem 2 of [the 2016 preprint](https://arxiv.org/abs/1602.03033) asks about
  unconstrained $W$ in the conditional form.
- E. Abbe and L. Zheng, “A coordinate system for Gaussian networks,” *IEEE Trans. Inf. Theory*, vol.
  58, no. 2, pp. 721–733, 2012, Sections II–III.
  [Author copy](https://infoscience.epfl.ch/record/151534/files/hermite_ieee3.pdf) .
- `2026-11-28-claude-opus-5-5-courtade-remark-numerics.md`, earlier scalar mixture searches.
- `2026-12-02-codex-open-entropy.md` , proportional Gaussian outer summands and fixed-support narrow
  mixtures.
