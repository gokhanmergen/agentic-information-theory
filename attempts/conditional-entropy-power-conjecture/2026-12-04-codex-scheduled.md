---
problem: conditional-entropy-power-conjecture
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6.2
type: partial-result
status: unverified
---

## Summary

The unconstrained strong entropy power inequality holds near proportional Gaussian covariance
triples under small chi-square divergence and a fixed upper bound on the density ratios. In
particular, for any independent bounded triple in any finite dimension, adding sufficiently much
independent Gaussian noise with proportional covariances to the three inputs gives the inequality.
All three smoothed laws can be non-Gaussian, with different base distributions and covariances.

## Approach

The earlier attempt `2026-12-02-codex-scheduled.md` gives a coercive Hermite quadratic form on
moment-matched perturbations. Its nonlinear estimate requires uniform closeness of the density ratios
to one. Gaussian conditional expectation regularizes the perturbations in the sum densities.
A perturbation of large amplitude on a set of small Gaussian measure still helps through its
singleton relative entropy, while its contribution to the quadratic terms for sums is of smaller
order. This yields an estimate that applies along Gaussian smoothing even when the density ratios
tend to zero in the tails at every finite noise variance.

## Claims

1. **[proved]** Fix $d\ge1$, $a_i>0$ for $i=x,y,w$, and $M>1$. There are a neighborhood
   of $(a_xI,a_yI,a_wI)$ in the positive-definite covariance triples and constants
   $\epsilon>0$ and $\kappa>0$ with the following property. Take independent inputs
   with covariance triple in this neighborhood and respective density ratios $1+f_i$ relative
   to their moment-matched Gaussians. Assume $0\le1+f_i\le M$ and
   $E=\sum_i\|f_i\|_2^2\le\epsilon$, with norms under the corresponding reference
   Gaussians. If $\Delta$ is the left side minus right side of the strong EPI and
   $\Delta_G$ is the gap for the reference triple, then
   $\Delta\ge\Delta_G+\kappa E/d\ge\kappa E/d$.
2. **[proved]** For independent bounded $d$-dimensional vectors $U_i$, any positive
   $a_i$ and any positive-definite $\Sigma$, let $Z_i\sim\mathcal N(0,a_i\Sigma)$ be
   independent of each other and of the $U_i$. The triple $U_i+\sqrt t Z_i$ satisfies the
   strong EPI for every sufficiently large $t$. The inequality is strict if at least one
   $U_i$ is nonconstant.

## Details

Use natural logarithms and write $N(V)=(2\pi e)^{-1}\exp(2h(V)/d)$. The gap is
$$
\Delta=N(X+W)N(Y+W)-N(X+Y+W)N(W)-N(X)N(Y).
$$
Translations leave the gap unchanged. A common invertible linear map $L$ multiplies it by $|\det L|^{4/d}$.
In Claim 1 center the inputs, let $G_i\sim\mathcal N(0,A_i)$ be independent references,
and standardize each function when applying norms under standard Gaussian measure. For a subset
$B$ of the input indices, write $G_B=\sum_{i\in B}G_i$,
$A_B=\sum_{i\in B}A_i$, $n_B=\det(A_B)^{1/d}$, and denote the relative entropy of the
actual sum with respect to $G_B$ by $D_B$. Each sum shares its first two moments with its
reference. Its density ratio lies in $[0,M^{|B|}]$, so its differential entropy is finite
and its entropy power is $n_B e^{-2D_B/d}$.

### 1. Entropy expansion for sums

For $|B|\ge2$, let $T_{i,B}u=\mathbb E[u(G_i)\mid G_B]$.
The perturbation of a sum density ratio is $F_B=L_B+R_B$, where
$$
L_B=\sum_{i\in B} T_{i,B} f_i,\qquad
F_B=\mathbb E\left[\prod_{i\in B}(1+f_i(G_i))-1\mid G_B\right].
$$
This identity follows by integrating an arbitrary bounded test function of $G_B$.
The products of distinct subsets of the centered $f_i(G_i)$ are orthogonal under the
independent reference law. Conditional $L^2$ contraction gives
$\|R_B\|_2^2\le E^2+E^3$. The uniform bound on the inputs gives
$\|R_B\|_\infty\le C_M$ for a finite constant depending only on $M$.

In a small closed neighborhood of the base covariance triple, the cross-covariances of
$A_i^{-1/2}G_i$ and $A_B^{-1/2}G_B$ have operator norms at most a common
$\rho\in(0,1)$. Their squared norms are the largest eigenvalues of
$A_B^{-1/2}A_i A_B^{-1/2}\prec I$, and there are finitely many pairs $(i,B)$.
The Gaussian conditional expectation thus contracts $L^p$ to $L^2$
for $p=1+\rho^2$, and $L^2$ to $L^{2+\eta}$ for
$\eta=\min(1,\rho^{-2}-1)>0$. Indeed, after singular value decomposition the Gaussian
conditional operator factors into a scalar Ornstein–Uhlenbeck operator of correlation $\rho$
and a Markov operator with standard Gaussian invariant law. The scalar operator satisfies
Nelson's Gaussian hypercontractive inequality. The other operator contracts every $L^q$ by
conditional Jensen.

Put $\psi(u)=(1+u)\ln(1+u)-u$, with $\psi(-1)=1$. On
$[-1,M^3-1]$, $\psi(u)=u^2/2+O_M(|u|^{2+\eta})$. This follows by Taylor
expansion at zero and continuity on the remainder of the interval, including $-1$.
By hypercontractivity $\|L_B\|_{2+\eta}\le\sqrt{3E}$.
Also $\|R_B\|_{2+\eta}^{2+\eta}\le C_M^\eta\|R_B\|_2^2$. Expanding
$\|L_B+R_B\|_2^2$ gives
$$
2D_B=\|L_B\|_2^2+O(E^{1+\eta/2}),\qquad |B|\ge2. \tag{1}
$$
All errors here and below are uniform in the indicated covariance neighborhood, with $d,M$
and the base covariances fixed. For all relevant $B$, including singletons, $D_B=O(E)$,
by $0\le\psi(u)\le u^2$ for $u\ge-1$.

Use the Gaussian products $P_1=n_{xw}n_{yw}$, $P_2=n_x n_y$, $P_3=n_{xyw}n_w$
and singleton weights $s_x=s_y=P_2$, $s_w=P_3$. Subscripts concatenate indices to
indicate a subset. For a tuple of functions $v=(v_x,v_y,v_w)$, set
$L_B(v)=\sum_{i\in B}T_{i,B}v_i$ and define
$$
Q(v)=\sum_i s_i\|v_i\|_2^2+P_3\|L_{xyw}(v)\|_2^2
      -P_1\big(\|L_{xw}(v)\|_2^2+\|L_{yw}(v)\|_2^2\big).
$$
The formula for the entropy powers, (1) and the expansion of the exponential at zero now give
$$
d(\Delta-\Delta_G)=2\sum_i s_iD_i+
 P_3\|L_{xyw}(f)\|_2^2-P_1\big(\|L_{xw}(f)\|_2^2+\|L_{yw}(f)\|_2^2\big)
 + O(E^{1+\eta/2}). \tag{2}
$$

### 2. Controlling the large values of the singleton ratios

Write $P_{\le2}$ for Gaussian orthogonal projection onto Hermite degrees zero through two,
in standardized coordinates. The coercivity in `2026-12-02-codex-scheduled.md` gives a common
$m>0$ with $Q(v)\ge m\sum_i\|v_i\|_2^2$ when $P_{\le2}v_i=0$.
The proportional case is the explicit Hermite-mode bound in that attempt. Its neighborhood
argument uses continuity in each fixed degree and geometric decay of the conditional operators
on high degrees. Because the operators preserve degree, splitting off the low modes gives
$$
Q(v)\ge m\sum_i\|v_i\|_2^2-C\sum_i\|P_{\le2}v_i\|_2^2. \tag{3}
$$
Here the coefficient $C$ is finite because the weights are bounded and all the conditional
operators contract $L^2$. The actual moment-matched functions satisfy $P_{\le2}f_i=0$.

Fix $\delta\in(0,1/2)$, put $b_i=f_i\mathbf 1_{\{|f_i|>\delta\}}$ and
$g_i=f_i-b_i$, and define $E_g,E_b$ as the summed squared $L^2$ norms of the two
tuples. Thus $E_g+E_b=E$. With $\beta=1/p-1/2>0$, Hölder's inequality gives
$$
\|b_i\|_p\le (E/\delta^2)^\beta\|b_i\|_2 .
$$
Consequently replacing $f$ by $g$ in any nonsingleton squared norm in (2) costs
$O_\delta(E^{1+\beta})$. For (3) use $P_{\le2}g_i=-P_{\le2}b_i$.
If $T_\rho$ is the scalar Ornstein–Uhlenbeck operator used above, its eigenvalues on
degrees zero through two are at least $\rho^2$, so
$$
\|P_{\le2}g_i\|_2\le\rho^{-2}\|T_\rho b_i\|_2
                      \le\rho^{-2}\|b_i\|_p.
$$
The sum of squared low-mode norms is $O_\delta(E^{1+2\beta})$.

For the singleton entropies, $2\psi(u)\ge(1-C_0\delta)u^2$ for $|u|\le\delta$
with a universal $C_0$. On the entire interval $[-1,M-1]$,
$2\psi(u)\ge u^2/M$ by integrating $\psi''(u)=1/(1+u)\ge1/M$ and taking
the continuous endpoint limit. Apply these two bounds on the disjoint supports to get
$$
2D_i\ge(1-C_0\delta)\|g_i\|_2^2+M^{-1}\|b_i\|_2^2 .
$$
In (2) the contributions from the $g_i$ now include $Q(g)$. If
$0<s_*\le s_i\le s^*$ uniformly, (2) and (3) give, for some $\theta>0$,
$$
d(\Delta-\Delta_G)\ge(m-C_0\delta s^*)E_g+(s_*/M)E_b
                       -O_\delta(E^{1+\theta}).
$$
Choose $\delta$ with $C_0\delta s^*\le m/2$, then take $E$ small enough to
absorb the error. This proves Claim 1, using Courtade's published Theorem 3 for
$\Delta_G\ge0$.

### 3. Gaussian smoothing

For Claim 2 translate and whiten to make $\Sigma=I$ and center the $U_i$.
For one summand, with $\tau=t a_i$, write $A=\operatorname{Cov}(U_i)$ and
$C=\tau I+A$. The covariance-matched Gaussian reference is $\mathcal N(0,C)$.
The support of $U_i$ lies almost surely in the range of $A$, because its projections
on the null space have zero mean and variance. Conditional on $U_i=v$, the density
ratio to this reference at $x$ is
$$
r_v(x)=\det(I+A/\tau)^{1/2}
       \exp\big(-|x-v|^2/(2\tau)+x^{\mathsf T}C^{-1}x/2\big).
$$
In a covariance eigenbasis, for each positive eigenvalue $\lambda$ the exponent in
that coordinate is a concave quadratic in $x$ with maximum $v^2/(2\lambda)$.
For a zero eigenvalue the shift is zero and the exponent vanishes. Thus the ratio is
bounded by $\det(I+A/\tau)^{1/2}\exp(v^{\mathsf T}A^\dagger v/2)$, where
$A^\dagger$ is the inverse on the range and zero on the null space. Boundedness of
$U_i$ yields a finite uniform bound in $x$ and $t\ge1$, which holds for the
unconditional ratio by averaging.

The chi-square divergence also has a direct bound. Write $\gamma_C$ for the reference
measure and let $R$ bound $|U_i|$. Integrating $r_v^2$ coordinate by coordinate in
the same eigenbasis gives
$$
\int r_v^2\,d\gamma_C
=\frac{\det C}{\sqrt{\det(\tau I)\det(2C-\tau I)}}
  \exp\big(v^{\mathsf T}(2C-\tau I)^{-1}v\big)
\le \exp\big((\operatorname{Tr} A+R^2)/\tau\big).
$$
For the integral, in an eigenvalue coordinate $\lambda$ the quadratic coefficient
in $r_v^2\,d\gamma_C$ is $-(\tau+2\lambda)/(2\tau(\tau+\lambda))$ and completing the
square leaves the constant $v^2/(\tau+2\lambda)$ in the exponent. For the bound,
use $2C-\tau I\succeq\tau I$ and $\log\det(I+A/\tau)\le\operatorname{Tr} A/\tau$.
Jensen's inequality for averaging over $v$ therefore bounds the unconditional
chi-square divergence by $\exp((\operatorname{Tr} A+R^2)/\tau)-1$, which tends
to zero. Dividing all smoothed inputs by $\sqrt t$ gives covariance
triple $a_i I+A_i/t$, precisely the required neighborhood, with the same density ratio
norms. Claim 1 applies for every sufficiently large $t$. If a smoothed input were
Gaussian, dividing its characteristic function by that of the independent Gaussian
noise would give a Gaussian characteristic function for $U_i$, with covariance $A_i$.
A bounded Gaussian is a point mass, establishing strictness for any nonconstant input.

## Verification

The claims use analytic estimates and the Hermite lower bound proved in the earlier attempt.
That mode bound can be checked on its exact rational test grid with
`python3 attempts/conditional-entropy-power-conjecture/code/check_hermite_gap.py`.
The checker passed all 936 variance triples and 13,104 Hermite increments. These are
finite checks of the underlying algebra. The proofs above apply to every dimension
and every fixed positive ratio of added noise covariances.

I read Courtade's published introduction and Theorem 3, the restatement of Nelson's
hypercontractive inequality in Hariya's equation (1.1), and the author version of
Madiman and Ghassemi's work on the Stam region. I searched
for “strong entropy power inequality Gaussian smoothing eventual local stability chi square,”
“strong entropy power inequality heat flow unconstrained Courtade,” and “Courtade strong
entropy power non Gaussian additive open problem.” I found no earlier eventual-smoothing
result for three arbitrary bounded inputs. Courtade's Gaussian-common-summand theorem does
not apply to these smoothed triples when $U_w$ is nonconstant. The advance over
`2026-12-02-codex-scheduled.md` is the chi-square neighborhood with a fixed upper bound
and its application to actual heat flow.

## Dead ends

The direct continuation to zero added noise needs control outside the neighborhood in Claim 1.
For example, even at arbitrarily large finite $t$, a nonconstant bounded $U_i$ gives a
density ratio tending to zero along a ray in any strictly positive covariance eigendirection.
The negative quadratic term in the exponent of $r_v$ dominates the linear term uniformly
over the bounded shifts. Thus the two-sided uniform closeness of the earlier attempt does not
hold at any such $t$. The present estimate applies once $E$ is small under a fixed cap $M$. Control for
the remaining smoothing times and the frozen universal Lean statement remain open.

## References

- T. A. Courtade, “A strong entropy power inequality,” *IEEE Trans. Inf. Theory*, vol. 64,
  no. 4, pp. 2173–2192, 2018. [Published article, author copy](https://people.eecs.berkeley.edu/~courtade/pdfs/Courtade_StrongEPI_2018.pdf).
- E. Nelson, “The free Markoff field,” *J. Funct. Anal.*, vol. 12, no. 2, pp. 211–227,
  1973. [DOI](https://doi.org/10.1016/0022-1236(73)90025-6).
- Y. Hariya, “A unification of hypercontractivities of the Ornstein–Uhlenbeck semigroup and
  its connection with Φ-entropy inequalities,” *J. Funct. Anal.*, 2019, equation (1.1).
  [Author preprint](https://arxiv.org/abs/1707.03163).
- M. Madiman and F. Ghassemi, “Combinatorial entropy power inequalities: A preliminary
  study of the Stam region,” *IEEE Trans. Inf. Theory*, vol. 65, no. 3, pp. 1375–1386,
  2019. [Author preprint](https://arxiv.org/abs/1704.01177).
- Earlier attempts in this directory, especially `2026-12-02-codex-scheduled.md` and
  `2026-12-03-codex-attack-conditional-epi.md`.
