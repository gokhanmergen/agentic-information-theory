---
problem: renyi-entropy-power-sharp
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The sharp two-summand linear Rényi entropy power constant in each fixed dimension is attained, strictly exceeds the Ram–Sason dimension-free constant, and is computable for each rational order above one. Both factors of every minimizing pair have continuous, bounded, compactly supported versions and satisfy coupled integral equations. The sharp power-sum exponent is also attained and strictly improves on Li's exponent in each fixed dimension, while Li's exponent is optimal over all dimensions.

## Approach

The frozen Lean statement is Ram–Sason's published inequality. I worked on the unresolved fixed-dimensional optimization over two independent densities, allowing unequally distributed inputs and arbitrary entropy-power ratios. Riesz rearrangement and the compactness argument in Jaye–Livshyts–Paouris–Pivovarov give convergence at the intermediate Young exponent. For two distinct inputs, restoring each limiting input's mass gives a strict improvement if either mass or either Rényi norm was lost. This yields attainment and allows variations of the two densities independently.

Fix $d\ge1$ and $1<\alpha<\infty$. Write $k=2\alpha/[d(\alpha-1)]$, $N(f)=\|f\|_\alpha^{-k}$ for a density $f$, and, for $\beta>0$, define
\[
 P_\beta(A,B)=(A^\beta+B^\beta)^{1/\beta},
 \qquad
 R_\beta(f,g)=\frac{N(f*g)}{P_\beta(N(f),N(g))}.
\]
Let $c_d(\alpha)=\inf_{f,g}R_1(f,g)$, and let $\beta_d(\alpha)$ be the infimum of the $\beta>0$ for which $R_\beta(f,g)\ge1$ for all such $f,g$. All densities are on $\mathbb R^d$ with finite $L^\alpha$ norm. Ordinary Young's inequality ensures the same property for their convolution.

## Claims

1. **[proved]** $c_*(\alpha)<c_d(\alpha)<1$. The infimum is attained by a radial nonincreasing pair. Every radial nonincreasing minimizing sequence with $N(f)+N(g)=1$ has a subsequence converging in $L^1\cap L^\alpha$ in each factor to a minimizer.
2. **[proved]** Every minimizing pair for $R_\beta$, whenever a minimum exists and $\beta>0$, has bounded continuous compactly supported versions satisfying the integral equations in (2) below.
3. **[proved]** For rational $\alpha>1$ and integer $d\ge1$, a terminating finite search computes $c_d(\alpha)$ to any prescribed absolute error. For $d=1,\alpha=2$, the explicit density proportional to $(1-x^2)(1-2x^2/5)\mathbf 1_{[-1,1]}(x)$ gives $c_1(2)<0.954187$.
4. **[proved]** $1<\beta_d(\alpha)<\beta_{\mathrm L}(\alpha)$, where
   \[
   \beta_{\mathrm L}(\alpha)=\frac{\log 2}{\log(2c_*(\alpha))}
   \]
   is Li's exponent. The inequality at $\beta_d(\alpha)$ has an equality pair with two finite positive input entropy powers. The sharp exponent over all $d$ is $\beta_{\mathrm L}(\alpha)$.

## Details

### Compactness for two different inputs

Rearranging $f,g$ into radial nonincreasing densities preserves their $L^1$ and $L^\alpha$ norms and can only increase $\|f*g\|_\alpha$. Indeed, use the Riesz rearrangement inequality in $\int (f*g)h$ for nonnegative $h$ with $\|h\|_{\alpha/(\alpha-1)}=1$, and take the supremum using $L^\alpha$ duality. A common dilation multiplies each entropy power by the same factor, so it permits the normalization $A+B=1$ for $A=N(f), B=N(g)$.

Consider a sequence of rearranged pairs $(f_j,g_j)$ with $A_j+B_j=1$ and $A_j\to A>0$, $B_j\to B>0$. Each $L^\alpha$ norm is bounded by a common $D<\infty$. With $v_d$ the unit ball volume, a nonincreasing radial profile $u$ in this sequence satisfies
\[
 u(r)\le \min\{(v_dr^d)^{-1},\,D(v_dr^d)^{-1/\alpha}\}
 \qquad (r>0).
\]
This follows by integrating $u$ or $u^\alpha$ over the ball of radius $r$. Helly selection on compact subintervals of $(0,\infty)$ and a diagonal subsequence give pointwise convergence at continuity radii of the limits $f,g$. The exceptional radii are countable. The displayed bound, raised to any power $p$ strictly between $1$ and $\alpha$, is integrable on $\mathbb R^d$. Dominated convergence gives strong $L^p$ convergence. In particular, for $p=2\alpha/(\alpha+1)$, ordinary Young's inequality gives $f_j*g_j\to f*g$ in $L^\alpha$.

Suppose additionally $R_{\beta_j}(f_j,g_j)\to L\in(0,\infty)$ and $\beta_j\to\beta>0$. The limiting convolution norm is therefore positive, and both limits have positive mass. By Fatou, $m=\int f\le1$, $n=\int g\le1$, $\|f\|_\alpha\le A^{-1/k}$ and $\|g\|_\alpha\le B^{-1/k}$. Put $Q=\|f*g\|_\alpha^{-k}=L P_\beta(A,B)$. Renormalizing each mass gives
\[
 \begin{aligned}
 R_\beta(f/m,g/n)
 &\le \frac{(mn)^k Q}{P_\beta(m^k A,n^k B)}
 = \frac{Q}{P_\beta(A/n^k,B/m^k)}
 \le L. \tag{1}
 \end{aligned}
\]
The first inequality is strict if either $L^\alpha$ norm is lost. The last is strict if either mass is lost, because $P_\beta$ is strictly increasing in each positive argument. If strict improvement over $L$ is impossible, both masses and norms converge. Almost-everywhere convergence and convergence of the integrals of $f_j$ and of $f_j^\alpha$ then give $L^1$ and $L^\alpha$ convergence. For the latter, apply the identity based on $\min(f_j^\alpha,f^\alpha)$ to get $\int |f_j^\alpha-f^\alpha|\to0$, and use $|s-t|^\alpha\le|s^\alpha-t^\alpha|$ for $s,t\ge0$.

### First variation and compact support (Claim 2)

Let $(f,g)$ minimize $R_\beta$ and put $H=f*g$, $M=\int H^\alpha$, $U=\int f^\alpha$, $V=\int g^\alpha$, and $w=A^\beta/(A^\beta+B^\beta)$. Let $\check g(x)=g(-x)$. Vary $f$ in direction $\phi$ by replacing it with $(f+t\phi)/(1+t\int\phi)$, whenever $f+t\phi\ge0$. Differentiability of the $L^\alpha$ power for $\alpha>1$, Young's inequality, and Fubini give the derivative of $\log R_\beta$, divided by $k$, as
\[
 \int \phi(x)\left[1-w+\frac{w f(x)^{\alpha-1}}{U}
                -\frac{(\check g*H^{\alpha-1})(x)}{M}\right]\,dx .
\]
For this computation, the derivative of the logarithm of the output entropy power divided by $k$ is $\int\phi-\int \phi(\check g*H^{\alpha-1})/M$, and the corresponding derivative for the first input is $\int\phi-\int\phi f^{\alpha-1}/U$. The factor $w$ is the logarithmic derivative of $P_\beta$ with respect to its first input. The same test with $f$ and $g$ exchanged uses $1-w$.

Taking all bounded nonnegative compactly supported test functions shows the bracket is nonnegative a.e. Taking negative directions $\phi=-\psi$ for nonnegative $\psi\le f$ with bounded support and bounded height shows the bracket vanishes a.e. on $\{f>0\}$. The equations are
\[
 \begin{aligned}
 f^{\alpha-1}&=\frac{U}{w}
       \left(\frac{\check g*H^{\alpha-1}}{M}-(1-w)\right)_+,\\
 g^{\alpha-1}&=\frac{V}{1-w}
       \left(\frac{\check f*H^{\alpha-1}}{M}-w\right)_+. \tag{2}
 \end{aligned}
\]
Here $z_+=\max(0,z)$. The convolutions in (2) are continuous and vanish at infinity because their factors are in the conjugate spaces $L^\alpha$ and $L^{\alpha/(\alpha-1)}$. To see this, approximate both factors by continuous compactly supported functions in their respective norms and apply Hölder to the uniform convolution error. Both thresholds in (2) are positive. This gives bounded continuous compactly supported representatives and also validates (2) pointwise for those representatives.

### Attainment and the strict linear gap (Claim 1)

Two identical nondegenerate Gaussians give $R_1=1$ by dilation. If $c_d(\alpha)=1$, they would be a minimizing pair, contradicting (2), since Gaussian densities have unbounded support. Thus $c_d(\alpha)<1$. Ordinary Young gives $N(f*g)\ge\max(A,B)$, so a minimizing sequence normalized by $A_j+B_j=1$ stays away from $A_j=0$ and $B_j=0$. Also $R_1\ge1/2$. Apply (1) after passage to a convergent subsequence of the two powers. Since $L=c_d(\alpha)$, strict improvement is impossible, giving the stated attainment and strong convergence.

To prove the strict gap, use the same exponents as Ram–Sason. With $a=1-1/\alpha$, set $\lambda=A/(A+B)$, $1/p=1-a\lambda$, $1/q=1-a(1-\lambda)$. For a minimizing pair, Hölder interpolation $\|f\|_p\le\|f\|_\alpha^\lambda$ is strict. Equality would make $f$ constant on its positive set a.e., which a nonzero continuous compactly supported function cannot be. One can take a line from a positive point to outside the support and use continuity to find open sets of distinct positive values. The sharp Young inequality followed by interpolation thus gives
\[
 R_1(f,g)>
 \frac{\exp\big(\gamma(\lambda)+\gamma(1-\lambda)\big)}
      {(1-a)^{(1-a)/a}}
 \ge c_*(\alpha),\qquad
 \gamma(t)=\frac{1-at}{a}\log(1-at).
\]
The last bound is Jensen's inequality for the convex $\gamma$, evaluated at $1/2$. This uses only the sharp Young bound and the strictness of interpolation for the attained pair.


### Effective finite approximation (Claim 3)

First find a rational $r\in(c_d(\alpha),1)$ by enumerating pairs of normalized nonnegative rational step functions on rational cubical grids. Evaluate their $R_1$ with certified additive errors tending to zero by dovetailing across pairs and precisions. Any verified upper bound below $1$ gives such an $r$ by increasing it slightly. The search terminates by $c_d(\alpha)<1$, the density of these step functions in $L^1\cap L^\alpha$ among probability densities, and continuity of the ratio there by Young's inequality. The evaluations are effective. For rational grid densities, each term in the convolution of two cubical cells is a product of one-dimensional interval-overlap lengths. This is a compactly supported piecewise multilinear function with rational data and a computable Lipschitz bound. Taking the rational power $\alpha>1$ on its bounded nonnegative range preserves a computable modulus. Riemann sums with this modulus certify the output norm, and all three norms are positive.

Now normalize a radial minimizing pair by $A+B=1$. Let $\delta=1-r$ and $D=\delta^{-1/k}$. Since $N(f*g)\ge\max(A,B)$ and $N(f*g)\le r$, the two input powers belong to $[\delta,r]$. Thus $\|f\|_\alpha,\|g\|_\alpha,\|H\|_\alpha\le D$, $M\ge1$, and $w=A$ in (2). Hölder in the convolution gives $\|\check g*H^{\alpha-1}\|_\infty\le D^\alpha$, and hence $f,g\le(D^{2\alpha}/\delta)^{1/(\alpha-1)}$.

Put $s=\max(1,1/(\alpha-1))$. When $\alpha\ge2$, interpolation between $L^1$ and $L^\alpha$ gives $\|H^{\alpha-1}\|_1\le D^{\alpha-1}$. When $1<\alpha<2$, $\|H^{\alpha-1}\|_s=1$. In both cases $\|\check g*H^{\alpha-1}\|_s\le D^{\alpha-1}$ by Young's inequality. On $\{f>0\}$ this convolution exceeds $M(1-w)\ge\delta$. The same reasoning holds for the other factor. Thus each positive set has volume at most $(D^{\alpha-1}/\delta)^s$. Since the continuous representatives of the radial nonincreasing pair are radial nonincreasing, their positive sets are balls. Compute rational $T,L>0$ with
\[
 v_d T^d>(D^{\alpha-1}/\delta)^s,\qquad
 L>(D^{2\alpha}/\delta)^{1/(\alpha-1)}.
\]
The supports lie in $[-T,T]^d$ and the heights are bounded by $L$.

For an integer $j\ge1$, subdivide this cube into $j^d$ cubes of side $2T/j$. Enumerate functions constant on the cells with values in $\{0,L/j,\ldots,L\}$, and normalize each nonzero candidate to mass one. These grids have a computable uniform approximation error for the radial pair. In fact, given any radial nonincreasing $u$ in the bounds, sample it at cell centers and round down to the grid of heights. Before rounding, at any level the sampled superlevel set and the true ball can differ only in the annulus of thickness $\rho=2T\sqrt{d}/j$ on either side of its boundary. Integrating over levels and adding rounding shows that the $L^1$ error is at most
\[
 e_j=2L v_d d\,\rho(T+\rho)^{d-1}+ (2T)^d L/j.
\]
This also covers balls of radius below $\rho$, by using $(b-\rho)_+$ as the inner radius for a ball of radius $b$. The $L^\alpha$ error before normalizing is at most $(L^{\alpha-1}e_j)^{1/\alpha}$. After normalizing, for $e_j<1/2$, each norm error in $L^\alpha$ is at most
\[
 b_j=2(L^{\alpha-1}e_j)^{1/\alpha}+2e_jD.
\]
The convolution norm error is at most $2b_j$ by Young, since the densities in the difference of convolutions have unit mass. The original three norms are at least $1$ by the normalization and $c_d(\alpha)<1$. For large enough computable $j$, the approximate norms are at least $1/2$. The map $x\mapsto x^{-k}$ is $k2^{k+1}$-Lipschitz there. In particular, with $J=k2^{k+1}$ and $2Jb_j<1/2$, the new denominator is at least $1/2$ and the absolute ratio error is at most $8Jb_j$. The true minimum over the finite grid is at least $c_d(\alpha)$ and at most $c_d(\alpha)+8Jb_j$. Combining these bounds with certified evaluations of all grid objectives gives the desired two-sided approximation. The enumeration is finite at every prescribed precision.

For the explicit upper bound, write $u(x)=(1-x^2)(1-2x^2/5)\mathbf1_{[-1,1]}(x)$, $m=\int u$, $I=\int u^2$, $J_0=\int(u*u)^2$. For $u/m$ the ratio is $(m^2 I/J_0)^2/2$. For $0\le z\le2$, the convolution is the polynomial $\int_{z-1}^{1}u(x)u(z-x)\,dx$, and it is even with support $[-2,2]$. The exact evaluation gives
\[
 \frac{6434728524414163102129}{6743677810317494555618}<\frac{954187}{1000000}.
\]
This is a certificate for a single trial density, valid also when the two input laws may differ.

### Power sums (Claim 4)

For $0<\lambda<1$ let $h(\lambda)=-\lambda\log\lambda-(1-\lambda)\log(1-\lambda)$,
\[
 D_a(\lambda)=\gamma(0)+\gamma(1)-\gamma(\lambda)-\gamma(1-\lambda),
 \qquad \log K(\lambda)=h(\lambda)-D_a(\lambda).
\]
The sharp Young and interpolation argument with the exponents above at arbitrary $\lambda$ gives
\[
 \log N(f*g)\ge \lambda\log A+(1-\lambda)\log B+\log K(\lambda). \tag{3}
\]
If either input is a continuous compactly supported density, then (3) is strict for every interior $\lambda$ by strict interpolation. Li's scalar estimate is
\[
 \frac{D_a(\lambda)}{h(\lambda)}
 \le \frac{D_a(1/2)}{\log2},\qquad
 \frac{D_a(\lambda)}{h(\lambda)}\longrightarrow0\quad(\lambda\downarrow0).
\]
For completeness, $D_a''/h''=a(2-a)t/(1-a+a^2t)$ at $t=\lambda(1-\lambda)$, strictly increasing for $0<\lambda<1/2$. The ratio $D_a'/h'$ is the weighted average of $D_a''/h''$ over $[\lambda,1/2]$ with weight $-h''$, since both derivatives vanish at $1/2$. It is increasing. Likewise $D_a/h$ is an increasing weighted average of $D_a'/h'$ over $[0,\lambda]$ with weight $h'$. $D_a$ and $h$ vanish at zero, $D_a=O(\lambda)$ there, and $h\ge\lambda\log(1/\lambda)$. Symmetry handles the other half of the range.

Since $K(1/2)=2c_*(\alpha)$, the estimate is $\log K(\lambda)\ge h(\lambda)/\beta_{\mathrm L}$. At $\lambda=A^{\beta_{\mathrm L}}/(A^{\beta_{\mathrm L}}+B^{\beta_{\mathrm L}})$, (3) gives $R_{\beta_{\mathrm L}}\ge1$ by the identity
\[
 \log P_\beta(A,B)=\lambda\log A+(1-\lambda)\log B+\frac{h(\lambda)}{\beta}
 \quad\left(\lambda=\frac{A^\beta}{A^\beta+B^\beta}\right).
\]
This also gives an exclusion of extremely unequal powers at every fixed $\beta_0>1$. The endpoint limit of $D_a/h$ implies $\log K>h/\beta_0$ for $\lambda$ close enough to either endpoint. At $\lambda=A^{\beta_0}/(A^{\beta_0}+B^{\beta_0})$, this proves $R_{\beta_0}>1$ whenever $\min(A,B)/\max(A,B)$ is below a positive threshold depending only on $\alpha,\beta_0$. Then $R_\beta\ge R_{\beta_0}>1$ for $\beta\ge\beta_0$ by monotonicity of the positive two-vector $\ell^\beta$ expression.

Because $c_d(\alpha)<1$, some pair still violates the inequality at an exponent strictly above $1$ by continuity. Hence $\beta_d>1$. Valid exponents form a closed upper interval in $(0,\infty)$ by pointwise continuity and monotonicity in $\beta$. Fix $\beta_0\in(1,\beta_d)$, choose $\beta_j\in[\beta_0,\beta_d)$ tending to $\beta_d$, and take a violating sequence. Rearrange and normalize each pair. The endpoint exclusion gives positive lower bounds on both input powers after normalization. Pass to a subsequence where those powers and the ratios converge. The ratios are bounded below by $2^{-1/\beta_0}$ using ordinary Young and bounded above by $1$. Now (1) gives a pair with $R_{\beta_d}\le1$. Since $\beta_d$ is valid, it is an equality pair, and (2) applies because this pair minimizes $R_{\beta_d}$. If $\beta_d=\beta_{\mathrm L}$, strict interpolation in (3) at the indicated interior $\lambda$ gives $R_{\beta_d}>1$, a contradiction.

To verify optimality of Li's exponent uniformly over dimensions, it suffices to use the equal-ball limit from the earlier attempts. A direct derivation uses $f_d=\mathbf 1_{B_2^d}/v_d$ and the fractional overlap
\[
 C_d(r)=\frac{2v_{d-1}}{v_d}\int_{r/2}^1(1-u^2)^{(d-1)/2}\,du
 \qquad (0\le r\le2).
\]
Then $\int(f_d*f_d)^\alpha=v_d^{1-\alpha} I_d$ with $I_d=d\int_0^2r^{d-1}C_d(r)^\alpha\,dr$. The prefactor in $C_d$ has $d$-th root tending to one, as follows by bounding its reciprocal integral over $[0,1]$ by $1$ above and by a constant times $1/\sqrt d$ below using $[0,1/\sqrt d]$. If $M_\alpha=\max_{0\le r\le2} r(1-r^2/4)^{\alpha/2}$, bounding the integrand at $u=r/2$ gives $I_d\le2d(2v_{d-1}/v_d)^\alpha M_\alpha^{d-1}$. For a lower bound restrict $r$ to $[r_*,r_*+\varepsilon]$ around a maximizer $r_*\in(0,2)$ and the cap integral to $[(r_*+\varepsilon)/2,(r_*+\varepsilon)/2+\varepsilon]$. Take $d$-th roots and send $\varepsilon\downarrow0$ to obtain $I_d^{1/d}\to M_\alpha$. Maximization gives $r_*^2=4/(\alpha+1)$ and $M_\alpha^{-2/(\alpha-1)}=2c_*(\alpha)$. Thus $N(f_d*f_d)/N(f_d)\to2c_*(\alpha)$. At any valid exponent for all dimensions this ratio must be at least $2^{1/\beta}$. Taking the limit gives $\beta\ge\beta_{\mathrm L}$, and Li's bound supplies the reverse inequality. In particular $\sup_d\beta_d(\alpha)=\beta_{\mathrm L}(\alpha)$, though each finite $d$ has a strict improvement.


## Verification

The proof of (1) permits the masses of the two limiting densities to differ. It also checks losses in the two $L^\alpha$ norms separately. For the power-sum threshold, the exclusion of vanishing input powers precedes compactness. The finite-grid proof certifies convergence to the unrestricted infimum through an approximating grid pair and uses the infimum itself as a lower bound for every trial pair. No floating-point estimate is needed for any claim.

The following Python 3 code verifies the rational bound by expanding the convolution on $[0,2]$ using the binomial theorem, then integrating the square. The previous numerical i.i.d. search in `2026-11-27-gemini-4-neon.md` motivated the choice of trial family. The exact evaluation concerns this witness only.

```python
from fractions import Fraction
from math import comb

coefficients = tuple(Fraction(c, 5) for c in (5, 0, -7, 0, 2))
mass = sum(
    2 * value / (degree + 1)
    for degree, value in enumerate(coefficients)
    if degree % 2 == 0
)
input_square = sum(
    2 * left * right / (i + j + 1)
    for i, left in enumerate(coefficients)
    for j, right in enumerate(coefficients)
    if (i + j) % 2 == 0
)

convolution = [Fraction(0)] * (2 * len(coefficients))
for i, left in enumerate(coefficients):
    for j, right in enumerate(coefficients):
        for h in range(j + 1):
            # x^i (z-x)^j contributes z^(j-h) x^(i+h).
            degree = i + h + 1
            z_power = j - h
            integrated = left * right * comb(j, h) * (-1)**h / degree
            convolution[z_power] += integrated
            for a in range(degree + 1):
                convolution[z_power + a] -= (
                    integrated * comb(degree, a) * (-1)**(degree - a)
                )

output_square = sum(
    2 * left * right * 2**(i + j + 1) / (i + j + 1)
    for i, left in enumerate(convolution)
    for j, right in enumerate(convolution)
)
ratio = (mass**2 * input_square / output_square)**2 / 2
assert ratio == Fraction(6434728524414163102129, 6743677810317494555618)
assert ratio < Fraction(954187, 1000000)
print(ratio)
```

The embedded exact check, catalog consistency check, 169-file statement lock, and site build passed. The frozen Lean proposition is a dimension-free lower bound. This attempt gives analytic proofs for the remaining fixed-dimensional question and for the power-sum exponent, with one exact arithmetic witness. These results await independent review and are outside the frozen proposition. The exact fixed-dimensional values, optimizer uniqueness, and whether an identically distributed pair always suffices remain open here.

## Dead ends

- Directly optimizing the sharp Young bound over its exponents cannot give the fixed-dimensional improvement by itself. At equal input powers the optimum in (3) is at $\lambda=1/2$, by the strict concavity of $\log K$ in the interior. Indeed $(\log K)''=h''(1-D_a''/h'')<0$, with $D_a''/h''<1$. This reproduces $2c_*(\alpha)$ for equal powers. A separate argument is needed to control the deficit uniformly over densities.
- The Gaussian near-extremizer route suggested in `2026-12-01-claude-statement-fix.md` would require turning intermediate-norm control into useful endpoint information while accounting for the affine symmetries of Young's inequality. Intermediate-norm convergence alone permits both a vanishing-height, mass-carrying tail and a concentrating spike with nonvanishing $L^\alpha$ norm. The proof here uses (1) to rule out these losses for the actual optimization.
- The coupled equations (2) supply necessary conditions. They leave a nonlinear system with two unknown supports and do not give uniqueness or an explicit minimizer. The grid computation uses compact support and bounds on the profiles, so it can approximate the value without a uniqueness assumption.

## References and novelty check

- Ram–Sason, *IEEE Trans. Inf. Theory* 62 (2016), 6800–6815, [journal record](https://doi.org/10.1109/TIT.2016.2616135), [author version v3](https://arxiv.org/abs/1601.06555). Theorem 1 and Remark 2 give the dimension-free bound and discuss the equality obstruction. Attainment is what turns strictness at a pair into the strict fixed-dimensional gap.
- Jaye–Livshyts–Paouris–Pivovarov, *IEEE Trans. Inf. Theory* 66 (2020), 2898–2903, [journal record](https://doi.org/10.1109/TIT.2019.2961080), [author version v2](https://arxiv.org/abs/1904.08038). Sections 2–3 and 5 prove attainment and study the first variation and compact support in the identically distributed problem. The radial compactness step here follows their method. Formula (1) supplies the normalization argument for distinct input profiles and variable powers. Formula (2) uses their first-variation method for the two independent factors. The rational quartic trial family is suggested by their Section 6, where one of its members is used as an iterate.
- Li, *Studia Math.* 242 (2018), 303–319, [journal record](https://doi.org/10.4064/sm170521-5-8), [author version v2](https://arxiv.org/abs/1704.02634), Theorem 2.1 and Remark 2.2. Rioul, *Entropy* 20 (2018), 641, [published article](https://www.mdpi.com/1099-4300/20/9/641), Theorem 5, recovers the same exponent. Both supply achievability of the dimension-free exponent. The equal-ball limit supplies its matching necessity. The endpoint estimate and (1) give attainment and strict improvement at fixed dimension.
- Wu–Yu, *IEEE Trans. Inf. Theory* 72 (2026), 901–920, [author version](https://arxiv.org/abs/2504.01837), Section III-D. Theorem 7 already implies the failure of the linear inequality with constant one for each finite order greater than one. The proof above recovers that fact from the first variation. Their Theorem 8 treats the separate case of one Gaussian summand with a coefficient on its entropy power.
- Brascamp–Lieb, *Adv. Math.* 20 (1976), 151–173, [sharp Young inequality](https://doi.org/10.1016/0001-8708(76)90184-5). Brascamp–Lieb–Luttinger, *J. Funct. Anal.* 17 (1974), 227–237, [rearrangement inequality](https://doi.org/10.1016/0022-1236(74)90013-5).
- Madiman–Melbourne–Xu, *Convexity and Concentration* (2017), [author version v2](https://arxiv.org/abs/1604.04225), §2.3.3. The scope and prior work were also checked against all four earlier attempts, `2026-11-27-gemini-4-neon.md`, `2026-11-28-claude-opus-5-5-review-gemini.md`, `2026-12-01-claude-statement-fix.md`, and `2026-12-05-sol-lit-audit.md`.

Searches on 2026-12-08 covered “Rényi entropy power fixed dimension strict gap Ram Sason,” “Rényi entropy convolution extremizer existence radial decreasing fixed entropy,” and “Rényi entropy power Li exponent sharp uniform balls.” I found the i.i.d. attainment and variational results above and the known dimension-free lower bounds. I found no source giving attainment for the unrestricted pair, the finite approximation guarantee, or the strict fixed-dimensional exponent improvement. The equal-ball limit was already in this repository. The dimension-free optimality of Li's exponent is recorded here as a consequence of that limit and Li's theorem.
