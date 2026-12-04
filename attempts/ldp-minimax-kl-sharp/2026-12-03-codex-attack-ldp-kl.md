---
problem: ldp-minimax-kl-sharp
date: 2026-12-03
attempter: codex-attack-ldp-kl
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The fixed-alphabet sharp KL constants for unrestricted local privacy and for the frozen Subset Selection family are computable to arbitrary precision, uniformly from a computable privacy parameter. The missing ingredient is an effective compact approximation of a Gaussian decision problem with an unbounded nonnegative parameter and unbounded loss. A finite algorithm can now certify any strict layer-mixture separation, including optimization over nonuniform regular designs.

## Approach

The frozen claim is equivalent to equality of two Gaussian boundary optimizations, by [3]. The proposed numerical separation [1] leaves a narrow global gap. I first considered a direct comparison of four-letter information matrices. Simple positive-semidefinite ordering does not resolve the optimization across regular designs. Instead I use independent Gaussian pilot and main observations generated from one observation, then apply finite games with certified error bounds. This supplies a terminating approximation for both minima, including the neighborhoods of unidentified input directions.

## Claims

Use nats and write $\phi(h,v)=h\ln(h/v)-h+v$ for $h\ge0,v>0$, with $\phi(0,v)=v$. For a positive-definite $d\times d$ covariance $\Sigma$, define $V(\Sigma)$ as the Gaussian minimax risk for observations $N(h,\Sigma)$, $h\in[0,\infty)^d$, and loss $\sum_i\phi(h_i,v_i)$. Let $V_L(\Sigma)$ restrict the parameter to $[0,L]^d$.

1. **[proved]** Given $d$, an upper bound on the diagonal entries of $\Sigma$, and a positive error tolerance, one can choose an explicit finite box $[0,L]^d$ for which $0\le V(\Sigma)-V_L(\Sigma)$ is at most that tolerance, uniformly over all such positive-definite covariances. The value $V(\Sigma)$ is a computable real uniformly from a computable positive-definite covariance matrix.
2. **[proved]** For every $k\ge2$ and computable $E=e^\varepsilon>1$, the two limits $\lim_n\sqrt n R_n^{\rm LDP}$ and $\lim_n\sqrt n R_n^{\rm SS}$ of [3] are uniformly computable reals. Given a tolerance, the same procedure produces admissible fixed channels whose asymptotic constants are within that tolerance of the respective minima. In the Subset Selection case the output is realizable by a finite multiset of equal-weight outputs in the frozen sense.
3. **[proved]** If the frozen Subset Selection optimality proposition is false for any alphabet size and any real $E>1$, a search over rational $E>1$ with these algorithms eventually certifies a counterexample. For each fixed $k$ the set of $E>1$ giving a strict separation is open, and on computable inputs the strict separation admits a semidecision procedure.

## Details

### 1. An effective bound on the parameter tail

The elementary inequalities are $\phi(h,v)\le(h-v)^2/v$ and $\phi(h,\max(v,\eta))\le\phi(h,v)+\eta$. For $h\in[0,T]$, clipping above at $T$ decreases the loss. A crude uniform upper bound for $V(\Sigma)$ is $G=2d(M+1)$ if every diagonal entry is at most $M\ge1$, by using $v_i=\max(1,X_i)$ and $|v_i-h_i|\le |X_i-h_i|+1$.

Take $0<\tau<1/2$ rational. Draw $W\sim N(0,((1-\tau)/\tau)\Sigma)$ independently of $X\sim N(h,\Sigma)$ and construct
$$X^{\rm p}=X+W,\qquad X^{\rm m}=X-\frac{\tau}{1-\tau}W.$$
Both have mean $h$, their cross-covariance is zero, and their covariances are $\Sigma/\tau$ and $\widetilde\Sigma=\Sigma/(1-\tau)$, respectively. Hence they are independent. Such randomization is allowed for constructing a rule because conditional averaging of the actions given $X$ decreases risk by convexity.

Fix $T\ge1$, $0<\eta<1$ and select $J=\{i:X^{\rm p}_i\le T\}$. On $J$, use an approximately minimax rule for the parameter box $[0,2T]^J$ with covariance $\widetilde\Sigma_J$, clipped to $[\eta,2T]^J$. This incurs at most $|J|\eta$ extra risk on the box. On the other coordinates use $v_i=\max(T/2,X^{\rm m}_i)$. Write $M'=M/(1-\tau)$, $c=\tau/(8M)$, and $B_T=2T\ln(2T/\eta)+2T$, an upper bound on each clipped coordinate loss for $h_i\le2T$.

On the pilot event $\|X^{\rm p}-h\|_\infty\le T/2$, all selected $h_i$ lie within $[0,2T]$. Independence of the main observation bounds the selected contribution by $\max_J V_{2T}(\widetilde\Sigma_J)+d\eta$ plus the approximation slack, taking value zero for an empty subset. Selected coordinates with $h_i\le2T$ on the complementary event contribute at most $2d^2 B_T e^{-cT^2}$. Those with $h_i>2T$ are selected with probability at most $\exp(-c h_i^2)$, while their clipped loss is at most $h_i^2/\eta+2T$. If $T$ is sufficiently large that $4T^2\ge1/c$, the resulting supremum over $h_i\ge2T$ is at most $(4T^2/\eta+2T)e^{-4cT^2}$ per coordinate, by monotonicity of each factor $u^2 e^{-cu^2}$ and $e^{-cu^2}$ there. For an unselected coordinate with $h_i\ge T/2$, flooring only decreases the distance from $h_i$, so its risk is at most $2M'/T$ conditionally on the pilot. If $h_i<T/2$ and it is unselected, the pilot event has probability at most $e^{-cT^2}$ and its risk under the main rule is at most $4M'/T+T$ by the quadratic bound. Combining these bounds and taking the approximation slack to zero gives
$$V(\Sigma)\le \max_J V_{2T}(\widetilde\Sigma_J)+d\eta+2d M'/T+\mathcal E(T,\eta,\tau,M,d), \tag{1}$$
where a uniform choice of $\mathcal E$ is the sum of the three preceding exponentially small bounds, including factors $d$ for the last two. At fixed $\eta,\tau,M,d$ this tends effectively to zero as $T$ grows.

To relate each marginal game to a single finite box, let $L\ge2T$. In the full experiment of covariance $\widetilde\Sigma$ take any $h_J\in[0,2T]^J$ and give the nuisance mean $h_{J^c}$ an independent uniform prior on $[0,L]^{J^c}$. For each noise realization $z$ in the full experiment, uniform $U$ and $U+z_{J^c}$ have total variation at most $\sum_{i\notin J}|z_i|/L$ by comparing translated intervals. Integrating over the joint noise shows that the mixed observation is within $d\sqrt{M'}/L$ in total variation of the experiment with observation $N(h_J,\widetilde\Sigma_J)$ and an independent uniform nuisance coordinate vector. This replaces the latter by randomization with a uniform bound independent of $h_J$. A full rule from the box $[0,L]^d$ can be clipped on the coordinates in $J$ only and evaluated in this comparison. Its bounded retained loss is at most $d B_T$, and clipping costs at most $d\eta$. Therefore
$$V_{2T}(\widetilde\Sigma_J)\le V_L(\widetilde\Sigma)+d\eta+d^2 B_T\sqrt{M'}/L.$$
This also covers the empty subset or the full subset where the comparison is unnecessary. By rescaling all coordinates and using the homogeneity of $\phi$,
$$V_L(\widetilde\Sigma)=\frac{1}{\sqrt{1-\tau}}V_{\sqrt{1-\tau}L}(\Sigma)\le\frac{1}{\sqrt{1-\tau}}V_L(\Sigma).$$
For an arbitrary positive tolerance first choose $\tau$ so $(1/\sqrt{1-\tau}-1)G$ is small, then choose $\eta$ small, then $T$ using the explicit terms in (1), then $L$ using the $1/L$ term. This proves effective exhaustion independently of the smallest eigenvalue.

### 2. Computing a certified finite game

It remains to compute $V_L(\Sigma)$. Clip decisions to $[\eta,L]^d$, changing the minimax value by at most $d\eta$. Its loss is then bounded. It has an effective uniform modulus in $h$ and $v$, since $h\ln h$ extends continuously with the explicit usual logarithmic modulus at zero, and $v$ is bounded away from zero. For changes in $h$ the observation law has total variation at most $\tfrac12\sqrt{(h-h')^\top\Sigma^{-1}(h-h')}$ by Pinsker and the Gaussian KL formula. Therefore a finite parameter mesh approximates the supremum risk uniformly over all clipped rules. A finite action mesh changes loss uniformly by its modulus in $v$.

Partition a finite cube containing $[0,L]^d$ and a sufficiently wide Gaussian margin into small rational cubes, with a single extra output for its complement. The tail probability is effectively small uniformly in $h$ by the individual Gaussian tail bounds. The quantized output can simulate the original observation up to any prescribed total variation by uniformly jittering in each cube and using a fixed outside distribution for the complement. For the interior, the continuous Gaussian density differs from its cell average by at most the gradient bound on the cube times its diameter. A bound uniform over the compact parameter range is computable from the density formula and $\Sigma^{-1}$. Thus the volume times this gradient bound times the cell diameter controls the interior $L^1$ error. The outside contribution is at most twice the uniform tail bound. Quantization is a deterministic function of the full observation, so these two simulations compare the minimax risks on both sides. Action discretization can use randomized finite decisions; the original loss remains convex under averaging.

For rational meshes the finite minimax value is the solution of a finite linear program in the probabilities of taking each action at each observed symbol. Its coefficients are Gaussian cell probabilities and bounded losses. Riemann integration of the finite cells with the same explicit gradient bound gives rational certified intervals for the probabilities, and the outside probability follows by summation. Loss entries have computable intervals as well. Rounding each payoff coefficient with a uniform error after accounting for the finite sum changes every strategy's risk by at most the resulting uniform total error. Solving the rational linear programs therefore yields an arbitrary certified bracket for $V_L$ and hence for $V$. Computable entries of a positive-definite $\Sigma$ suffice, since one can search for a positive lower eigenvalue bound and all the estimates above are stable once such a bound is found.

### 3. Effective optimization over staircase channels

Use [3, Claims 1–2] for the fixed-privacy risk limits as minima of $C(Q)$, where $C(Q)=\sup_{p\in\partial\Delta}V(C_{Z(p)}(p,Q))$ and $C_Z$ is the efficient rare-coordinate covariance. Let $A$ have orthonormal columns spanning the tangent plane $\{x:\sum_i x_i=0\}$. With $w_S(i)=1+(E-1)\mathbf1_{i\in S}$ and staircase weights $\mu_S$, put
$$
 G=\sum_S\mu_S A^\top w_S w_S^\top A,\qquad
 I(p)=\sum_S\frac{\mu_S A^\top w_S w_S^\top A}{w_S^\top p}.
$$
The full covariance on the tangent plane is $A I(p)^{-1}A^\top$, and $G/E\preceq I(p)\preceq G$ for all $p$. For fixed identifying designs and a proper nonempty $Z$, the covariance on $Z$ is continuous on the closed face specified by $p_Z=0$. The points with other coordinates positive are dense in that face. Hence $C(Q)$ is the maximum over finitely many such closed faces of the respective $V(C_Z(p,Q))$. This avoids needing a continuity assertion for the exact zero set as it changes at the boundary.

A computable coercivity bound controls the outer optimization. Write $a=\lambda_{\min}(G)>0$. Take a unit eigenvector in tangent coordinates and embed it as $b\in\mathbb R^k$ using $A$. Some coordinate satisfies $|b_i|\ge1/\sqrt k$. At a vertex $p=e_j$ with $j\ne i$, take two rare Gaussian parameters to be the positive and negative parts of the vector $L b$ restricted to coordinates outside $j$. On reconstruction of the tangent shifts their difference is exactly $Lb$ because the missing coordinate is forced by the zero sum. At $L=1/\sqrt a$ the corresponding Gaussian laws have squared Mahalanobis separation at most one by $I(e_j)\preceq G$. Their total variation is at most $1/2$. The coordinate $i$ has true means $0$ and $L|b_i|$ in some order. Pointwise, the minimum of the average of their two $\phi$ losses is $L|b_i|\ln 2/2$, by differentiating the sum in the common action. Integrating against the smaller of the two densities gives
$$C(Q)\ge\frac{\ln2}{4\sqrt{k}}\,a^{-1/2}. \tag{2}$$
At an unidentified channel $C(Q)=+\infty$ by [3].

An explicit finite upper bound for $C$ at uniform singleton randomized response follows from its identifying information and the crude marginal Gaussian risk bound in §1. Take a computable rational cap $B$ strictly above this uniform singleton value. Truncating the outer objective to $C\wedge B$ preserves both design minima. By (2) this objective equals $B$ on a whole effectively specified neighborhood of the singular designs. Away from that neighborhood $G$ has a known positive eigenvalue lower bound, so all information inverses vary with a computable modulus. In more detail, the denominator $w_S^\top p$ is in $[1,E]$ and all information entries are bounded by explicit finite sums. The same holds for their first derivatives in the face coordinates and weights on any region with a lower eigenvalue bound. For proper $Z$, nonzero vectors supported on $Z$ have squared projection onto the tangent plane at least $1/k$ times their squared norm. This gives a uniform positive lower eigenvalue bound for all their covariance matrices from an upper bound on $\|I(p)\|$. Finally, Gaussian garbling and scaling give $V(c\Sigma)=\sqrt c V(\Sigma)$ and monotonicity in the positive-semidefinite order, so a covariance operator norm bound gives an effective modulus of the Gaussian value. These facts give an effective uniform modulus of the truncated objective. To evaluate it with a computable design, compare the approximate smallest eigenvalue against a threshold strictly inside the neighborhood on which the cap is attained. On the other side a smaller positive eigenvalue threshold suffices for the inverse and the face meshes. The overlap makes the comparisons effective even when the eigenvalue equals one of the thresholds.

For compact design search, set $\nu_S=\mu_S/\sum_{S'}\mu_{S'}$. The normalized feasible polytope is the rational polytope
$$\nu\ge0,\quad \sum_S\nu_S=1,\quad
\sum_{S:i\in S}\nu_S=\sum_{S:j\in S}\nu_S\quad\text{for all }i,j.$$
If the common inclusion frequency is $s_0$, the original weights are $\mu_S=\nu_S/(1+(E-1)s_0)$. This parametrizes every valid staircase design and each layer is the corresponding rational face. Rational grids on convex combinations of the finitely many rational vertices provide effective finite nets. For each grid point compute the face maxima of $V$ using the covariance moduli just proved, then minimize over the grid and over the finite layers as appropriate. The global modulus controls the discretization loss. A rational point on a layer is a regular multiset by clearing denominators, as in [3]. The cap is above the feasible singleton bound, so choosing sufficiently fine grids also gives designs with the stated untruncated objective guarantee. This completes the algorithms for the constants in nats, with division by $\ln 2$ giving bits.

### 4. Strict separation

The same compact net argument, or the uniform coercivity and modulus on any closed privacy interval inside $E>1$, gives continuous constants as functions of $E$. Both are positive by [3]. Hence strict inequality between them persists in a neighborhood of a strict witness. For fixed computable $E$, compute certified intervals for both constants to increasing precision until they separate. If the proposition is false at any real privacy value, there is a rational $E>1$ in the open witness set. Dovetail the computations over positive rational $E>1$ and integers $k\ge2$. Each finite-precision computation terminates, and a strict witness eventually separates its intervals. The procedure does not certify equality from overlapping intervals.

## Verification

Checked the pilot and main covariance and independence calculation, the uniform comparison against translated nuisance cubes, the direction of the two total-variation simulations, the singular-design coercivity, and density of the rational regular-design polytope. All algorithmic approximations have two-sided error bounds before optimizing or searching over privacy parameters. I did not run the large finite games for the proposed four-letter example, and the existence of a strict gap remains unverified.

## Dead ends and novelty check

The direct Fisher comparison leaves incomparable covariance matrices for the candidate mixture and for some single-layer designs. The product-rule upper bound and scalar-oracle lower bound in [3] are too far apart to certify the reported separation at the candidate design. The finite approximation argument resolves the issue of an effective radius and a terminating evaluation but gives large grids at small tolerances. I checked [1–4], the staircase reduction in [5], and the fixed-law asymptotics of [6]. I searched “Gaussian nonnegative mean minimax generalized KL computability,” “LDP exact minimax finite game KL boundary,” and “staircase KL exact minimax regular design.” The computable reduction here strengthens the existence-only compact exhaustion and compact design extrema in [3]. I found no certified strict separation for the frozen family in those sources.

## References

- [1] `2026-11-28-claude-opus-5-5-boundary-local-minimax.md`, Gaussian formulation and numerical four-letter witness.
- [2] `2026-12-02-codex-open-quantum.md`, binary fixed-privacy limit.
- [3] `2026-12-02-codex-scheduled.md`, Gaussian minimax limit and staircase optimization.
- [4] `2026-12-03-codex-wave-ldp.md`, binary varying-privacy limits.
- [5] P. Kairouz, S. Oh, and P. Viswanath, “Extremal mechanisms for local differential privacy,” *J. Mach. Learn. Res.*, vol. 17, no. 17, pp. 1–51, 2016. [Published paper](https://jmlr.org/papers/v17/15-135.html).
- [6] A. Pastore and M. Gastpar, “Locally differentially-private randomized response for discrete distribution learning,” *J. Mach. Learn. Res.*, vol. 22, no. 132, 2021. [Published paper](https://jmlr.org/papers/v22/18-726.html).
