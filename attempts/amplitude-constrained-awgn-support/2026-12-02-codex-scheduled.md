---
problem: amplitude-constrained-awgn-support
date: 2026-12-02
attempter: codex-scheduled
model: GPT-6 (Codex)
type: partial-result
status: unverified
---

## Summary

The support size of the capacity-achieving scalar AWGN input changes at only finitely many amplitudes in every compact subinterval of $(0,\infty)$. An analytic scalar function determines the support size near any candidate transition, including a higher-order zero of that function. The same function determines the local regularity of capacity. Its sign as the amplitude increases remains open in general. A separate support bound gives the sharp leading constant for constellations within $A^{-\beta}$ nats of capacity when $0<\beta<1$, and doubles the leading coefficient in the published lower bound for the exact optimizer.

## Approach

Use the local support theorem of Barletta and Dytso to reduce the true optimizer near any fixed amplitude to finitely many coordinates. The only coordinate that may reach its constraint is the mass at the origin or the squared radius of a pair near the origin. Prove strict negativity of the entropy Hessian in those coordinates and apply the analytic implicit function theorem before imposing the coordinate's nonnegativity.

For the large-amplitude bound, reduce the Gaussian output modulo the input interval. Retain a bounded-density part of the mixture and use the energy-minimizing property of a regular polygon for the resulting circular Gaussian kernel.

## Claims

1. **[proved]** The optimal support size $K(A)$ is locally constant except at a locally finite set of amplitudes. On each open component of the complement, the optimal masses, ordered support locations and capacity are real analytic.
2. **[proved]** At each candidate transition $A_0$, there are real-analytic functions $s,B,L,G$ on a neighborhood of $A_0$, with $s(A_0)=0$ and $L,G>0$. The optimal transition coordinate is $L(A)[s(A)]_+$, where $[z]_+=\max(z,0)$. Here the coordinate is either the mass at the origin or the squared radius of the pair that replaces it. On that neighborhood
   $$
   K(A)=K(A_0)+\mathbf 1_{\{s(A)>0\}},\qquad
   C(A)=B(A)+G(A)[s(A)]_+^2 .
   $$
   The scalar $s$ is the derivative of mutual information with respect to the transition coordinate at zero, after the other masses and locations have been optimized along the local stationary family.
3. **[proved]** Capacity is continuously differentiable for $A>0$. At a sign-changing zero of order $m$ of $s$, capacity is $C^{2m-1}$ and fails to be $C^{2m}$ there. Its one-sided derivatives of order $2m$ differ by $(2m)!\,G(A_0)c^2$, with the larger value on the larger-support side, where $c$ is the leading Taylor coefficient of $s$. If $s$ has an even-order zero with positive leading coefficient, the support would have an isolated dip and capacity would be analytic there. Global support monotonicity is equivalent to every actual transition having odd order and positive leading coefficient.

4. **[proved]** Let $K_\epsilon(A)$ be the least number of atoms of any input on $[-A,A]$ with information gap at most $\epsilon$ nats under unit noise, so $K_0(A)=K(A)$. Write $L=2A$ and $R=\ln(1/(\epsilon+1/L))$. For all sufficiently large $R$,
   $$
   \left(\frac{2\pi K_\epsilon(A)}L\right)^2\ge R-O(1)
   $$
   with an absolute constant. In particular, $\liminf_{A\to\infty} K(A)/(A\sqrt{\ln A})\ge1/\pi$. The proof also gives the exact best circular $\chi^2$ approximation by a Gaussian mixture with at most $K$ atoms, attained by equal masses at equally spaced points.
5. **[proved]** If $\epsilon(A)\to0$ and $\liminf_{A\to\infty}2A\epsilon(A)>\sqrt{2\pi e}$, then
   $$
   K_{\epsilon(A)}(A)=(1+o(1))\frac{A}{\pi}\sqrt{\ln(1/\epsilon(A))}.
   $$
   For $\epsilon(A)=A^{-\beta}$ with $0<\beta<1$, the leading coefficient in units of $A\sqrt{\ln A}$ is $\sqrt\beta/\pi$. An explicit uniform grid attains the bound to leading order.

## Details

### Local coordinates and the objective (Claims 1 and 2)

Take unit noise and measure information in nats. Write $\varphi$ for the standard Gaussian density, $p=\varphi*P$ for the output density, and
$$
i_p(x)=-h(Z)-\int_{\mathbb R}\varphi(y-x)\log p(y)\,dy .
$$
For $P=P_{A_0}^\star$, the KKT function is $i_p-C(A_0)$. Theorem 3 and the proof of that theorem in Barletta–Dytso give a neighborhood of $A_0$ on which each positive support point at $A_0$ persists uniquely, its mass and location converge to their values at $A_0$, and the boundary points stay at $\pm A$. Their Theorem 2 rules out inactive contacts and degenerate support points anywhere in the interior except at zero. Symmetry and the four origin cases in the proof of Theorem 3 give the following local description.

- If zero is absent and the KKT inequality is strict at zero, no nearby atom occurs there. If zero is a nondegenerate support point, it persists as a single atom at zero.
- If zero is an inactive contact, the only possible extra atom is at zero, with mass $t\ge0$ converging to zero.
- If zero is a degenerate support point, its positive mass either stays at zero or becomes a symmetric pair with squared radius $t\ge0$ converging to zero. The total mass of the central group converges to the original positive mass. Corollary 1 of Barletta–Dytso gives $i_p''(0)=0$ and $i_p^{(4)}(0)<0$ in this case.

For every ordinary symmetric pair with positive location $a$, use the density
$$
g_a(y)=\tfrac12\{\varphi(y-a)+\varphi(y+a)\}
      =\varphi(y)e^{-a^2/2}\cosh(ay).
$$
Use the total mass of each group, with the endpoint group $\pm A$ receiving the residual mass. Let $u$ collect the independent masses other than $t$ and the ordinary positive interior locations. In the inactive-contact case, include $t\varphi$ in $p$ and subtract $t$ from the residual endpoint mass. In the split case, keep the total central mass $w$ among the $u$ coordinates and represent its density by $wR_t$, where
$$
R_t(y)=\varphi(y)e^{-t/2}\sum_{k\ge0}\frac{t^k y^{2k}}{(2k)!}.
$$
Thus $R_t=g_{\sqrt t}$ for $t\ge0$. Near the parameters at $A_0$ all ordinary coordinates can vary in an open set because the masses are positive and the distinct ordinary locations are strictly ordered. In a transition chart the one extra constraint is $t\ge0$, with a sufficiently small upper bound to keep any new pair inside the ordinary locations. Write $F(A,u,t)=-\int p\log p-h(Z)$, dropping $t$ when there is no transition coordinate.

**Analytic extension of $F$.** Complexify the parameters in a small polydisc around the real base point. On the positive tail the single endpoint term
$$
E_+(y)=\tfrac12 w_A\varphi(y-A)
$$
dominates, where $w_A$ is the residual group mass. Indeed, the real parts of the other Gaussian exponents are at a uniform positive distance below $\operatorname{Re} A$. For $R_t/\varphi$ use the bound $e^{|t|/2+\sqrt{|t|}|y|}$ and shrink the disc so that $\sqrt{|t|}<\operatorname{Re} A$ with a uniform gap. The same argument with $-A$ works on the negative tail. Thus on either tail $p=E_\pm(1+\rho_\pm)$ with $|\rho_\pm|\le1/2$ for $|y|$ sufficiently large, uniformly in the polydisc. Take $\log E_\pm$ from its explicit Gaussian exponent and the holomorphic log of $w_A/2$ about the positive base mass. Add the convergent power series for $\log(1+\rho_\pm)$. On the remaining compact interval in $y$, shrink the disc again so that $|p/p_0-1|\le1/2$ uniformly, where $p_0$ denotes the real base density. Use $\log p_0+\log(p/p_0)$. For real parameters all these logs agree with the real log, and in particular $p$ stays positive for small negative $t$. The absolute value of the integrand is dominated by a constant times $(1+y^2)\exp(-y^2/2+M|y|)$ for some finite $M$. Holomorphic integration therefore gives real analyticity of $F$ across $t=0$. The kernels are normalized on this extension, by the same dominated holomorphic integration and the identity for nonnegative real $t$ and real locations.

**Hessian.** At fixed $A=A_0$, use a straight line in the free coordinates and write dots for derivatives at its base point. Then
$$
\ddot F=-\int_{\mathbb R}\frac{(\dot p)^2}{p_0}\,dy
        -\int_{\mathbb R}(\log p_0)\ddot p\,dy .
$$
The second term on the right equals
$$
\sum_j w_j\,i_{p_0}''(a_j)\dot a_j^2
+\begin{cases}
w\,i_{p_0}^{(4)}(0)\dot t^2/12 & \text{in the split case},\\
0 & \text{otherwise},
\end{cases}
$$
where $j$ ranges over ordinary positive interior locations. Weight-location cross terms vanish since $i_{p_0}'(a_j)=0$. In the split case, $\partial_t R_0=\varphi''/2$ and $\partial_t^2 R_0=\varphi^{(4)}/12$, so the mixed weight-split term vanishes since $i_{p_0}''(0)=0$. All coefficients displayed are nonpositive by KKT and the origin cases above.

For any nonzero coordinate direction, $\dot p$ is nonzero. After division by $\varphi(y)$ it is a sum of polynomials times exponentials with distinct real exponents among $0,\pm a_j,\pm A$. Such a sum can vanish identically only if each polynomial is zero, by taking the largest exponent and passing to $y\to+\infty$ after division by that exponential, then repeating. At each ordinary interior exponent $+a_j$, the linear term detects $\dot a_j$ because $w_j>0$, and the constant term then detects its mass variation. At exponent zero the quadratic term detects $\dot t$ in a split, after which the constant term detects the central mass variation. In the inactive-contact case the constant term detects $\dot t$ directly. This accounts for all independent coordinates since the endpoint mass is residual. Hence the first term is strictly negative for every nonzero direction. The full Hessian in $(u,t)$, or in $u$ alone at an ordinary point, is negative definite. The argument also covers a zero-dimensional $u$, with no stationary equations to solve in those coordinates.

### Selecting the optimal branch (Claims 1 and 2)

At an ordinary point the true local optimizer must satisfy $F_u=0$. Its coordinates converge to the base point, so the implicit function theorem and Hessian prove that it lies on the unique analytic stationary family. The support size is locally constant there.

In either transition chart the theorem first gives an analytic $u=U(A,t)$ with $F_u(A,U(A,t),t)=0$. Set $V(A,t)=F(A,U(A,t),t)$ and $B(A)=V(A,0)$. At $(A_0,0)$,
$$
V_{tt}=F_{tt}-F_{tu}(F_{uu})^{-1}F_{ut}=-\kappa<0 ,
$$
by the negative definite Hessian, and $V_{tt}$ remains negative in a smaller neighborhood. An empty $u$ block contributes zero. The scalar $s(A)=V_t(A,0)$ equals $i_p(0)-i_p(A)$ in the inactive-contact case and $w\,i_p''(0)/2$ in the split case, with $p$ and $w$ taken at $U(A,0)$ and $t=0$. Both expressions vanish at $A_0$. At a simple zero the slope can be computed directly at the base point as $s'=F_{tA}-F_{tu}(F_{uu})^{-1}F_{uA}$.

There is a unique analytic root $\tau(A)$ of $V_t(A,\tau(A))=0$ near $t=0$. The true optimizer lies in these coordinates by the local support theorem and thus has $u=U(A,t)$. If it has $t>0$, interior stationarity forces $t=\tau(A)$. If it has $t=0$, the feasible right derivative must be nonpositive. Strict negativity of $V_{tt}$ now gives $t=[\tau(A)]_+$ in all cases. This identifies the globally optimal law by stationarity in the configurations guaranteed by the local support theorem.

The fundamental theorem of calculus gives $\tau=Ls$, with
$$
L(A)=\left[-\int_0^1 V_{tt}(A,v\tau(A))\,dv\right]^{-1}.
$$
Integration by parts in $v$, using $V_t(A,\tau(A))=0$, gives
$$
V(A,\tau(A))-V(A,0)=-\tau(A)^2\int_0^1 v V_{tt}(A,v\tau(A))\,dv .
$$
Both integrals depend analytically on $A$ by integration over a compact parameter interval. Therefore $G(A)=-L(A)^2\int_0^1 v V_{tt}(A,v\tau(A))\,dv$ is positive and analytic, and $C(A)=B(A)+G(A)[s(A)]_+^2$. At the base point $L(A_0)=1/\kappa$ and $G(A_0)=1/(2\kappa)$. In either chart $t>0$ adds exactly one support point relative to $t=0$.

### Local finiteness, regularity and orientation (Claims 1 and 3)

An analytic $s$ vanishing at $A_0$ is either identically zero locally or has no other zeros in a sufficiently small neighborhood. In the first case the support size is locally constant. In the second case it is constant on each punctured side. Thus every $A_0>0$ has a neighborhood with at most one point where $K$ is not locally constant. A finite subcover gives the compact-interval assertion. On the complement the analytic coordinates give analytic masses and locations. For a split with $t>0$ take the positive analytic square root locally. At a candidate with $s$ identically zero, or with $s$ negative on both punctured sides, the optimizer follows the analytic family with $t=0$ throughout.

The square of the positive part of an analytic function is continuously differentiable. At a sign-changing zero, $s(A)=c(A-A_0)^m+O((A-A_0)^{m+1})$ with odd $m$, so the analytic correction on the larger-support side has first nonzero Taylor term $G(A_0)c^2(A-A_0)^{2m}$. The correction vanishes on the other side, giving the claimed derivative difference. At an even-order zero with $c>0$ the analytic expression $B+Gs^2$ holds on both sides and at the point, while $K$ drops by one at the point itself. Even order with $c<0$ gives no change. Consequently, an odd-order zero with $c<0$, or an even-order zero with $c>0$, violates global monotonicity. If every actual transition is of odd order with $c>0$, each is nondecreasing through the transition point and there are finitely many to cross between any two positive amplitudes.

### Output divergence after reduction modulo the input interval (Claim 4)

Translate the input interval to $[0,L]$. In this section $C(A)$ is the scalar capacity in nats, $Y=X+Z$ with independent $Z\sim N(0,1)$, and $\varphi$ is the density of $Z$. Let $W=Y\bmod L$ take values in $[0,L)$ and let $U_L$ denote the uniform law there. If $f$ is the density of $Y$, the density of $W$ is $w(u)=\sum_{j\in\mathbb Z}f(u+jL)$. The difference $h(Y)-h(W)$ equals the integral of $\sum_j f(u+jL)\ln(w(u)/f(u+jL))$ over $[0,L)$, which is nonnegative. The entropies are finite by the Gaussian tails and the strict positivity and continuity of the periodic density. Uniform input gives $W\sim U_L$, so $C(A)\ge\ln L-h(Z)$.

Use the McKellips test density
$$
q(y)=\frac{1}{L+b}
\begin{cases}
1,& 0\le y\le L,\\
\exp((1-d(y,[0,L])^2)/2),& y\notin[0,L],
\end{cases}
\qquad b=\sqrt{2\pi e},
$$
where $d$ denotes distance. The two tails of the unnormalized density have total integral $b$. For fixed $x\in[0,L]$, the two tail corrections in $D(N(x,1)\|Q)$, relative to $\ln(L+b)-h(Z)$, are each half of
$$
\int_a^\infty ((z-a)^2-1)\varphi(z)\,dz
=-a\int_a^\infty(z-a)\varphi(z)\,dz\le0,
$$
with $a=x$ and $a=L-x$, respectively. The equality follows by integrating the derivative of $(z-a)\varphi(z)$. Averaging the conditional divergences gives $I(X;Y)+D(P_Y\|Q)$, so
$$
C(A)\le\ln(L+b)-h(Z),\qquad
D(P_Y\|Q)\le\epsilon+\ln(1+b/L)
$$
for every input with $C(A)-I(X;Y)\le\epsilon$.

Write $Q^{\rm mod}$ for the image of $Q$ modulo $L$. Its uniform component has mass $L/(L+b)$, so $\operatorname{TV}(Q^{\rm mod},U_L)\le b/(L+b)$. Use the squared Hellinger distance $H^2(P,Q)=\int(\sqrt p-\sqrt q)^2$. The inequalities $H^2\le 2\operatorname{TV}$ and $H^2\le D(P\|Q)$, data processing for relative entropy, and the triangle inequality for $H$ give
$$
H^2(P_W,U_L)\le 2\{\epsilon+\ln(1+b/L)+2b/(L+b)\}
=O(\epsilon+1/L).
\tag{1}
$$

### Removing concentrated input mass (Claim 4)

Write $\delta=H^2(P_W,U_L)$ and assume $L\ge1$. Partition $[0,L)$ into $\lceil L\rceil$ equal cells of length $\ell\in[1/2,1]$. For this step reduce $X$ modulo $L$ as well, since its Gaussian-smoothed law on the circle depends only on that image. If $X\bmod L$ is in a cell, the conditional probability of $W$ lying in the same cell is at least $\ell\varphi(1)\ge q_0=\varphi(1)/2$. To see this, before reducing the output modulo $L$, integrate the Gaussian centered at the representative of the input over the cell.

Let $B$ be the union of cells with input mass exceeding $(4/q_0)\ell/L$, and let $\theta=P(X\bmod L\in B)$. Then $P_W(B)\ge q_0\theta$ and $P_W(B)\ge4U_L(B)$. Cauchy–Schwarz applied on $B$ gives
$$
\delta\ge\big(\sqrt{P_W(B)}-\sqrt{U_L(B)}\big)^2
\ge P_W(B)/4\ge q_0\theta/4.
$$
For $\epsilon+1/L$ sufficiently small, (1) ensures $\theta\le1/2$. Condition the input on the complementary cells, and denote its output law modulo $L$ by $P_g$. The conditioned input uses at most as many atoms as the original. Since the original wrapped output is a mixture with weight $1-\theta$ on $P_g$, their total variation distance is at most $\theta$. Thus $H^2(P_g,U_L)\le2\delta+4\theta=O(\epsilon+1/L)$.

The conditioned input's mass in each cell is at most $(8/q_0)\ell/L$. Extend this conditioned input periodically to the real line, with one copy of the probability measure per period. Its convolution with $\varphi$ equals the wrapped output density on $[0,L)$. For a point $u$ in a cell of the extended grid, the cells $j$ steps to its right and left, $j\ge1$, are at least $(j-1)\ell$ from $u$. The sum over cells of the supremum of the kernel on each cell is bounded by
$$
\varphi(0)+2\sum_{j\ge1}\varphi((j-1)/2)<\infty.
$$
It follows that $dP_g/dU_L\le M$ for an absolute $M$. Under this bound
$$
\chi^2(P_g\|U_L)\le(\sqrt M+1)^2 H^2(P_g,U_L)=O(\epsilon+1/L),
\tag{2}
$$
by factoring the squared difference of the densities. Conditioning avoids assuming that the original near-optimal mixture has a bounded density ratio when $\epsilon$ is larger than order $1/L$.

### The exact circular approximation bound (Claim 4)

For a wrapped input with at most $K$ atoms, write $\theta_i=2\pi x_i/L$ for its angles and $p_i$ for its masses. Put $r=\exp(-4\pi^2/L^2)$. Parseval in uniform probability measure and the Gaussian characteristic function give
$$
1+\chi^2(P_W\|U_L)=\sum_{k\in\mathbb Z}r^{k^2}\left|\sum_i p_i e^{ik\theta_i}\right|^2
=\sum_{i,j}p_i p_j\,a(\cos(\theta_i-\theta_j)),
$$
where $a(\cos t)=\sum_{k\in\mathbb Z}r^{k^2}e^{ikt}$. The Jacobi product expresses $a(s)$ as
$$
a(s)=\prod_{n\ge1}(1-r^{2n})(1+2r^{2n-1}s+r^{4n-2}).
$$
Writing the second factor as $(1-r^{2n-1})^2+2r^{2n-1}(1+s)$ shows that all derivatives of each finite product are nonnegative on $[-1,1]$. The products converge uniformly on compact subsets of complex $s$ since the factor differences from 1 are uniformly summable there. All derivatives therefore converge locally uniformly, making $a$ absolutely monotone on $[-1,1]$.

Use the auxiliary polynomial $h$ constructed in the proof of Cohn and Kumar's Theorem 1.2 for the regular $K$-gon and potential $v\mapsto a(1-v/2)$ of squared chordal distance $v$. Indeed, the polygon is a spherical $(K-1)$-design on the circle by the roots-of-unity sum and has $\lfloor K/2\rfloor$ distinct inner products between distinct vertices, so it is sharp. Their polynomial has degree at most $2\lfloor K/2\rfloor-1\le K-1$. It minorizes $a$ on $[-1,1)$ and agrees at those inner products. By continuity $h(1)\le a(1)$. Its nonconstant Fourier coefficients on the circle, in $h(\cos t)$, are nonnegative by the positive-definiteness property in their proof. Write $h_0$ for its constant coefficient. For any probabilities on at most $K$ distinct angles and using the same diagonal correction as in their Section 4,
$$
\sum_{i,j}p_i p_j a(\cos(\theta_i-\theta_j))
\ge h_0+(a(1)-h(1))\sum_i p_i^2
\ge h_0+\frac{a(1)-h(1)}{K}.
$$
For the first inequality, sum $h$ over all pairs using its Fourier coefficients and add the exact difference on the diagonal. Both inequalities are equalities for equal masses on the regular $K$-gon, since all its nonconstant moments through degree $K-1$ vanish. For $K=1$ every one-point law has the same energy. Thus the minimum circular $\chi^2$ over arbitrary probabilities supported on at most $K$ points is exactly
$$
2\sum_{m\ge1}\exp\big(-(2\pi K m/L)^2\big).
\tag{3}
$$
This applies to $P_g$ from (2), since its conditioned input has at most $K$ points. Keeping the $m=1$ term in (3) gives $2e^{-(2\pi K/L)^2}\le O(\epsilon+1/L)$ and hence Claim 4. In the exact case $R=\ln(2A)$.

### Uniform grid achievability (Claim 5)

Take the $K$ equiprobable inputs $(j+1/2)L/K$ for $0\le j<K$. Their wrapped input moments vanish except at multiples of $K$, where their moduli are one. For this input, set $a=(2\pi K/L)^2$. As $D(P_W\|U_L)\le\chi^2(P_W\|U_L)$,
$$
D(P_W\|U_L)\le 2\sum_{m\ge1}e^{-am^2}\le\frac{2}{e^a-1}.
$$
Since $h(Y)\ge h(W)=\ln L-D(P_W\|U_L)$, the capacity upper bound gives
$$
C(A)-I(X;Y)\le \ln(1+b/L)+\frac{2}{e^a-1}.
$$
When $\gamma=\epsilon-\ln(1+b/L)>0$, it suffices to take
$$
K=\left\lceil\frac{L}{2\pi}\sqrt{\ln(1+2/\gamma)}\right\rceil.
$$
Under the conditions of Claim 5, $\gamma$ is bounded below by a positive constant multiple of $\epsilon$ for all sufficiently large $A$, and $\epsilon+1/L$ is bounded above by a constant multiple of $\epsilon$. The grid and Claim 4 therefore give matching leading terms. At gaps below the boundary scale, Claim 4 still gives the lower coefficient $1/\pi$ in units of $A\sqrt{\ln A}$, while this grid estimate needs $\epsilon>\ln(1+b/L)$.

## Verification

The proofs use the published KKT and local support conditions and standard analytic implicit function and integration theorems. The split factors $1/2$ and $1/12$ can be checked by expanding $R_t=\varphi+t\varphi''/2+t^2\varphi^{(4)}/24+O(t^3)$ at fixed $y$. The elimination of $u$ uses the Schur complement of the same Hessian at both types of transition. At a simple zero the formulas specialize to linear mass growth or square-root radius growth and the second-derivative difference $s'(A_0)^2/\kappa$, consistent with the three scalar cases treated by Liu–Xu–Xu. I checked the split coefficients with exact rational arithmetic using the Gaussian derivative recurrence, and checked the attempt’s metadata and rendering with the catalog parser. The result is an analytic proof and awaits independent review.

For Claims 4 and 5, the proof was checked by recovering the Gaussian tail correction from the two conditional tails, by checking that the Cohn–Kumar polynomial attains equality for equal masses and that the weighted diagonal correction has the required sign, and by checking the wrapped density of the grid through its vanishing moments. For $K=2$, (3) also follows directly: the kernel $a$ is increasing in the cosine of the separation, so opposite points minimize the off-diagonal term. Equal masses then minimize the full energy because $a(1)\ge a(-1)$. The estimates concern the information-theoretic capacity formulation and use no computed optimizer or numerical certificate. They leave open the global support monotonicity question.

## Dead ends

Using the ordinary radius as a split coordinate gives zero location Hessian at the origin. At that point the density derivative with respect to radius vanishes by symmetry and the remaining second-order term is proportional to the vanishing KKT curvature. The squared radius gives an independent density variation and a nonzero Hessian. The negative Hessian then controls the response to the transition coordinate, while the orientation requires the amplitude derivative $F_{tA}-F_{tu}(F_{uu})^{-1}F_{uA}$ or, at a higher-order zero, the first nonzero Taylor coefficient. The argument gives no general sign for those amplitude derivatives.

Using the unconditioned mixture's maximum density in the Hellinger-to-$\chi^2$ step fails to yield the sharp coefficient uniformly when $L\epsilon\to\infty$. Indeed, mixing an optimal input with a point mass of weight of order $\epsilon/\ln L$ keeps the information gap at most $\epsilon$ by concavity and $C(A)=O(\ln L)$, while its wrapped density ratio at the atom can grow as $L\epsilon/\ln L$. The conditioning step incurs only $O(\epsilon+1/L)$ squared Hellinger error.

## Novelty check

I searched for amplitude-constrained Gaussian support transitions together with “accumulation,” “analytic implicit function,” and “Hessian.” I checked Barletta–Dytso, Theorem 2, Corollary 1 and Section 4, and Liu–Xu–Xu, Sections V, VI and VIII. Barletta–Dytso give the local support topology and continuity. Liu–Xu–Xu give transversality, splitting and rate-loss laws for the first transitions, including an implicit-function argument and the effect of reoptimizing the old input in the third scalar case. Their preprint reports interval certificates through the first three scalar transitions. Those certificates were outside this attempt’s verification. The earlier repository attempt numerically continues the families and uses the squared radius for its quadratic amplitude expansion. I found no prior statement of local finiteness or of the analytic branch rule at arbitrary scalar amplitudes, including nonsimple and identically zero cases.

For Claims 4 and 5 I checked Wang–Barletta–Dytso, Theorem 1 and Section 3, Barletta–Dytso, Theorems 2–4, and Thangaraj–Kramer–Böcherer, Section II.A. I searched for “amplitude-constrained Gaussian near-capacity support size leading constant,” “uniformly spaced discrete inputs amplitude constrained Gaussian channel high SNR,” and “amplitude-constrained AWGN support size Fejér.” Wang–Barletta–Dytso use the circle and a rank-based moment bound at frequency $2K$, and obtain leading coefficient $1/(2\pi)$ for exact capacity. An elementary alternative uses the same moment matrix at size $J=\lceil(1+1/R)K\rceil$. The trace and rank bound its squared Frobenius norm below by $J^2/K$, giving the weaker squared-frequency bound $R-\ln R-O(1)$ and the same leading coefficient. The circular energy identity (3) removes the logarithmic loss. It is a specialization of the Cohn–Kumar construction with its positive-weight extension, and the equal-weight Gaussian energy minimizer is explicit in Faulhuber–Steinerberger, Proposition 1.1. Barletta–Dytso prove the order $A\sqrt{\ln A}$ for gaps $A^{-\beta}$ with $\beta\ge1$, with different leading constants in their upper and lower bounds. I did not find the matching coefficient in Claim 5. Wang–Barletta–Dytso also report a related sharp grid-spacing result of Z. Zhang in his 1994 dissertation. I could verify their account but did not obtain the dissertation, so priority for the grid spacing alone is left open. The shared wrapping and Fejér argument was also developed in the repository's [Poisson support attempt](https://github.com/gokhanmergen/information-theory-problems/blob/43e8749/attempts/poisson-channel-discrete-capacity/2026-12-02-codex-quantitative-support.md). The Gaussian tail comparison, removal of concentrated input mass, and circular energy bound together yield matching bounds for the near-optimal class.

## References

- J. G. Smith, “The Information Capacity of Amplitude- and Variance-Constrained Scalar Gaussian Channels,” *Information and Control* 18 (1971), 203–219. [Publisher record](https://doi.org/10.1016/S0019-9958(71)90346-9).
- L. Barletta and A. Dytso, “On the Evolution of the Capacity-Achieving Input Support for the Amplitude-Constrained AWGN Channel,” 2026. [arXiv:2609.10039](https://arxiv.org/html/2609.10039v1).
- G. Liu, G. Xu and G. Xu, “Support Transitions of the Amplitude-Constrained Gaussian Channel: Location, Splitting Law, and Second-Order Capacity Behavior,” 2026. [arXiv:2611.41093v1](https://arxiv.org/html/2611.41093v1).
- Prior attempt: [2026-11-30-claude-opus-5-5-transition-table.md](2026-11-30-claude-opus-5-5-transition-table.md).
- H. Wang, L. Barletta and A. Dytso, “An Improved Lower Bound on Cardinality of Support of the Amplitude-Constrained AWGN Channel,” Theorem 1 and Section 3. [arXiv:2512.22691v2](https://arxiv.org/html/2512.22691v2).
- L. Barletta and A. Dytso, “Support Size of $\varepsilon$-Capacity-Achieving Inputs for the Amplitude-Constrained AWGN Channel,” *Entropy* 28 (2026), 500. [Published article](https://www.mdpi.com/1099-4300/28/5/500).
- A. L. McKellips, “Simple Tight Bounds on Capacity for the Peak-Limited Discrete-Time Channel,” ISIT 2004. [Publisher record](https://doi.org/10.1109/ISIT.2004.1365385).
- A. Thangaraj, G. Kramer and G. Böcherer, “Capacity Bounds for Discrete-Time, Amplitude-Constrained, Additive White Gaussian Noise Channels,” *IEEE Trans. Inf. Theory* 63 (2017), 4172–4182. [Author manuscript](https://arxiv.org/pdf/1511.08742).
- H. Cohn and A. Kumar, “Universally Optimal Distribution of Points on Spheres,” *J. Amer. Math. Soc.* 20 (2007), 99–148, Sections 4 and 6 and the discussion of regular polygons in Section 9. [Author manuscript](https://arxiv.org/pdf/math/0607446).
- M. Faulhuber and S. Steinerberger, “Maximal Polarization for Periodic Configurations on the Real Line,” *Int. Math. Res. Not.* 2024, 7914–7943, Proposition 1.1. [Author manuscript](https://arxiv.org/abs/2305.01532).
- NIST Digital Library of Mathematical Functions, Jacobi product for $\theta_3$. [Equation 20.5.3](https://dlmf.nist.gov/20.5.E3).
