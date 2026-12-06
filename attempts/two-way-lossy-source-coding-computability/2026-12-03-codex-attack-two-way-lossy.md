---
problem: two-way-lossy-source-coding-computability
date: 2026-12-03
attempter: codex-attack-two-way-lossy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Two earlier attempts give a halting algorithm for the unrestricted two-way lossy sum-rate. Their algorithm searches for majorant polynomials of unbounded degree and finite protocol trees of unbounded depth. An explicit derivative bound for a smoothed envelope replaces those searches with finite rational linear programs of polynomial size for fixed source alphabets. With the frozen unary input convention, the mathematical decision algorithm then runs in polynomial time for fixed source alphabets.

## Approach

Write the penalized objective as the least separately concave majorant of a terminal reward on two likelihood simplices, as in the earlier attempts. Use a uniform modulus, contraction, and convolution to bound the required Bernstein polynomial degree explicitly. Constrain the Bernstein coefficients and sample Hessian quadratic forms on rational grids in both the state and direction variables. The coefficient bounds certify the interpolated inequalities over the full domain. A small distortion relaxation and a bounded search over penalties give the desired two-sided rate estimate.

## Claims

1. **[proved]** For each pair of input alphabet sizes and each nonnegative rational penalty \(\lambda\), the least separately concave majorant \(G_\lambda\) of the penalized terminal reward admits an explicit rational linear program that estimates \(G_\lambda(s_0)\) from above to error \(\varepsilon\). With the alphabet sizes fixed, its size is polynomial in \(1/\varepsilon\), the magnitudes of \(\lambda\) and the loss entries, and the bit length of the input rationals.
2. **[proved]** For fixed source alphabet sizes, the frozen unary promise decision problem has a mathematical polynomial-time algorithm, including zero distortion thresholds, and the proof also gives a uniform halting algorithm for variable sizes. The running-time statement uses the prior attempts' finite repair estimate and the fixed-round coding theorem. No kernel proof is supplied.

## Details

### 1. The envelope and its modulus

Use \(k,\ell\) for the two alphabet sizes and \(K=k\ell\). Let \(p\) be the source law and \(S=\Delta_k\times\Delta_\ell\). Its affine coordinates omit the last coordinate in each simplex. The resulting dimension is \(d=k+\ell-2\) and \(S\subset[0,1]^d\). Write \(s=(a,b)\) in full simplex coordinates, \(s_0\) for the uniform pair, \(u_s(x,y)=p(x,y)a_xb_y\) and \(Z(s)=\sum u_s\). Denote the Bayes losses under the unnormalized law \(u_s\) by \(L_1(s),L_2(s)\), minimizing over deterministic local reconstruction maps. Let \(B(s)\) be \(Z(s)\) times the sum of conditional entropies \(H(X\mid Y)+H(Y\mid X)\) under \(u_s/Z(s)\), taking zero at \(Z=0\). The terminal reward is \(F_\lambda=B-\lambda_1L_1-\lambda_2L_2\).

Under an independent uniform reference source, a transcript posterior stays of the form \(a\otimes b\). A message by the first terminal is a finite convex split of \(a\) with \(b\) fixed, and the other terminal splits \(b\) with \(a\) fixed. The true probability of a reference leaf of weight \(v\) at \(s\) is \(v Z(s)/Z(s_0)\). Therefore the supremum of reference averages of \(F_\lambda\) over finite split trees is \(G_\lambda\), the least separately concave majorant, by grafting subtrees and applying Jensen at each node. Full reveal has reward zero and the entropy reward is bounded above by \(M=k+\ell\), so \(0\le G_\lambda\le M\). With \(C_p=H_p(X\mid Y)+H_p(Y\mid X)\), the optimal rate plus weighted losses is
\[
 \Phi(\lambda)=C_p-K G_\lambda(s_0).
\]
This is the finite-tree reduction in [2026-12-02-codex-solve-wave2.md](2026-12-02-codex-solve-wave2.md), equations (1) and (5). That attempt checks its equivalence with the frozen block problem via the fixed-round Kaspi theorem.

Here is a rationally controllable modulus common to \(F_\lambda,G_\lambda\). Write \(D_{\max,i}=\max d_i\), \(A_0=\log_2(k+1)+\log_2(\ell+1)+\sum_i\lambda_iD_{\max,i}\). Put \(b_v=\min(1,(k+\ell)v)\) and
\[
 \omega(v)= A_0 b_v + 2 h_2(\min(b_v,1/2)).
\]
For any fixed tree with fixed reconstructions, augment its unnormalized law by a fresh paired dummy symbol and a fresh transcript of mass \(1-Z\). Changing \(s\) to \(s'\) at distance \(v\) in the sup norm changes the augmented law by total variation at most \(\|u_s-u_{s'}\|_1\le b_v\). For the latter bound, each missing coordinate changes by at most \((k-1)v\) or \((\ell-1)v\), while \(u_s,u_{s'}\) are dominated pointwise by \(p\). In fact the \(\ell_1\) distance is at most one for this reason. At total variation \(b\), conditional entropy with alphabet size \(m\) changes by at most \(b\log_2 m+h_2(b)\), by decomposing into a common part and residuals with a binary mixture flag. The modulus is independent of the transcript size. The same holds for the bounded losses with their linear total variation modulus. Taking a supremum over the same trees, or just over one-leaf maps for \(F_\lambda\), preserves the modulus. The bound \(h_2(x)\le4\sqrt{x}\) for \(0\le x\le1/2\) follows from \(-x\ln x\le(2/e)\sqrt{x}\), \(-(1-x)\ln(1-x)\le x\), and \(\ln2>1/2\). Thus a rational inverse-power choice in the parameters suffices to make \(\omega(v)\) small.

### 2. An explicit degree and coefficient bound

Take \(0<\varepsilon\le1\), assume \(d\ge1\), and put \(\alpha=\varepsilon/[16(d+1)]\). Choose rational \(0<\eta\le1/4\) with \(\omega(2\eta)\le\varepsilon/16\), and let \(\rho=\eta/[4(d+1)^2]\). Write \(T_\eta(x)=(1-\eta)x+\eta s_0\). For every \(x\in S\) the point \(T_\eta(x)-v\) is in \(S\) whenever \(\|v\|_\infty\le\rho\): each barycentric coordinate has margin at least \(\eta/(d+1)\) before the shift, and each change after restoring the missing coordinates is at most \((d+1)\rho\).

Extend \(G_\lambda\) to \(\mathbb R^d\) by composing with Euclidean projection onto \(S\). Use the nonnegative product kernel \(K_\rho\) of mass one, with each coordinate a scaled multiple of \((1-t^2)^4\) on \([-1,1]\) and zero outside. Let \(g\) be the convolution of the extension with \(K_\rho\), evaluated at \(T_\eta(x)\). On \(S\) the projection acts as the identity inside the integrals. Each integrand is separately concave in \(x\in S\), hence so is \(g\). Also \(|g-G_\lambda|\le\omega(2\eta)\) on \(S\). Globally \(0\le g\le M\). Let \(A\ge1\) be a rational upper bound for the one-variable kernel's derivative \(L^1\) norms through order three before scaling, using the absolute coefficient sums of the polynomial derivatives on \([-1,1]\). The kernel is \(C^3\), including the endpoints. Every partial derivative of \(g\) up to order three is bounded by \(B_0=M A^3\rho^{-3}\), from differentiation under the integral, scaling, and the affine contraction.

Let \(\mathcal B_n g\) be the tensor Bernstein polynomial of equal degree \(n\ge2\) in each coordinate on \([0,1]^d\). For value and individual second partial derivatives the uniform error is at most \(6B_0(d+1)/\sqrt n\). For the value, represent evaluation as the expectation of \(g\) at independent binomial proportions, and bound their summed expected deviations by \(d/(2\sqrt n)\). For a second derivative with respect to two different coordinates, its formula replaces the sampled coefficient by the corresponding forward mixed difference times \(n^2\), with one less binomial trial in each differentiated coordinate. For two derivatives in the same coordinate the multiplier is \(n(n-1)\) and two trials are removed. Express each scaled finite difference by integrating the corresponding second derivative on the one or two forward steps. The mean shifts and the steps together add at most \(4/n\) per coordinate, the variance contribution is at most \(1/(2\sqrt n)\) per coordinate, and \(B_0\) bounds the derivatives of the second derivative. The additional factor \(1-1/n\) in the pure second derivative causes error at most \(B_0/n\). These give the stated bound, including evaluations on box faces.

Take \(n\) large enough that this error is at most \(\min\{\varepsilon/16,\alpha/(2d)\}\), for example by squaring the ratio with numerator \(6B_0(d+1)\) and rounding up. The polynomial
\[
 P_*=\mathcal B_n g-\alpha\sum_{i=1}^d x_i^2+\varepsilon/2
\]
satisfies \(P_*-G_\lambda\ge5\varepsilon/16\) on \(S\) and \(P_*-G_\lambda\le5\varepsilon/8\). Its diagonal Hessian blocks are bounded above in quadratic form by \(-3\alpha I/2\): the block-specific Hessian of \(g\) is negative semidefinite on the relative interior, hence on all of \(S\) by continuity, and the entrywise derivative error has operator norm at most \(\alpha/2\). Its tensor Bernstein coefficients are bounded in absolute value by \(U=M+1\), since those of \(\mathcal B_n g\) are in \([0,M]\), the constant coefficients for \(\varepsilon/2\) equal \(\varepsilon/2\), and \(x_i^2\) has coefficients \(j_i(j_i-1)/(n(n-1))\) in \([0,1]\). Existence of \(P_*\) is enough for feasibility. The algorithm does not evaluate \(g\) or the coefficients of \(P_*\).

### 3. A rational linear program

Use the tensor Bernstein coefficients \(c_j\in[-U,U]\) as variables for a polynomial \(P\) of the prescribed degree. Every mixed partial derivative of order \(q\le3\) has absolute value at most \(2^q U n^q\) on the box. Differentiate the Bernstein representation and use the finite differences of the bounded coefficients. When a coordinate is differentiated beyond its degree the result is zero.

Take a rational simplex grid with denominator \(N\) in each factor, giving sup norm covering distance \(h=1/N\) by rounding the retained coordinates down. Also use a rational direction grid of mesh \(h'=1/J\) on the boundary of the cube \([-1,1]^b\) for each nonzero block dimension \(b\). Rounding a direction while keeping one coordinate with absolute value one gives distance at most \(h'\). Choose \(N,J\) satisfying
\[
 2Undh+\omega(h)\le\varepsilon/8,\qquad
 8Un^3d^3h+8Un^2d^2h'\le\alpha/2.
\]
At each state grid point \(z\), compute a rational upper enclosure \(\overline F(z)\) with \(\overline F(z)-F_\lambda(z)\le\varepsilon/16\). Impose the linear constraints
\[
 P(z)\ge \overline F(z)+\varepsilon/8,\qquad
 v^\top H_{hh}P(z)v\le-\alpha
\]
for both nonempty diagonal blocks \(h\) and all directions \(v\) in the corresponding direction grid. In these two displays \(H_{hh}\) denotes the block of the Hessian for the indicated factor. Each coefficient in these constraints is rational.

The first mesh bound ensures \(P\ge F_\lambda\) on \(S\), by the derivative and reward modulus. For the second, replacing a state by its grid point changes each Hessian entry by at most \(8Un^3dh\). A direction with sup norm one has at most \(d^2\) products of magnitude at most one. Rounding each product of direction coordinates changes it by at most \(2h'\), and the Hessian entries have magnitude at most \(4Un^2\). The second mesh bound controls the total quadratic-form variation by \(\alpha/2\), giving separate concavity. Thus every feasible polynomial majorizes \(G_\lambda\). The real polynomial \(P_*\) is feasible by its value margin and Hessian bound, since all sampled directions have Euclidean length at least one. Minimizing \(P(s_0)\) over this bounded rational polytope therefore returns \(L\) with
\[
 G_\lambda(s_0)\le L\le G_\lambda(s_0)+\varepsilon.
\]
If \(d=0\), there is a single state and no Hessian or smoothing is needed.

Taking \(\eta,\rho,h,h'\) to have inverse sizes bounded by polynomials in \(1/\varepsilon\), \(A_0\), and the degree is possible by the displayed square-root modulus. For fixed \(k,\ell\), the tensor coefficient count, state grid count, and direction grid count are polynomial in those parameters. State and direction evaluations and Bernstein coefficients of the constraints have bit lengths polynomial in the same parameters and in the binary input lengths. To enclose entropies at rational grid points, range-reduce each positive log argument by a power of two to \([1,2]\), then use the atanh series with geometric ratio at most \(1/9\) for the magnitude of successive powers. Express \(0\log 0\) exactly as zero. This gives polynomial-time enclosures, including for very small positive masses. The remaining loss minimization is finite over maps on fixed alphabets. Finally rational linear programming has polynomial bit complexity. This proves Claim 1.

### 4. Rate decision with bounded penalties

Use the exact-zero repair in [2026-12-02-codex-solve-wave2.md](2026-12-02-codex-solve-wave2.md), equations (2)–(4). With hard threshold set \(J=\{i:D_i=0\}\), least positive threshold \(D_+\) when it exists, and \(\theta=\min(1,K\sqrt{|J|t/p_{\min}})\), it gives
\[
 0\le R^*(D)-R^*(D+t\mathbf1)
 \le h_2(\min(\theta,1/2))+
       \theta(\log_2 3+\log_2 K)+C_p\,\frac{t}{D_++t},
\]
omitting the last term when there is no positive threshold. Here \(p_{\min}\) is the least strictly positive source mass. The repair is finite and covers integer distortions with off-diagonal zeros. For additive tolerance \(\gamma\le1\), choose a rational \(t>0\) so this bound is below \(\gamma/4\). The square-root entropy bound means that \(1/t\) can be chosen polynomial in \(K,1/\gamma,1/p_{\min}\) and \(1/D_+\) when present.

For \(D'=D+t\mathbf1\), separation of the closed upward convex rate–distortion set gives
\[
 R^*(D')=\sup_{\lambda\ge0}\bigl(C_p-KG_\lambda(s_0)-\lambda\cdot D'\bigr).
\]
For any point directly below the slice at \(D'\), a strict separating vector has nonnegative entries. Its rate coefficient must be positive since full reveal has zero losses, strictly below the positive targets \(D'\). Normalize by that coefficient to obtain the stated dual. The whole expression is at most \(C_p-t\|\lambda\|_1\) by testing full reveal, and is zero at \(\lambda=0\) by testing constant messages for the unconstrained rate. Thus the search may be restricted to the square \([0,M/t]^2\). Since each tree has losses in \([0,D_{\max,i}]\), the dual expression varies by at most \(\sum_i(D_{\max,i}+D_i')|\lambda_i-\lambda_i'|\). A finite rational penalty grid with the resulting error below \(\gamma/8\) suffices. At each point apply Claim 1 with precision \(\gamma/(8K)\) and evaluate \(C_p\) within \(\gamma/8\). Maximizing the resulting values estimates \(R^*(D')\) to error at most \(3\gamma/8\), hence \(R^*(D)\) to error less than \(\gamma\).

In the frozen unary input, the weight sum, the distortion magnitudes, the positive denominator bounds \(1/D_+\le\max_i b_i\), and \(1/p_{\min}\) are all bounded by the input length when they occur. Take \(\gamma=\min(1/2,1/(2\,\mathrm{prec}))\) so the two promised cases are distinguished by comparing the estimate with the input threshold. The penalty cutoff, its grid size, and all the envelope evaluations are consequently of polynomial size and cost for fixed \(k,\ell\). For variable alphabet sizes the same finite recipe halts. The earlier attempt's binary-tape simulation applies to this discrete algorithm too. This gives the frozen answer in the mathematical sense, and no Lean proof is included here.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I checked the smoothing, the polynomial witness, LP soundness and the dual step (§§2–4) and found no gap. The base reduction and the zero-distortion repair from 2026-12-02 were not re-derived. See `2026-12-06-claude-opus-5-5-review-lp-envelope.md`.


I checked the finite-difference prefactors for pure and mixed Hessian entries, the contraction margin for the missing simplex coordinates, the upper sign of the estimated majorant, the gradient and direction rounding errors, and the orientation of the distortion relaxation and penalty bounds. The size estimate uses the stated unary input convention. In a binary encoding of numerical magnitudes it is instead a polynomial bound in the magnitudes and inverse positive probabilities specified above. The fixed-round coding result and the exact-zero repair are the dependencies already used in the earlier attempts. There is no numerical or kernel certificate claimed here.

## Dead ends

Bounding the change between alternating concavification iterates does not give an error bound to the infinite-round value. The prior polynomial certificate enumeration establishes termination but gives no bound for the degree of a certificate. Testing Hessians only at grid states also leaves possible violations between states. A coefficient bound and a second grid over directions give uniform, finite checks without searching for a suitable degree or doing real quantifier elimination.

## References

- Prior attempts [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) and [2026-12-02-codex-solve-wave2.md](2026-12-02-codex-solve-wave2.md). They establish computability and develop the likelihood envelope and zero-face repair. The new step is an a priori size bound and a finite LP estimate.
- A. H. Kaspi, “Two-way source coding with a fidelity criterion,” *IEEE Trans. Inf. Theory*, vol. 31, no. 6, pp. 735–740, 1985. [Published paper](https://doi.org/10.1109/TIT.1985.1057118)
- N. Ma and P. Ishwar, “The infinite-message limit of two-terminal interactive source coding,” *IEEE Trans. Inf. Theory*, vol. 59, no. 7, pp. 4071–4094, 2013. See Theorem 5 and Section VII-D for the envelope and alternating algorithm. [Author version](https://arxiv.org/abs/0908.3512)
- M. Braverman and J. Schneider, “Information complexity is computable,” *ICALP*, 2016. Their protocol-size approximation treats zero-error function computation. [Published paper](https://doi.org/10.4230/LIPIcs.ICALP.2016.87)
- L. G. Khachiyan, “Polynomial algorithms in linear programming,” *U.S.S.R. Comput. Math. Math. Phys.*, vol. 20, no. 1, pp. 53–72, 1980. [Published paper](https://doi.org/10.1016/0041-5553(80)90061-0)

I checked “interactive two-way lossy source coding finite linear programming infinite-round,” “information complexity computable nonzero error arbitrary relation,” and “separately convex envelope quantitative finite discretization linear programming.” The sources above give the fixed-round, envelope, and rational optimization results. In these sources I found no comparable fixed-alphabet polynomial bound for the bounded-loss two-way rate using the unary parameters of the frozen problem.
