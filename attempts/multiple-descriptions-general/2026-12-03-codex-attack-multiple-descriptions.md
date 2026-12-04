---
problem: multiple-descriptions-general
date: 2026-12-03
attempter: codex-attack-multiple-descriptions
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I determine the global Zhang–Berger minimum sum rate for the fair binary source with Hamming distortion and lossless central reconstruction, under either equal side-distortion caps or a cap on their average. The earlier cubic construction is optimal over all common auxiliaries and time sharing throughout this regime. I also prove strict local optimality of its tensor products for perturbations retaining the coordinatewise OR central rule and the one-letter side-pair marginals.

## Approach

I tried to move the operational description-dependence budget to a one-letter problem. Conditioning on enough history to control dependence can change the source posterior by more than that budget. The earlier attempts quantify the loss in precisely this step. I studied the exact inner optimum next, to obtain a benchmark for a multiletter separation. The key is to minimize dependence at fixed agreement masses, then to optimize how much of the side distortion is spent on disagreement.

Use bits. Let $D_*=(\sqrt2-1)/2$ and let $D$ be the cap on $(D_1+D_2)/2$. Denote binary entropy by $h$ and finite entropy by $H$.

## Claims

1. **[proved]** On the fair binary Hamming slice $D_0=0$, the minimum sum rate of the full closed Zhang–Berger region equals $2$ at $D=0$, equals $1$ for $D\ge D_*$, and for $0<D<D_*$ equals
   $$
   2-h(p)+2h(p-D)-H(1-p,D,D,p-2D).
   $$
   Here $p$ is the stationary root of the cubic family in `2026-11-26-gemini-4-neon.md`. Equivalently, with $1<t<1+\sqrt2$, put
   $$
   \alpha=\frac{(t-1)^2}{2t},\qquad \beta=\frac{t^2-1}{2},\qquad
   D=\frac{1}{2+1/\alpha+1/\beta},\qquad p=1-\frac{D}{\alpha}.
   $$
   The root is unique in $[2D,1/2]$. The curve is strictly convex and decreasing on $(0,D_*)$. A binary common auxiliary attains it with equal side distortions and equal rates.
2. **[proved]** For any finite alphabets of the frozen Zhang–Berger formula, $|U_0|\le |\mathcal X|+6$ suffices. The raw region in the five rate and distortion coordinates is closed as well as convex, so the frozen closure leaves it unchanged.
3. **[proved]** Fix $0<D<D_*$ and the canonical positive side-pair law $r=(1-p,D,D,p-2D)$ of Claim 1 in one common-auxiliary slice. For every fixed $n$, $r^{\otimes n}$ is a strict local minimizer of $n-H(X^n)+I(Y_1^n;Y_2^n)$ among joint side-pair laws with every coordinate marginal equal to $r$, when $X_i=Y_{1i}\lor Y_{2i}$ at all coordinates. This restricts one multiletter perturbation strategy. The operational region and general Zhang–Berger tightness remain open.

## Details

### 1. Global optimization of each common-auxiliary slice

Because $D_0=0$, the central reconstruction equals $X$ almost surely. Write $p=P(X=1)$ in a common-auxiliary slice, and let $r$ be the law of the two side bits. The slice excess cost is $1-h(p)+I_r(Y_1;Y_2)$. The full sum-rate inequality reads $R_1+R_2\ge 1$ plus its average over the auxiliary. We can complement all the bits in an individual slice to assume $p\le 1/2$. Conversely, any slice can be paired with its bit complement with equal weights to produce a fair source and the same excess cost and distortions.

At fixed $p,r$, the smallest mean of the two Hamming distortions is
$$
\frac12\max\{r_{01}+r_{10},\ |r_{00}-r_{11}-(1-2p)|\}.
$$
This is the binary transport relation of the December 1 attempt. For clarity, disagreement cells always cost a total of one, and an agreement cell costs zero if the source bit matches and two if it differs. The fraction of agreement mass forced to use the wrong bit is exactly the overflow from either agreement cell over the available matching source mass. Their overflows cannot both be positive. This gives the maximum displayed above.

For a slice distortion cap $D$, put $u=r_{00},v=r_{11},2w=r_{01}+r_{10}$. We can take $u\ge v$ since exchanging the two bit labels of the side pair preserves mutual information and moves $u-v$ closer to $1-2p\ge0$ when it was negative. Thus $0\le w\le D$, $u+v=1-2w$, and $|2p-2w-2v|\le2D$.

For fixed $u,v,w$, write $r_{01}=z,r_{10}=2w-z$. The optimum over $z$ has a simple description.
- If $uv\le w^2$, choose $z(2w-z)=uv$. The side bits are independent and the minimum mutual information is zero.
- If $uv>w^2$, the minimum occurs at $z=w$. In the open interval of $z$, the derivative of the mutual information has the sign of
  $$
  z(u+2w-z)(v+2w-z)-(2w-z)(u+z)(v+z)
  =(2z-2w)[uv-z(2w-z)].
  $$
  Thus it is negative below $w$ and positive above it. Endpoint statements follow by continuity.

With $w$ fixed and $u=1-2w-v\ge v$, this minimum is nondecreasing in $v$. It is identically zero when $uv\le w^2$. In the remaining range $r_{01}=r_{10}=w$, and differentiating $2h(v+w)-H(u,w,w,v)$ with respect to $v$ gives the sign of
$$
v(u+w)^2-u(v+w)^2=(u-v)(uv-w^2)\ge0.
$$
Thus it suffices to take the smallest feasible $v$, namely $v=\max(0,p-D-w)$.

Now increase $w$ toward $D$. As long as $v>0$ and the optimized dependence is positive, $v+w=p-D$ is fixed, so the only change in the dependence cost comes from $-H(1-p+D-w,w,w,p-D-w)$. The derivative of the entropy in nats is $\ln(uv/w^2)$, which is positive there. The dependence therefore decreases. Once the covariance condition allows zero cost it remains allowed, since $uv-w^2=(1-p+D)(p-D)-w$ while $v>0$, and $uv=0$ when $v=0$. Therefore $w=D$ gives a minimum. Its optimized dependence is zero if $p\le2D$ or $(1-p)(p-2D)\le D^2$. In the other case the optimal side law is $(1-p,D,D,p-2D)$, whose optimal coupling is the coordinatewise OR. The argument includes zero cell probabilities by continuity.

For $0<D<D_*$, $(1-p)(p-2D)$ strictly increases from zero to a number above $D^2$ on $[2D,1/2]$. Let $p_0$ be the unique crossing. On $[0,p_0]$ the dependence cost is zero and $1-h(p)$ decreases. At $p_0$ the right derivative of the dependence cost is zero, because its mutual information is differentiable at the strictly positive product table and minimized there. Thus the total still decreases just to the right of $p_0$.

On $(p_0,1/2]$ the full slice cost is the explicit four-cell expression above minus $1$. Write $u=1-p,v=p-2D$, use natural logarithms just for derivatives, and put $\alpha=D/u,\beta=D/v$. The derivative with respect to $p$ is
$$\ln\frac{p v (u+D)^2}{u^2(v+D)^2}
 =\ln\frac{(1+2\beta)(1+\alpha)^2}{(1+\beta)^2}.$$
At $p=1/2$ this derivative is positive. Its log argument is $1+4D(1-4D-4D^2)/(1-2D)^2$. At any stationary value put $t=\sqrt{1+2\beta}$, which gives the stated formulas for $\alpha,\beta$. Since both are strictly increasing in $t>1$, the corresponding $D$ increases from $0$ to $D_*$ on $[1,1+\sqrt2]$. The stationary value at each $D$ is unique and is the global slice minimum. Cross multiplication gives the earlier cubic.

Along that optimal branch, the derivative of the minimum in nats with respect to $D$ is its partial derivative, equal to
$$2\ln\frac{D(v+D)}{v(u+D)}=2\ln(\alpha t)=2\ln((t-1)^2/2).$$
It increases strictly from $-\infty$ to zero, proving strict convexity. At the right endpoint $p=1/2$ and the side bits are independent, so the excess is zero. It stays zero at all larger distortion caps. At the left endpoint the side bits must both equal the source, so the excess is one, and the explicit branch tends to this value. Thus the slice minimum extended by zero above $D_*$ is convex and nonincreasing everywhere. Apply Jensen over common-auxiliary slices. Mirroring the attaining slice gives two common values, both side distortions equal $D$, and equal individual information constraints. At equal rates the sum-rate constraint dominates those individual constraints because
$$I(X;Y_1\mid U_0)+I(X;Y_2\mid U_0)
 \le H(X\mid U_0)+I(Y_1;Y_2\mid U_0).$$
This proves the claimed full inner optimum.

### 2. Closure and the cardinality bound

For a general source, a common-auxiliary slice is specified by its conditional law of $(X,Y_0,Y_1,Y_2)$. Preserve the $|\mathcal X|-1$ free source probabilities, the three expected distortions, the two $H(X\mid Y_i)$ for the individual costs, and the single combination $-2H(X)+I(X;Y_0,Y_1,Y_2)+I(Y_1;Y_2)$ within the slice for the sum cost. These are continuous functions of that conditional law. Their averages determine the source, distortions and all three information costs up to the fixed unconditional terms involving $H(X)$. Carathéodory gives at most $|\mathcal X|+6$ slices. The bounded-alphabet joint-law simplex with fixed source marginal is compact. Hence the feasible auxiliary sequence along any convergent sequence of rate-distortion tuples admits a limiting feasible auxiliary. Convexity follows by absorbing independent time sharing into the common auxiliary as in the November 26 attempt. The frozen time-sharing closure is therefore equivalent to the raw formula. In particular no sequence with positive central distortion tending to zero can evade Claim 1.

### 3. Strict local stability under coordinate coupling with the OR rule

Let $A=Y_1,B=Y_2,R=(A,B)$ denote the variables in one slice with law $r$ from Claim 1 and $X=A\lor B$. Let $a,b,x$ now denote the centered and variance-normalized versions of these three bits as functions on the four side-pair states. Write $\rho=\mathbb E[ab]$ and $c=\mathbb E[ax]=\mathbb E[bx]$. If $m=v+D$ is the side marginal and $p=1-u$ the OR marginal, then
$$\rho=\frac{uv-D^2}{m(1-m)}>0,\qquad
  c^2=\frac{m u}{p(1-m)},\qquad
  c^2-\rho=\frac{D^2}{p m(1-m)}>0.$$
The last identity uses $(v+D)^2-v(v+2D)=D^2$.

For a joint law $Q$ of $R^n$ with the fixed one-letter marginals, the excess cost minus its product value equals
$$D(Q\|r^{\otimes n})+D(Q_{X^n}\|P_X^{\otimes n})
    -D(Q_{A^n}\|P_A^{\otimes n})-D(Q_{B^n}\|P_B^{\otimes n}).$$
This follows by expressing each entropy deficit from its product value as a relative entropy. Any nearby law has density $1+f$ relative to $r^{\otimes n}$, with zero mean and zero projection onto each individual-coordinate space. Up to the common factor $1/(2\ln2)$, the quadratic term in the last display is the form of
$$I+P_X-P_A-P_B,$$
where $P_X,P_A,P_B$ are conditional expectation projections onto the respective sequences. This uses the quadratic expansion of relative entropy, and projected densities are obtained by conditional expectation under the product law.

Decompose the mean-zero product function space orthogonally according to the set of coordinates on which its factor is centered. All contributing subsets have size $\ell\ge2$. On a subset of size $\ell$, the three projections are onto the unit tensors $x^{\otimes\ell},a^{\otimes\ell},b^{\otimes\ell}$. The latter two have inner product $\rho^\ell$. Their difference direction is orthogonal to $x^{\otimes\ell}$ and has positive eigenvalue $\rho^\ell$ for the quadratic form. Their normalized sum direction has squared overlap $v_*=2c^{2\ell}/(1+\rho^\ell)$ with $x^{\otimes\ell}$. On its plane with the orthogonal part of $x^{\otimes\ell}$, the form starts with diagonal entries $(-\rho^\ell,1)$ and adds the rank-one projection onto that tensor. Its determinant is $v_*(1+\rho^\ell)-2\rho^\ell=2(c^{2\ell}-\rho^\ell)>0$, and the entry in the orthogonal direction is positive. If the plane degenerates to a line, that line has eigenvalue $1-\rho^\ell>0$. Outside these directions the form is the identity. Thus at any fixed $n$ the quadratic form is positive definite on nonzero admissible perturbations, which proves strict local minimality by the finite-dimensional Taylor remainder. This holds only for the stated fixed marginals and coordinatewise OR coupling.

## Verification

The optimization uses the whole two-bit transport feasible set within each source-prior slice. The two separate symmetries used are bit complementation of the whole slice and relabeling the side pair in the transport problem. Both preserve the required costs in the stated way. The curvature is computed along the unique global slice minimizer. The proof is mathematical, with no Lean theorem claimed.

## Dead ends and novelty check

The full operational problem needs a converse beyond the one-letter inner region. The earlier wringing conversion loses an exponent in the binary stability bound. The local stability result above prevents one fixed-marginal infinitesimal perturbation of the product construction from improving it. Large or nonlocal perturbations remain possible, as do problems with other distortions and nonbinary sources.

I read the prior attempts and checked the published Zhang–Berger abstract, Venkataramani–Kramer–Goyal's primary multiple-description paper, Goyal's discussion of the binary example, and Zhang et al.'s no-excess marginal-rate evaluation. I did not obtain the full 1987 article from a legitimate accessible source. Searches included “binary Zhang Berger exact evaluation lossless central decoder,” “Zhang Berger cubic globally optimal binary Hamming,” and “binary multiple descriptions tensorization strict local stability.” The earlier repo attempt derives the cubic within one family and the December 2 attempt proves its local coefficient for the full inner region. The result above gives a global reduction to that family, proves convexity, and characterizes local product stability under the stated restrictions.

## References

- Earlier attempts `2026-11-26-gemini-4-neon.md`, `2026-12-01-claude-opus-5-5-wringing-outer-bound.md`, `2026-12-02-codex-open-network.md`, and `2026-12-03-codex-wave-md.md`.
- Z. Zhang and T. Berger, “New Results in Binary Multiple Descriptions,” *IEEE Trans. Inf. Theory*, 1987. [Journal abstract](https://doi.org/10.1109/TIT.1987.1057330).
- R. Venkataramani, G. Kramer and V. K. Goyal, “Multiple Description Coding With Many Channels,” *IEEE Trans. Inf. Theory*, 2003. [Published text](https://mandolinraman.github.io/pubs/multiple-description-coding-many-channels.pdf).
- V. K. Goyal, *Beyond Traditional Transform Coding*, UC Berkeley, 1999, Chapter 5. [Dissertation](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1999/ERL-99-2.pdf).
- Y. Zhang, S. Dumitrescu, J. Chen and Z. Sun, “LDGM-Based Multiple Description Coding for Finite Alphabet Sources.” [Author copy](https://www.ece.mcmaster.ca/~sorina/papers/LDGM%20MDC.pdf).
