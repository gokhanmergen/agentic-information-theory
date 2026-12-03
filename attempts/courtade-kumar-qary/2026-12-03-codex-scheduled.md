---
problem: courtade-kumar-qary
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every fixed alphabet size, copying one coordinate up to a symbol permutation uniquely maximizes mutual information in an explicit high-noise interval independent of blocklength. The information deficit bounds the probability of disagreement with the nearest coordinate permutation. At every fixed interior noise level, the deficit has an exact first-order coefficient for perturbations of a coordinate permutation, including perturbations that unbalance the output law.

## Approach

The quadratic term of mutual information measures the degree-one energy of the fiber indicators, weighted by their inverse masses. Hypercontractivity controls both the contribution of rare labels and the Taylor remainder for the other labels. A stability estimate for almost additive indicators identifies the quantizers with nearly maximal quadratic term. Near a coordinate permutation, comparing posteriors with the same marginal law gives a remainder that vanishes with the disagreement probability.

## Claims

1. **[proved]** Put $\rho=1-q\alpha/(q-1)$ and let $C_q(\rho)$ be the one-coordinate information in nats. For every $q\ge2$, $n\ge1$, $f:[q]^n\to[q]$, and $0<\rho\le 2^{-68}q^{-11}$,
   $$
   C_q(\rho)-I(f(X);Y)\ \ge\ 2^{-52}q^{-7}\rho^2
      \min_{i,\pi}\Pr[f(X)\ne\pi(X_i)] .
   $$
   In particular the high-noise interval and the stability constant depend only on $q$. The minimization is over coordinate indices and symbol permutations.
2. **[proved]** Fix $0<\rho<1$ and a coordinate permutation $g$. Write $\delta=\Pr[f(X)\ne g(X)]$, $t=1/(4\sqrt q)$, $\theta=\min\{1,\ln\rho/\ln t\}$, and $L=\ln[(1+(q-1)\rho)/(1-\rho)]$. Then
   $$
   0\le \rho L\delta-[C_q(\rho)-I(f(X);Y)]
   \le \frac{2q}{1-\rho}\,\delta^{1+\theta/2}.
   $$
   In particular, the deficit is $\rho L\delta+o(\delta)$ as $\delta\downarrow0$, uniformly over blocklength at each fixed $q,\rho$. If $0<\delta\le [\rho L(1-\rho)/(4q)]^{2/\theta}$, the deficit is at least $\rho L\delta/2$.

## Details

### The noise operator

All expectations and norms use the uniform product probability measure. Let $T_s$ independently retain each coordinate with probability $s$ and otherwise resample it uniformly. The one-use channel in the problem is exactly $T_\rho$. Its block transition matrix is symmetric and doubly stochastic, so $Y$ is uniform and
$$
P_a(y)=\Pr(f(X)=a\mid Y=y)=T_\rho F_a(y),
\qquad F_a=\mathbf 1_{\{f=a\}},\quad p_a=\mathbb E F_a .
$$
Use the orthogonal decomposition obtained by tensoring the constant and mean-zero spaces of the individual coordinates. Write $z_{=k}$ for the projection of $z$ onto the terms involving exactly $k$ mean-zero factors. Then $T_s z_{=k}=s^k z_{=k}$. For a coordinate permutation the marginal is $u=1/q$ in each label and the posterior is $u+\rho(G_a-u)$, where $G_a=\mathbf 1_{\{g=a\}}$. Its information is $C_q(\rho)=\ln q-h_{\rm nat}(\alpha)-\alpha\ln(q-1)$.

We use $\|T_t z\|_4\le\|z\|_2$ and its self-adjoint dual $\|T_t z\|_2\le\|z\|_{4/3}$. To see the first inequality, in one coordinate write $z=m+b$ with $\mathbb E b=0$ and $v=\mathbb E b^2$. The uniform atom bound gives $|\mathbb E b^3|\le\sqrt q\,v^{3/2}$ and $\mathbb E b^4\le qv^2$. The fourth-power expansion, with $2|m|\sqrt v\le m^2+v$, is bounded by
$$
m^4+(6t^2+2t^3\sqrt q)m^2v+(qt^4+2t^3\sqrt q)v^2
\le (m^2+v)^2
$$
at $t=1/(4\sqrt q)$. For tensorization, write the product as two blocks with output variables $x,y$. Applying the second block operator first, followed by the first, gives an $L_y^4(L_x^4)$ norm bounded by the $L_y^4(L_x^2)$ norm after the second block. Minkowski bounds this by the $L_x^2(L_y^4)$ norm, which in turn is bounded by the original $L_x^2(L_y^2)$ norm. Induction gives the claim for all $n$. In particular, for $0\le s\le t$ and any centered $z$,
$$
\|T_s z\|_4\le (s/t)\|z\|_2,qquad
\|T_s(z-\mathbb E z)\|_2\le (s/t)\|z\|_{4/3}
\quad\text{for arbitrary }z\text{ in the second inequality}.
\tag{1}
$$
For the first bound apply the $2\to4$ inequality after $T_{s/t}$. For the second use the spectral bound on the centered part of $T_t z$ and duality. A polynomial of degree at most $k$ also satisfies $\|z\|_4\le t^{-k}\|z\|_2$, by applying $T_t$ to $\sum_{j=0}^k t^{-j}z_{=j}$.

### Stability of almost additive indicators

Let $F$ be one indicator with mean $p$. Write its degree-at-most-one projection as $A=p+\sum_i b_i$, with each $b_i$ centered and depending on coordinate $i$. Set $\epsilon=\|F-A\|_2^2$, $v_i=\|b_i\|_2^2$, and $V=\sum_i v_i=p(1-p)-\epsilon$. The degree-two part of $A^2-A$ is $B=2\sum_{i<j} b_i b_j$. As $F^2-F=0$,
$$
\|B\|_2^2
= \mathbb E[B(A-F)(A+F-1)]
\le \sqrt\epsilon\,\|B\|_4\,\|A+F-1\|_4
\le 2 t^{-3}\sqrt\epsilon\,\|B\|_2.
$$
Here $\|A\|_2\le1$ and $\|F-1\|_4\le1$. Orthogonality and independence give
$\sum_{i<j}v_i v_j=\|B\|_2^2/4\le t^{-6}\epsilon$.
If $V>0$, choose $i$ maximizing $v_i$. Since $V(V-v_i)\le 2\sum_{j<k}v_jv_k$, the indicator
$J=\mathbf 1_{\{\mathbb E[F\mid X_i]\ge1/2\}}$
disagrees with $F$ with probability at most
$$
2\mathbb E\operatorname{Var}(F\mid X_i)=2(\epsilon+V-v_i)
\le 2\epsilon+4t^{-6}\epsilon/V.
\tag{2}
$$
The rounding step uses $\min(c,1-c)\le2c(1-c)$ for $c\in[0,1]$.

Take
$$
\tau=t^4/64=2^{-14}q^{-2},\qquad d_0=t^4/4096=2^{-20}q^{-2},
\qquad \eta=d_0\tau t^6/16=2^{-50}q^{-7}.
$$
Suppose all $p_a\ge\tau$, and put $\Delta=\sum_a\epsilon_a/p_a$, where $\epsilon_a$ is the squared degree-$\ge2$ energy of $F_a$. If $\Delta\le\eta$, then $1-p_a\ge\tau$ and $\epsilon_a\le p_a\eta$, so $V_a\ge p_a(1-p_a)/2>0$. By (2) the sum of rounding errors is at most
$$
2\sum_a\epsilon_a+\frac{8 t^{-6}}{\tau}\sum_a\frac{\epsilon_a}{p_a}
\le \frac{10t^{-6}}{\tau}\eta
< d_0 .
$$
Each rounded indicator is nonconstant, since a constant would have error at least $\tau>d_0$. A pair of rounded indicators overlaps on a set of probability at most the sum of its errors, since the original indicators are disjoint. Two nonempty one-coordinate sets on different coordinates overlap with probability at least $1/q^2$. On the same coordinate, intersecting sets overlap with probability at least $1/q$. Since $d_0<1/q^2$, the rounded sets are pairwise disjoint and all use the same coordinate. There are $q$ such nonempty sets in a $q$-symbol coordinate, so each is a singleton and they define a coordinate permutation $g$. Its disagreement with $f$ is at most the sum of rounding errors.

### High noise away from coordinate permutations

For $p>0$ and $x\ge0$ put $\phi_p(x)=x\ln(x/p)-x+p$, using its continuous value at zero. Then
$$
0\le\phi_p(x)\le(x-p)^2/p,qquad
\left|\phi_p(x)-\frac{(x-p)^2}{2p}\right|\le |x-p|^3/p^2.
\tag{3}
$$
The upper bound follows from $\ln z\le z-1$. For the remainder, set $w=(x-p)/p$. If $w\ge-1/2$, the third derivative of $(1+w)\ln(1+w)-w$ has magnitude at most $4$ on the segment from $0$ to $w$. For $-1\le w<-1/2$, its value belongs to $[0,w^2]$, giving error at most $w^2/2\le|w|^3$.

The information is the sum of $I_a=\mathbb E\phi_{p_a}(P_a)$ over used labels. For $0<p_a<\tau$ and $\rho\le t$, (1) and (3) give
$$
I_a\le (\rho/t)^2\|F_a\|_{4/3}^2/p_a
=\rho^2 t^{-2}\sqrt{p_a}\le \rho^2/8 .
$$
The same bound holds for the zero contribution of an unused label. For $p_a\ge\tau$ the first bound of (1), the cubic remainder of (3), and the noise spectrum give
$$
\left| I_a-\frac{\|T_\rho(F_a-p_a)\|_2^2}{2p_a}\right|
\le\frac{\rho^3t^{-3}}{\sqrt\tau},
\qquad
\frac{\|T_\rho(F_a-p_a)\|_2^2}{p_a}
\le\rho^2\left[1-p_a-(1-\rho^2)\frac{\epsilon_a}{p_a}\right].
\tag{4}
$$
Indeed $\|F_a-p_a\|_2\le\sqrt{p_a}$. For the coordinate permutation the squared norms in (4) sum, after division by $u$, to $(q-1)\rho^2$ exactly, and the same remainder bound applies.

Take $0<\rho\le 2^{-68}q^{-11}$. This ensures $\rho^2\le1/4$ and
$2q\rho t^{-3}/\sqrt\tau\le\eta/16$, since
$\eta t^3\sqrt\tau/(32q)=2^{-68}q^{-21/2}$.
If there are $r\ge1$ labels of mass below $\tau$, then
$\sum_{a:p_a\ge\tau}(1-p_a)\le q-1-r(1-\tau)$.
Subtracting the upper bounds for all labels from the coordinate lower
bound shows
$$
C_q-I(f(X);Y)\ge
\rho^2\left[r\left(\frac{1-\tau}{2}-\frac18\right)-\frac{\eta}{16}\right]
\ge \frac{\eta}{4}\rho^2 .
$$
If all labels have mass at least $\tau$ and $\Delta>\eta$, (4) similarly gives
$C_q-I(f(X);Y)\ge\rho^2[(1-\rho^2)\eta/2-\eta/16]\ge\eta\rho^2/4$.
Thus these two cases give the desired bound, using that disagreement is at most one.

### High noise near a coordinate permutation

It remains to consider the permutation $g$ constructed by rounding, with $\delta\le d_0$. Put
$h_a=F_a-G_a$, $d_a=p_a-u$, $v_a=G_a-u$, and
$Q_a=p_a+\rho v_a$. The vector $Q$ is a probability vector with mean $p$.
In this section we only need $\rho\le\min(t,u/4)$.
The inequalities $|d_a|\le\delta$, $\sum_a|d_a|\le2\delta$,
and $d_0\le u/4$ imply $p_a\ge u/2$ and $Q_a\ge u/2$.
The posterior perturbation is centered:
$P_a-Q_a=T_\rho h_a-d_a$.

Write $J(Q)=\mathbb E\sum_a Q_a\ln Q_a-\sum_a p_a\ln p_a$.
For a Bernoulli indicator $G$ with mean $u$, put $v=G-u$ and
$M(x)=\mathbb E[(x+\rho v)\ln(x+\rho v)]-x\ln x$.
Then $J(Q)=\sum_a M(p_a)$ and $C_q=qM(u)$. On every segment between $u$ and $p_a$,
$$
M''(x)=\mathbb E\frac{\rho^2 v^2}{x^2(x+\rho v)}
\le 8q^3\rho^2,
$$
using $\mathbb E v=0$ and the lower bounds above. As $\sum_a d_a=0$ and $\sum_a d_a^2\le 2\delta^2$, Taylor's theorem gives $J(Q)\le C_q+8q^3\rho^2\delta^2$.

Define $L(x)=\ln[(x+\rho(1-u))/(x-\rho u)]$. The centered perturbation cancels the constant part of $\ln Q_a$, and self-adjointness gives
$$
\mathbb E\sum_a (P_a-Q_a)\ln Q_a
 = \rho\sum_a L(p_a)\mathbb E[G_a(h_a-d_a)] .
$$
Here $T_\rho G_a=u+\rho(G_a-u)$, and
$\mathbb E[G_a h_a]=-\Pr(g=a,f\ne a)$.
Therefore the sum of $\mathbb E[G_a(h_a-d_a)]$ over labels is $-\delta$
and the sum of their absolute values is at most $\delta+2u\delta\le2\delta$.
On the specified segments $|L'(x)|\le4q^2\rho$, and
$L(u)\ge\rho/(u+\rho)\ge q\rho/2$. Consequently the tangent term is at most
$-q\rho^2\delta/2+8q^2\rho^2\delta^2$.

Finally, $D(P\|Q)\le\sum_a(P_a-Q_a)^2/Q_a$ by (3).
Each $h_a$ takes values in $\{-1,0,1\}$, and the sum of its support
probabilities over $a$ is $2\delta$, with each at most $\delta$. By (1),
$$
\mathbb E D(P\|Q)\le
2q(\rho/t)^2\sum_a\|h_a\|_{4/3}^2
\le4q\rho^2 t^{-2}\delta^{3/2}.
$$
The exact identity $I(f(X);Y)=J(Q)+\mathbb E\sum_a(P_a-Q_a)\ln Q_a+\mathbb E D(P\|Q)$ follows by expanding relative entropy. Since $\delta\le t^4/4096$, the last bound is at most $q\rho^2\delta/16$, and $(8q^3+8q^2)\delta\le q/16$. This gives $C_q-I(f(X);Y)\ge q\rho^2\delta/4$. Together with the preceding cases, this proves Claim 1 since $\eta/4=2^{-52}q^{-7}$.

### The first variation at a coordinate permutation

For Claim 2 take $D_a=u+\rho(G_a-u)$, the exact posterior for $g$, as the reference. Expanding about $D$ at the posterior and about $\boldsymbol u=(u,\ldots,u)$ at the marginal yields
$$
I(f(X);Y)-C_q(\rho)
 = -\rho L\delta +\mathbb E D(P\|D)-D(p\|\boldsymbol u).
\tag{5}
$$
For the tangent term, use $\ln D_a=\ln[(1-\rho)u]+L G_a$,
$P_a-D_a=T_\rho h_a$ and $\sum_a h_a=0$. Self-adjointness leaves
$\rho L\sum_a\mathbb E G_a h_a=-\rho L\delta$.
Joint convexity makes the divergence difference in (5) nonnegative because $\mathbb E P=p$ and $\mathbb E D=\boldsymbol u$. For the upper bound, $D_a\ge(1-\rho)u$ and hence
$\mathbb E D(P\|D)\le[q/(1-\rho)]\sum_a\|T_\rho h_a\|_2^2$.

If $\rho\le t$, $L^2$ contraction and dual hypercontractivity give
$\|T_\rho h_a\|_2^2\le\Pr(h_a\ne0)^{3/2}$. For $t<\rho<1$, $\rho=t^\theta$ and Hölder's inequality on the squared spectral coefficients gives
$$
\|T_\rho h_a\|_2^2\le
  (\|T_t h_a\|_2^2)^\theta (\|h_a\|_2^2)^{1-\theta}
\le\Pr(h_a\ne0)^{1+\theta/2}.
$$
Summing over labels gives at most $2\delta^{1+\theta/2}$ in both cases, proving Claim 2. The marginal term in (5) also explains why the centered reference $Q$ was used for the uniform high-noise estimate. With the uncentered reference, the bound on the posterior divergence alone does not scale as $\rho^2$.

## Verification

The analytic proof uses finite products and elementary moment, logarithm and orthogonality inequalities. The parameter substitution agrees with the frozen Lean statement. At $\alpha=0$ that statement reduces to $H(f(X))\le\ln q$ in nats, and every balanced quantizer attains equality there. At $\rho=0$ all quantizers have zero information. The two claims concern positive, interior correlations. The unrestricted conjecture remains open for larger correlations and quantizers outside these local neighborhoods. The proof awaits Lean formalization.

The [exact arithmetic check](code/check_dimension_free_high_noise.py) replays finite cases of the spectral, entropy and local comparison estimates. It uses rational probabilities and outward-rounded logarithms. The run checks all 19,921 nondictator maps at $(q,n)=(2,3),(3,2)$ and 16 additional sparse-perturbation or rare-label cases. The sparse cases aggregate the exact posterior by the first output symbol and the number of remaining zeros. The all-dimensions results follow from the proof above.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/check_dimension_free_high_noise.py

## Dead ends

The first direct attempt was to compare individual fiber scores with their one-coordinate analogues using compression. Compression of one fiber can create overlap with others, so the fixed-size fiber compressions in the earlier attempts give no reduction to a partition by slabs. Neither does the second-order coefficient by itself give a dimension-independent noise interval. A one-word change to a coordinate permutation produces nondictators with disagreement $q^{-n}$ and quadratic deficits tending to zero by $L^2$ contraction of projection and convergence of their label masses to $1/q$. A uniform $O(\rho^3)$ error alone cannot compare these quantizers with the dictator. For the full correlation range, the local tangent estimate has a coefficient bound on the posterior divergence that deteriorates as $\rho\uparrow1$, and the high-noise expansion gives no global comparison there.

## References and novelty check

- T. A. Courtade and G. R. Kumar, [Which Boolean functions maximize mutual information on noisy inputs?](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf), *IEEE Trans. Inf. Theory*, 2014, Conjecture 1 and Section IV. The published conjectures use binary input and noise.
- A. Samorodnitsky, [The “Most informative boolean function” conjecture holds for high noise](https://arxiv.org/abs/1510.08656), Theorem 1.2. The binary proof also uses first-level concentration followed by a local comparison. A. Javanmard and D. P. Woodruff, [Progress on the Courtade–Kumar conjecture](https://arxiv.org/html/2601.09679v1), Theorem 2 and Section 3, also use binary input.
- L. Yu, [Local optimality of dictator functions with applications to Courtade–Kumar and Li–Médard conjectures](https://arxiv.org/html/2410.10147), Section 4, proves local optimality for balanced Boolean functions. V. K. Ky and T. Tran, [Stability of the Courtade–Kumar inequality](https://arxiv.org/html/2609.31797), Theorem 1.1 and Section 4, prove dimension-independent stability over the binary noise range. The proof by [Chen et al.](https://arxiv.org/abs/2609.24931) also concerns binary alphabets.
- [2026-11-29-m7mdd77-noise-endpoints.md](2026-11-29-m7mdd77-noise-endpoints.md), Claims 1 and 4, supplies the previous general-$q$ high-noise cutoffs in this repository, which decay with $n$. The [two-coordinate bound](2026-11-29-m7mdd77-two-coordinate-analytic-endpoints.md) gives a larger cutoff for $n=2$. The [Cartesian-fiber comparison](2026-11-29-m7mdd77-cartesian-fibers.md), [few-label comparison](2026-11-29-m7mdd77-small-output-quantizers.md) and [decision-tree comparison](2026-12-02-codex-open-entropy.md) cover special classes over the full noise range.
- The recently merged three-coordinate attempts cover all quantizers for $5\le q\le9$ and some size profiles for $q=10$. The [unrestricted nine-symbol proof](2026-12-01-m7mdd77-unrestricted-nine-symbol-three-coordinate.md) uses the earlier dimension-dependent endpoint bounds, and the [nearly balanced ten-symbol proof](2026-12-01-m7mdd77-nearly-balanced-ten-symbol-three-coordinate.md) also uses that cutoff. Those finite-dimensional results cover broader noise intervals in their respective cases.
- Searches for “q-ary most informative function q-ary symmetric channel high noise,” “q-ary Courtade Kumar high noise dimension-free,” and “q-ary symmetric most informative dictator” on 2026-12-03, followed by checks of the primary sources above and the prior attempts, did not locate an all-blocklength interval for unrestricted $q\ge3$ quantizers or the first-variation formula in Claim 2. The advance over the prior endpoint proof is uniformity over $n$ with no balance or fiber-shape restriction. The explicit cutoff is conservative.
