---
problem: sdpi-kl-vs-chisq-equality
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For finite sources obtained by scaling a fixed centered joint density, I
characterize when KL and chi-squared contraction agree at both signs of a
small nonzero coupling. The criterion applies to rectangular channels and
arbitrary singular spectra. It combines a strict bound on the log moment
generating function with a fourth-order test that accounts for the weaker
singular directions. A reversible three-state family has a sharp
weak-coupling threshold and, at that threshold, gives equality for one
sign and strict inequality for the other.

## Approach

The frozen Lean statement is the implication about the hypercontractivity
ribbon already disproved in
[the certified three-state attempt](2026-11-27-claude-known-lean-disproof-feasibility.md).
The question addressed here is the remaining characterization of the
fixed-input coefficients. I start with the exact normalized KL
gap along a linear family. Averaging the two signed gaps cancels the
output cubic and leaves a strictly positive fourth-order term. For
sufficiency I control the output cubic using the spectral gap off the
top singular space and the fourth-order bound on that space.

Let $Q,R$ be full-support laws on finite alphabets and $K(x,y)$
a real array with $\mathbb E_Q K(X,y)=\mathbb E_R K(x,Y)=0$ for all
$y,x$. On centered real $L^2$ spaces, let
$Sh(y)=\mathbb E_Q[K(X,y)h(X)]$. Normalize a nonzero $K$ so that
$\|S\|=1$. Write $I=\{\delta:1+\delta K(x,y)>0\text{ for all }x,y\}$.
For $\delta\in I$, the joint law has density $1+\delta K$ relative
to $Q\otimes R$ and channel $W_\delta$ from $X$ to $Y$.
All logarithms are natural. The reverse uses $S^*$ and exchanges
$Q,R$.

For centered $h$ with $1+h\ge0$, use the notation
$D_Q(h)=D(Q(1+h)\|Q)$ and define
$$
 F_\delta(h)=
 \begin{cases}
 D_R(\delta Sh)/\delta^2,&\delta\ne0,\\
 \|Sh\|_R^2/2,&\delta=0.
 \end{cases}
 \qquad
 \Lambda(z)=\log\mathbb E_Q e^{S^*z},\quad z\in L^2_0(R).
$$
Let $E=\ker(\mathrm{Id}-S^*S)$ in $L^2_0(Q)$, and
$A=(\mathrm{Id}-S^*S)|_{E^\perp}$, where the complement is in the
centered space. Define $B(u)=\operatorname{proj}_{E^\perp}(u^2)$ and
$$
 L(u)=\frac{\mathbb E_Q u^4}{12}
       -\frac18\langle B(u),A^{-1}B(u)\rangle_Q .
$$
When $E^\perp=\{0\}$, the second term is zero.

## Claims

1. **[proved]** At each $\delta\ne0$ in $I$, the fixed-input
   chi-squared coefficient equals $\delta^2$ in either direction. The
   set of $\delta$ for which $F_\delta(h)\le D_Q(h)$ for all
   feasible $h$ is an interval, possibly empty, closed relative to
   $I$. At nonzero parameters this is exactly forward KL/chi-squared
   equality. At zero the condition is equivalent to
   $\Lambda(z)\le \|z\|_R^2/2$ for every $z$. Moreover,
   $$
   \lim_{\delta\to0}\frac{s_{\rm KL}(Q,W_\delta)}{\delta^2}
      = \sup_{z\ne0}\frac{2\Lambda(z)}{\|z\|_R^2}.
   $$
2. **[proved]** Forward equality at both $r$ and $-r$ for some
   $r>0$ in their common admissible range is equivalent to all three
   conditions
   $$
   \Lambda(z)<\tfrac12\|z\|_R^2\quad(z\ne0),\qquad
   \mathbb E_R(Su)^3=0\quad(u\in E),\qquad
   L(u)>0\quad(u\in E\setminus\{0\}).
   $$
   These conditions give equality at every sufficiently small signed
   nonzero parameter. Equality in both directions at both signs is
   characterized by the strict Laplace and fourth-order conditions
   for $S$ and $S^*$. In this case each output cubic condition
   follows from the other direction's Laplace condition.
3. **[proved]** Take $Q=R=(1/4,1/2,1/4)$, $U=(\sqrt2,0,-\sqrt2)$,
   $V=(1,-1,1)$, and $K(x,y)=U(x)U(y)+\sigma V(x)V(y)$ with
   $0\le\sigma<1$. If $0\le\sigma<1/2$, both directions have
   equality at every sufficiently small signed nonzero $\delta$.
   If $\sigma>1/2$, both directions have strict inequality for
   every sufficiently small nonzero $\delta$. At $\sigma=1/2$,
   equality holds throughout $0<\delta\le1/2$, and strict inequality
   holds throughout $-2/5<\delta<0$. Thus the singular values alone,
   even with both marginal laws fixed, can give different answers.

## Details

### 1. Convexity in the coupling and the weak-coupling limit

The output density under $P=Q(1+h)$ is $1+\delta Sh$. The
chi-squared ratio is $\delta^2\|Sh\|_R^2/\|h\|_Q^2$. Every centered
direction is feasible after scaling, and a unit right singular
vector attains the norm. The KL ratio along a perturbation tending to
zero in that direction tends to $\delta^2$, by the second-order KL
expansion. These statements also apply to the reverse.

With $\phi(v)=(1+v)\log(1+v)-v$ and $\phi(-1)=1$, integrating
$\phi''(v)=1/(1+v)$ twice gives
$$
 F_\delta(h)=\mathbb E_R\left[(Sh)^2\int_0^1
                 \frac{1-b}{1+b\delta Sh}\,db\right]. \tag{1}
$$
For every feasible $h$ and $\delta\in I$, positivity holds because
$1+\delta Sh(y)=\mathbb E_{Q(1+h)}[1+\delta K(X,y)]>0$.
The formula includes $\delta=0$. A reciprocal of a positive affine
function is continuous and convex. Equation (1) gives the same
properties for $F_\delta(h)$ on $I$. Intersecting the sublevel
intervals over all feasible $h$ gives the claimed interval and its
relative closedness.

Let $G_0(h)=D_Q(h)-\|Sh\|_R^2/2$. The finite Gibbs identity is
$$
 \Lambda(z)=\sup_h\{\langle z,Sh\rangle_R-D_Q(h)\}. \tag{2}
$$
Its maximizer is the centered density of the exponential tilt by
$S^*z$. This follows by taking KL divergence relative to that tilt
and includes alternatives with zero masses. For any $v>0$, completing
the square in (2) shows that
$D_Q(h)\ge\|Sh\|_R^2/(2v)$ for all $h$ implies
$\Lambda(z)\le v\|z\|_R^2/2$ for all $z$.
Conversely, (2) at $z=Sh/v$ gives the entropy inequality.
The two best constants therefore coincide. The constant on the
Laplace side is at least one by its second-order expansion along a
unit left singular vector.

The feasible $h$ form a compact simplex. On it, $\|Sh\|_\infty$
is bounded and $D_Q(h)\ge c_Q\|h\|_Q^2$ for some $c_Q>0$.
The latter follows by minimizing $\phi(v)/v^2$, continuously
extended at zero, on $[-1,1/\min_x Q(x)-1]$.
For small $|\delta|$, the difference between the integrand factor
$(1+b\delta Sh)^{-1}$ and one in (1) is bounded by
$2|\delta|\|Sh\|_\infty$. Hence the difference
$|F_\delta(h)-F_0(h)|/D_Q(h)$ is $O(|\delta|)$ uniformly for
$h\ne0$. Taking suprema and using (2) proves the limit.

### 2. Characterizing equality at both signs

Suppose the two signs work at magnitude $r>0$. Averaging (1) at
$r,-r$ replaces the reciprocal by $1/[1-(brSh)^2]$, which is
at least $1+(brSh)^2$. Thus
$$
 G_0(h)\ge\frac{r^2}{12}\mathbb E_R(Sh)^4
           \ge\frac{r^2}{12}\|Sh\|_R^4. \tag{3}
$$
It follows that $G_0(h)>0$ for $h\ne0$, using $D_Q(h)>0$
when $Sh=0$. If $h_z$ maximizes (2), then
$$
 \Lambda(z)=\tfrac12\|z\|_R^2
    -\tfrac12\|z-Sh_z\|_R^2-G_0(h_z).
$$
For $z\ne0$ at least one of the two subtracted terms is positive.
Conversely, the strict Laplace condition gives $G_0(h)>0$ for
$Sh\ne0$ by (2) at $z=Sh$, and the case $Sh=0$ follows as before.

Expanding $G_0(tu)$ at zero for $u\in E$ shows that
$\mathbb E_Q u^3=0$, since the second-order term is zero and
$G_0\ge0$ for both signs of $t$. The corresponding cubic term of
$D_Q(tu)-F_r(tu)$ is then $r\,\mathbb E_R(Su)^3/6$. It must
also vanish. Now test (3) at $h=tu+t^2w$ for $w\in E^\perp$.
The coefficient of $t^4$ in $G_0(h)$ is
$$
 \tfrac12\langle w,Aw\rangle_Q-\tfrac12\langle B(u),w\rangle_Q
          +\tfrac1{12}\mathbb E_Q u^4 .
$$
Its minimum over $w$ is $L(u)$, at $w=A^{-1}B(u)/2$.
Dividing (3) by $t^4$ and taking $t\to0$ proves
$L(u)\ge r^2\|u\|_Q^4/12$.

For sufficiency, assume the three strict or vanishing conditions.
The first gives $G_0(h)>0$ away from zero, and forces the input
cubic to vanish on $E$ as above. For $h=u+w$ split along
$E\oplus E^\perp$, Taylor expansion gives
$$
 G_0(u+w)= L(u)+\tfrac12\left\|A^{1/2}
           \left(w-\tfrac12 A^{-1}B(u)\right)\right\|_Q^2
         +o(\|u\|_Q^4+\|w\|_Q^2).
$$
Indeed the other cubic terms are $O(\|u\|\|w\|^2+\|w\|^3)$,
the mixed quartics are $O((\|u\|+\|w\|)^3\|w\|)$, and the
remainder is $O((\|u\|+\|w\|)^5)$, all of the stated little-oh
order. Here all norms on the input are $L^2(Q)$, and equivalence of
norms in finite dimension bounds the pointwise Taylor terms.
The unit sphere of $E$ is compact, so $L(u)\ge\ell\|u\|^4$
with $\ell>0$. The square controls $w-A^{-1}B(u)/2$ quadratically
since $A$ is positive definite on the complement. Because
$\|A^{-1}B(u)\|=O(\|u\|^2)$, these terms together give
$G_0(u+w)\ge c(\|u\|^4+\|w\|^2)$ on a neighborhood of zero with
some $c>0$. For a zero complement the assertion uses $L$ alone.

The change from $F_0$ satisfies
$$
 F_\delta(h)-F_0(h)= -\tfrac{\delta}{6}\mathbb E_R(Sh)^3
                     + O(\delta^2\mathbb E_R(Sh)^4)
$$
uniformly near zero, by (1) or Taylor's formula. The output cubic
vanishes on $Su$, so its absolute value is bounded by a constant
times $\|u\|^2\|w\|+\|u\|\|w\|^2+\|w\|^3$. Both this expression
and $\mathbb E(Sh)^4$ are $O(\|u\|^4+\|w\|^2)$ in the
neighborhood. Choosing $|\delta|$ sufficiently small absorbs the
whole change into the lower bound on $G_0$. Outside that neighborhood
$G_0$ has a positive minimum on the compact feasible set, and
$F_\delta$ tends uniformly to $F_0$ by (1). This proves equality
for the two signs and indeed the entire small punctured interval.

Finally, $S$ is an isometry on $E$ onto the top space for $S^*$.
The reverse strict Laplace condition makes the reverse input cubic
vanish on this space, which is exactly $\mathbb E_R(Su)^3=0$.
The opposite output cubic follows by exchanging the directions.

### 3. Three states and the sign of the coupling

The scores $U,V$ are orthonormal and centered, with $U^2=1+V$.
The centered eigenvalues are $\delta,\sigma\delta$ and the joint
law is reversible. For all $a,b\in\mathbb R$,
$$
 \log\mathbb E_Q e^{aU+bV}\le \tfrac12 a^2+2b^2, \tag{4}
$$
strictly away from $(0,0)$. To see this, represent $U=(X_1+X_2)/\sqrt2$
and $V=X_1X_2$ for independent fair signs. Put $x=a/\sqrt2$.
The exponential tilt by $aU$ leaves independent signs with mean
$\tanh x$, and therefore the tilted $V$ has mean $\tanh^2 x$.
The second derivative in $b$ of its log moment generating function
is the variance of a sign under a further tilt and is at most one.
Consequently the left side of (4) is at most
$2\log\cosh x + b\tanh^2 x+b^2/2$.
Completing the square gives $b\tanh^2 x-3b^2/2\le\tanh^4 x/6$.
For $x>0$,
$x-\tanh x=\int_0^x\tanh^2 t\,dt>\tanh^3 x/3$, since the derivative
of $\tanh^3 t/3$ is $\tanh^2 t/\cosh^2 t$.
Integrating again gives $x^2-2\log\cosh x>\tanh^4 x/6$.
The bound is even in $x$, and for $x=0,b\ne0$ the estimate
$b^2/2<2b^2$ suffices. This proves (4).

For $z=aU+cV$, $S^*z=aU+\sigma cV$, so (4) gives the strict
Laplace condition for every $\sigma\le1/2$. The output cubic on the
top space vanishes, and the fourth-order coefficient can be tracked
at general $\delta$. For $h=tU+t^2\beta V$, the coefficient of
$t^4$ in $D_Q(h)-F_\delta(h)$ is
$$
 \frac{1-\sigma^2}{2}\beta^2-\frac{1-\delta\sigma}{2}\beta
                  +\frac{1-\delta^2}{6}.
$$
Here $\mathbb E U^2 V=1$, $\mathbb E U^4=2$, and the quadratic and
cubic terms in $t$ cancel. Minimization over $\beta$ gives
$$
 \frac{1-\delta^2}{6}-\frac{(1-\delta\sigma)^2}{8(1-\sigma^2)}. \tag{5}
$$
At $\delta=0$ this is $(1-4\sigma^2)/[24(1-\sigma^2)]$.
It is positive when $\sigma<1/2$, giving Claim 2 in both directions,
and negative when $\sigma>1/2$, giving violating alternatives
arbitrarily close to $Q$ for each sufficiently small nonzero
$\delta$. At $\sigma=1/2$, the range of strict positivity of
$1+\delta K$ is $(-2/5,2/3)$. Expression (5) is now
$\delta(4-5\delta)/24$, negative at every admissible negative
$\delta$. This proves strict inequality there.

For the positive branch at $\sigma=1/2$, use the strict bound from
(4) at $\delta=0$ and an exact endpoint at $\delta=1/2$. Two
independent binary symmetric channels on $(X_1,X_2)$, each with
correlation $1/2$, act on the orthonormal symmetric scores
$1,U,V$ with eigenvalues $1,1/2,1/4$. Their output law, mapped
to the three values of $U$, therefore supplies the channel with
$(\sigma,\delta)=(1/2,1/2)$. This also follows by testing the
conditional expectations of $U,V$ against the three input
states. For an alternative three-state law, lift it to the two
signs with the reference conditional law given $U$. The lift
preserves input divergence by the chain rule. The two-bit product
satisfies $D_{\rm out}\le D_{\rm in}/4$ by KL tensorization. Each
bit has this coefficient since the fair binary divergence has
positive even coefficients and each term of degree $2j$ is
multiplied by $2^{-2j}\le1/4$. Applying the output projection
cannot increase KL. Thus $F_{1/2}\le D_Q$. Convexity from (1)
between zero and $1/2$ proves equality everywhere on the
asserted positive interval.

## Verification

The proofs above use finite-dimensional Taylor expansions, the Gibbs
variational identity, and KL tensorization. The [exact replay](code/verify_signed_coupling.py)
checks the product-channel identity at four sign configurations, the
spectrum and fourth-order coefficient in 2,084 rational cases, and
39 strict negative-coupling witnesses using rational entropy intervals. Run
`python3 attempts/sdpi-kl-vs-chisq-equality/code/verify_signed_coupling.py`
from the repository root. These checks verify specific identities and
witnesses. The continuum claims follow from the proofs above and have
not been formalized in Lean.

## Dead ends

The prior flat-spectrum condition on the top score law alone omits
the mixed term $\mathbb E_Q u^2w$ off that space. In the three-state
family the top score and its Gaussian bound stay fixed as $\sigma$
varies, while the optimized fourth-order coefficient at zero changes
sign at $\sigma=1/2$. A local fourth-order test also leaves the
global alternative-input simplex uncontrolled. The strict Laplace
condition supplies that control for Claim 2. When the fourth-order
coefficient is zero, Claim 3 uses additional structure at a positive
parameter to prove equality. A general characterization for a single
prescribed sign or coupling, and the extent of equality above
$\delta=1/2$ in the last case of Claim 3, remain open here.

## References and novelty check

- I read the catalog statement and all earlier attempts. The closest
  predecessors are [the rectangular fourth-order calculation](2026-12-03-codex-attack-sdpi.md),
  [the rank-one weak-coupling classification](2026-12-04-codex-scheduled.md),
  and [the flat nonzero spectrum classification](2026-12-06-codex-scheduled.md).
  The first supplies the local expansion at a fixed kernel, while the
  last two collapse the output to the top score means. Claim 2 allows
  arbitrary lower singular values and identifies exactly when both
  coupling signs attain equality. Claim 3 shows why the signs matter
  at a zero fourth-order coefficient. The earlier three-state example
  uses the same marginal law at the single pair
  $(\delta,\sigma)=(3/10,2/3)$.
- V. Anantharam, A. Gohari, S. Kamath, and C. Nair, *On
  Hypercontractivity and a Data Processing Inequality*, ISIT 2014,
  Theorem 2 and Section III, for the local/global distinction and the
  tight fixed-input coefficient. I read the
  [authors' proceedings copy](https://chandra.ie.cuhk.edu.hk/pub/papers/HC/EC-ISIT.pdf).
- M. Raginsky, *Strong Data Processing Inequalities and Φ-Sobolev
  Inequalities for Discrete Channels*, IEEE Trans. Inf. Theory, 2016.
  Sections 3.2, 3.5 and Theorem 3.9 of the
  [author version](https://arxiv.org/abs/1411.3575) give the spectral
  comparison, moment-generating-function bounds, and tensorization.
  The practical moment bounds give upper bounds on the coefficient.
  Claim 2 gives an equality criterion along a fixed signed family.
- A. Makur and L. Zheng, *Comparison of Contraction Coefficients
  for $f$-Divergences*, Problems Inf. Transmission, 2020.
  [The journal record](https://www.mathnet.ru/eng/ppi2315) and the
  [author preprint](https://arxiv.org/abs/1510.01844) give the local
  characterization as the alternative input approaches the reference.
  The limit in Claim 1 instead varies the channel and can be greater
  than one because the alternative input can stay away from the
  reference.
- I also checked Theorem 1 of [O. Faust and H. Fawzi, *Strong Data
  Processing Inequalities via Sums of Squares*](https://www.damtp.cam.ac.uk/user/hf323/sdpi-sos.pdf),
  which gives convergent upper approximations for fixed coefficients.
  Searches on 2026-12-07 for fixed-reference KL/chi-squared equality
  at weak coupling, fourth-order spectral tests, and three-state
  binomial channels did not turn up the signed criterion or the
  sign-dependent example. These comparisons support a provisional
  novelty claim for the two results.
