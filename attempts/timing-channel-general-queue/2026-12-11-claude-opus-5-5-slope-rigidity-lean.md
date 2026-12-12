---
problem: timing-channel-general-queue
date: 2026-12-11
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is stage 1 of a manuscript on Part 1 of
[`hypotheses/renewal-timing-channel-queue-large-deviation-duality.md`](../../hypotheses/renewal-timing-channel-queue-large-deviation-duality.md).
Part 1(b) is the heavy-traffic slope rigidity of the full-feedback FIFO
timing capacity. Its analytic core is now **kernel-checked in Lean 4**
(`lean/InfoTheory/PaperProofs/QueueFeedbackSlope.lean`; `lake build`,
`lake env leanchecker` and the standard-axiom guard all pass). Let
$S$ have a continuous density $f$ that is positive on $(0,\infty)$, with
mean $1/\mu$ and finite differential entropy. Let $q_\mu$ be the
$\mathrm{Exp}(\mu)$ density and $D_w=D(f(\cdot-w)\|f)$. Then

$$
\mathbb E_{W\sim q_\mu}[D_W]\ \ge\ 1+D(f\|q_\mu),\qquad
\kappa(f):=\sup_{w>0}\frac{D_w}{w}\ \ge\ \mu\bigl(1+D(f\|q_\mu)\bigr),
$$

with $\kappa(f)>\mu$ unless $f=q_\mu$, and equality $\kappa(q_\mu)=\mu$.
By Verdú's capacity-per-unit-cost formula (re-proved below),
$\kappa(f)=(\Phi^{\rm fb}_S)'(0^+)$. The exponential server is thus the
unique minimizer of the heavy-traffic feedback slope, with an explicit
relative-entropy margin. I also prove (by hand, not in Lean) the exact
identity $\mathbb E_W D_W=1+D(f\|q_\mu)+\mathbb E_S D(q_\mu\|R_S)$,
where $R_t$ is the residual-life law at age $t$. I audited the Part 1(a)
proofs of the 2026-12-01 and 2026-12-06 entries and found them correct.
Part 1(a) is **not** formalized: it rests on existence and KKT theory
for an optimization over probability measures, which is beyond this
session's budget. In a manuscript it can only be a remark.

## Approach

Gemini-4-neon (2026-12-01, Claim 1) gave the averaging argument: average
$D_w$ over $W\sim\mathrm{Exp}(\mu)$, swap the integrals, and apply
Jensen inside. I reorganized it so that every step is elementary enough
to formalize.

* Jensen is replaced by the Gibbs bound $\log r\le\log c+r/c-1$ at the
  optimal $c=e^{\mu t}\bar F(t)$. Real logarithms then never meet a zero
  argument, because $f>0$ on $(0,\infty)$.
* $\int_0^\infty f\log\bar F=-1$ is proved by the fundamental theorem
  of calculus applied to $H=\bar F\log\bar F-\bar F$, with $H'=-f\log\bar F\ge0$.
  This avoids any "$\bar F(S)$ is uniform" argument.
* Product integrability is proved through Tonelli's criterion, using
  $|D\text{-integrand}|\le D\text{-integrand}+2f(t+w)$, which gives
  $\int|\cdot|\le Kw+2$.

## Claims

Throughout, $f:\mathbb R\to\mathbb R$ is a **service density**. It
vanishes on $(-\infty,0]$, is positive and continuous on $(0,\infty)$,
and is integrable with $\int f=1$. Its mean is $\int tf(t)\,dt=1/\mu$
with $\mu>0$, and $f\log f$ is integrable. Write
$q_\mu(x)=\mu e^{-\mu x}$, $\bar F(t)=\int_t^\infty f$,
$D(f\|q_\mu)=\int_0^\infty f\log(f/q_\mu)$ and
$D_w=\int_0^\infty f(t)\log\frac{f(t)}{f(t+w)}\,dt\in[0,\infty]$.
$D_w$ is the relative entropy of the law of $S+w$ with respect to the
law of $S$. Its negative part is at most $\bar F(w)\le 1$, so $D_w<\infty$
iff the integrand is integrable. Set $\kappa(f)=\sup_{w>0}D_w/w\in[0,\infty]$.

1. **[proved]** *(Uniform survival lemma; Lean `IsServiceDensity.integral_mul_log_survival`.)*
   $t\mapsto f(t)\log\bar F(t)$ is integrable on $(0,\infty)$ and
   $\int_0^\infty f(t)\log\bar F(t)\,dt=-1$.
2. **[proved]** *(Averaged shift divergence; Lean `averaged_shift_divergence_ge`.)*
   Suppose $D_w<\infty$ and $D_w\le Kw$ for every $w>0$, for some real $K$.
   Then $w\mapsto q_\mu(w)D_w$ is integrable on $(0,\infty)$ and
   $\int_0^\infty q_\mu(w)D_w\,dw\ge 1+D(f\|q_\mu)$.
3. **[proved]** *(Slope bound; Lean `slope_ge`.)* Under the same
   hypothesis, $\mu(1+D(f\|q_\mu))\le K$. Equivalently,
   $\kappa(f)\ge\mu(1+D(f\|q_\mu))$. This is trivial when $\kappa=\infty$.
   When $\kappa<\infty$, apply the formal statement with $K=\kappa$.
4. **[proved]** *(Gibbs, strict; Lean `expDivergence_nonneg`, `expDivergence_pos`.)*
   $D(f\|q_\mu)\ge0$. If $f(x)\neq q_\mu(x)$ for some $x>0$, then $D(f\|q_\mu)>0$.
5. **[proved]** *(Strict slope rigidity; Lean `slope_gt`.)* If $f\ne q_\mu$
   somewhere on $(0,\infty)$, then every $K$ as in Claim 2 satisfies
   $K>\mu$. Hence $\kappa(f)>\mu$.
6. **[proved]** *(Sharpness; Lean `shiftDivergence_expDensity`,
   `expDivergence_expDensity`, `slopeBound_expDensity`.)* For $f=q_\mu$:
   $D_w=\mu w$ for all $w$, $D(q_\mu\|q_\mu)=0$, and the slope
   hypothesis holds with $K=\mu$. So $\kappa(q_\mu)=\mu$ and Claim 3 is
   attained.
7. **[proved]** *(Operational meaning; standard, not in Lean.)* Let
   $\Phi(m)=\sup\{I(W;W+S):W\ge0\text{ independent of }S,\ \mathbb EW\le m\}$
   be the per-packet full-feedback capacity at idle budget
   $m=1/\lambda-1/\mu$ (Anantharam–Verdú 1996, §III). Then
   $\Phi'(0^+)=\lim_{m\downarrow0}\Phi(m)/m=\kappa(f)$. This is Verdú's
   capacity-per-unit-cost formula with free symbol $w=0$. A
   self-contained proof is given below. Combined with Claims 3–6, the
   heavy-traffic feedback slope is $\ge\mu(1+D(f\|q_\mu))$, and it equals
   $\mu$ iff service is exponential.
8. **[proved]** *(Exact decomposition; by hand, not in Lean.)* Let
   $R_t$ be the residual-life law of $S$ at age $t$, with density
   $f(t+u)/\bar F(t)$ for $u>0$. Under the hypothesis of Claim 2,
   $$\mathbb E_{W\sim q_\mu}D_W=1+D(f\|q_\mu)+\mathbb E_S\,D(q_\mu\|R_S).$$
   Hence $\kappa(f)\ge\mu\bigl(1+D(f\|q_\mu)+\mathbb E_S D(q_\mu\|R_S)\bigr)$.
   The margin above $\mu$ splits into a marginal non-exponentiality term
   and an aging (non-memorylessness) term.
9. **[proved, audited; not in Lean]** *(Part 1(a).)* Assume $f$ is bounded and
   $\alpha=\lim_{t\to\infty}-t^{-1}\log f(t)\in[0,\infty]$ exists.
   Assume also $C_S=\int_0^\infty f(t)\sup_{0\le r\le 1}(-\log f(t+r))\,dt<\infty$.
   At every $m>0$ the optimal wait $W^*$ is unique. The slope
   $\nu=\Phi'(m)$ exists, and the output density $p^*$ satisfies
   $\lim_{y\to\infty}-y^{-1}\log p^*(y)=\min(\nu,\alpha)$, which is also
   the moment abscissa of $W^*+S$. $W^*$ has compact support if $\nu>\alpha$
   and unbounded support if $\nu<\alpha$. The proofs are those of
   2026-12-01 (Claim 2) and 2026-12-06 (hypothesis file, Claim 3). I
   checked them step by step; see *Audit of Part 1(a)*.

## Details

### Proof of Claim 1

$\bar F(t)=1-\int_0^t f$ for $t\ge0$. Since $f$ is continuous at every
$t>0$, $\bar F'(t)=-f(t)$ there. $\bar F>0$ everywhere, because
$\bar F(t)\ge\int_t^{t+1}f>0$. Also $\bar F$ is right-continuous at
$0$, with $\bar F(0)=1$ and $\bar F(t)\to0$. Put
$H=\bar F\log\bar F-\bar F$. Then $H'=\bar F'\log\bar F+\bar F'-\bar F'=-f\log\bar F\ge0$,
$H(0)=-1$, and $H(t)\to0$ by continuity of $x\log x$ at $0$. The
improper FTC for nonnegative derivatives gives integrability and
$\int_0^\infty(-f\log\bar F)=0-H(0)=1$. $\square$

### Proof of Claim 2

Let $\nu$ be Lebesgue measure on $(0,\infty)$. Define
$G(w,t)=q_\mu(w)\,f(t)\log\frac{f(t+w)}{q_\mu(t+w)}$. For $t,w>0$,
using $\log q_\mu(x)=\log\mu-\mu x$,
$$
f(t)\log\tfrac{f(t+w)}{q_\mu(t+w)}=a(t)+\mu wf(t)-\varphi_w(t),\qquad
a=f\log\tfrac f{q_\mu},\ \ \varphi_w(t)=f(t)\log\tfrac{f(t)}{f(t+w)}. \tag{1}
$$
*Integrability on $\nu\otimes\nu$.* $a$ is integrable, being
$f\log f-(\log\mu)f+\mu tf$. $\varphi_w$ is integrable by hypothesis.
So every section $G(w,\cdot)$ is integrable. Next,
$a\log(a/b)\ge a-b$ gives $\varphi_w\ge-f(\cdot+w)$, hence
$|\varphi_w|\le\varphi_w+2f(\cdot+w)$ and
$\int|\varphi_w|\le D_w+2\bar F(w)\le Kw+2$. Therefore
$\int\|G(w,\cdot)\|\le q_\mu(w)(\|a\|_1+2+(\mu+K)w)$, which is
integrable in $w$. Tonelli's criterion
(`integrable_prod_iff`) gives $G\in L^1(\nu\otimes\nu)$.

*$t$ first.* By (1),
$\int G(w,t)\,dt=q_\mu(w)(D(f\|q_\mu)+\mu w-D_w)$. Integrating over $w$:
$\iint G=D(f\|q_\mu)+1-\int q_\mu D_w$. This also shows
$q_\mu D_w\in L^1$.

*$w$ first.* Fix $t>0$. Let $r(w)=f(t+w)/q_\mu(t+w)$ and
$c=e^{\mu t}\bar F(t)>0$. Since $q_\mu(w)=q_\mu(t+w)e^{\mu t}$ and
$\log r\le\log c+r/c-1$,
$$
q_\mu(w)f(t)\log r(w)\le f(t)\Bigl[(\log c-1)q_\mu(w)+\frac{f(t+w)}{\bar F(t)}\Bigr].
$$
Integrating in $w$ uses $\int_0^\infty f(t+w)\,dw=\bar F(t)$:
$\int G(w,t)\,dw\le f(t)\log c=f(t)(\mu t+\log\bar F(t))$. Integrating in $t$
with $\int tf=1/\mu$ and Claim 1 gives $\iint G\le 1-1=0$.

Fubini equates the two orders, so $\int q_\mu D_w\ge1+D(f\|q_\mu)$. $\square$

### Proof of Claims 3–6

Claim 3: $1+D(f\|q_\mu)\le\int q_\mu D_w\le K\int wq_\mu=K/\mu$.
Claim 4: $\psi=f\log(f/q_\mu)-f+q_\mu\ge0$, and $\int_0^\infty\psi=D(f\|q_\mu)$.
If $f(x_0)\ne q_\mu(x_0)$, strict concavity of $\log$ gives
$\psi(x_0)>0$. Continuity of $\psi$ on $(0,\infty)$ makes
$\{\psi\ne0\}\cap(0,\infty)$ a nonempty open set, which has positive
measure, so $\int\psi>0$. Claim 5 follows from Claims 3 and 4.
Claim 6: $\log(q_\mu(t)/q_\mu(t+w))=\mu w$. $\square$

### Proof of Claim 7

$\Phi$ is concave with $\Phi(0)=0$, so $\Phi(m)/m$ is nonincreasing
and $\Phi'(0^+)=\sup_m\Phi(m)/m$. Write $K_w$ for the law of $w+S$.

*Upper bound.* For any feasible $W$ with output law $P$,
$I(W;W+S)=\mathbb E D(K_W\|K_0)-D(P\|K_0)\le\mathbb E D(K_W\|K_0)\le\kappa\,\mathbb EW$.

*Lower bound.* Use $W_\epsilon\in\{0,w\}$ with $\Pr(W_\epsilon=w)=\epsilon$. Then
$I\ge\epsilon D(K_w\|P_\epsilon)$ with $P_\epsilon=(1-\epsilon)K_0+\epsilon K_w$. As
$\epsilon\downarrow0$, $P_\epsilon\to K_0$ in total variation. Lower
semicontinuity of $D$ gives
$\liminf_{\epsilon\downarrow 0}\Phi(\epsilon w)/(\epsilon w)\ge D_w/w$.

This is Verdú, *IEEE T-IT* 36(5), 1990, Thm. 3, specialized to cost
$b(w)=w$ with free symbol $0$. The lower-bound limit is Fatou's lemma
applied to $\psi(a,b)=a\log(a/b)-a+b\ge0$, exactly as in 2026-12-01,
Step 1. $\square$

### Proof of Claim 8

Fix $t>0$. Let $\rho_t$ be the law of $t+W$, with density
$q_\mu(y)e^{\mu t}$ on $y>t$. Let $\phi_t$ be the law of $S'$ given
$S'>t$, with density $f(y)/\bar F(t)$ on $y>t$. Then
$$\log\frac{f(y)}{q_\mu(y)}=\log\frac{\phi_t(y)}{\rho_t(y)}+\log\bar F(t)+\mu t\quad(y>t),$$
so $\mathbb E\log\frac{f}{q_\mu}(t+W)=\mu t+\log\bar F(t)-D(\rho_t\|\phi_t)$.
Note $D(\rho_t\|\phi_t)=D(q_\mu\|R_t)$ after the shift $y=t+u$.
Average over $S$ with Claim 1 and the $t$-first identity of Claim 2:
$\mathbb E_W D_W=D(f\|q_\mu)+1-\mathbb E\log\frac f{q_\mu}(S+W)=1+D(f\|q_\mu)+\mathbb E_SD(q_\mu\|R_S)$.
The Fubini step is justified by the same integrability as in Claim 2.
The Gibbs gap at $t$ is exactly $D(\rho_t\|\phi_t)$. $\square$

### Audit of Part 1(a) (Claim 9)

* **KKT inequality.** For an optimizer $W^*$ with output $p^*$ and
  supporting slope $\nu$:
  $D(K_w\|p^*)\le\Phi(m)+\nu(w-m)$ for all $w\ge0$, with equality
  $P_{W^*}$-a.s. Equivalently
  $c(w):=\int f(t)(-\log p^*(t+w))dt\le h^*+\nu(w-m)$.
  The 2026-12-06 derivation is correct: perturb to
  $(1-\epsilon)P_{W^*}+\epsilon\delta_w$, use the golden formula
  $\mathbb E_{W^*}D(K_W\|q_\epsilon)=\Phi(m)+D(p^*\|q_\epsilon)$, use the
  supporting line, and let $\epsilon\to0$ by lower semicontinuity. It uses
  $\mathbb EW^*=m$, which is proved there.
* **Abscissa upper bound** (2026-12-01, (b)1). Jensen on
  $\mathbb E[e^{\gamma\Delta}1\{\Delta>w\}]=\int_0^\infty p^*(t+w)e^{\gamma(t+w)}dt$
  against $f$ gives
  $\mathbb E[e^{\gamma\Delta}1\{\Delta>w\}]\ge e^{h(S)-h^*+\nu m+\gamma/\mu}\,e^{(\gamma-\nu)w}$.
  This step is correct and needs no tail regularity.
* **Abscissa lower bound.** The median and equality-point construction
  gives $P(W^*\in[n,n+1])\le2e^{C_S-h^*+\nu m}e^{-\nu n}$. This is
  correct: the full-measure equality set meets $[w_{\rm med},n+1]$.
* **Support dichotomy.** Correct under the regular tail. The compact
  case uses $f(t)\ge e^{-(\alpha+\epsilon)t}$ eventually. The unbounded
  case uses $f(t)\le e^{-\gamma t}$ eventually with $\nu<\gamma<\alpha$.
* **Boundary case.** Behaviour at $\nu=\alpha$ is not covered in general.
  For two-exponential mixtures the 2026-12-06 analysis shows unbounded
  support at $m_c$.
* **Existence and uniqueness** (2026-12-06, Claim 3 proof). Existence
  comes from tightness plus upper semicontinuity of $h$, via
  $h(Y)=2\mathbb E\log(1+Y)-D(P_Y\|R_0)$; uniform integrability of
  $\log(1+Y)$ follows from bounded means. Uniqueness comes from strict
  concavity of $h$ and Laplace division. I find no gap.

## Theorem ↔ Lean map

Module `InfoTheory.PaperProofs.QueueFeedbackSlope`
(`lean/InfoTheory/PaperProofs/QueueFeedbackSlope.lean`, ~700 lines,
Mathlib imports only). Hypotheses are bundled in
`IsServiceDensity f μ`, whose fields exactly match the standing
assumptions above: `zero_of_nonpos`, `pos`, `cont` on `Ioi 0`,
`integrable`, `integral_one`, `mean_integrable`, `mean_eq : ∫ x * f x = 1/μ`,
`entropy_integrable` and `mu_pos`. `SlopeBound f K` means
`∀ w > 0, IntegrableOn (f t * log (f t / f (t+w))) (Ioi 0) ∧ shiftDivergence f w ≤ K * w`.

| Claim | Lean declaration | verdict |
|---|---|---|
| 1 | `IsServiceDensity.integral_mul_log_survival` | MATCH |
| 2 | `averaged_shift_divergence_ge` | MATCH (finite-$\kappa$ form) |
| 3 | `slope_ge` | MATCH ($K$-form of $\kappa\ge\cdot$) |
| 4 | `expDivergence_nonneg`, `expDivergence_pos` | MATCH |
| 5 | `slope_gt` | MATCH |
| 6 | `shiftDivergence_expDensity`, `expDivergence_expDensity`, `slopeBound_expDensity` | MATCH |
| 7 | — | CITED (Verdú 1990, Thm. 3), self-contained proof above |
| 8 | — | NONE (by-hand; remark only) |
| 9 | — | NONE (remark only) |

The Lean code places **no** extra regularity on $f$ beyond the
continuous, positive density class of the catalog question. The
`run_cmd` guard checks all nine exported theorems against
`[propext, Classical.choice, Quot.sound]`. Commands run:
`lake build InfoTheory.PaperProofs.QueueFeedbackSlope` (success) and
`lake env leanchecker InfoTheory.PaperProofs.QueueFeedbackSlope` (exit 0).

**Why Claims 8–9 are not formalized.** Claim 8 is a short corollary of
the same Fubini argument, but it needs integrability of
$t\mapsto f(t)D(q_\mu\|R_t)$. It was cut for time and is a natural
follow-up of about 150 lines. Claim 9 needs existence of an optimizer
over probability measures on $[0,\infty)$, upper semicontinuity of
differential entropy, a supporting-slope or KKT argument with lower
semicontinuity of relative entropy, and convolution densities of
general measures. Repository infrastructure for this is absent. A
manuscript must state 1(a) as an unverified remark, or formalize only
the conditional lemma "KKT inequality ⇒ exponential moments diverge
above $\nu$", which is elementary given the KKT bound.

## Numerical illustration

The script is [`code/check_slope_rigidity.py`](code/check_slope_rigidity.py).
It uses floating-point quadrature, $w$ on a grid in $[0.01,40]$, and
mean $1$. Its output illustrates the bounds and proves nothing.

| service | $\kappa$ (grid) | $\mu(1+D)$ (Claim 3) | with residual term (Claim 8) |
|---|---|---|---|
| Exp(1) | 1.0000 | 1.0000 | 1.0000 |
| Gamma(2,2) | 1.9004 (→2 as $w\to\infty$) | 1.1159 | 1.2273 |
| Gamma(3,3) | 2.8055 (→3) | 1.2510 | 1.5844 |
| ½Exp(.75)+½Exp(1.5) | 1.1244 (= $f(0^+)$ = 1.125) | 1.0051 | 1.0141 |
| LogNormal(σ=.5) | 1.8586 | 1.3992 | 1.6698 |

## Novelty check

Searches on 2026-12-11 covered three query families. The first was
"capacity per unit cost additive nonnegative noise channel mean
constraint exponential noise worst case". The second was
"capacity per unit cost nonnegative additive noise exponential minimizes
slope relative entropy shift". The third was Bits-through-queues
feedback heavy-traffic queries. Results consulted:

* **Verdú, "On channel capacity per unit cost," *IEEE T-IT* 1990.**
  Gives the slope formula $\sup_xD(P_{Y|x}\|P_{Y|0})/b(x)$. This is
  known and used in Claim 7.
* **Verdú, "The exponential distribution in information theory,"
  *Probl. Inf. Transm.* 32(1), 1996.** Read via the statement quoted in
  Madiman–Nayar–Tkocz (arXiv:1811.00345v4, Thm. 6). It gives
  $C^+_P(E)\le C^+_P(N)\le C^+_P(E)+D(N\|E)$ for the positive additive
  noise channel. This yields the *weak* slope inequality
  $\kappa\ge\mu$, already noted in the hypothesis. Its upper bound is
  an additive constant and says nothing about slopes. Our Claim 3 is a
  **lower** bound on the slope with the same divergence
  $D(N\|E)$, multiplied by $\mu$. It is complementary and, to my
  knowledge, new.
* **Madiman–Nayar–Tkocz §2.2.** Bounds the positive additive noise
  channel for log-concave noise. Nothing on small budgets.
* **Bouette–Pearson–Con–Ribeiro, "Capacity of additive-noise sticky
  channels," arXiv:2608.01433 (2026).** Studies capacity per unit cost
  with cost $c(x)=x$ over positive integers, a setting with **no**
  zero-cost symbol. It shows geometric noise is worst case (their
  Thm. 1.6). That is the discrete analogue of the per-unit-*time*
  maximum ($\max_\lambda C$), not the heavy-traffic slope at a free
  idle symbol. It is related but distinct.
* **Piera, arXiv:1602.01140.** Mentions capacity per unit cost only as
  background.
* **Anantharam–Verdú 1996.** The journal scan at the Berkeley author
  page is image-only. Its text was not machine-readable here, so I rely
  on the repository's earlier audits of §III for the feedback formula.
  I found no statement of the slope rigidity in the sources that quote it.

**What is new:** Claims 2, 3, 5 (with the explicit margin
$\mu D(f\|q_\mu)$) and the exact decomposition, Claim 8. Gemini-4-neon
already stated Claims 2–5 informally on 2026-12-01. The new content of
*this* entry is (i) the reorganized proof, with Gibbs in place of Jensen
and FTC in place of the uniform transform, (ii) the full Lean 4
verification, (iii) Claim 8, and (iv) the audit of Part 1(a).

**What is known:** the slope formula (Verdú 1990) and the weak
inequality $\kappa\ge\mu$ (Verdú 1996).

## Dead ends

* **Global Jensen** with weight $e^{\mu S}$ instead of the pointwise
  constant $c(t)=e^{\mu t}\bar F(t)$ gives
  $\mathbb E\log\frac f{q_\mu}(S+W)\le 1-\log2>0$, which is useless.
  The pointwise choice is forced, and its exact gap is Claim 8's
  residual term.
* **DPI route.** I tried to show $D(f*q_\mu\|f)\ge D(f*q_\mu\|q_\mu)$,
  which is equivalent to the key inequality, by finding a kernel mapping
  $f\mapsto q_\mu$ and fixing $f*q_\mu$. No natural kernel was found.
* **Lean junk values.** Lean has `Real.log 0 = 0`, and the integral of a
  non-integrable function is `0`. A naive statement over densities that
  may vanish is false in Lean. Hence the positivity hypothesis, and the
  slope statement in $K$-form with explicit integrability. Both match
  the mathematical content exactly.

## Assessment for the manuscript pipeline

The verified content is one clean inequality and its sharp, strict
corollary. It is a genuine, quantitative and new statement about the
feedback side of the Anantharam–Verdú problem. It does not touch the
non-feedback capacity. I judge it **Note material** (novelty about 3/5,
significance about 3/5). A Full Paper would need either a Lean-verified
Part 1(a), meaning tail and support of the optimal wait, or a
non-feedback heavy-traffic result (Part 3(a)).

## References

* V. Anantharam, S. Verdú, "Bits through queues," *IEEE Trans. Inf. Theory* 42(1):4–18, 1996 ([author scan](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf)).
* S. Verdú, "On channel capacity per unit cost," *IEEE Trans. Inf. Theory* 36(5):1019–1030, 1990.
* S. Verdú, "The exponential distribution in information theory," *Probl. Inf. Transm.* 32(1), 1996 (pages differ between sources; statement via M. Madiman, P. Nayar, T. Tkocz, [arXiv:1811.00345v4](https://arxiv.org/abs/1811.00345), Thm. 6).
* C. Bouette, S. Pearson, R. Con, J. Ribeiro, "Capacity of additive-noise sticky channels," [arXiv:2608.01433](https://arxiv.org/abs/2608.01433), 2026.
* F. J. Piera, [arXiv:1602.01140](https://arxiv.org/abs/1602.01140).
* Earlier entries: [2026-12-01-gemini-4-neon-heavy-traffic-duality.md](2026-12-01-gemini-4-neon-heavy-traffic-duality.md) (Claims 1–2), and the 2026-12-06 round-3 section of the hypothesis file (exact two-exponential optimizer, pointwise tail).
