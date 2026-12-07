---
problem: timing-channel-general-queue
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Full feedback strictly increases FIFO timing capacity at every admissible
rate for every nonexponential **mixture of exponentials**, that is, for every
completely monotone (CM) service density with finite mean and finite
differential entropy. The new ingredient covers the low-rate regime
$\lambda\le\alpha_1$, where $\alpha_1$ is the infimum of the mixing support.
There the full-feedback optimum is an exactly exponential output. A
self-contained two-departure converse, together with complete-Bernstein-function
positivity and Titchmarsh's convolution theorem, rules out any no-feedback code
that matches it. The other regimes follow from earlier attempts. The result
extends the finite hyperexponential claims of
[2026-12-03-codex-attack-queue-feedback.md](2026-12-03-codex-attack-queue-feedback.md)
(§§6–7) to arbitrary, including continuous, mixing laws. Through the
packet-index shift it also gives strict gain for every shifted
nonexponential CM law. The general continuous-density question remains open.

## What I tried first (direct attack) and where it stalls

The direct question asks whether $C(S,\lambda)<C_{\rm fb}(S,\lambda)$ for every
nonexponential continuous density at every $\lambda$. I checked three routes.

* **Smoothing the shifted exponential (dead end, see below).** A continuity
  argument can only show that the gap tends to zero along smoothings. It cannot
  produce a continuous no-gain law, and it cannot prove strictness either.
* **A general pair-equality characterization.** Suppose there is no gain at
  budget $m$. The two-departure bound then forces a law of $(U,Z)$, independent
  of the service, such that $(Y_1,(Z-Y_1)_+)$ is independent with marginals
  $q=f*P_{W^*}$ and $P_{W^*}$ (Claim 2 below). This is a necessary condition for
  every service law. I could only turn it into a contradiction when the survival
  function of $W^*$ is completely monotone. In general the causal
  deconvolution of $y\mapsto q(y)\bar G(z-y)$ by $f$ has no explicit sign.
* **A local diagonal inequality** (heuristic, Dead Ends §3). It refutes no-gain
  for strictly log-convex $f$ in the exponential-output regime. It is vacuous
  for log-concave (IFR) $f$, which is where the problem is genuinely open.

The most consequential tractable target was therefore the full
mixture-of-exponentials class. It is the natural DFR class that contains the
exponential law, and it was covered before only for finitely many components.

## Claims

Notation: $S$ has density $f$, mean $1/\mu$, and finite $h(S)$. For
$0<\lambda<\mu$ the budget is $m=1/\lambda-1/\mu$, and
$\Phi(m)=\sup_{W\ge0,\ \mathbb E W\le m}I(W;W+S)$, so that
$C_{\rm fb}=\lambda\Phi(m)$ (Anantharam–Verdú 1996, Thm 8; Sahasranand–Tchamkerten
v2, Prop. 2). A CM density is $f(t)=\int\alpha e^{-\alpha t}\,\pi(d\alpha)$ for
a probability measure $\pi$ on $(0,\infty)$. Put
$\alpha_1=\inf\operatorname{supp}\pi$.

1. **[proved]** *(Shift normalization.)* Let $f$ be continuous on $(0,\infty)$
   with essential infimum $c>0$ of $S$. Then $S-c$ has a density that is
   continuous on $(0,\infty)$ and vanishes at $0^+$. Moreover $S$ has strict
   gain at $\lambda$ iff $S-c$ has strict gain at $\lambda_0=(1/\lambda-c)^{-1}$.
   The continuous-density question therefore reduces to laws with essential
   infimum $0$.
2. **[proved]** *(Two-departure converse and equality structure in the
   exponential-output regime.)* For every service law with a density, finite
   mean and finite $h(S)$,
   $C(S,\lambda)\le\frac\lambda2[\Xi(m)-2h(S)]$, where
   $\Xi(m)=\max h\big(U+S,(X-S)_++S'\big)$ over laws of $(U,X)\ge0$ independent
   of the i.i.d. pair $(S,S')$ with $\mathbb E U+\mathbb E(X-S)_+\le2m$. The
   maximum is attained. If $\mathrm{Exp}(\lambda)=S+W^*$ for some independent
   $W^*\ge0$, then $C_{\rm fb}=\lambda[1-\ln\lambda-h(S)]$. In that case
   $C=C_{\rm fb}$ forces some $(U,X)$ with $U\sim W^*$, $V:=(X-S)_+\sim W^*$, and
   $Y_1:=U+S\sim\mathrm{Exp}(\lambda)$ independent of $V$.
3. **[proved]** *(Exponential output for CM service.)* Let $f$ be CM with
   $f(0)=\int\alpha\,\pi(d\alpha)<\infty$, and let $0<\lambda\le\alpha_1$. Then
   $\mathrm{Exp}(\lambda)=S+W^*$, where $W^*$ has an atom $\lambda/f(0)$ at $0$ and
   survival function
   $$\bar G(v)=\psi(-\lambda)e^{-\lambda v}+\int\frac{\lambda}{r-\lambda}e^{-rv}\,\sigma(dr),
     \qquad v\ge 0 .$$
   Here $\psi=1/\hat f$ is a complete Bernstein function with representing
   measure $\sigma$ on $(\lambda,\infty)$. Also $\sigma\neq0$ iff $S$ is not
   exponential. In particular
   $C_{\rm fb}(S,\lambda)=\lambda[1-\ln\lambda-h(S)]$ for all $\lambda\le\alpha_1$.
4. **[proved]** *(New strict gain, low rates.)* For every nonexponential CM $f$
   with $f(0)<\infty$ and every $0<\lambda\le\alpha_1$,
   $C(S,\lambda)<C_{\rm fb}(S,\lambda)$.
5. **[proved]** *(All rates, whole CM class; combines Claim 4 with earlier
   attempts.)* Every nonexponential CM density with finite mean and finite
   $h(S)$ has strict feedback gain at every $\lambda\in(0,\mu)$. The proof
   relies on the cited arguments of
   [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md) (Claim 1)
   and [2026-12-03-codex-attack-queue-feedback.md](2026-12-03-codex-attack-queue-feedback.md)
   (§§2, 7, 8, Claim 7) in the regimes listed in the proof. Those attempts are
   themselves unverified.
6. **[proved]** *(Broad published model.)* For every $c\ge0$ and every
   nonexponential CM $S_0$ as in Claim 5, $c+S_0$ has strict gain at every
   admissible rate. Together with the shift Note, the no-gain class within
   $\{c+S_0:\ c\ge0,\ S_0\ \text{CM}\}$ is exactly the shifted exponentials.
7. **[conjectural]** *(Shift-invariant corrected conjecture.)* In the published
   model, $C(S,\lambda)=C_{\rm fb}(S,\lambda)$ at some admissible $\lambda$ iff
   $S-\operatorname{ess\,inf}S$ is exponential. In particular, every
   nonexponential density that is continuous on $(0,\infty)$ has strict gain at
   every rate.

## Details

### Claim 1

If $\operatorname{ess\,inf}S=c>0$ then $f=0$ on $(0,c)$, and continuity at $c$
gives $f(c)=0$. So $f_0(t)=f(t+c)$ is continuous on $(0,\infty)$ with
$f_0(0^+)=0$. The packet-index shift (proved in
[2026-12-02-codex-cat-sync.md](2026-12-02-codex-cat-sync.md) and in the Note's
Theorems 1–2, Lean `queueNoFeedbackCapacity_perPacket_shift` and
`FifoServiceShift.fullFeedbackPerPacket_shift`) gives
$C(S,\lambda)/\lambda=C(S_0,\lambda_0)/\lambda_0$ and the same identity for
$C_{\rm fb}$. Strictness is therefore equivalent. A shift of a continuous
density with $f_0(0^+)>0$ is discontinuous. This is exactly why the shift
counterexample cannot enter the continuous class, and why no continuous
no-gain law can come from shifting the exponential.

### Claim 2: two-departure converse

Take an $(n,M)$ code with $n=2k$, $\mathbb E D_n\le n/\lambda$, average error
$\varepsilon$ and a uniform message $J$. Let $Y_i=D_i-D_{i-1}=W_i+S_i$ with
$W_i=(A_i-D_{i-1})_+$, and let $B_i=\max(A_i,D_{i-1})$. For the $j$th pair set
$U_j=W_{2j-1}$ and $X_j=(A_{2j}-B_{2j-1})_+$. Then
$W_{2j}=(X_j-S_{2j-1})_+$, because $S\ge0$ lets us replace $A_{2j}-B_{2j-1}$
by its positive part. Both $U_j$ and $X_j$ are functions of
$(J,S_1,\dots,S_{2j-2})$, so they are independent of $(S_{2j-1},S_{2j})$.

Given $J$, the map $S^n\mapsto D^n$ is triangular with unit Jacobian, so
$h(D^n|J)=nh(S)$. Also $h(D^n)=h(Y^n)$. Subadditivity over pairs, concavity of
$h$ under the uniform mixture over $j$ (the output law of the mixed input is
the mixture of the output laws), and
$\sum_j\mathbb E[U_j+W_{2j}]=\mathbb E D_n-n/\mu\le 2km$ give
$I(J;D^n)\le k[\Xi(m)-2h(S)]$. For odd $n$ the last gap costs
$h(Y_n)-h(S)\le 1+\ln(n/\lambda)-h(S)=O(\ln n)$. Fano's inequality gives
$\ln M\le (I+\ln2)/(1-\varepsilon)$. Dividing by $n/\lambda$ and letting
$n\to\infty$ and then $\varepsilon\to0$ proves the converse.

*Attainment.* $\mathbb E U\le 2m$, and $X\le (X-S)_++S$ gives
$\mathbb E X\le 2m+1/\mu$, so feasible laws are tight. The cost is lower
semicontinuous, and the output map $(u,x,s,s')\mapsto(u+s,(x-s)_++s')$ is
continuous, so weak limits stay feasible and outputs converge weakly with
bounded first moments. With the reference density
$r(y)=(1+y_1)^{-2}(1+y_2)^{-2}$,
$h(Y)=2\mathbb E[\ln(1+Y_1)+\ln(1+Y_2)]-D(P_Y\|r)$. The first term is
continuous under uniformly bounded first moments, because $\ln(1+y)\le C_\epsilon+\epsilon y$.
The divergence is lower semicontinuous. So $h$ is upper semicontinuous and the
supremum, which is at most $2(1-\ln\lambda)$, is attained. All outputs have
densities and $h\ge 2h(S)>-\infty$.

*Equality.* If $\mathrm{Exp}(\lambda)=S+W^*$, the maximum-entropy bound
$h(Y)\le 1+\ln\mathbb E Y$ for $Y>0$ is attained by $W^*$, so
$\Phi(m)=1-\ln\lambda-h(S)$. For any pair,
$$h(Y_1,Y_2)\le h(Y_1)+h(Y_2)\le 2+\ln\mathbb EY_1+\ln\mathbb EY_2
\le 2+2\ln\tfrac{\mathbb EY_1+\mathbb EY_2}{2}\le 2(1-\ln\lambda),$$
because $\mathbb EY_1+\mathbb EY_2\le 2m+2/\mu=2/\lambda$. Hence
$\Xi(m)\le2h(S)+2\Phi(m)$. If $C=C_{\rm fb}$ then equality holds, and for the
attaining pair every inequality is tight. So $Y_1$ and $Y_2$ are independent
$\mathrm{Exp}(\lambda)$. Laplace division by $\hat f>0$ gives $U\sim W^*$ and,
since $V\perp S'$, also $V\sim W^*$. From
$\mathbb E[\phi(Y_1)e^{-sY_2}]=\hat f(s)\mathbb E[\phi(Y_1)e^{-sV}]$, the same
division turns $Y_1\perp Y_2$ into $Y_1\perp V$. Unlike §7 of the 2026-12-03
attempt, this regime needs neither strict concavity of $\Phi$ nor a KKT
argument.

### Claim 3: exponential output for CM service

$\hat f(s)=\int\frac{\alpha}{\alpha+s}\pi(d\alpha)$ is a Stieltjes function,
with representing measure $\alpha\pi(d\alpha)$. Therefore
$\psi:=1/\hat f$ is a complete Bernstein function (Schilling–Song–Vondraček,
*Bernstein Functions*, Thm 7.3):
$$\psi(s)=a+bs+\int_{(0,\infty)}\frac{s}{s+r}\,\sigma(dr),\qquad
\int\frac{\sigma(dr)}{1+r}<\infty$$
(ibid. Thm 6.2). Here $a=\psi(0)=1$, and $b=\lim\psi(s)/s=1/f(0)$ because
$s\hat f(s)\uparrow f(0)$.

$\hat f$ is analytic on $\mathbb C\setminus(-\infty,-\alpha_1]$, nonzero off
the real axis (its imaginary part is $-\operatorname{Im}s\int\alpha|\alpha+s|^{-2}\pi(d\alpha)$),
and positive on $(-\alpha_1,\infty)$. So $\psi$ is analytic and real on
$(-\alpha_1,0)$, and Stieltjes inversion gives $\sigma((0,\alpha_1))=0$.

For $\lambda<\alpha_1$ the algebraic identity
$\frac{s}{s+r}+\frac{\lambda}{r-\lambda}=\frac{r(s+\lambda)}{(s+r)(r-\lambda)}$ gives
$$\frac{\lambda\psi(s)}{\lambda+s}
=\frac{\lambda b}{1}+\frac{\lambda\psi(-\lambda)}{s+\lambda}
 +\int\frac{\lambda r}{(r-\lambda)(s+r)}\sigma(dr),$$
with $\psi(-\lambda)=1/\hat f(-\lambda)>0$. The right side is the Laplace
transform of the positive measure
$$W^*=\tfrac{\lambda}{f(0)}\delta_0+\Big[\lambda\psi(-\lambda)e^{-\lambda t}
 +\int\tfrac{\lambda r}{r-\lambda}e^{-rt}\sigma(dr)\Big]dt .$$
It has total mass $\psi(0)=1$, and $\hat f\,\widehat{W^*}=\lambda/(\lambda+s)$.

At $\lambda=\alpha_1$, let $\lambda'\uparrow\alpha_1$. Monotone convergence
in the same identity gives the same formula with
$\psi(-\alpha_1)=1/\hat f(-\alpha_1)\in[0,\infty)$, $\sigma(\{\alpha_1\})=0$
and $\int\sigma(dr)/(r-\alpha_1)<\infty$, because the transform is finite at
$s=0$.

If $\sigma=0$ then $\hat f=f(0)/(f(0)+s)$, which is exponential. Integrating
the density gives the displayed $\bar G$, which is CM:
$\bar G(v)=\int e^{-rv}\kappa(dr)$ with
$\kappa=\psi(-\lambda)\delta_\lambda+\frac{\lambda}{r-\lambda}\sigma(dr)$. For
nonexponential $f$, $\kappa((\lambda,\infty))>0$. The density of $W^*$ on
$(0,\infty)$ is $g(u)=\int re^{-ru}\kappa(dr)<\infty$.

### Claim 4: the contradiction

Assume $C=C_{\rm fb}$ at some $\lambda\le\alpha_1$, and take the pair of Claim 2.
Put $Z=U+X$, so that $Y_1+V=U+\max(S,X)=\max(Y_1,Z)$. For $0<y<z$, the event
$\{Y_1+V>z\}$ coincides with $\{Z>z\}$ on $\{Y_1=y\}$. Independence then gives
$$\big(f*H_z\big)(y)=\lambda e^{-\lambda y}\bar G(z-y)\quad\text{a.e. }y\in(0,z),
\qquad H_z(du):=\Pr(U\in du,\ Z>z).$$
Only $H_z|_{[0,y)}$ enters. For $\beta\ge0$ let $I_\beta$ be the measure with
Laplace transform $\psi(s)/(s-\beta)$, $s>\beta$. Splitting
$\psi(s)/(s-\beta)=\frac{\psi(s)-\psi(\beta)}{s-\beta}+\frac{\psi(\beta)}{s-\beta}$ gives
$$I_\beta=b\,\delta_0+\Big[\psi(\beta)e^{\beta u}+\int\tfrac{r}{\beta+r}e^{-ru}\sigma(dr)\Big]du
\ \ge\ \psi(\beta)e^{\beta u}du,$$
and $f*I_\beta=e^{\beta y}$. By Tonelli,
$M_z:=\lambda\int\kappa(dr)e^{-rz}I_{r-\lambda}$ is locally finite on
$[0,z')$ for every $z'<z$. Here one uses $\psi(x)\le C(1+x)$ and
$\int\sigma(d\rho)/\rho<\infty$, since $\sigma$ lives on $[\alpha_1,\infty)$ with
$\alpha_1>0$. Moreover $f*M_z=\lambda e^{-\lambda y}\bar G(z-y)$.

*Uniqueness.* $f>0$ near $0$. By Titchmarsh's convolution theorem, in the form
of Lions' support theorem $\inf\operatorname{supp}(T*R)=\inf\operatorname{supp}T+\inf\operatorname{supp}R$
for compactly supported distributions, applied to $T=f\mathbf 1_{[0,z']}$ and
$R=(H_z-M_z)|_{[0,z')}$, we get $H_z=M_z$ on $[0,z')$.

So, for every $0<u<z$, the density of $H_z$ is at least
$\lambda\int\kappa(dr)\psi(r-\lambda)e^{-rz}e^{(r-\lambda)u}$. Since
$H_z\le P_U=W^*$, and both sides are continuous in $u$,
$$\lambda\int\kappa(dr)\,\psi(r-\lambda)e^{-rz}e^{(r-\lambda)u}\le g(u)\qquad(0<u<z).$$
Let $z\downarrow u$ (monotone convergence) and multiply by $e^{\lambda u}$:
$$\lambda\int\kappa(dr)\,\psi(r-\lambda)\ \le\ \int r e^{-(r-\lambda)u}\kappa(dr)
\ \xrightarrow[u\to\infty]{}\ \lambda\kappa(\{\lambda\}),$$
where the limit is by dominated convergence. Since $\psi$ is increasing,
$\psi(r-\lambda)\ge\psi(0)=1$, so the left side is at least
$\lambda\kappa([\lambda,\infty))>\lambda\kappa(\{\lambda\})$. This is a
contradiction. Hence $\Xi(m)<2h(S)+2\Phi(m)$, and Claim 2 gives
$C<C_{\rm fb}$.

Sanity check with exponential $f$: there $\sigma=0$ and $\kappa=\psi(-\lambda)\delta_\lambda$,
and the two sides are equal, as they must be. The argument is the
hyperexponential argument of the 2026-12-03 attempt (§7), made general by
complete Bernstein positivity of $I_\beta$ and by Titchmarsh uniqueness. The
latter replaces the Gronwall step, which needs $f'$ bounded and fails when
$\int\alpha^2\pi(d\alpha)=\infty$.

### Claim 5: assembling the CM class

Nonexponential CM with finite mean forces $\alpha_1<\mu$, because
$1/\mu=\int\alpha^{-1}\pi(d\alpha)\le1/\alpha_1$ with equality only for
$\pi=\delta_{\alpha_1}$.

* $f(0)=\infty$: $F(t)/t=\int\frac{1-e^{-\alpha t}}{t}\pi(d\alpha)\uparrow\int\alpha\,\pi=\infty$,
  so the singular-origin criterion (open-entropy attempt, Claim 1) applies at
  every rate. Its hypotheses are satisfied: unbounded support, a continuous
  density, finite mean and finite $h$.
* $f(0)<\infty$, $\alpha_1=0$: $f(y)\ge e^{-\delta y}\int_{(0,\delta]}\alpha\,\pi(d\alpha)$,
  so $\limsup(-\ln f(y))/y\le\delta$ for every $\delta>0$. The density is
  bounded by $f(0)$, and Claim 7 of the 2026-12-03 attempt applies.
* $f(0)<\infty$, $\alpha_1>0$, $\lambda\le\alpha_1$: Claim 4.
* $f(0)<\infty$, $\alpha_1>0$, $\alpha_1<\lambda<\mu$: by Claim 3,
  $\Phi(m)=\ln(m+1/\mu)+{\rm const}$ for $m\ge m_c:=1/\alpha_1-1/\mu$, so
  $\Phi'_+(m_c)=\alpha_1$. Strict concavity of $\Phi$ (2026-12-03 attempt,
  §7) gives every supergradient $\nu>\alpha_1$ at $m<m_c$. Choose
  $\alpha_1<a<\nu$. Then $f(y)\ge \pi([\alpha_1,a))\,\alpha_1 e^{-ay}$, and the
  compact-optimal-wait argument (§§2, 7, 8 there) gives strict gain.

### Claim 6

Strict gain transfers in both directions under the exact shift, by Claim 1's
identities, which hold for any $c\ge0$ and any admissible law. The shifted
exponential has no gain (Note, Example 1).

### Numerical sanity check (not a proof)

[`code/cm_exponential_output_check.py`](code/cm_exponential_output_check.py)
solves the second-kind Volterra equation for $W^*$ by the trapezoid rule
(step $5\cdot10^{-4}$ on $[0,12]$). It uses $\pi=\mathrm{Unif}[1,3]$ (200-node
Gauss–Legendre) and $\pi=0.3\delta_1+0.3\delta_2+0.4\delta_5$, at
$\lambda\in\{0.5,1\}$. In all four cases the computed density is positive
(minimum $>0$), the atom is $\lambda/f(0)$, and the mass and mean match $1$ and
$m$ up to truncation at $T=12$. At $\lambda=0.5$ the tail ratio
$e^{\lambda u}g(u)$ at $u=12$ is $0.35659$ and $0.34644$, against
$\lambda/\hat f(-\lambda)=0.35654$ and $0.34615$. At $\lambda=\alpha_1=1$ the
ratio decays, consistent with $\kappa(\{\lambda\})=\psi(-\alpha_1)=0$ there.
This checks the formulas of Claim 3 only.

## Verification

* The converse and the exponential-output equality analysis (Claim 2) are
  self-contained here. The only external input is the Anantharam–Verdú
  feedback formula. Claims 3–4 use two textbook facts: the
  Stieltjes/complete-Bernstein duality with its representation (SSV Thms 6.2,
  7.3) and the Titchmarsh–Lions support theorem.
* Claim 5 combines Claim 4 with three regimes proved only in earlier
  unverified attempts. A referee should check §§2, 7, 8 of the 2026-12-03
  attempt, in particular strict concavity of $\Phi$ and the KKT perturbation,
  before treating Claim 5 as established.
* **No Lean formalization.** The proof needs Laplace-transform uniqueness for
  measures, complete Bernstein representation, the Titchmarsh theorem and
  entropy upper semicontinuity on $\mathbb R^2$. None of these is available in
  `InfoTheory.Bridge`/`Known`, and they did not fit this budget. No frozen
  statement is affected, since the frozen statement is already disproved.

## Novelty check

I read every earlier attempt in this directory, the Note `paper/fifo-service-shift`
(REVIEW.md), Anantharam–Verdú (1996), Aptel–Tchamkerten (2020, arXiv
1710.06190) and Sahasranand–Tchamkerten (arXiv 2309.14145v2). On 2026-12-06 I
web-searched "feedback capacity queue timing channel mixture of exponentials
hyperexponential" and "Sahasranand Tchamkerten feedback unbounded service
2025", and found no result on unbounded service beyond these sources. The
finite hyperexponential case is in the 2026-12-03 attempt. To my knowledge the
following are new: the extension to arbitrary mixing laws, the closed form
$C_{\rm fb}=\lambda(1-\ln\lambda-h(S))$ for CM service at
$\lambda\le\alpha_1$, the Bernstein-function positivity of the deconvolution
kernels $I_\beta$, and the strict-concavity-free equality analysis.

## Dead ends

1. **Smoothing the shifted exponential.** Let $S_\epsilon\to c+E$ be continuous.
   Continuity or semicontinuity of $C$ and $C_{\rm fb}$ in the service law can
   give at most $C_{\rm fb}(S_\epsilon)-C(S_\epsilon)\to0$, which
   2026-12-02-codex-cat-sync already shows quantitatively. A limit of strict
   inequalities can be an equality, and an equality at the limit says nothing
   about each $\epsilon$. Continuity arguments therefore cannot settle the
   continuous class in either direction. By Claim 1, any continuous no-gain law
   would need essential infimum $0$ and could not be a shift of the exponential.
2. **Pair condition for general $f$.** The pair constraint
   $f*H_z=q(\cdot)\bar G(z-\cdot)$ on $(0,z)$, with $0\le H_z\le P_{W^*}$
   nonincreasing in $z$, holds for every service law at a no-gain rate. The
   argument needs an explicit sign for the causal deconvolution, which I have
   only when $\bar G$ is a mixture of exponentials and $1/\hat f$ is complete
   Bernstein.
3. **Diagonal inequality (heuristic).** Assume $f\in C^1[0,\infty)$,
   $f(0)>0$, exponential output, and continuous densities of $H_z$. Comparing
   the densities of $H_z$ and $W^*$ at $u=z^-$ gives
   $\mathbb E_\omega[\kappa_f(u-V)]\ge\kappa_f(0)$, where
   $\kappa_f=-(\ln f)'$ and $\omega$ is a probability on $[0,u)$. For strictly
   log-convex $f$ this is a contradiction. For log-concave $f$ it holds
   automatically, so it gives nothing there. Moreover, for IFR $f$ with
   $-f'(0)/f(0)<\lambda$, the exponential output is infeasible: the deconvolved
   density has $g(0^+)=\lambda(\kappa_f(0)-\lambda)/f(0)<0$. Example:
   $f=\tfrac12(1+y)e^{-y}$. The optimum then has a structured support and no
   closed form. **The open core is IFR/log-concave densities with $f(0)>0$
   (half-normal, $\tfrac12(1+y)e^{-y}$, truncated normals) at rates where the
   optimal wait has unbounded support, and flat-at-zero densities.**

## What remains open

The continuous-density question outside these classes: log-concave or
general densities with $0<f(0)<\infty$ and exponential or lighter tails at low
rates, densities flat at zero, and in general a single argument valid for
every continuous nonexponential density. Claim 7 is the natural shift-invariant
replacement for the refuted conjecture.

## References

- V. Anantharam and S. Verdú, "Bits through queues," *IEEE Trans. Inf. Theory*, 42(1):4–18, 1996. [Author copy](https://people.eecs.berkeley.edu/~ananth/1996-1998/Sergio/BTQ96.pdf).
- L. Aptel and A. Tchamkerten, "Bits through queues with feedback," *IEEE Trans. Inf. Theory*, 66(6):3317–3326, 2020. [arXiv:1710.06190](https://arxiv.org/abs/1710.06190).
- K. R. Sahasranand and A. Tchamkerten, "Feedback increases the capacity of queues with bounded service times," [arXiv:2309.14145v2](https://arxiv.org/html/2309.14145v2).
- R. L. Schilling, R. Song and Z. Vondraček, *Bernstein Functions: Theory and Applications*, 2nd ed., de Gruyter, 2012 (Thms 6.2, 7.3).
- E. C. Titchmarsh, "The zeros of certain integral functions," *Proc. London Math. Soc.*, 25:283–302, 1926; J.-L. Lions, "Supports de produits de composition," *C. R. Acad. Sci. Paris*, 232:1530–1532, 1951.
- Earlier attempts: [2026-12-02-codex-cat-sync.md](2026-12-02-codex-cat-sync.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-03-codex-attack-queue-feedback.md](2026-12-03-codex-attack-queue-feedback.md), [2026-12-02-codex-wave7-fifo.md](2026-12-02-codex-wave7-fifo.md).
