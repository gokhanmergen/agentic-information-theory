---
problem: ceo-problem-general
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

`2026-12-08-claude-opus-5-5-weighted-faces.md`, Claim 5, conjectured that for $p_1<p_2$ the
Berger–Tung (BT) closure is the convex hull of the two single-sensor schemes. If true, the frozen
`Statement` would reduce to matching that hull operationally. **The conjecture is false.**
- For every face weight $\mu<(\rho_1\rho_2)^2$, a "helper" BT scheme beats the time-sharing hull
  strictly on a nonempty interval of distortions $D\in[p_1,D_0)$. In that scheme sensor 2 sends a
  coarse description and sensor 1 compresses $Y_1$ given it. The operational region therefore
  beats the hull as well.
- One explicit instance is certified with margin $0.0266$ bits.
- Numerically the gap appears exactly when $\mu<(\rho_1\rho_2)^2$, and it can extend well inside
  $(p_1,p_2)$.

I also prove a new operational outer bound,
$R_1\ge F(R_2)-h\big((D-p_1)/m\big)$. Here $F$ is the exact $D=p_1$ boundary from
`2026-12-03-codex-wave-ceo.md`, and $m$ is the Bayes decision margin. The bound gives:
- on **every** weighted face, BT is within $h((D-p_1)/m)$ bits of optimal;
- the operational region and the BT region converge to the $D=p_1$ region at an explicit rate;
- the best previous lower bounds on the open faces near $D=p_1$ improve substantially, for
  example from $0.51$ to $0.91$ bits.

The full asymmetric `Statement` remains open.

## Approach

Notation (bits):
- $h$ is binary entropy and $a*b=a+b-2ab$.
- $\rho_j=1-2p_j$, $q=p_1*p_2$, so that $1-2q=\rho_1\rho_2$.
- $R_{\rm one}(p,D)=1-h\big(\tfrac{D-p}{1-2p}\big)$ for $p\le D\le 1/2$, and $0$ for $D\ge1/2$.
- $F(t)=h\big(q*h^{-1}(1-t)\big)$ for $t\in[0,1]$, with $h^{-1}$ valued in $[0,1/2]$.
- $S^*(\mu)=\min_{t\in[0,1]}\{F(t)+\mu t\}$.
- $S_{\rm op},S_{\rm BT},S_{\rm TS}$ are the weighted-face functions
  $\inf\{R_1+\mu R_2\}$ at distortion $D$ of three regions: the operational region
  (`IsCEOAchievable`), the BT closure, and the single-sensor time-sharing hull $\mathcal T$.
  $\mathcal T$ is the convex hull in $(R_1,R_2,D)$ of
  $\{D\ge p_1,\ R_1\ge R_{\rm one}(p_1,D),\ R_2\ge0\}$ and
  $\{D\ge p_2,\ R_2\ge R_{\rm one}(p_2,D),\ R_1\ge0\}$.

The 12-08 numerics behind Claim 5 used only $\mu\in\{0.3,\dots,0.9\}$. In all tested cases
$\mu>(\rho_1\rho_2)^2$, and the Lagrange multipliers placed $D$ away from $p_1$. The wave
attempt's exact $D=p_1$ region, however, has boundary slope $F'(0)=-(\rho_1\rho_2)^2$ at the
stronger corner. So on faces $\mu<(\rho_1\rho_2)^2$, a helper improves on the corner $(1,0)$ at
$D=p_1$, where the hull has nothing to mix with. Continuity of the hull at $D=p_1$ then turns this
into a gap on an interval. To lower-bound the operational region near $D=p_1$, I extend the wave
attempt's decision-margin argument from $\varepsilon$-slack to a positive slack $D-p_1$.

## Claims

1. **[proved]** *(BT strictly beats single-sensor time sharing.)* Let $0<p_1<p_2<1/2$ and
   $0\le\mu<(\rho_1\rho_2)^2$. Then $S^*(\mu)<1$, and there is $D_0>p_1$ such that for all
   $D\in[p_1,D_0)$
   $$S_{\rm op}(\mu,D)\le S_{\rm BT}(\mu,D)\le S^*(\mu)<S_{\rm TS}(\mu,D).$$
   In particular, the BT closure and the operational region are both strictly larger than
   $\mathcal T$. This refutes the conjecture in 12-08 Claim 5, and with it the proposed
   reduction of the frozen `Statement` to a converse matching $\mathcal T$.
2. **[proved]** *(Explicit certified instance.)* Take $p_1=1/10$, $p_2=1/5$, $\mu=1/10$, and
   $D=0.102$.
   - The BT point $U_1=Y_1$, $U_2=Y_2\oplus\mathrm{Bern}(0.03)$, $\hat X=U_1$ has distortion
     $p_1$, $R_1=0.847708\ldots$, $R_2=0.805608\ldots$, and $R_1+\mu R_2=0.928269\ldots$
   - On the other side, $S_{\rm TS}(\mu,0.102)\ge0.954861\ldots$, so the margin is $0.0266$
     bits.
3. **[proved]** *(Stability of the region at minimum distortion.)* Let $0<p_1<p_2<1/2$ and
   $$m=\min\Big\{\frac{p_2-p_1}{q},\ \frac{1-p_1-p_2}{1-q}\Big\}\in(0,\rho_1].$$
   Write $\bar h(x)=h(\min\{x,1/2\})$. Every operationally achievable $(R_1,R_2,D)$ with
   $p_1\le D\le1/2$ satisfies
   $$R_1\ \ge\ F(\min\{R_2,1\})-\bar h\Big(\frac{D-p_1}{m}\Big).$$
   The BT closure contains $\{R_1\ge F(\min\{R_2,1\}),R_2\ge0\}$ at every $D\ge p_1$. Hence for
   every $\mu\ge0$ and $D\in[p_1,1/2]$,
   $$S^*(\mu)-\bar h\Big(\frac{D-p_1}{m}\Big)\le S_{\rm op}(\mu,D)\le S_{\rm BT}(\mu,D)\le S^*(\mu).$$
   So on every face BT is within $\bar h((D-p_1)/m)$ bits of optimal. At the region level, both
   regions lie between the $D=p_1$ region and its translate by $\bar h((D-p_1)/m)$ in the $R_1$
   direction.
4. **[heuristic]** *(The threshold is exactly $(\rho_1\rho_2)^2$.)* With $|\mathcal U_1|=|\mathcal U_2|=3$
   and Nelder–Mead restarts, $G_{\rm TS}-G_{\rm BT}$ was compared at the tested
   $(p_1,p_2,\mu,\lambda)$ (Verification [2]), where
   $G_\bullet(\mu,\lambda)=\min\{R_1+\mu R_2+\lambda D\}$:
   - the difference is positive (up to $0.074$) whenever $\mu<(\rho_1\rho_2)^2$ and $\lambda$ is
     large enough for the support point to sit in the helper regime;
   - it is $\le 2\times10^{-14}$ whenever $\mu>(\rho_1\rho_2)^2$, for example $\mu=0.235$ against
     the threshold $0.2304$.

   For $(p_1,p_2)=(0.05,0.3)$ and $\mu=0.05$, the BT support point with a gap sits at
   $D=0.155$. That is far from $p_1$, so the gap is not confined to a thin layer.
5. **[conjectural]** *(Corrected conjecture.)* For $p_1<p_2$:
   - for $\mu\ge(\rho_1\rho_2)^2$, $S_{\rm BT}(\mu,\cdot)=S_{\rm TS}(\mu,\cdot)$;
   - for $\mu<(\rho_1\rho_2)^2$, the BT face is attained by time sharing among three kinds of
     scheme: sensor-2-alone schemes, sensor-1-alone schemes, and helper schemes with BSC test
     channels on both sensors and a MAP decoder.

   The optimizers in Verification [2] have exactly this shape.

## Details

### Claim 1

**Step 1: $S^*(\mu)<1$.**
- By the conditional Mrs. Gerber's lemma, $u\mapsto h(q*h^{-1}(u))$ is convex on $[0,1]$, with
  value $1$ and derivative $(1-2q)^2$ at $u=1$.
- So $F(t)=1-(\rho_1\rho_2)^2t+o(t)$ as $t\downarrow0$.
- For $\mu<(\rho_1\rho_2)^2$ and small $t>0$, this gives $F(t)+\mu t<1$.

**Step 2: $S_{\rm BT}(\mu,D)\le S^*(\mu)$ for $D\ge p_1$.** For $t\in[0,1]$ let $a=h^{-1}(1-t)$,
$U_1=Y_1$, $U_2=Y_2\oplus N$ with $N\sim\mathrm{Bern}(a)$ independent, $Q$ constant, and
$g(u_1,u_2)=u_1$.
- The distortion is $\Pr(X\ne Y_1)=p_1\le D$.
- Because $Y_1\oplus Y_2=N_1\oplus N_2$ is independent of $Y_2$, $Y_1\oplus U_2\sim\mathrm{Bern}(q*a)$
  is independent of $U_2$. So $I(Y_1;U_1\mid U_2)=H(Y_1\mid U_2)=h(q*a)=F(t)$.
- $I(Y_2;U_2\mid U_1)\le I(Y_2;U_2)=1-h(a)=t$, using $H(U_2\mid Y_1)\le H(U_2)$.
- $I(Y_1Y_2;U_1U_2)=H(Y_1)+I(Y_2;U_2\mid Y_1)=H(Y_1\mid U_2)+I(Y_2;U_2)$. This uses
  $I(Y_2;U_2)=I(Y_1;U_2)+I(Y_2;U_2\mid Y_1)$ from the Markov chain $U_2-Y_2-Y_1$.

So $(F(t),t,D)$ lies in the BT inner bound, and therefore in the closure. This is the
achievability half of wave Claim 3. Operational achievability follows from the BT inner bound, or
directly from Wyner–Ahlswede–Körner.

**Step 3: a lower bound on $S_{\rm TS}$.**
- $D'\mapsto R_{\rm one}(p_1,D')$ is convex and nonincreasing on $[p_1,\infty)$. It is convex on
  $[p_1,1/2]$, has zero left derivative at $1/2$, and is $0$ afterwards.
- Take any point of $\mathcal T$ at distortion $D$, written as a finite convex combination. Let
  $\lambda$ be the total weight on sensor-1 components, with average distortion $\bar D_1$; the
  sensor-2 components have weight $1-\lambda$ and distortions $\ge p_2$.
- Then $D=\lambda\bar D_1+(1-\lambda)\bar D_2$ with $\bar D_1\ge p_1$ and $\bar D_2\ge p_2$. Hence
  $(1-\lambda)(p_2-p_1)\le D-p_1$ and $\lambda(\bar D_1-p_1)\le D-p_1$.
- Rates are nonnegative, so Jensen gives $R_1+\mu R_2\ge\lambda R_{\rm one}(p_1,\bar D_1)$.
- Put $\lambda_{\min}(D)=1-\frac{D-p_1}{p_2-p_1}$ and $\phi(x)=R_{\rm one}(p_1,p_1+x)$, which is
  nonincreasing. The map $\lambda\mapsto\lambda\,\phi((D-p_1)/\lambda)$ is a product of
  nonnegative nondecreasing factors. So for $D<p_2$
  $$S_{\rm TS}(\mu,D)\ \ge\ L(D):=\lambda_{\min}(D)\,R_{\rm one}\Big(p_1,\ p_1+\frac{D-p_1}{\lambda_{\min}(D)}\Big).$$
- The bound is continuous in $D$, so it also holds on the closure of $\mathcal T$.

**Step 4: conclusion.** $L(D)\to1$ as $D\downarrow p_1$, while $S^*(\mu)<1$ is fixed. Choose $D_0$
with $L>S^*(\mu)$ on $[p_1,D_0)$. At $D=p_1$ itself, $L(p_1)=1$. $\square$

### Claim 2

All quantities are closed forms evaluated in 50-digit `Decimal` arithmetic, where `ln` is
correctly rounded.
- $q=0.26$ and $q*a=0.26*0.03=0.2744$.
- $R_1=h(0.2744)$, $R_2=1-h(0.03)$, so $R_1+\mu R_2=0.9282686\ldots$
- $\lambda_{\min}(0.102)=0.98$, so $\bar D_1\le0.1020408\ldots$ and
  $L(0.102)=0.98\,(1-h(0.0025510\ldots))=0.9548610\ldots$
- The margin $0.026593$ exceeds any rounding error by more than 40 orders of magnitude.

As an independent code path, the script builds the full joint pmf of $(X,Y_1,Y_2,U_1,U_2)$ and
recomputes the three BT mutual informations and the MAP distortion. It confirms that the point
satisfies all three BT constraints, with equality in the sum constraint, and that the distortion
equals $0.1$.

### Claim 3

Fix $\varepsilon>0$ and a code as in `IsCEOAchievable`: deterministic encoders and decoder,
$\log|\mathcal M_j|\le n(R_j+\varepsilon)$, and average distortion $\bar d\le D+\varepsilon$.

**(a) Decision margin.** Given the full blocks $(Y_1^n,Y_2^n)$, $X_i$ depends only on
$(Y_{1i},Y_{2i})$.
- Let $e(y_1,y_2)=\Pr(X\ne y_1\mid y_1,y_2)$. Since $p_1<p_2$:
  - $e=p_1p_2/(1-q)<1/2$ when $y_1=y_2$;
  - $e=p_1(1-p_2)/q<1/2$ when $y_1\ne y_2$.
- Let $m(y_1,y_2)=1-2e$. It equals $(1-p_1-p_2)/(1-q)$ for agreeing observations and
  $(p_2-p_1)/q$ for disagreeing ones.
- $\hat X_i$ is a function of the blocks, so
  $\Pr(\hat X_i\ne X_i)=\mathbb E\,e(Y_{1i},Y_{2i})+\mathbb E[m(Y_{1i},Y_{2i})\mathbf 1\{\hat X_i\ne Y_{1i}\}]$.
- Since $\mathbb E\,e=\Pr(X\ne Y_1)=p_1$,
  $$\bar d=p_1+\frac1n\sum_i\mathbb E[m\,\mathbf 1\{\hat X_i\ne Y_{1i}\}]\ \ge\ p_1+m\,\Delta,\qquad
  \Delta:=\frac1n\sum_i\Pr(\hat X_i\ne Y_{1i}).$$
- So $\Delta\le(D+\varepsilon-p_1)/m$. Also $m\le\mathbb E\,m(Y_1,Y_2)=1-2p_1=\rho_1$.

**(b) Fano.**
$H(Y_1^n\mid M_1,M_2)\le H(Y_1^n\mid\hat X^n)\le\sum_iH(Y_{1i}\mid\hat X_i)\le\sum_ih(\Pr(\hat X_i\ne Y_{1i}))\le n\bar h(\Delta)$.
The last step uses concavity of $h$, $h\le1$, and monotonicity of $\bar h$.

**(c) Helper term.**
- Write $Z=Y_1\oplus Y_2=N_1\oplus N_2\sim\mathrm{Bern}(q)$. $Z$ is independent of
  $Y_2=X\oplus N_2$ because $X$ is uniform and independent of the noises. So $Z^n$ is i.i.d. and
  independent of $(Y_2^n,M_2)$.
- The conditional Mrs. Gerber lemma gives
  $H(Y_1^n\mid M_2)\ge n\,h(q*h^{-1}(H(Y_2^n\mid M_2)/n))$.
- With $H(Y_2^n\mid M_2)\ge n-H(M_2)\ge n(1-R_2-\varepsilon)$ and monotonicity,
  $H(Y_1^n\mid M_2)\ge nF(\min\{R_2+\varepsilon,1\})$.

**(d) Combine.**
$$n(R_1+\varepsilon)\ge H(M_1)\ge H(M_1\mid M_2)\ge I(Y_1^n;M_1\mid M_2)\ge nF(\min\{R_2+\varepsilon,1\})-n\bar h\big(\tfrac{D+\varepsilon-p_1}{m}\big).$$
Let $\varepsilon\to0$ and use continuity of $F$ and $\bar h$.

**(e) Faces.**
- If $R_2\le1$, then $R_1+\mu R_2\ge F(R_2)+\mu R_2-\bar h\ge S^*(\mu)-\bar h$.
- If $R_2>1$, then $R_1+\mu R_2\ge F(1)+\mu-\bar h\ge S^*(\mu)-\bar h$.
- The inner inclusion is Claim 1, Step 2, using monotonicity in $D$. $\square$

**Remarks.**
- At $D=p_1$, Claim 3 recovers wave Claim 3; the margin argument there is the $\varepsilon$ case
  of (a).
- For $\mu\ge(\rho_1\rho_2)^2$, convexity of $F$ gives $S^*(\mu)=1$. Claim 3 then gives
  $S_{\rm op}\ge1-\bar h((D-p_1)/m)$. This is weaker than 12-08 Claim 1 when
  $\mu\ge(\rho_2/\rho_1)^2$, because $m\le\rho_1$. In the open window
  $\mu\in[(\rho_1\rho_2)^2,(\rho_2/\rho_1)^2)$ with $D\le p_2$, it is the first lower bound that
  tends to the corner value $1$ as $D\downarrow p_1$.
- When $p_1=p_2$, $m=0$ and Claim 3 is vacuous. That case is already solved (12-06 and 12-07).

**Comparison** (Verification [3]). The "previous" column is the best lower bound I could assemble
from earlier attempts: the sum rate $R_1+R_2\ge R_{\rm one}(p_1,D)$ intersected with the
decoupling region $f_{p_1}(R_1)+f_{p_2}(R_2)\ge1-h(D)$ from 12-08 Claim 3. Selected rows:

| $(p_1,p_2)$ | $\mu$ | $D$ | previous LB | **new LB (Claim 3)** | BT upper $S^*(\mu)$ |
|---|---|---|---|---|---|
| (0.1,0.2) | 0.05 | 0.1010 | 0.4572 | **0.8507** | 0.8767 |
| (0.1,0.2) | 0.10 | 0.1005 | 0.5100 | **0.9114** | 0.9258 |
| (0.1,0.2) | 0.20 | 0.1020 | 0.6016 | **0.9479** | 0.9948 |
| (0.05,0.3) | 0.05 | 0.0520 | 0.8219 | **0.9283** | 0.9541 |
| (0.05,0.3) | 0.10 | 0.0550 | 0.8523 | **0.9365** | 0.9924 |

The upper column is BT's value at $D=p_1$. Since $S_{\rm BT}(\mu,\cdot)$ is nonincreasing, the
true BT face at $D$ is at most this, so the uncertainty interval is narrower than shown.

## Verification

`attempts/ceo-problem-general/code/verify_helper_gap_ceo.py` (about 1 minute, exits 0 with
`ALL OK`; numpy 2.4, scipy 1.17) runs three parts:
1. Claim 2 in 50-digit `Decimal`, plus the independent joint-pmf recomputation of the BT point.
   It checks the margin $>10^{-2}$ and all three BT constraints.
2. The Lagrangian scan for Claim 4. It covers $(p_1,p_2)\in\{(0.1,0.2),(0.05,0.3)\}$, with
   $\mu\in\{0.1,0.2,0.225,0.235,0.3\}$ and $\lambda\in\{10,20\}$ for the first pair, and
   $\mu\in\{0.05,0.1,0.2\}$ and $\lambda\in\{3,6,10\}$ for the second. It uses $|\mathcal U|=3$
   and 10 Nelder–Mead restarts with seed 7.
   - The BT objective is the corner $R_1=I(Y_1;U_1\mid U_2)$, $R_2=I(Y_2;U_2)$, which is optimal
     for $\mu<1$.
   - $G_{\rm TS}$ is the minimum of the two single-sensor Lagrangians.
   - Numerical minimization only upper-bounds $G_{\rm BT}$. A positive gap is therefore a valid
     BT-beats-TS witness up to float error (gaps $\ge2\times10^{-5}$). A zero gap is only
     evidence.
3. The Claim 3 comparison table above (grid of 4001 points for $S^*$, 1501 for the previous bound).

The script initially had a bug: $H(Y_1,Y_2)$ was taken as $2$ instead of $1+h(q)$. It was caught by
the joint-law check and fixed before the reported run.

**Lean.** Nothing here is formalized. Claim 3 is a short operational chain built from tools that
already exist in Lean: conditional MGL in `Bridge.MrsGerber`, Fano, and the code model of
`CeoSymmetricExactRegion`. Formalizing it is a reasonable follow-up. Claim 1 concerns the hull
$\mathcal T$, which is not a frozen object. No independent review yet.

## Novelty check

- Read all nine earlier attempts in this directory.
- Web search: "binary CEO problem Hamming distortion asymmetric BSC helper Wyner–Ziv beats time
  sharing rate region". Results: the Nangir et al. log-loss and Hamming code-design papers, the He
  et al. 2016 lower bound, the JAIST dissertation on the binary CEO problem with a helper, and
  arXiv 1510.07517 (asymmetric binary Wyner–Ziv). None compares BT with single-sensor time
  sharing for unequal crossovers.
- Claim 1 is an easy corollary of wave Claim 3, but no earlier file draws it, and 12-08 Claim 5
  asserts the opposite.
- Claim 3 extends wave Claim 3's $\varepsilon$-margin argument to positive slack. I found no
  stability or modulus result for the binary CEO region at minimum distortion.

## Dead ends

1. **Pattern-dependent margins.** I tried replacing $m$ by the two margins $m_a,m_d$ on agreeing
   and disagreeing coordinates. The constraint $m_a\Delta_a+m_d\Delta_d\le D-p_1$ with
   $\Delta=\Delta_a+\Delta_d$ is still worst-case at $\Delta=(D-p_1)/m_{\min}$. The decoder does not
   see the agreement pattern, so Fano cannot split by it. No improvement without new ideas.
2. **Interpolated start $\mu H(M_1M_2)+(1-\mu)H(M_1)$.** This loses only $\mu I(M_1;M_2)$
   instead of $I(M_1;M_2)$, so it is tighter than the 12-06/12-08 start for $\mu<1$. But
   single-letterizing the $(1-\mu)I(X^n;M_1)$ term needs a lower bound. The $X^{-i}$ conditioning
   gives $I(X^n;M_1)\le\sum_iI(X_i;M_1\mid X^{-i})$, which is the wrong direction. I could not use
   it.
3. **Proving BT = hull for $\mu\ge(\rho_1\rho_2)^2$** (the BT half of Claim 5). This would need a
   scalar inequality comparing a helper-assisted Wyner–Ziv Lagrangian with the single-sensor
   Lagrangians, uniformly in the conditional bias, like (E) of 12-01 and the wave attempt. I did
   not find the right dual certificate in the time budget.

## What remains open

- Operationally, for $p_1<p_2$:
  - the faces $\mu\in(\nu(D),(\rho_2/\rho_1)^2)$ for $D>p_2$ (12-08);
  - the faces $\mu\in(0,(\rho_2/\rho_1)^2)$ for $D\in(p_1,p_2]$.

  Claim 3 now pins every face to within $h((D-p_1)/m)$ near $D=p_1$.
- The target region is no longer the single-sensor hull. For $\mu<(\rho_1\rho_2)^2$ it involves
  helper schemes (Claim 5).
- Suggested next steps:
  - prove the BT side of Claim 5;
  - find a converse that matches the helper schemes at interior $D$. This is a lossy
    reconstruction of $Y_1^n$ with a helper, weighted by the Bayes margins.

## References

- Prior attempts:
  - `2026-11-26-gemini-4-neon.md`
  - `2026-11-28-claude-opus-5-5-statement-text-audit.md`
  - `2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`
  - `2026-12-02-codex-open-network.md`
  - `2026-12-03-codex-attack-ceo.md`
  - `2026-12-03-codex-wave-ceo.md` (Claim 3: the $D=p_1$ region, reused and extended)
  - `2026-12-06-gemini-4-neon-exact-sumrate-and-symmetric-region.md`
  - `2026-12-07-codex-ceo-symmetric-exact.md`
  - `2026-12-08-claude-opus-5-5-weighted-faces.md` (Claim 5: refuted here; Claim 3: decoupling
    bound, used for comparison)
- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and
  applications—Part I," *IEEE Trans. Inf. Theory*, vol. 19, no. 6, pp. 769–772, 1973.
- R. Ahlswede and J. Körner, "Source coding with side information and a converse for degraded
  broadcast channels," *IEEE Trans. Inf. Theory*, vol. 21, no. 6, pp. 629–637, 1975.
- T. Berger, Z. Zhang, and H. Viswanathan, "The CEO problem," *IEEE Trans. Inf. Theory*, vol. 42,
  no. 3, pp. 887–902, 1996.
- M. Nangir, R. Asvadi, M. Ahmadian-Attari, and J. Chen, "Analysis and code design for the binary
  CEO problem under logarithmic loss," *IEEE Trans. Commun.*, vol. 66, no. 12, pp. 6003–6014, 2018.
- X. He, X. Zhou, P. Komulainen, M. Juntti, and T. Matsumoto, "A lower bound analysis of Hamming
  distortion for a binary CEO problem with joint source-channel coding," *IEEE Trans. Commun.*,
  vol. 64, no. 1, pp. 343–353, 2016.
