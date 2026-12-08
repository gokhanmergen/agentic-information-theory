---
problem: ceo-problem-general
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

After the sum-rate and equal-crossover results, the open part of the frozen statement is the
rate tradeoff for unequal crossovers $p_1<p_2$. For fixed $D$ the operational region is closed
and convex, so it is fixed by its weighted faces $S_{\rm op}(\mu,D)=\inf\{R_1+\mu R_2\}$, $\mu\ge0$.
Previously only $\mu\ge1$ was known (sum rate). I prove that the stronger sensor's single-sensor
corner is operationally optimal, and so Berger–Tung is tight, on every face with
$\mu\ge(\rho_2/\rho_1)^2$, at every $D\in[p_1,1/2]$. Here $\rho_j=1-2p_j$. The threshold does not
depend on $D$ and is sharp as $D\to1/2$. For $D>p_2$ a decoupling bound also settles the faces
$\mu\le\nu(D)$ at the weaker sensor's corner. Together these give the whole region to leading order
as $D\to1/2$. The faces with $\nu(D)<\mu<(\rho_2/\rho_1)^2$ remain open; that window closes as
$D\to1/2$. Numerically, Berger–Tung never beats time sharing between the two single-sensor schemes.

## Approach

The 2026-12-06 sum-rate proof (`2026-12-06-gemini-4-neon-exact-sumrate-and-symmetric-region.md`)
breaks down for $\mu<1$ because of the negative term $-(1-\mu)I(X^n;M_2)$ (its Dead End 3). The new
idea is not to bound $I(X^n;M_2)$ jointly with the decoding constraint. Instead, the tensorized
strong data-processing inequality for the BSC trades it against the weaker sensor's
conditional-information term: $I(X^n;M_2)\le\frac{\rho_2^2}{1-\rho_2^2}I(Y_2^n;M_2\mid X^n)$.
What is left is the 12-06 functional with weight $\theta<1$ on the second sensor's
"$g_{\rho_2}$-cost". A termwise power-series comparison shows that weight $\theta$ is still
enough for the separable bias inequality exactly when $\mu\ge(\rho_2/\rho_1)^2$.

Notation (bits): $h$ is binary entropy, $a*b=a+b-2ab$, $\rho_j=1-2p_j$,
$\psi(s)=1-h(\tfrac{1+s}2)$, $g_\rho(s)=\psi(s)-\psi(\rho s)$, $q_j=(D-p_j)/\rho_j$, and
$R_{\rm one}(p,D)=1-h\big(\tfrac{D-p}{1-2p}\big)$ for $D\in[p,1/2]$. $S_{\rm op}$ and $S_{\rm BT}$ are
the weighted-face functions of the operational region (`IsCEOAchievable`) and of the Berger–Tung
closure.

## Claims

1. **[proved]** *(Exact faces with $\mu\ge(\rho_2/\rho_1)^2$.)* Let $0<p_1\le p_2<1/2$,
   $D\in[p_1,1/2]$ and $\mu\ge(\rho_2/\rho_1)^2$. Every operationally achievable $(R_1,R_2,D)$
   satisfies $R_1+\mu R_2\ge R_{\rm one}(p_1,D)$. The point $(R_{\rm one}(p_1,D),0,D)$ lies in the
   Berger–Tung inner bound, so $S_{\rm op}(\mu,D)=S_{\rm BT}(\mu,D)=R_{\rm one}(p_1,D)$. For $\mu\ge1$
   this is the known sum-rate theorem; the range $\mu\in[(\rho_2/\rho_1)^2,1)$ is new.
2. **[proved]** *(Coefficient lemma.)* If $0<\rho_2\le\rho_1<1$, $\mu\ge(\rho_2/\rho_1)^2$ and
   $\theta=(\mu-\rho_2^2)/(1-\rho_2^2)$, then
   $\theta(1-\rho_2^{2m})\ge(1-\rho_1^{2m})(\rho_2/\rho_1)^{2m}$ for every $m\ge1$. Hence
   $\theta\,g_{\rho_2}(s)\ge g_{\rho_1}(\tfrac{\rho_2}{\rho_1}s)$ on $[-1,1]$.
3. **[proved]** *(Faces at the weaker corner.)* For $p_1<p_2$ and $D\in(p_2,1/2)$, put
   $$\nu(D)=\frac{\rho_2\ln\frac{1-D}{D}}{\rho_1^2\ln\frac{1-q_2}{q_2}}\in(0,(\rho_2/\rho_1)^2).$$
   For $0\le\mu\le\nu(D)$, $S_{\rm op}(\mu,D)=S_{\rm BT}(\mu,D)=\mu R_{\rm one}(p_2,D)$. The bound
   comes from the decoupled outer bound $f_{p_1}(R_1)+f_{p_2}(R_2)\ge1-h(D)$, where
   $f_p(R)=1-h(p*h^{-1}(1-\min\{R,1\}))$. This is the chain of `2026-11-26-gemini-4-neon.md`,
   Claim 2, written as a region. That attempt used it only on the sum-rate face.
4. **[proved]** *(Whole region to leading order as $D\to1/2$.)* For $p_1<p_2$, $D\in[p_2,1/2)$ and
   every $\mu\ge0$,
   $$(1-h(D))\min\{\rho_1^{-2},\mu\rho_2^{-2}\}\le S_{\rm op}(\mu,D)\le S_{\rm BT}(\mu,D)\le\min\{R_{\rm one}(p_1,D),\mu R_{\rm one}(p_2,D)\}.$$
   The ratio of the outer quantities is at most
   $\max_j\rho_j^2\psi(s/\rho_j)/\psi(s)=1+O(s^2/\rho_2^2)$, where $s=1-2D$. So both regions, scaled
   by $(1/2-D)^{-2}$, converge to $\{r_1,r_2\ge0:\rho_1^2r_1+\rho_2^2r_2\ge 2/\ln2\}$.
5. **[heuristic]** *(Berger–Tung equals single-sensor time sharing.)* With $|\mathcal U_1|=|\mathcal U_2|=3$
   and Nelder–Mead restarts, the Lagrangian dual
   $\min_{U}[I(Y_1;U_1\mid U_2)+\mu I(Y_2;U_2)+\lambda D(U)]$ equals the single-sensor time-sharing
   dual to $10^{-14}$ in every tested case: 58 cases of $(p_1,p_2,\mu,\lambda)$, all with
   $\mu<1$. The conjecture: for $p_1<p_2$, the Berger–Tung closure is the convex hull in
   $(R_1,R_2,D)$ of the two single-sensor schemes. If so, the frozen `Statement` reduces to an
   operational converse on the window $\nu(D)<\mu<(\rho_2/\rho_1)^2$, plus
   $0<\mu<(\rho_2/\rho_1)^2$ when $D\le p_2$. That converse would match the time-sharing hull.
6. **[heuristic]** *(Claim 1's threshold is not the true one at interior $D$.)* In the
   time-sharing hull, the corner $(R_{\rm one}(p_1,D),0)$ stays optimal down to
   $\mu_{\rm TS}(D)<(\rho_2/\rho_1)^2$; see the table below. At $D=p_1$ the exact threshold is
   $(\rho_1\rho_2)^2$, which follows from `2026-12-03-codex-wave-ceo.md`, Claim 3, since
   $F'(0)=-(1-2(p_1*p_2))^2$. So Claim 1 is sharp only as $D\to1/2$.

## Details

### Claim 2

Write $a=\rho_1^{2m}$, $b=\rho_2^{2m}$ and $r=\rho_2/\rho_1\le1$. At $m=1$ the inequality is
$\mu-\rho_2^2\ge r^2(1-\rho_1^2)=r^2-\rho_2^2$, which is the hypothesis. For general $m$ the
inequality reads $\theta\ge T_m:=\frac{b(1-a)}{a(1-b)}$. With $S_m(x)=\sum_{k=0}^{m-1}x^{2k}$,
$$\frac{T_m}{T_1}=\frac{r^{2m-2}S_m(\rho_1)}{S_m(\rho_2)}
=\frac{\sum_k\rho_2^{2k}r^{2(m-1-k)}}{\sum_k\rho_2^{2k}}\le1,$$
so $\theta\ge T_1\ge T_m$. Multiplying by the positive coefficients $1/(2m(2m-1)\ln2)$ and
summing the uniformly convergent Maclaurin series of $g_\rho$ gives the functional inequality.
The full series is written out in the 12-06 attempt, proof of Claim 3. $\square$

### Claim 1

Take $D<1/2$; the case $D=1/2$ is trivial. Fix $\varepsilon>0$ and a blocklength-$n$ code with
$\log|\mathcal M_j|\le n(R_j+\varepsilon)$ and average distortion $\bar d\le D+\varepsilon<1/2$.
Since $\mu\ge0$,
$$n(R_1+\mu R_2+(1+\mu)\varepsilon)\ge H(M_1)+\mu H(M_2)\ge H(M_1,M_2)-(1-\mu)H(M_2).$$
Both $(M_1,Y_1^n)$ and $(M_2,Y_2^n)$ are conditionally independent given $X^n$, and $M_j$ is a
function of $Y_j^n$. Hence
$H(M_1,M_2)=I(X^n;M_1M_2)+I(Y_1^n;M_1\mid X^n)+I(Y_2^n;M_2\mid X^n)$ and
$H(M_2)=I(X^n;M_2)+I(Y_2^n;M_2\mid X^n)$. The right side therefore equals
$$I(X^n;M_1M_2)+I(Y_1^n;M_1\mid X^n)+\mu I(Y_2^n;M_2\mid X^n)-(1-\mu)I(X^n;M_2).$$

**SDPI step.** Fix $j$ and $p=p_j$. By Mrs. Gerber's lemma (Wyner–Ziv 1973),
$H(X^n\mid M_j)\ge n\varphi(H(Y_j^n\mid M_j)/n)$, where $\varphi(u)=h(p*h^{-1}(u))$ is convex on
$[0,1]$. Also $\varphi(1)=1$ and $\varphi'(1^-)=\rho^2$. Convexity gives
$\varphi(u)\ge1-\rho^2(1-u)$, so $I(X^n;M_2)\le\rho_2^2I(Y_2^n;M_2)$. This is the tensorized BSC
SDPI (Ahlswede–Gács). Splitting $I(Y_2^n;M_2)=I(X^n;M_2)+I(Y_2^n;M_2\mid X^n)$ gives
$I(X^n;M_2)\le\frac{\rho_2^2}{1-\rho_2^2}I(Y_2^n;M_2\mid X^n)$. Since $\mu\le1$ (the case $\mu>1$
follows from $\mu=1$), the expression above is at least
$$I(X^n;M_1M_2)+I(Y_1^n;M_1\mid X^n)+\theta\,I(Y_2^n;M_2\mid X^n),\qquad
\theta=\mu-(1-\mu)\tfrac{\rho_2^2}{1-\rho_2^2}=\tfrac{\mu-\rho_2^2}{1-\rho_2^2}\ge0 .$$

**Remaining steps (as on 12-06, with weight $\theta$).**
- Fano and concavity give $I(X^n;M_1M_2)\ge n(1-h(\bar d))$.
- The $X^{-i}$ single-letterization gives
  $I(Y_j^n;M_j\mid X^n)\ge\sum_i\mathbb E_{X^{-i}}I(Y_{j,i};M_j\mid X_i,X^{-i})$. This needs
  $\theta\ge0$ for $j=2$.
- Conditioned on $X^{-i}=x^{-i}$, the per-letter terms equal $\mathbb E g_{\rho_j}(S_j)$. Here
  $S_1,S_2$ are independent mean-zero posterior biases in $[-1,1]$, and the coordinate's
  conditional error satisfies $1-2d_{i,x^{-i}}\le\rho_1\mathbb E|S_1+\tfrac{\rho_2}{\rho_1}S_2|$.
- Claim 2, then the 12-06 Claim 3 for the even series $g_{\rho_1}$ applied to the pair
  $(S_1,\tfrac{\rho_2}{\rho_1}S_2)$, give
  $$\mathbb E g_{\rho_1}(S_1)+\theta\,\mathbb E g_{\rho_2}(S_2)\ge\mathbb E g_{\rho_1}(S_1)+\mathbb E g_{\rho_1}(\tfrac{\rho_2}{\rho_1}S_2)
  \ge g_{\rho_1}\!\big(\mathbb E|S_1+\tfrac{\rho_2}{\rho_1}S_2|\big)\ge g_{\rho_1}\!\big(\tfrac{(1-2d_{i,x^{-i}})_+}{\rho_1}\big).$$
- The convexity, Jensen and cancellation steps of the 12-06 Step 4 are unchanged. They give
  $R_1+\mu R_2+(1+\mu)\varepsilon\ge1-h\big(\tfrac{\bar d-p_1}{\rho_1}\big)\ge R_{\rm one}(p_1,D+\varepsilon)$.
- Letting $\varepsilon\to0$ finishes the proof. For $D<p_1$ the region is empty
  (`operational_distortion_floor`).

Achievability of the corner is single-sensor noisy rate–distortion coding. As a Berger–Tung
point it uses $U_1=Y_1\oplus\mathrm{Bern}(q_1)$, constant $U_2$, and decoder $U_1$. The time-sharing
witness for this already exists in Lean (`symmetric_berger_tung_region` uses the same single-phase
construction). $\square$

### Claim 3

The bound $f_{p_1}(R_1)+f_{p_2}(R_2)\ge1-h(D)$ comes from three facts:
- Fano: $n(1-h(\bar d))\le I(X^n;M_1M_2)$.
- Subadditivity under $M_1-X^n-M_2$:
  $I(X^n;M_1M_2)=I(X^n;M_1)+I(X^n;M_2\mid M_1)\le I(X^n;M_1)+I(X^n;M_2)$, because
  $H(M_2\mid X^n,M_1)=H(M_2\mid X^n)$.
- MGL: $I(X^n;M_j)\le nf_{p_j}(R_j+\varepsilon)$, using $H(Y_j^n\mid M_j)\ge n(1-R_j-\varepsilon)$
  and the monotonicity of $\varphi$.

Each $f_p$ is concave and nondecreasing on $[0,\infty)$, with $f_p(0)=0$ and $f_p'(0)=\rho^2$, so
the outer set $\mathcal O_D$ is convex. Also $f_{p_2}(R_{\rm one}(p_2,D))=1-h(p_2*q_2)=1-h(D)$, so
$(0,R_{\rm one}(p_2,D))$ lies on its boundary. Along the boundary
$R_2=\psi_D(R_1):=f_{p_2}^{-1}(1-h(D)-f_{p_1}(R_1))$, which is convex, we have
$\psi_D'(0)=-\rho_1^2/f_{p_2}'(R_{\rm one}(p_2,D))$. Here
$f_{p}'(R)=\rho\,h'(p*v)/h'(v)$ with $v=h^{-1}(1-R)$, so
$f_{p_2}'(R_{\rm one}(p_2,D))=\rho_2\ln\frac{1-D}{D}\big/\ln\frac{1-q_2}{q_2}$. Therefore
$R_1+\mu\psi_D(R_1)$ is minimized at $R_1=0$ exactly when $\mu\le\nu(D)$.
- $\nu(D)<(\rho_2/\rho_1)^2$: $f_{p_2}'$ is nonincreasing with $f_{p_2}'(0)=\rho_2^2$.
- $\nu(D)\to(\rho_2/\rho_1)^2$ as $D\to1/2$ and $\nu(D)\to0$ as $D\downarrow p_2$.

Achievability of the corner is single-sensor coding by sensor 2. $\square$

The same region gives the corner threshold $\mu_{\rm OB}(D)=\rho_2^2\lambda(D)$ at the stronger
corner, which is the condition of 2026-11-26, Claim 2. Since $\lambda(D)>\rho_1^{-2}$ for $D<1/2$,
we have $\mu_{\rm OB}(D)>(\rho_2/\rho_1)^2$, so Claim 1 strictly supersedes the decoupling bound
there.

### Claim 4

Lower bound. Concavity gives $f_p(R)\le\rho^2R$, so Claim 3 implies
$\rho_1^2R_1+\rho_2^2R_2\ge1-h(D)$. Then
$R_1+\mu R_2\ge\min\{\rho_1^{-2},\mu\rho_2^{-2}\}(\rho_1^2R_1+\rho_2^2R_2)$.

Upper bound. Use the two single-sensor corners.

Ratio. Note $1-h(D)=\psi(s)$ and $R_{\rm one}(p_j,D)=\psi(s/\rho_j)$. From
$\psi(t)=\frac1{\ln2}\sum_{m\ge1}\frac{t^{2m}}{2m(2m-1)}$,
$$1\le\frac{\rho^2\psi(s/\rho)}{\psi(s)}
=\frac{\sum_m c_m s^{2m}\rho^{2-2m}}{\sum_m c_m s^{2m}}\le1+\frac{\sum_{m\ge2}c_m s^{2m}\rho^{2-2m}}{c_1s^2}=1+O(s^2/\rho^2).$$
Here $c_m=1/(2m(2m-1))$, and the lower bound is the monotonicity of $\psi(t)/t^2$. Case analysis
on $\mu\gtrless(\rho_2/\rho_1)^2$ bounds the ratio of the outer quantities by the larger of the two
$j$-ratios. $\square$

### Thresholds table (from the verification script)

| $p_1$ | $p_2$ | $D$ | $(\rho_2/\rho_1)^2$ (Claim 1) | $\nu(D)$ (Claim 3) | $\mu_{\rm TS}(D)$ (Claim 6) | $\mu_{\rm OB}(D)$ (11-26) |
|---|---|---|---|---|---|---|
| 0.10 | 0.20 | 0.22 | 0.5625 | 0.3524 | 0.5068 | 0.6167 |
| 0.10 | 0.20 | 0.35 | 0.5625 | 0.5283 | 0.5511 | 0.5732 |
| 0.10 | 0.20 | 0.45 | 0.5625 | 0.5591 | 0.5613 | 0.5636 |
| 0.05 | 0.30 | 0.32 | 0.1975 | 0.1264 | 0.1724 | 0.1998 |
| 0.05 | 0.30 | 0.40 | 0.1975 | 0.1823 | 0.1906 | 0.1982 |
| 0.20 | 0.30 | 0.32 | 0.4444 | 0.2844 | 0.3988 | 0.4904 |
| 0.20 | 0.30 | 0.45 | 0.4444 | 0.4365 | 0.4418 | 0.4471 |

The open faces at each $D>p_2$ are $\mu\in(\nu(D),(\rho_2/\rho_1)^2)$. If Claim 5 holds, the
corner is optimal on $[\mu_{\rm TS}(D),(\rho_2/\rho_1)^2)$, and on $(\nu(D),\mu_{\rm TS}(D))$ the
face is a time-sharing combination across distortions.

## Verification

`attempts/ceo-problem-general/code/verify_weighted_faces_ceo.py` runs in about 3 minutes and exits
0:
1. Claim 2 is checked with exact `Fraction` arithmetic on 6840 triples $(\rho_1,\rho_2,m)$, with
   $\rho$ on a grid of step $1/20$ and $m\le40$, at the boundary value $\mu=(\rho_2/\rho_1)^2$.
2. The full chain of Claim 1 is tested at $\mu=(\rho_2/\rho_1)^2$ on 300 random deterministic
   block codes with $n\in\{2,3\}$, random $p_1\le p_2$ and MAP decoding:
   $H(M_1)+\mu H(M_2)\ge I(X;M_1M_2)+I(Y_1;M_1|X)+\theta I(Y_2;M_2|X)\ge nR_{\rm one}(p_1,\bar d)$.
   There were 0 failures. The minimum slack is 0, attained by trivial codes.
3. The thresholds table above.
4. The Claim 5 dual comparison, on 18 cases.

A further 40 cases with $|\mathcal U|=3$ were run separately, with $(p_1,p_2)\in\{(0.1,0.2),(0.05,0.3)\}$,
$\mu\in\{0.3,0.5,0.7,0.9\}$ and $\lambda\in\{1,2,3,5,8\}$. All matched to $\le4\times10^{-15}$.

Nothing here is formalized in Lean. Claim 1 reuses the 12-06 chain, which is formalized in
`lean/InfoTheory/PaperProofs/CeoSymmetricExactRegion.lean`, with two changes:
- the SDPI step, which follows from `Bridge.MrsGerber.mrs_gerber_vector` plus
  `convexOn_mglFun`;
- a weight $\theta$ inside `separable_bias_inequality`, through Claim 2.

Formalizing Claim 1 would mean generalizing `operational_sum_rate_converse` to a weighted form.
That was outside the time budget. No independent review yet.

## Novelty check

- Searched the web for "binary CEO problem Hamming distortion rate region asymmetric BSC weighted
  sum rate outer bound" and "binary CEO Hamming distortion converse strong data processing".
- Checked the problem file's references: Berger–Zhang–Viswanathan 1996, Wagner–Anantharam
  2005/2008, Courtade–Weissman 2014, He et al. 2016, Nangir et al. 2018, and arXiv 1605.03755
  (mismatched rate allocation).
- Read all eight prior attempts in this directory.

No source characterizes any weighted face with $\mu<1$ for the binary Hamming CEO problem at
interior distortion. The repo had only $\mu\ge1$ (12-06) and the endpoint $D=p_1$
(12-03 wave, Claim 3). 2026-11-26 Claim 2 contains the decoupling inequality behind Claim 3, but
uses it only for $\mu=1$. The weighting trick of Claim 1, SDPI absorption plus the termwise
coefficient lemma, was not found.

## Dead ends

1. **The same argument at the weaker corner.** Swapping roles would need
   $\theta'g_{\rho_1}(s)\ge g_{\rho_2}(\tfrac{\rho_1}{\rho_2}s)$. The required coefficient ratio grows
   like $(\rho_1/\rho_2)^{2m}$, so no finite $\theta'$ works. Also $\tfrac{\rho_1}{\rho_2}S_1$ leaves
   $[-1,1]$, where the power-sum lemma is not available. The weaker corner therefore relies on the
   decoupling bound (Claim 3), which is strictly loose between the corners.
2. **Lowering the Claim 1 threshold with nonlinear MGL in place of the SDPI.** Replacing
   $I(X^n;M_2)\le\kappa_2I(Y_2^n;M_2|X^n)$ by the concave MGL relation $b\le\beta(c)$ and linearizing
   at $c_0>0$ leaves an additive constant $(1-\mu)(\beta(c_0)-c_0\beta'(c_0))>0$. Nothing cancels it,
   so the bound falls below $R_{\rm one}(p_1,D)$. The linear SDPI is the only absorption without
   loss, and its constant is tight only in the low-rate limit. This is why Claim 1 is sharp only
   as $D\to1/2$ (Claim 6).
3. **The decoupling bound (Claim 3) at the strong corner.** It gives the threshold
   $\mu_{\rm OB}(D)>(\rho_2/\rho_1)^2$ everywhere, so it is strictly weaker than Claim 1. Its Fano
   step forgets how the two descriptions combine.

## What remains open

- For $p_1<p_2$ and $D\in(p_2,1/2)$: the faces $\mu\in(\nu(D),(\rho_2/\rho_1)^2)$.
- For $D\in(p_1,p_2]$: the faces $\mu\in(0,(\rho_2/\rho_1)^2)$.

Both windows shrink to empty as $D\to1/2$. By Claim 5, the natural conjecture is that the
operational region equals the single-sensor time-sharing hull. Proving the Berger–Tung half of
that conjecture is itself open; it is a single-letter inequality, like (E) of the 12-01 attempt.

## References

- Prior attempts: `2026-11-26-gemini-4-neon.md` (Claim 2, decoupling chain),
  `2026-11-28-claude-opus-5-5-statement-text-audit.md`,
  `2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`, `2026-12-02-codex-open-network.md`,
  `2026-12-03-codex-attack-ceo.md`, `2026-12-03-codex-wave-ceo.md` (Claim 3, $D=p_1$),
  `2026-12-06-gemini-4-neon-exact-sumrate-and-symmetric-region.md` (Claims 2–4, reused),
  `2026-12-07-codex-ceo-symmetric-exact.md` (Lean formalization of 12-06).
- R. Ahlswede and P. Gács, "Spreading of sets in product spaces and hypercontraction of the Markov
  operator," *Ann. Probab.*, vol. 4, no. 6, pp. 925–939, 1976. (BSC SDPI constant $\rho^2$, tensorization.)
- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and
  applications—Part I," *IEEE Trans. Inf. Theory*, vol. 19, no. 6, pp. 769–772, 1973.
- T. Berger, Z. Zhang, and H. Viswanathan, "The CEO problem," *IEEE Trans. Inf. Theory*, vol. 42,
  no. 3, pp. 887–902, 1996.
- A. B. Wagner and V. Anantharam, "An improved outer bound for multiterminal source coding,"
  *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1919–1937, 2008.
