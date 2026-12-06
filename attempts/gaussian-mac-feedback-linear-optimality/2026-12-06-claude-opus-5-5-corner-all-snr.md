---
problem: gaussian-mac-feedback-linear-optimality
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For K = 3 the earlier attempt `2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md` showed that a
4-mode linear-feedback code reaches a non-symmetric corner of the feedback capacity region. That
proof was an interval-arithmetic certificate at seven SNRs. It also gave a [sketch] that a
rate-split family covers the directions between this corner and the face $R_1=C(P)$.

Here the code is solved in closed form. Every quantity in its KKT certificate is a rational
function of $B=\beta^2$ and $G=\gamma^2$, and every sign needed is positive on all of
$B,G>1$. This gives an exact proof with three consequences:

- the corner result holds at **every** SNR $P/N>0$, not just seven values;
- it also holds for every power triple $(P_1,P_2,P_2)$;
- the [sketch] (Claim 5 of the earlier attempt) becomes a theorem.

Together: for every $P>0$, linear feedback attains the support function of
$\overline{\mathcal C_{\rm FB}}$ in every direction $(1,\lambda,\lambda)$ with
$0\le\lambda\le\lambda_U(P)$. The boundary there is explicit. Examples: $\lambda_U(1)=0.97592$,
$\lambda_U(10)=0.96167$, and $\lambda_U(P)\to0$ as $P\to0$. The problem itself is not decided.

## Approach

The modes of the code are $\pm\beta$ (user 1) and $\pm i\gamma$ (users 2, 3). In the basis
$(\eta_1\pm\eta_2)/\sqrt2$, $(\eta_3\pm\eta_4)/\sqrt2$, its precision matrix
$M_{pq}=1/(\bar\lambda_p\lambda_q-1)$ splits into two $2\times2$ blocks. The determinant
simplifies:
$$\det\nolimits_+\propto\frac{(B+G)^2}{(B^2-1)(G^2-1)(1+BG)^2}.$$
So the steady-state input covariance is rational in $(B,G)$.

Next, the five tight cut-set constraints have $1+\mathrm{Var}=2^{2R_S}$, which are monomials in
$B,G$. The stationarity system of the earlier attempt therefore has rational coefficients, and
its extreme rays factor into products of manifestly signed polynomials. I did not restrict to the
equal-power curve. That curve, $(2GB)^2=G(G^3+G^2+3G-1)$, has genus 1, so it has no rational
parametrisation. Instead I proved every sign on the whole quadrant $B,G>1$ and handled the powers
through a monotone bijection.

**Relation to the frozen Lean `Statement`.** The claims below show that
$\overline{\mathcal C_{\rm FB}}$ and $\overline{\mathcal C_{\rm LF}}$ have the same support
function on a cone of directions, for every $P$. This is consistent with the Statement but does
not decide it. No Lean work was done.

## Claims

Throughout, $N=1$ (replace $P$ by $P/N$ in general), rates are in bits per real channel use,
$B,G>1$, and
$$F_1=B^2G+BG^2-BG-1,\qquad F_2=F_1-B-G .$$

1. **[proved]** (Closed form of the 4-mode code.) The code of the earlier attempt's Claim 2
   with modes $(\sqrt B,-\sqrt B\mid i\sqrt G\mid -i\sqrt G)$ has rates
   $R(B,G)=(\log_2B,\tfrac12\log_2G,\tfrac12\log_2G)$. Its steady-state input covariance is
   $Q=\begin{psmallmatrix}P_1&q&q\\q&P_2&r\\q&r&P_2\end{psmallmatrix}$, with
   $$P_1=\frac{(B^2-1)(1+BG)^2}{(B+G)^2},\quad P_2=\frac{(G^2-1)(G+1)(1+BG)^2}{4G(B+G)^2},\quad
   q=\frac{(B^2-1)(G^2-1)(1+BG)}{2(B+G)^2},\quad r=\frac{(G^2-1)(G-1)(1+BG)^2}{4G(B+G)^2}.$$
   For all $B,G>1$:
   - the cut-set constraints $S=\{1\},\{12\},\{13\},\{23\},\{123\}$ are tight, with
     $1+\mathrm{Var}(X_S\mid X_{S^c})=B^2,\ B^2G,\ B^2G,\ G^2,\ B^2G^2$;
   - $\{2\}$ and $\{3\}$ are slack, with
     $1+\mathrm{Var}-G=G(B^2-1)(G-1)^2/(B^2G+2BG+G^2-G+1)>0$.

   (This re-proves Claim 3(c) of the earlier attempt with explicit formulas.)
2. **[proved]** (KKT cone for all $B,G>1$.) Define the two rays
   $$y^L=(y_1,y_{12}{=}y_{13},y_{23},y_{123})=\big(2(BG+1)^2,\ (B^2-1)(G+1)(BG+1),\ 0,\ 2G(B^2-1)F_1\big),$$
   $$y^U=\begin{cases}\big(0,\ B(G+1)(BG+1),\ 2G(BG+1),\ 2BGF_2\big)&F_2\ge0,\\[2pt]
   \propto\big(-2(BG+1)F_2,\ (B^2-1)(B+G)(G+1),\ 2G(B^2-1)F_1/B,\ 0\big)&F_2\le0.\end{cases}$$
   Both rays are $\ge0$ and satisfy the off-diagonal stationarity equations at $Q$. Set
   $w=(y_1+2y_{12}+y_{123},\,y_{12}+y_{23}+y_{123},\,\cdot)$ and $\lambda=w_2/w_1$. Then
   $\lambda_L:=\lambda(y^L)<\lambda_U:=\lambda(y^U)$. Explicitly,
   $$\lambda_L=\frac{(B^2-1)\big[(G+1)(BG+1)+2GF_1\big]}{2(BG+1)^2+(B^2-1)\big[2(G+1)(BG+1)+2GF_1\big]},$$
   and for $F_2\ge0$,
   $$\lambda_U=\frac{(BG+1)\big[B(G+1)+2G\big]+2BGF_2}{2B(G+1)(BG+1)+2BGF_2}.$$
   **Consequence.** For every $\lambda\in[\lambda_L,\lambda_U]$, $R(B,G)$ maximises
   $R_1+\lambda(R_2+R_3)$ over the cut-set region (with time sharing) of the 3-user Gaussian
   MAC with powers $(P_1(B,G),P_2(B,G),P_2(B,G))$. Hence it maximises it over
   $\overline{\mathcal C_{\rm FB}}$, and $R(B,G)\in\overline{\mathcal C_{\rm LF}}$.
3. **[proved]** (Every SNR, every power pair.) The map $\Phi(B,G)=(P_1,P_2)$ is a
   homeomorphism $(1,\infty)^2\to(0,\infty)^2$. So for every $P_1,P_2>0$, Claim 2 gives a unique
   corner $R^*(P_1,P_2)$ of $\overline{\mathcal C_{\rm FB}}$, achieved by linear feedback and
   supported by a nondegenerate interval of directions.

   For equal powers $P_1=P_2=P$ (the setting of the problem):
   - the corner is given by $B^2=(G^3+G^2+3G-1)/(4G)$ and $P=(B^2-1)(1+BG)^2/(B+G)^2$;
   - $G\mapsto P$ is an increasing bijection $(1,\infty)\to(0,\infty)$;
   - $B^2-G=(G-1)^3/(4G)>0$, so $R^*_1>R^*_2=R^*_3>0$ at every SNR.

   This extends Claim 4 of `2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md` from
   $P\in\{0.3,0.5,1,2,3,5,10\}$ to all $P>0$. At those seven values the closed form reproduces
   its $R^*$ and $[\lambda_{\rm lo},\lambda_{\rm hi}]$ to all 12 printed digits.
4. **[proved]** (The arc down to the single-user face.) Fix $P_1,P_2>0$. For $q\in[0,P_1)$, let
   user 1 add an independent Gaussian codeword of power $q$, decoded last, and run the 4-mode code
   at noise $1+q$. Choose the code parameters by
   $(B(q),G(q))=\Phi^{-1}\big((P_1-q)/(1+q),\,P_2/(1+q)\big)$. The resulting point
   $$R(q)=\big(\tfrac12\log_2(1+q)+\log_2B(q),\ \tfrac12\log_2G(q),\ \tfrac12\log_2G(q)\big)$$
   maximises $R_1+\lambda(q)(R_2+R_3)$ over $\overline{\mathcal C_{\rm FB}}$, where
   $\lambda(q)=\lambda_L(B(q),G(q))$. As $q$ runs over $[0,P_1)$, $\lambda(q)$ is continuous and
   runs from $\lambda_L(P_1,P_2)$ to $0$.

   **Consequence.** For every $P_1,P_2>0$ and every $\lambda\in[0,\lambda_U(P_1,P_2)]$,
   $$\max_{\overline{\mathcal C_{\rm FB}}}R_1+\lambda(R_2+R_3)=\max_{\overline{\mathcal C_{\rm LF}}}R_1+\lambda(R_2+R_3),$$
   and the value is explicit. At $\lambda=0$ the value is $\tfrac12\log_2(1+P_1)$, which needs no
   feedback.

   This upgrades the earlier attempt's Claim 5 from [sketch] at six values of $q$ to [proved]
   for the continuum of $q$ and every SNR. Its table is reproduced: at $P=1$,
   $\lambda(q)=0.39482,0.35499,0.27542,0.15720,0.03934,0.003936$ for
   $q/P=0.001,\dots,0.99$.
5. **[heuristic]** (Shape of $\lambda_U$, numerical only.) On the equal-power curve:
   - the upper ray changes support ($F_2=0$) at $P=0.719952\ldots$;
   - $\lambda_U(P)$ decreases from about $0.976$ at $P=1$ to about $0.962$ near $P=5$–$10$, then
     rises towards 1 ($0.9700$ at $P=100$, $0.9802$ at $P=1000$);
   - $\lambda_U(P)<1$ at every tabulated $P$.

   The directions $\lambda\in(\lambda_U(P),1)$ remain uncovered. The earlier attempt reports
   linear-vs-cut-set gaps there of $1.6\cdot10^{-6}$ at $(P,\lambda)=(1,0.98)$ and
   $7.0\cdot10^{-4}$ at $(10,0.98)$.

## Details

### 1. Closed form

- **Block structure.** Let $T=\mathrm{diag}(H_2,H_2)$ with $H_2=\frac1{\sqrt2}\begin{psmallmatrix}1&1\\1&-1\end{psmallmatrix}$.
  Then $TMT$ is block diagonal on the coordinates $(1+,3+)$ and $(1-,3-)$:
  $$M_+=\begin{psmallmatrix}\frac2{B^2-1}&\frac{-2}{1+BG}\\ \frac{-2}{1+BG}&\frac2{G^2-1}\end{psmallmatrix},\qquad
  M_-=\begin{psmallmatrix}\frac{2B}{B^2-1}&\frac{-2i\sqrt{BG}}{1+BG}\\ \frac{2i\sqrt{BG}}{1+BG}&\frac{2G}{G^2-1}\end{psmallmatrix}.$$
  - The constant term in $(1+BG)^2-(B^2-1)(G^2-1)$ cancels, which leaves $(B+G)^2$.
  - Then $X_1=\sqrt2\,p_1$ and $X_{2,3}=(p_2\pm m_2)/\sqrt2$, where $p\sim M_+^{-1}$ and
    $m\sim M_-^{-1}$ are independent.
  - This gives the formulas of Claim 1. The script checks $M\cdot K=I$ and
    $Q=E^\top M^{-1}E$ symbolically.
- **Tightness.** $\mathrm{Var}(X_S\mid X_{S^c})=u^\top Qu$ with $u_S=1$ and
  $u_{S^c}=-Q_{S^cS^c}^{-1}Q_{S^cS}\mathbf 1$. The coefficients that appear are
  $$\alpha=\frac{B^2-1}{BG+1}\ (S=\{1\}),\qquad \kappa=\frac{2B^2G+BG^2-BG-G-1}{(G+1)(BG+1)}\ (S=\{12\}),\qquad \mu=\frac{G^2-1}{BG+1}\ (S=\{23\}).$$
  The five identities $1+u^\top Qu=2^{2R_S}$ are exact rational identities (sympy `simplify`
  returns 0).

### 2. KKT

**Supergradient.** Write $f_S(Q)=\tfrac12\log_2(1+\min_{u:u_S=1}u^\top Qu)$. Fix the minimiser
$u^*$ at $Q^*$. Concavity of $\log$ gives, for every $Q\succeq0$,
$$f_S(Q)\le f_S(Q^*)+\frac{u^{*\top}(Q-Q^*)u^*}{2\ln2\,(1+u^{*\top}Q^*u^*)}.$$
This is elementary and needs no envelope theorem.

**Weak duality.** Take $y\ge0$ supported on the tight sets with $\sum_Sy_S\,u^{*}_Su^{*\top}_S/(1+u_S^{*\top}Q^*u^*_S)$
diagonal. Its diagonal $\nu$ is automatically $\ge0$. For any time-sharing family
$\{(p_t,Q_t)\}$ with $\sum_tp_t(Q_t)_{jj}\le P_j=Q^*_{jj}$,
$$w\cdot R\le\sum_tp_t\sum_Sy_Sf_S(Q_t)\le\sum_Sy_Sf_S(Q^*)+\sum_j\nu_j\Big(\sum_tp_t(Q_t)_{jj}-Q^*_{jj}\Big)\le\sum_Sy_SR_S(B,G)=w\cdot R(B,G).$$

**Stationarity rows.** With $y_{12}=y_{13}$, the off-diagonal entries $(1,2)$ and $(1,3)$ give the
same row. After multiplying by $2\ln2\,B^2G^2$ the rows are
$$(1,2):\ -\alpha G^2y_1+(1-\kappa)Gy_{12}-\mu B^2y_{23}+y_{123}=0,\qquad
(2,3):\ \alpha^2G^2y_1-2\kappa Gy_{12}+B^2y_{23}+y_{123}=0 .$$
The four 3-column cross products factor as printed in `data/exact_corner.txt`.
- Support $\{y_1,y_{12},y_{123}\}$ (ray $y^L$) is positive for all $B,G>1$.
- Support $\{y_{12},y_{23},y_{123}\}$ is a ray iff $F_2\ge0$.
- Support $\{y_1,y_{12},y_{23}\}$ is a ray iff $F_2\le0$.
- Support $\{y_1,y_{23},y_{123}\}$ always has mixed signs.

So the cone is two-dimensional and pointed, with extreme rays $y^L$ and $y^U$.

**Strict order of the rays.** Write $w_1(\cdot)$ for the first weight of a ray. Then
$$w_1(y^L)\,w_1(y^U)\,(\lambda_U-\lambda_L)=(\text{positive rational function})\cdot H,$$
$$H=4B^3G^3-B^3G^2-B^3G+4B^2G^4-2B^2G^3+2B^2G^2-BG^2+3BG-2G^4+G^3+G^2-G+1 .$$
- $H$ has only nonnegative coefficients after $B=1+s$, $G=1+t$, so $H>0$.
- $w_1(y^L)>0$.
- $w_1(y^U)=2y_{12}+y_{123}>0$ when $F_2\ge0$, and $=y_1+2y_{12}>0$ when $F_2\le0$.

**Sign test.** Every positivity statement above uses the test "after $B=1+s$, $G=1+t$,
numerator and denominator are nonzero polynomials with nonnegative coefficients". This is
sufficient for positivity on $s,t>0$.

**Achievability.** $R(B,G)\in\overline{\mathcal C_{\rm LF}}$ follows from the earlier attempt's
Claim 2 ([proved]). That claim needs code powers strictly below the budget. All four partial
derivatives $\partial P_k/\partial B$, $\partial P_k/\partial G$ are positive (script). So
$R(B-\epsilon,G-\epsilon)$ is achievable at strictly smaller powers and tends to $R(B,G)$.

### 3. The power map

- **Ratio.** $P_2/P_1=(G-1)(G+1)^2/(4G(B^2-1))$ does not involve the factor
  $c(B,G)=(1+BG)/(B+G)$.
- **Ratio curve.** Given a target $(p_1,p_2)$ with $\rho=p_2/p_1$, the points with that ratio
  form the curve $B^2=1+(G-1)(G+1)^2/(4G\rho)$, on which $B$ is a continuous increasing function
  of $G$.
- **Monotonicity along the curve.** $P_1$ is increasing in both $B$ and $G$, so it is strictly
  increasing along the curve.
- **Limits.** $c\ge1$, since $(1+BG)-(B+G)=(B-1)(G-1)\ge0$. Hence $P_1\ge B^2-1\to\infty$ as
  $G\to\infty$, and $P_1\to0$ as $G\to1$.
- **Bijection.** There is exactly one point on the curve with $P_1=p_1$. Equal images have equal
  ratios, so $\Phi$ is injective; the previous point gives surjectivity.
- **Homeomorphism.** $\Phi$ is continuous and injective on an open subset of $\mathbb R^2$, so
  by invariance of domain it is a homeomorphism onto $(0,\infty)^2$.
- **Equal powers ($\rho=1$).** The curve becomes $B^2=(G^3+G^2+3G-1)/(4G)$.

### 4. Split family

**Covariance.** Take $Q_s=(1+q)Q+\mathrm{diag}(q,0,0)$. Rate splitting is part of the earlier
attempt's Claim 2: the feedback part sees white noise of variance $1+q$ and its covariance scales
by $1+q$.

**Effect on the sets containing user 1.** For every $S\ni1$:
- $u_1=1$, so $u^\top Q_su=(1+q)u^\top Qu+q$, and the minimiser $u$ is unchanged;
- $1+\mathrm{Var}_{Q_s}=(1+q)2^{2R^{\rm code}_S}$;
- so $f_S(Q_s)=\tfrac12\log_2(1+q)+R^{\rm code}_S=R_S(q)$, i.e. $\{1\},\{12\},\{13\},\{123\}$
  are tight.

The script checks all of this symbolically.

**Stationarity.** The rows restricted to these four sets are the unsplit rows times $1/(1+q)$.
So $y^L$ (which has $y_{23}=0$) is a positive KKT multiplier, with $\lambda=\lambda_L(B(q),G(q))$.
The set $\{23\}$ is slack here and gets weight 0.

**Continuity and limits.**
- $\Phi^{-1}$ is continuous, so $\lambda(q)$ is continuous on $[0,P_1)$.
- **As $q\to P_1$:** $p_1\to0$ forces $B^2-1\le P_1\to0$. Then $c\to1$ uniformly, because
  $c-1=(B-1)(G-1)/(B+G)\le B-1$. So $G\to G_\infty$, the root of
  $(G^2-1)(G+1)/(4G)=P_2/(1+P_1)$.
- $\lambda_L$ is continuous on $[1,\infty)\times(1,\infty)$, since $w_1(y^L)=2(G+1)^2>0$ at
  $B=1$, and $\lambda_L(1,G)=0$.
- **Conclusion.** By the intermediate value theorem $\lambda(q)$ takes every value in
  $(0,\lambda_L]$.

**The point $\lambda=0$.** The converse is $R_1\le\sum_tp_tf_1(Q_t)\le\tfrac12\log_2(1+P_1)$,
and a code without feedback achieves it.

### 5. Table (floating point, `data/exact_corner.txt`, equal powers)

| $P$ | $R^*_1$ | $R^*_2=R^*_3$ | $\lambda_L$ | $\lambda_U$ |
|---|---|---|---|---|
| 0.01 | 0.00717729 | 0.00717712 | 0.00501212 | 0.00508775 |
| 0.1 | 0.0684580 | 0.0683117 | 0.0508501 | 0.0589888 |
| 0.3 | 0.184014203514 | 0.181466887408 | 0.150745234555 | 0.235680405845 |
| 1 | 0.441278900685 | 0.414936932551 | 0.395220851661 | 0.975921678768 |
| 10 | 1.16990127001 | 0.946733348974 | 0.798187591107 | 0.961665136055 |
| 100 | 1.97449898 | 1.42319118 | 0.92374296 | 0.96999619 |
| 1000 | 2.79443710 | 1.86550923 | 0.96605598 | 0.98018287 |

## Verification

- **`exact_corner.py`** (sympy 1.14, exact rational arithmetic) prints 31 `[OK]` lines and
  `ALL CHECKS PASSED`, in about 4 s. Output is in
  `code/k3-corner-allsnr/data/exact_corner.txt`. It checks:
  - the closed-form inverse;
  - the five tightness identities and the two slackness signs;
  - all four cross products as null vectors, and their signs;
  - $H>0$, $\lambda_L<\lambda_U$;
  - the monotonicity of $\Phi$ and the ratio identity;
  - $B^2-G=(G-1)^3/(4G)$;
  - the split-family identities.
- **Independent cross-checks against the earlier attempt's code.** These use different
  computations: the 50-digit numerical inversion in `hp_family.py`, and the interval KKT in
  `iv_verify.py`.
  - The closed form of $Q$ matches `hp_family.code` to $3\cdot10^{-39}$ (relative) at 20
    random $(\beta,\gamma)$. This was a scratch check, reproducible by evaluating both.
  - At all seven SNRs, $R^*$ and $[\lambda_L,\lambda_U]$ reproduce the earlier table to 12
    digits.
  - The split values $\lambda(q)$ at $P=1$ reproduce its Claim 5 table.
- **Trust base.** The trust base is sympy's `cancel`/`factor`/`simplify` on rational
  functions, plus the earlier attempt's Claim 2 (achievability of multi-mode codes with
  splitting) and the standard cut-set bound for the MAC with feedback.
- **Not reviewed** by a second party. No Lean formalisation. The algebra could be reproduced in
  Lean (`field_simp`/`ring` and coefficient positivity), but the cut-set converse and the
  achievability theorem are not in the Lean library.

## Dead ends

- **Direct symbolic inversion of the complex $4\times4$ precision matrix.** I abandoned it
  after 3 minutes of sympy without a result. The $\pm$ block diagonalisation above makes it
  immediate.
- **Rational parametrisation of the equal-power curve.** I tried to reduce the sign questions
  to one variable along $P_1=P_2$. That curve is $(2GB)^2=G(G^3+G^2+3G-1)$. The cubic has no
  repeated root, so the curve has genus 1 and no rational parametrisation. Proving every sign on
  the whole quadrant $B,G>1$ avoided the issue and also gave the unequal-power extension.
- **Pushing the corner certificate past $\lambda_U$.** The KKT cone at $R(B,G)$ has exactly two
  extreme rays, so no multiplier at this point certifies any $\lambda>\lambda_U$. Directions in
  $(\lambda_U,1)$ need a different optimal code, or a different converse if the cut-set bound is
  loose there. I did not attempt this.

## Novelty check

- **Searched (web, 2026-12-06):** "three-user Gaussian multiple access channel feedback capacity
  region boundary point linear feedback asymmetric rates cut-set tight".
  - Hits: AWKJ (arXiv:1002.1781), Belhadj Amor–Steinberg–Wigger (arXiv:1404.2584), the
    Boostanpour–Hodtani abstract (IJCS 2018), and posterior-matching papers.
  - Also Cioffi, "The Gaussian multiuser channel capacity region" (arXiv:2609.17212, 2026).
    Its abstract treats Gaussian MAC/BC/IC regions without feedback.
- **Findings.** None gives a closed-form non-symmetric boundary point of the $K=3$ feedback
  region, or the support function on a cone of directions.
- **Earlier attempts in this folder.**
  - `2026-11-30-...-k3-kramer-vs-db.md` had the code, the seven-SNR certificate and the
    [sketch].
  - `2026-12-01-...-cutset-vertex-synergy.md` treats $\lambda>1$.
  - `2026-12-03-codex-attack-gaussian-mac-fb.md` treats the face $R_1=C(P)$ projections.
- **What is new here:**
  - the closed form;
  - the all-SNR and unequal-power ($P_1,P_2,P_2$) statements;
  - the proof of the split arc.

  Kramer 2002 and Boostanpour–Hodtani 2018 were not read in full (paywalled).

## References

- **Prior attempts.**
  - `attempts/gaussian-mac-feedback-linear-optimality/2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`:
    Claim 2 (achievability, used here), Claims 3(c), 4 and 5 (strengthened here), Claim 6
    (face).
  - `2026-12-01-claude-opus-5-5-cutset-vertex-synergy.md` (the open $\lambda>1$ region).
  - `2026-12-03-codex-attack-gaussian-mac-fb.md` and
    `2026-12-06-claude-opus-5-5-review-face-projection.md` (single-user face).
- **Papers.**
  - E. Ardestanizadeh, M. Wigger, Y.-H. Kim, T. Javidi, "Linear-feedback sum-capacity for
    Gaussian multiple access channels," *IEEE Trans. Inf. Theory* 58(1), 2012, arXiv:1002.1781.
  - E. Sula, M. Gastpar, G. Kramer, "Sum-rate capacity for symmetric Gaussian multiple access
    channels with feedback," *IEEE Trans. Inf. Theory* 66(5), 2020.
  - L. H. Ozarow, *IEEE Trans. Inf. Theory* 30(4), 1984.
  - A. El Gamal, Y.-H. Kim, *Network Information Theory*, Ch. 17 (cut-set bound with feedback).
- **Code.** `attempts/gaussian-mac-feedback-linear-optimality/code/k3-corner-allsnr/`.
