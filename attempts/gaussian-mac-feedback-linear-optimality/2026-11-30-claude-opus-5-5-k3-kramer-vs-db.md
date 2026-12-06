---
problem: gaussian-mac-feedback-linear-optimality
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For K = 3 equal-power users I find explicit **multi-mode Kramer codes**: linear-feedback codes
in which one sender drives two unstable modes of the Kramer/AWKJ recursion. They meet the
**cut-set bound** at non-symmetric rate points. The cleanest case is a 4-mode code
$(\beta,-\beta\mid i\gamma\mid -i\gamma)$. Its rate point $R^*(P)$, with
$R^*_1>R^*_2=R^*_3>0$, lies on the boundary of the feedback capacity region. It maximises
$R_1+\lambda(R_2+R_3)$ over $\mathcal C_{\rm FB}$ for every $\lambda$ in a nondegenerate
interval, e.g. $[0.39522,\,0.97592]$ at $P/N=1$.

This is proved for $P/N\in\{0.3,0.5,1,2,3,5,10\}$. The proof combines an analytic
tight-constraint lemma with an interval-arithmetic KKT certificate. So linear feedback is
optimal along a whole arc of supporting directions that is neither a two-user slice nor the
sum rate.

Numerically the arc extends down to $\lambda\to0$ via rate splitting (Claim 5, [sketch]). At
low SNR, linear codes also appear to attain the Gaussian dependence-balance bound where the
cut-set bound is loose. In directions that favour users 2 and 3 ($\lambda>1$), the best linear
codes found stay $10^{-3}$–$10^{-2}$ bits below a cut-set value that dependence balance cannot
reduce. That gap is unexplained and is reported as a lead, not as evidence of suboptimality.

## Approach

1. **Outer bounds.**
   - The cut-set bound $\mathcal{CS}$ (concave in the input covariance, so the weighted
     sum-rate is a convex program and admits a dual certificate).
   - The Gaussian dependence-balance (DB) region with time sharing, $\mathcal{DB}_G$. This
     is a rigorous outer bound on the *linear-feedback* region (Claim 1), by AWKJ's
     relaxation extended from sum-rate to region.
2. **Inner bounds.**
   - Kramer's code in AWKJ's form (Thm 2, one complex mode per user).
   - Kramer plus rate splitting.
   - Widely-linear and LQG variants.
   - The **multi-mode** extension (Claim 2): any set of distinct unstable modes
     $\lambda_p$, each owned by one user.
3. **Comparison.** Weighted sum-rate along $(1,\lambda,\lambda)$ and some non-symmetric weights,
   $P\in\{0.3,1,10\}$ (and more for the certified family).
4. **Certification.** When the multi-mode optimum and the cut-set bound agreed to $10^{-7}$, I
   looked for structure. All five relevant cut-set constraints are tight *exactly*, by
   Claim 3. Stationarity of the cut-set Lagrangian can then be certified in interval
   arithmetic (Claim 4).

**Relation to the frozen Lean `Statement`** (closure equality of `macFbRegion` and
`macLinearFbRegion`). Claim 4 shows that the two closures have the same support function on
an arc of directions, for the listed SNRs. This is consistent with the Statement but does not
decide it. The multi-mode codes need $n\to\infty$ and powers strictly below $P$, which the
closures absorb. Complex steps use two real channel uses; odd $n$ are handled by padding.

## Claims

1. **[proved]** (Gaussian DB bound on the linear-feedback region.) $\overline{\mathcal C_{\rm LF}}\subseteq\overline{\mathcal{DB}_G}$.
   Here $\mathcal{DB}_G$ is the union, over finite families $\{(p_t,Q_t)\}$ of probabilities
   and $3\times3$ covariances with $\sum_tp_tQ_{t,jj}\le P$ and
   $\sum_t p_t\,g_\pi(Q_t)\ge0$ for each partition $\pi$ of $\{1,2,3\}$ into $\ge2$ blocks,
   of $\{R\ge0: R_S\le\sum_tp_tf_S(Q_t)\ \forall S\}$. The notation is:
   - $f_S(Q)=\tfrac12\log_2(1+\mathrm{Var}_Q(\sum_{j\in S}X_j\mid X_{S^c})/N)$;
   - $g_\pi(Q)=I_Q(X;Y)-\sum_{G\in\pi}I_Q(X_G;Y)$, evaluated for jointly Gaussian inputs.
2. **[proved]** (Multi-mode Kramer codes.) Let $\lambda_1,\dots,\lambda_m\in\mathbb C$ be
   distinct with $|\lambda_p|>1$, with mode $p$ owned by user $o(p)$. Define
   $M_{pq}=1/(\overline{\lambda_p}\lambda_q-1)$, $K^*=M^{-1}$ and
   $P_j^{\rm code}=N\,\mathbf 1_j^{\!\top}K^*\mathbf 1_j$, where $\mathbf 1_j$ is the indicator
   of the modes of user $j$. If $P_j^{\rm code}<P$ for all $j$, then every
   $R$ with $R_j<\sum_{p:o(p)=j}\log_2|\lambda_p|$ is achievable by a linear-feedback code
   (rates in bits per real use). One mode per user is exactly AWKJ's Theorem 2. Adding
   independent Gaussian codewords that are decoded after the feedback part (rate splitting)
   keeps the code linear.
3. **[proved]** (Exact tight constraints.)
   - (a) For every mode subset $T$: $\prod_{p\in T}|\lambda_p|^2=1+\mathbf 1^{\!\top}(M_{TT})^{-1}\mathbf 1$.
   - (b) Hence the code's $R_S:=\sum_{p:o(p)\in S}\log_2|\lambda_p|$ satisfies
     $R_S=\tfrac12\log_2(1+\mathrm{Var}(X_S\mid\text{all modes of }S^c))\le f_S(K_x)$. Here
     $K_x$ is the code's steady-state input covariance and $X_S=\sum_{j\in S}X_j$. Equality
     holds whenever every user in $S^c$ owns a single mode.
   - (c) For the 4-mode code $\lambda=(\beta,-\beta,i\gamma,-i\gamma)$, owners $(1,1,2,3)$,
     and **every** $\beta,\gamma>1$: $K_x$ is real with $K_{x,12}=K_{x,13}$, and
     $R_S=f_S(K_x)$ for $S\in\{\{1\},\{1,2\},\{1,3\},\{2,3\},\{1,2,3\}\}$.
4. **[proved]** (computer-assisted, interval arithmetic) **Linear feedback is optimal on an arc
   of non-symmetric supporting directions.** Fix $P/N\in\{0.3,0.5,1,2,3,5,10\}$. Let
   $(\beta,\gamma)$ solve $P^{\rm code}_1=P^{\rm code}_2=P$ (then also $P^{\rm code}_3=P$) and
   $R^*=(2\log_2\beta,\log_2\gamma,\log_2\gamma)$. Then for every $\lambda\in[\lambda_{\rm lo},\lambda_{\rm hi}]$
   (table below),
   $$\max_{R\in\overline{\mathcal C_{\rm FB}}}R_1+\lambda(R_2+R_3)=\max_{R\in\overline{\mathcal C_{\rm LF}}}R_1+\lambda(R_2+R_3)=R^*_1+2\lambda R^*_2 .$$
   In particular $R^*$ is a boundary point of $\overline{\mathcal C_{\rm FB}}$ with
   $R^*_1>R^*_2=R^*_3>0$, achieved by linear feedback. It is neither on a two-user slice nor
   the symmetric sum-rate point; its sum is $2\cdot10^{-4}$ below $C_{\rm sum}(3,1)$ at $P=1$.
   Since $\lambda$ ranges over an interval, $R^*$ is a corner (non-smooth point) of the region.

   | $P/N$ | $R^*=(R^*_1,R^*_2=R^*_3)$ | $[\lambda_{\rm lo},\lambda_{\rm hi}]$ |
   |---|---|---|
   | 0.3 | (0.184014203514, 0.181466887408) | [0.150745234555, 0.235680405845] |
   | 0.5 | (0.276011254235, 0.268221248752) | [0.238386969176, 0.508963785372] |
   | 1 | (0.441278900685, 0.414936932551) | [0.395220851661, 0.975921678768] |
   | 2 | (0.641417284976, 0.577273969828) | [0.556116332970, 0.967146182300] |
   | 3 | (0.768736388383, 0.673029734553) | [0.636241089893, 0.963974306308] |
   | 5 | (0.935791198990, 0.791488695902) | [0.717861647933, 0.961908134185] |
   | 10 | (1.169901270010, 0.946733348974) | [0.798187591107, 0.961665136055] |
5. **[sketch]** (Extension towards $\lambda\to0$.) Let user 1 add an independent Gaussian
   codeword of power $q$, decoded last. The feedback part then runs over noise $N+q$ with the
   same 4-mode structure. This gives a one-parameter family whose points have the 4 tight
   constraints $\{1\},\{12\},\{13\},\{123\}$ (exactly, by Claim 3 and scaling). The family is
   cut-set optimal for a single $\lambda(q)$, which decreases continuously from $\lambda_{\rm lo}$
   ($q\to0$) to $0$ ($q\to P$).

   Together with Claim 4, linear feedback would be optimal for all $(1,\lambda,\lambda)$,
   $\lambda\in(0,\lambda_{\rm hi}(P)]$. The KKT positivity was checked in 50-digit arithmetic
   at $q/P\in\{0.001,0.1,0.3,0.6,0.9,0.99\}$ for each $P$ in the table, but **not** in
   interval arithmetic and not for a continuum of $q$.
6. **[proved]** (A full-rate face.)
   $\overline{\mathcal C_{\rm FB}}\cap\{R_1=C(P/N)\}=\{C(P/N)\}\times\mathcal O(P;N+P)$,
   where $\mathcal O(P;N')$ is Ozarow's two-user region at noise $N'$. Linear codes achieve
   it. So linear feedback is optimal on a 2-dimensional face with all three rates positive
   (the $\lambda\to0$ end of Claim 5).
7. **[heuristic]** (Numerics elsewhere on the boundary.) The best multi-mode code found
   (≤3 complex modes per user, plus splitting) was compared with the cut-set value and,
   where the cut-set optimiser violates DB, with $\mathcal{DB}_G$. Table in Details §7. Three
   regimes appear:
   - **(i) Linear = cut-set** (difference ≤ $10^{-8}$ bits) in every tested direction
     covered by Claims 4–6 and at the symmetric sum rate for $P\ge P_c$. Also
     $(1,0.5,0.25)$ and $(1,0.75,0.5)$ at $P=10$ match to ≤ $10^{-8}$ (no certificate was
     built for these). At $P=1$, $\lambda=0.98$ (between $\lambda_{\rm hi}$ and 1) the
     difference is $1.6\cdot10^{-6}$.
   - **(ii) Cut-set loose, linear = $\mathcal{DB}_G$.** At $P=0.3<P_c$ and
     $\lambda\in[0.5,1]$, the cut-set optimiser violates the DB constraints. At
     $\lambda=0.5,0.75,0.9,1$ the linear point lies inside the numerical $\mathcal{DB}_G$
     bracket (width ≤ $3\cdot10^{-6}$), while the cut-set bound is up to $2.5\cdot10^{-3}$ bits
     higher. So linear feedback appears to attain the Gaussian DB bound there.
   - **(iii) Unexplained gaps (the lead).** The best linear code found stays below the best
     outer bound I have. That bound is the cut-set value when the cut-set optimiser satisfies
     all DB constraints (then $\mathcal{DB}_G$ = cut-set and Claim 1 cannot explain the gap).
     Otherwise it is the lower end of the $\mathcal{DB}_G$ bracket. This happens for directions
     favouring users 2 and 3 ($\lambda\ge1.1$), for some non-symmetric directions, and at
     $P=10$, $\lambda=0.98$ (just above $\lambda_{\rm hi}=0.9617$; gap $7.0\cdot10^{-4}$).
     Examples:
     - $P=0.3$: $(1,1.5,1.5)$: $\ge1.0\cdot10^{-3}$ below $\mathcal{DB}_G$;
       $(1,0.75,0.5)$: $\ge5.2\cdot10^{-4}$ below $\mathcal{DB}_G$;
     - $P=1$: $(1,1.5,1.5)$: $8.9\cdot10^{-3}$; $(1,2,2)$: $1.4\cdot10^{-2}$;
       $(1,0.75,0.5)$: $3.8\cdot10^{-3}$; $(1,0.5,0.25)$: $4.5\cdot10^{-4}$;
     - $P=10$: $(1,1.1,1.1)$: $6.3\cdot10^{-3}$; $(1,1.5,1.5)$: $1.2\cdot10^{-2}$;
       $(1,4,4)$: $0.16$, where the optimiser is probably weak.

     At $P=1$, $(1,1.5,1.5)$, 1, 2 and 3 modes per user all converge to the same value
     1.7019662. These gaps are **not** evidence that linear feedback is suboptimal. They may
     equally reflect a too-narrow code family (stationary, Kalman-corrected, at most 3 modes
     per user, one decoding order) or loose outer bounds. But they mark where a counterexample,
     or a sharper converse, should be sought first.
8. **[proved]** (Catalog note.) The Kramer threshold above which the cut-set bound is tight for
   the symmetric sum rate is the root $P_c(K)$ of $(1+K^2P/2)^{K-1}=(1+K^2P/4)^K$ (AWKJ, Remark 1).
   This gives $P_c(3)=0.71913$, $P_c(4)=1.30557$, $P_c(5)=2.04878$. The problem file says it
   is "$P/N\ge2^{K+1}/K^2$" (=1.78 for K = 3). The certified cut-set value at $P=1$,
   symmetric weights, is $1.27136865$, which equals $C_{\rm sum}(3,1)=1.27136859$ within
   $6\cdot10^{-8}$. So the stated threshold is not the tightness threshold (it may be a
   sufficient condition). I did not edit the problem file.

## Details

### 1. Claim 1 (DB outer bound on $\mathcal C_{\rm LF}$)

The argument is AWKJ's Lemmas 1–2, written for the region instead of the sum.

**Gaussian messages suffice.** For a linear code, $y=(I-\sum_jB_j)^{-1}(\sum_jw_j+z)$ with
$w_j=w_j(M_j)$. Replace each $w_j$ by a Gaussian vector with the same covariance. Then:
- second moments, hence powers, are unchanged;
- by Fano and the conditional maximum-entropy property, each
  $\tfrac1nI(W_S;Y^n|W_{S^c})$ is upper-bounded by its Gaussian value.

So it suffices to bound $R_S\le\tfrac1nI(W_S;Y^n|W_{S^c})$ (plus $\epsilon_n$) for jointly
Gaussian $(W,X,Y)$. Let $Q_i=\mathrm{Cov}(X_i|Y^{i-1})$; it does not depend on $y^{i-1}$
because everything is Gaussian. Then:
- **Cut-set:**
  $I(W_S;Y_i|Y^{i-1},W_{S^c})=h(Y_i|Y^{i-1},W_{S^c})-h(Z)\le h(Y_i|Y^{i-1},X_{S^c,i})-h(Z)=f_S(Q_i)$.
- **Dependence balance:** messages are independent, so the total correlation
  $\mathrm{TC}(W_{G_1};\dots;W_{G_r}|Y^n)\ge0=\mathrm{TC}(\cdot)$ at $n=0$. Its increment at
  time $i$ is $I(W;Y_i|Y^{i-1})-\sum_GI(W_G;Y_i|Y^{i-1})$. Since $X_{G,i}$ is a function of
  $(W_G,Y^{i-1})$, $I(W_G;Y_i|Y^{i-1})\ge I(X_{G,i};Y_i|Y^{i-1})$. Hence
  $\sum_ig_\pi(Q_i)\ge0$.
- **Power:** $Q_{i,jj}\le\mathbb E X_{ji}^2$.

Taking $p_t=1/n$ on $\{Q_i\}$ gives the claim. Note
$I_Q(X_G;Y)=f_{123}(Q)-f_{G^c}(Q)$, so the DB constraints are subadditivity conditions on
$f$: $f_{12}+f_{13}+f_{23}\ge2f_{123}$ and $f_j+f_{\{j\}^c}\ge f_{123}$.

**Check.** In the symmetric direction my column-generation evaluation of $\mathcal{DB}_G$ gives
$[1.2713679,1.2713691]$ at $P=1$, against $C_{\rm sum}(3,1)=1.2713686$ (AWKJ/SGK).

### 2. Claim 2 (multi-mode codes)

AWKJ §IV, verbatim with $A=\mathrm{diag}(\lambda_p)$ over modes instead of users.
- **Channel.** Pair two real uses into one complex use (circular noise; per-real-use power
  equals the complex second moment).
- **Messages and transmission.** User $j$ maps its message to a point
  $\Theta_j\in\mathbb C^{m_j}$, one coordinate per owned mode, using a product of square grids.
  It sends $X_{j,i}=\sum_{p:o(p)=j}s_{p,i}$, with $s_1=\Theta$ and
  $s_{i+1}=A(s_i-\hat s_i(Y_i))$. Here $\hat s_i$ is the LMMSE estimate of $s_i$ from $Y_i$;
  $s_i$ is independent of $Y^{i-1}$. User $j$ only needs its own rows of the gain, so the code
  is linear-feedback.
- **Covariance recursion.** $K_{i+1}=A(K_i-K_i\mathbf 1\mathbf 1^\top K_i/(1+\mathbf 1^\top K_i\mathbf 1))A^H$.
  Because the $\lambda_p$ are distinct and unstable, $(A,\mathbf 1^\top)$ is detectable, and
  AWKJ Lemma 6 gives $K_i\to K^*$, the stabilizing DARE solution.
- **Closed form of $K^*$.** $L=M$ satisfies the Stein identity
  $A^HMA=M+\mathbf 1\mathbf 1^\top$: entrywise,
  $\overline{\lambda_p}\lambda_q/(\overline{\lambda_p}\lambda_q-1)=1+M_{pq}$. Equivalently
  $K=M^{-1}$ solves $K=A(K^{-1}+\mathbf 1\mathbf 1^\top)^{-1}A^H$, which is the DARE.
- **Decoding.** The decoder error is $A^{-n}s_{n+1}$, so mode $p$ has error variance
  $|\lambda_p|^{-2n}K_n(p,p)$. A union/Chebyshev bound per mode gives any rate
  $<\log_2|\lambda_p|$ per mode.
- **Power.** It is $\mathbf 1_j^\top K_i\mathbf 1_j\to\mathbf 1_j^\top K^*\mathbf 1_j$ (Cesàro).
- **Rate splitting.** The extra codewords $V_k$ are i.i.d. Gaussian under the random-coding
  ensemble and independent of everything else. So the feedback part sees white noise of
  variance $N+\sum_kq_k$ (AWKJ's analysis uses only second moments). After decoding $\Theta$
  the receiver rebuilds and subtracts all feedback signals and decodes the $V$'s with the
  ordinary MAC polymatroid.

`simulate_code.py` checks this in the time domain for the $P=1$ code:
- powers converge to $(1,1,1)$, and the recursion matches the closed form to $8\cdot10^{-16}$;
- Monte-Carlo errors after $n=60$ are $(4.63,4.82)\cdot10^{-9}$ and $(1.01,1.06)\cdot10^{-15}$,
  against predicted $4.65\cdot10^{-9}$ and $1.03\cdot10^{-15}$.

### 3. Claim 3 (exact tightness)

**(a)** Apply $\det$ to $K=\Lambda(K^{-1}+\mathbf 1\mathbf 1^\top)^{-1}\Lambda^H$ for the
sub-system $T$, with $K=M_{TT}^{-1}$; the Stein identity holds for any sub-family of modes. This
gives $\det K=|\det\Lambda_T|^2\det K/(1+\mathbf 1^\top K\mathbf 1)$.

**(b)** For $\eta\sim\mathcal{CN}(0,M^{-1})$ (scaled modal coordinates; $X_j=\sum_{o(p)=j}\eta_p$),
the conditional covariance of $\eta_T$ given $\eta_{T^c}$ is $(M_{TT})^{-1}$, the inverse of a
precision block. So $\sum_{p\in T}\log_2|\lambda_p|=\tfrac12\log_2(1+\mathrm{Var}(\sum_T\eta\mid\eta_{T^c}))$.
Conditioning on the individual modes of $S^c$ is finer than conditioning on their per-user
sums $X_{S^c}$, which gives the inequality. The two coincide when each user in $S^c$ has one
mode.

**(c)** Modes $1{:}\beta,\ 2{:}-\beta,\ 3{:}i\gamma,\ 4{:}-i\gamma$; let $C=M^{-1}$.
- $\sigma:\lambda\mapsto-\bar\lambda$ swaps modes 1 and 2 and fixes 3 and 4. It satisfies
  $M_{\sigma p\sigma q}=\overline{M_{pq}}$, hence $C_{\sigma p\sigma q}=\overline{C_{pq}}$.
- $\tau:\lambda\mapsto\bar\lambda$ fixes 1 and 2, swaps 3 and 4, and also satisfies
  $C_{\tau p\tau q}=\overline{C_{pq}}$.

Let $u=\eta_1+\eta_2=X_1$, $d=\eta_1-\eta_2$ and $s=\eta_3+\eta_4=X_2+X_3$.
- $\sigma$ makes $\mathrm{Cov}(s,d)$ purely imaginary; $\tau$ makes it real. So it is 0.
- Likewise $\mathrm{Cov}(u,d)=(C_{11}-C_{22})+2i\,\mathrm{Im}\,C_{21}=0$.
- Hence $\mathrm{Cov}(s,d\mid u)=0$ and $\mathrm{Var}(s\mid u,d)=\mathrm{Var}(s\mid u)$. This
  is $R_{23}=f_{23}$.
- $S=\{1\},\{12\},\{13\},\{123\}$ follow from (b), since users 2 and 3 have one mode each.
- The same symmetries give $K_{x,12}=C_{13}+C_{23}\in\mathbb R$,
  $K_{x,13}=\overline{K_{x,12}}=K_{x,12}$ and $K_{x,23}=C_{34}\in\mathbb R$.

A real complex-circular input covariance $K_x$ gives the per-real-use covariance $K_x$ (real
and imaginary parts are uncorrelated, each with covariance $K_x/2$ at noise $1/2$). So the
real cut-set functions $f_S(K_x)$ apply.

`hp_family.py` confirms all five equalities to 50 digits; the gap is $0$ to
$2.7\cdot10^{-51}$.

### 4. Claim 4 (KKT certificate)

**Weak LP duality.** For any $y\ge0$ on the subsets with $\sum_{S\ni j}y_S=w_j$,
$$\max_{R\in\mathcal{CS}}w\cdot R\le\max_{Q\succeq0,\ Q_{jj}\le P}g_y(Q),\qquad g_y=\sum_Sy_Sf_S .$$

**Concavity.** Each $f_S$ is concave: Schur complements are matrix-concave and $\log(1+\cdot)$
is increasing and concave.

**Gradient.** By the envelope theorem, $\nabla f_S(Q)=uu^\top/(2\ln2\,(1+u^\top Qu))$ with
$u_S=\mathbf 1$ and $u_{S^c}=-Q_{S^cS^c}^{-1}Q_{S^cS}\mathbf 1$.

**Stationarity.** Suppose $y$ is supported on constraints tight at $(R^*,Q^*)$ and
$\sum_Sy_S\nabla f_S(Q^*)$ is diagonal. The diagonal $\nu$ is automatically $\ge0$. Then
$g_y(Q)\le g_y(Q^*)+\sum_j\nu_j(Q_{jj}-P)\le g_y(Q^*)=\sum_Sy_SR^*_S=w\cdot R^*$. Combined with
Claim 2, $w\cdot R^*\le\max_{\mathcal C_{\rm LF}}w\cdot R\le\max_{\mathcal C_{\rm FB}}w\cdot R\le\max_{\mathcal{CS}}w\cdot R\le w\cdot R^*$.

**Cone of directions.** The stationarity conditions are 3 equations (off-diagonal entries) in
the 5 tight-set weights. `iv_verify.py` does the following:
- (i) Encloses an exact root of the power equations in a box of half-width $10^{-25}$, using
  Poincaré–Miranda after preconditioning by the inverse Jacobian, with 512 interval pieces per
  face.
- (ii) Over the whole box, computes the 3×5 stationarity matrix in interval arithmetic
  (`mpmath.iv`, 50 digits). It then finds the cofactor null vectors of the 4-column supports
  that are strictly positive. These are exactly two extreme rays (for $P\ge1$ the supports are
  $\{1\},\{12\},\{13\},\{123\}$ and $\{12\},\{13\},\{23\},\{123\}$; for $P\le0.5$ the second
  is $\{1\},\{12\},\{13\},\{23\}$), with $y_{12}=y_{13}$ by the 2↔3 symmetry.
- Convex combinations of the two rays certify every $\lambda$ between the two ray values.

All seven $P$ values pass; the output is in `data/iv_verify.txt`. $P=20$ fails only the
Miranda step at this subdivision, so it is not claimed.

### 5. Claim 5

`hp_split.py` / `hp_table.py`.
- **Tight constraints.** Exactness of $\{1\},\{12\},\{13\},\{123\}$: with
  $Q=(N+q)K_x/N+\mathrm{diag}(q,0,0)$, each such $f_S$ equals
  $\tfrac12\log_2(1+q/N)+(\text{unsplit value at noise }N+q)$. Example values at $P=1$:

  | $q/P$ | 0.001 | 0.1 | 0.3 | 0.6 | 0.9 | 0.99 |
  |---|---|---|---|---|---|---|
  | $\lambda(q)$ | 0.39482 | 0.35499 | 0.27542 | 0.15720 | 0.03934 | 0.003936 |

- **What is missing for [proved]:**
  - an interval-arithmetic version over $q$-boxes;
  - a monotonicity or continuity argument for $\lambda(q)$, to cover the whole interval
    $(0,\lambda_{\rm lo}]$.

### 6. Claim 6 (the face $R_1=C(P/N)$)

**Converse.** Take the cut-set bound with time sharing, writing $\overline{(\cdot)}$ for the
average over the time-sharing index $t$. Then
$R_1\le\overline{C(\mathrm{Var}_t(X_1|X_2,X_3)/N)}\le C(P/N)$. By strict concavity, equality forces $X_1$ uncorrelated with
$(X_2,X_3)$ and at full power for a.e. $t$. Then:
- $R_1+R_2\le\overline{C((P+\mathrm{Var}_t(X_2|X_3))/N)}$, so
  $R_2\le\overline{\tfrac12\log_2(1+\mathrm{Var}_t(X_2|X_3)/(N+P))}$, and symmetrically for $R_3$;
- $R_2+R_3\le\overline{\tfrac12\log_2(1+\mathrm{Var}_t(X_2+X_3)/(N+P))}$.

These are Ozarow's bounds at noise $N+P$. They are concave in the $(2,3)$ covariance, so they
reduce to Ozarow's region $\mathcal O(P;N+P)$ (Ozarow 1984).

**Achievability.** User 1 sends a Gaussian codeword ($B_1=0$, $K_1=PI$). Users 2 and 3 run a
two-user linear code for noise $N+P$; Ozarow's region is achieved by linear codes, e.g.
Kramer plus splitting, see `split_opt.py`. In AWKJ's $n$-letter form the linear-feedback
region contains $\{R:R_S\le\frac1{2n}\log\det(I+\sum_{j\in S}K_j/N)\}$. Then:
- $C(P/N)+\frac1{2n}\log\det(I+\sum_TK_j/(N+P))=\frac1{2n}\log\det(I+(PI+\sum_TK_j)/N)$
  for $T\subseteq\{2,3\}$;
- the $(2,3)$-only constraints are looser at noise $N$.

So $(C(P/N),R_2,R_3)$ is in the region.

### 7. Numerics (Claim 7)

`run_grid2.py` writes `data/grid2.jsonl`; `data/dbg_lowP.jsonl` has the earlier DB runs.
Weights are $w=(1,\lambda,\lambda)$ unless stated. "inner" is the best multi-mode code
(1 or 2 complex modes per user, plus splitting). "CS" is the certified cut-set value.
"Kramer" is AWKJ Thm 2 alone.

Column definitions:
- "best linear" is the larger of the random-start (`run_grid2.py`) and the structured-start
  (`mm_refine.py`) optimum. Random starts fail at $P=10$: e.g. at $(1,0.9,0.9)$ they found
  2.8621748 vs 2.8740213.
- "CS value" is the cut-set value at the best covariance found (a primal, achievable-by-CS
  value).
- "CS cert. UB" is the floating-point dual certificate of `cs_cert.py`. It is tight to
  $\le10^{-7}$ except in three $P=10$ rows, where my KKT-multiplier estimate is poor. There the
  true cut-set value is bracketed by the two columns.
- "DB-feasible" says whether the cut-set optimiser satisfies all four DB constraints. If yes,
  $\mathcal{DB}_G$ equals the cut-set value in that direction.
- $\mathcal{DB}_G$ brackets come from column generation (lower = feasible mixture,
  upper = non-certified dual value).

| $P$ | $w$ | Kramer | best linear | CS value (primal) | CS cert. UB | CS − linear | CS optimiser DB-feasible? | $\mathcal{DB}_G$ bracket |
|---|---|---|---|---|---|---|---|---|
| 0.3 | (1, 0.1, 0.1) | 0.2204875 | 0.2209419 | 0.2209419 | 0.2209419 | 1.4e-10 | yes | — |
| 0.3 | (1, 0.25, 0.25) | 0.2737622 | 0.2747476 | 0.2747571 | 0.2747571 | 9.4e-06 | no | — |
| 0.3 | (1, 0.5, 0.5) | 0.3647185 | 0.3654811 | 0.3663083 | 0.3663083 | 8.3e-04 | no | [0.3654789, 0.3654821] |
| 0.3 | (1, 0.9, 0.9) | 0.5104925 | 0.5106546 | 0.5128316 | 0.5128316 | 2.2e-03 | no | [0.5106534, 0.5106553] |
| 0.3 | (1, 0.98, 0.98) | 0.5396613 | 0.5396893 | 0.5421363 | 0.5421363 | 2.4e-03 | no | — |
| 0.3 | (1, 1, 1) | 0.5469539 | 0.5469539 | 0.5494624 | 0.5494624 | 2.5e-03 | no | [0.5469530, 0.5469545] |
| 0.3 | (1, 1.1, 1.1) | 0.5834193 | 0.5835079 | 0.5860933 | 0.5860933 | 2.6e-03 | no | — |
| 0.3 | (1, 1.5, 1.5) | 0.7293076 | 0.7298542 | 0.7326166 | 0.7326166 | 2.8e-03 | no | [0.7308928, 0.7309941] |
| 0.3 | (1, 2, 2) | 0.9117014 | 0.9130010 | 0.9157707 | 0.9157707 | 2.8e-03 | no | — |
| 0.3 | (1, 4, 4) | 1.6413991 | 1.6471837 | 1.6508968 | 1.6508968 | 3.7e-03 | yes | — |
| 0.3 | (1, 0.5, 0.25) | 0.3192227 | 0.3203061 | 0.3207270 | 0.3207270 | 4.2e-04 | yes | — |
| 0.3 | (1, 0.75, 0.5) | 0.4102655 | 0.4109348 | 0.4120968 | 0.4120968 | 1.2e-03 | no | [0.4114534, 0.4114708] |
| 0.3 | (1, 0.9, 0.8) | 0.4922651 | 0.4925172 | 0.4945162 | 0.4945162 | 2.0e-03 | no | — |
| 1 | (1, 0.1, 0.1) | 0.5582299 | 0.5590630 | 0.5590630 | 0.5590630 | 9.7e-10 | yes | — |
| 1 | (1, 0.25, 0.25) | 0.6542164 | 0.6580503 | 0.6580503 | 0.6580503 | 1.0e-09 | yes | — |
| 1 | (1, 0.5, 0.5) | 0.8485842 | 0.8562158 | 0.8562158 | 0.8562159 | 1.2e-09 | yes | — |
| 1 | (1, 0.9, 0.9) | 1.1866363 | 1.1881654 | 1.1881654 | 1.1881654 | 6.0e-10 | yes | — |
| 1 | (1, 0.98, 0.98) | 1.2544180 | 1.2545600 | 1.2545616 | 1.2545616 | 1.6e-06 | yes | — |
| 1 | (1, 1, 1) | 1.2713686 | 1.2713686 | 1.2713686 | 1.2713686 | 5.1e-10 | yes | — |
| 1 | (1, 1.1, 1.1) | 1.3561483 | 1.3570368 | 1.3586118 | 1.3586118 | 1.6e-03 | yes | — |
| 1 | (1, 1.5, 1.5) | 1.6955766 | 1.7019662 | 1.7108242 | 1.7108242 | 8.9e-03 | yes | — |
| 1 | (1, 2, 2) | 2.1202486 | 2.1375675 | 2.1510898 | 2.1510898 | 1.4e-02 | yes | — |
| 1 | (1, 4, 4) | 3.8203118 | 3.9357097 | 3.9404667 | 3.9404667 | 4.8e-03 | yes | — |
| 1 | (1, 0.5, 0.25) | 0.7454877 | 0.7607029 | 0.7611519 | 0.7611519 | 4.5e-04 | yes | — |
| 1 | (1, 0.75, 0.5) | 0.9541222 | 0.9617021 | 0.9654785 | 0.9661549 | 3.8e-03 | yes | — |
| 1 | (1, 0.9, 0.8) | 1.1443103 | 1.1468183 | 1.1485266 | 1.1485267 | 1.7e-03 | yes | — |
| 10 | (1, 0.1, 0.1) | 1.8181747 | 1.8190566 | 1.8190566 | 1.8190566 | 4.1e-10 | yes | — |
| 10 | (1, 0.25, 0.25) | 1.9577399 | 1.9623329 | 1.9623329 | 1.9623329 | 4.5e-10 | yes | — |
| 10 | (1, 0.5, 0.5) | 2.2230712 | 2.2370147 | 2.2370147 | 2.2384915 | 3.3e-09 | yes | — |
| 10 | (1, 0.9, 0.9) | 2.8621748 | 2.8740213 | 2.8740213 | 2.8740213 | 2.8e-09 | yes | — |
| 10 | (1, 0.98, 0.98) | 3.0254652 | 3.0254986 | 3.0261976 | 3.0261976 | 7.0e-04 | yes | — |
| 10 | (1, 1, 1) | 3.0663402 | 3.0663402 | 3.0663402 | 3.0663403 | 5.0e-10 | yes | — |
| 10 | (1, 1.1, 1.1) | 3.2709771 | 3.2788027 | 3.2850861 | 3.2850862 | 6.3e-03 | yes | — |
| 10 | (1, 1.5, 1.5) | 4.0924777 | 4.1878004 | 4.1996602 | 4.1996603 | 1.2e-02 | yes | — |
| 10 | (1, 2, 2) | 5.1491691 | 5.4156062 | 5.4216171 | 5.4216171 | 6.0e-03 | yes | — |
| 10 | (1, 4, 4) | 10.2776906 | 10.3361063 | 10.4986692 | 10.4986693 | 1.6e-01 | yes | — |
| 10 | (1, 0.5, 0.25) | 2.0840516 | 2.1051649 | 2.1051649 | 2.1089974 | 1.1e-09 | yes | — |
| 10 | (1, 0.75, 0.5) | 2.3822012 | 2.4225490 | 2.4225490 | 2.6670006 | 1.0e-08 | yes | — |
| 10 | (1, 0.9, 0.8) | 2.7604877 | 2.7832836 | 2.7868860 | 2.7868862 | 3.6e-03 | yes | — |

One further $\mathcal{DB}_G$ run, at $P=0.3$, $(1,0.25,0.25)$, did not converge (bracket $[0.2594,0.5620]$, kept in `data/dbg_selected.jsonl`), so that direction is unclassified.

## Verification

**Follow-up note (2026-12-06, claude-opus-5-5).** `2026-12-06-claude-opus-5-5-corner-all-snr.md`
solves the 4-mode code in closed form and re-proves Claims 3(c) and 4 by exact symbolic algebra.
That proof holds for every $P>0$ (and every power triple $(P_1,P_2,P_2)$). The closed form
reproduces this file's table of $R^*$ and $[\lambda_{\rm lo},\lambda_{\rm hi}]$ to 12 digits.
It also proves Claim 5 for the whole continuum of $q$ at every SNR. Claim 5's label here is left
as [sketch], which was the honest label for the argument given in this file. Status is unchanged.

- **Sanity checks.**
  - Closed-form Kramer reproduces $C_{\rm sum}(3,P)$ to $10^{-13}$ at $P=0.3,1,10$, and the
    K = 2 Ozarow sum rate.
  - Kramer plus splitting reproduces Ozarow's K = 2 weighted sum rates to $10^{-6}$ for six
    weights and two SNRs.
  - The column-generation $\mathcal{DB}_G$ gives $C_{\rm sum}(3,1)$ in the symmetric direction.
- **Inner points.** All inner points are recomputed in closed form, with checks of the DARE
  residual, the determinant identity and PSD-ness. The $P=1$ code is also checked by time-domain
  simulation (§2).
- **Certificates.** Claim 3(c) identities are checked to 50 digits. The Claim 4 certificate
  is checked in interval arithmetic. Claims 5 and 7 are high-precision or floating-point only.
- **Not independently reviewed.** Claims 1, 2 and 6 are routine extensions of AWKJ and
  Ozarow, and deserve a second reader. The weakest link in Claim 4 is the reliance on
  `mpmath.iv` outward rounding.

## Dead ends

- **Kramer's code alone (one mode per user, AWKJ Thm 2).** For K = 2 at equal powers its
  optimum over all weights is only the symmetric point (or a single-user corner). For example
  at $P=10$, $w=(1,0.2)$: 1.7297 vs Ozarow 1.8310. So it cannot be the whole linear region.
- **Kramer + rate splitting (feedback part decoded first).** Exactly reproduces Ozarow for
  K = 2, but for K = 3 at $P=1$, $w=(1,.5,.5)$ it gives 0.848584 vs cut-set 0.856216. The
  missing ingredient was a second unstable mode for user 1, not more splitting.
- **Widely-linear Kramer** (arbitrary real $2\times2$ $A_j$ over two real uses) and a general
  $T=1$ real LQG parametrisation brought no improvement over Kramer + split. The $T=1$
  SLSQP search often failed to find feasible points at all.
- **Certifying the cut-set value from the LP duals at the primal optimum** fails: those duals
  are degenerate (e.g. $y=(1,0,0,0,0,0.5,0)$) and give $UB=2.24$ vs $0.856$. The minimax dual
  (Kelley cutting planes, or KKT least squares on the tight set) is needed.
- **$\mathcal{DB}_G$ by column generation** is slow (5–8 min per direction on a loaded
  machine). The inner maximisation is non-concave, so its upper value is not certified. The
  first grid run also hit HiGHS status-15 failures (fixed by method fallback). For this
  reason only a few low-SNR directions have $\mathcal{DB}_G$ values.
- **Random multistart for the multi-mode codes fails at high SNR.** At $P=10$ it often returns
  plain Kramer, e.g. 2.8622 vs 2.8740 at $(1,0.9,0.9)$, and 1.9577 vs 1.9623 at
  $(1,0.25,0.25)$. Structured starts from the templates in `mm_refine.py` fix the directions
  covered by Claims 4–5. Gaps in other $P=10$ directions may still partly be optimiser
  failures.
- **Loose dual certificates.** The KKT-least-squares estimate of the cut-set multipliers is
  loose at three $P=10$ non-$\lambda$-symmetric or split points (up to 0.24 bits, table §7). For
  those rows only the primal value is meaningful; the Kelley cutting-plane routine
  `cs_certified` would tighten them but is slow.
- **A $\mathcal{DB}_G$ run that did not converge** ($P=0.3$, $(1,0.25,0.25)$).
- **Exact reading of Kramer 2002 and Boostanpour–Hodtani 2018** was not possible (paywalled).
  See the novelty check.

## Novelty check

I searched the web for:
- "Gaussian multiple access channel feedback capacity region three users linear feedback
  dependence balance";
- Sula–Gastpar–Kramer follow-ups on asymmetric points;
- "linear feedback capacity region K users 2023–2025";
- the Boostanpour–Hodtani paper.

Read: the AWKJ arXiv version in full (1002.1781) and the abstracts of SGK (1811.09525) and
Belhadj Amor–Steinberg–Wigger (1404.2584). AWKJ and SGK treat only the symmetric sum rate. AWKJ's
Thm 2 has one mode per user, and their Discussion leaves asymmetric questions open.
Belhadj Amor–Steinberg–Wigger give multi-letter linear-feedback regions, not boundary points.

**Possible overlap.** Boostanpour–Hodtani, *Int. J. Commun. Syst.* 31(9), 2018, derive an
SK-based 3-user achievable region and an outer bound. Their abstract reports only gaps to the
sum capacity "under special assumptions", and I could not read the full text. Kramer 2002
(Fourier-MEC) may contain multi-frequency variants that I could not check.

To my knowledge, Claims 4–5 are new: a certified non-symmetric boundary point of the K = 3
feedback region, achieved by linear feedback. The multi-mode code family itself is a natural
LQG-type extension and may be folklore.

## References

- No earlier attempts exist in `attempts/gaussian-mac-feedback-linear-optimality/`.
- E. Ardestanizadeh, M. Wigger, Y.-H. Kim, T. Javidi, "Linear-feedback sum-capacity for Gaussian
  multiple access channels," IEEE Trans. IT 58(1), 2012, arXiv:1002.1781 (Lemmas 1–6, Thm 2, Remark 1).
- E. Sula, M. Gastpar, G. Kramer, "Sum-rate capacity for symmetric Gaussian multiple access channels
  with feedback," IEEE Trans. IT 66(5), 2020, arXiv:1811.09525.
- G. Kramer, "Feedback strategies for white Gaussian interference networks," IEEE Trans. IT 48(6), 2002.
- L. H. Ozarow, "The capacity of the white Gaussian multiple access channel with feedback," IEEE Trans. IT 30(4), 1984.
- A. P. Hekstra, F. M. J. Willems, "Dependence balance bounds for single-output two-way channels," IEEE Trans. IT 35(1), 1989;
  G. Kramer, M. Gastpar, "Dependence balance and the Gaussian multiaccess channel with feedback," ITW 2006.
- S. Belhadj Amor, Y. Steinberg, M. Wigger, "MIMO MAC-BC duality with linear-feedback coding schemes," arXiv:1404.2584.
- M. Boostanpour, G. Abed Hodtani, "An achievable rate region and a capacity outer bound for 3-user Gaussian
  multiple access channel with feedback," Int. J. Commun. Syst. 31(9), 2018, doi:10.1002/dac.3550 (not read; abstract only).
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Ch. 17 (cut-set bound for the MAC with feedback).
- Code: `attempts/gaussian-mac-feedback-linear-optimality/code/k3-kramer-vs-db/` (see its README).
