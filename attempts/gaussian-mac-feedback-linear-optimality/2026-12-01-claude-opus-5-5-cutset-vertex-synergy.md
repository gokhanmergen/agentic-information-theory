---
problem: gaussian-mac-feedback-linear-optimality
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt explains the "unexplained gap" of `2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`
(Claim 7(iii)). That file found that in directions favouring users 2 and 3 ($w=(1,\lambda,\lambda)$,
$\lambda>1$) the best linear codes found stay $10^{-3}$ to $10^{-2}$ bits below the cut-set value.

1. **The gap sits at one point.** In a whole cone of such directions the cut-set bound is maximised
   at a single vertex $C^*(P)$ (certified in interval arithmetic for
   $P/N\in\{0.3,0.5,1,2,3,5,10\}$; e.g. $\lambda\in(1.0506,2.6126)$ at $P=1$). $C^*$ also satisfies
   every Gaussian dependence-balance constraint. So in these directions, "linear feedback meets the
   cut-set bound" is exactly the statement $C^*\in\overline{\mathcal C_{\rm LF}}$. Every
   $\lambda>1$ gap in the earlier table at $P=1$ ($\lambda=1.1,1.5,2$), at $P=10$ ($\lambda=1.1$) and
   at $P=0.3$ ($\lambda=4$) is the distance to this one point.
2. **Linear codes reach that point only through "synergy by cancellation".** At $C^*$ the
   cut-set constraint $\{1\}$ is slack, by $s^*(P)>0$. For linear codes, submodularity then forces a
   per-letter *synergy loss* $\ell_{23}\ge s^*$: the pair $(W_2,W_3)$ must be jointly informative
   about $X_1$. At the same time the losses $\ell_2,\ell_3,\ell_{12},\ell_{13}$ must vanish. I prove a
   Gaussian lemma: these two requirements together force the posterior canonical correlation between
   $W_2$ and $W_3$ to tend to 1.
3. **Separation theorem.** For every $\bar\rho<1$ there is $\delta>0$ such that linear-feedback
   codes whose posterior canonical correlation $\rho_{\max}(W_2;W_3\mid Y^{i-1})$ stays $\le\bar\rho$
   are at least $\delta$ below the cut-set value in these directions. The best codes found so far
   have $\rho_{\max}\approx0.36$.

The problem is not decided. Linear codes with $\rho_{\max}\to1$ are not excluded, nonlinear codes
are not excluded, and the cut-set bound may be loose at $C^*$. But the target is now a single
explicit point, with an explicit mechanism that any code reaching it must have.

## Approach

The earlier attempt worked direction by direction. Here I looked at *where* the cut-set optimiser
sits for $\lambda>1$. The cut-set optimiser printed by its `cs_cert.py` is the same point for
$\lambda=1.1,1.5,2$ at $P=1$. It is a vertex with six tight constraints
$\{2\},\{3\},\{12\},\{13\},\{23\},\{123\}$ and slack $\{1\}$.

Two questions follow.

- **Why can the multi-mode codes not reach it?** For linear (Gaussian) codes I write every
  cut-set term *exactly* as "cut-set value minus a loss". A loss $\ell_T$ measures how much the
  messages $W_T$ tell the receiver about $Y_i$ beyond the current inputs $X_{T,i}$. Then:
  - the six tight constraints force five losses to vanish;
  - submodularity of the linear-code polymatroid forces $\ell_{23}\ge s^*$;
  - a covariance computation (Claim 3) shows the two are compatible only through near-perfect
    cancellation between functionals of $W_2$ and of $W_3$.
- **Does the earlier "DB cannot reduce the gap" have a structural reason?** Yes. All Gaussian DB
  constraints hold at $C^*$: three with equality (automatically, from tightness) and the fourth
  with slack $s^*$.

All numerics are in `code/k3-nletter-cutset-vertex/`. Units are bits per real channel use, with
$N=1$.

## Claims

1. **[proved]** (computer-assisted, Arb ball arithmetic) **The cut-set vertex.**

   Fix $P\in\{0.3,0.5,1,2,3,5,10\}$ and $N=1$. Let
   $Q^*=\begin{psmallmatrix}P&a&a\\a&P&b\\a&b&P\end{psmallmatrix}$, where $(a,b)$ is the root,
   unique in the certified box, of
   $$f_{23}(Q)=2f_2(Q),\qquad f_{123}(Q)=f_{12}(Q)+f_2(Q).$$
   Here $f_S(Q)=\tfrac12\log_2(1+\mathrm{Var}_Q(\sum_{j\in S}X_j\mid X_{S^c}))$. Put
   $C^*=(f_{12}-f_2,\ f_2,\ f_2)(Q^*)$. Then:
   - **(a)** $Q^*\succ0$. The six constraints $\{2\},\{3\},\{12\},\{13\},\{23\},\{123\}$ are tight
     at $(C^*,Q^*)$. The constraint $\{1\}$ is slack by $s^*=f_1(Q^*)-C^*_1>0$.
   - **(b)** For every $\lambda$ strictly between the two values $\lambda_{\rm lo},\lambda_{\rm hi}$ in
     the table, $C^*$ is the **unique** maximiser of $R_1+\lambda(R_2+R_3)$ over the cut-set region
     (with time sharing). The same holds for every $w$ in the interior of the 3-dimensional cone
     spanned by the full-cone rays in `data/vertex_iv.txt`. In all these directions there is a
     multiplier $y$ that is strictly positive on all six tight sets, and $Q^*$ is the unique maximiser
     of $g_y(Q)-\sum_j\nu_jQ_{jj}$ over $Q\succeq0$.
   - **(c)** $C^*$ lies in the Gaussian dependence-balance region $\mathcal{DB}_G$ of the earlier
     attempt's Claim 1. The DB slacks are $g_{1,2,3}=g_{2|13}=g_{3|12}=0$ and $g_{1|23}=s^*>0$.
   - **Consequence.** For these $w$,
     $$\max_{\overline{\mathcal C_{\rm LF}}}w\cdot R=\max_{\mathcal{CS}}w\cdot R\iff C^*\in\overline{\mathcal C_{\rm LF}},$$
     and the same holds with $\mathcal C_{\rm FB}$ in place of $\mathcal C_{\rm LF}$.

   | $P$ | $Q^*_{12}=Q^*_{13}$ | $Q^*_{23}$ | $C^*=(C^*_1,\ C^*_2=C^*_3)$ | $s^*$ | symmetric cone $(\lambda_{\rm lo},\lambda_{\rm hi})$ |
   |---|---|---|---|---|---|
   | 0.3 | 0.0375338368 | 0.0421547487 | (0.1789416572, 0.1839943921) | 0.0057303 | (2.72813985140, 6.53582296363) |
   | 0.5 | 0.0918698508 | 0.1081554811 | (0.2605899631, 0.2758811922) | 0.0184183 | (1.54630540060, 4.19220913575) |
   | 1 | 0.2795704172 | 0.3510572346 | (0.3900275464, 0.4402655635) | 0.0669862 | (1.05060741915, 2.61261970412) |
   | 2 | 0.7580822943 | 0.9978347694 | (0.5204014118, 0.6368804726) | 0.1734446 | (1.06972042229, 1.91413625943) |
   | 3 | 1.3019013143 | 1.7407201413 | (0.5923587187, 0.7598508873) | 0.2655750 | (1.07623158977, 1.69202363347) |
   | 5 | 2.4895221874 | 3.3545944650 | (0.6786172201, 0.9181349719) | 0.4089586 | (1.07957945068, 1.51010320358) |
   | 10 | 5.7501894771 | 7.6971931911 | (0.7913345778, 1.1335234144) | 0.6389766 | (1.07761131413, 1.35794229638) |

   The table values are rounded. Enclosures of width $\le10^{-30}$ are in `data/vertex_iv.txt`. The
   cut-set values $w\cdot C^*$ reproduce the "CS value" column of the earlier table at
   $(P,\lambda)=(1,1.1),(1,1.5),(1,2),(10,1.1),(0.3,4)$ to all 7 printed digits.

2. **[proved]** **Exact loss identities for linear codes.**

   Take any length-$n$ linear-feedback code (AWKJ Def. 1) and its Gaussian surrogate (message maps
   replaced by Gaussian vectors $W_j$ with the same covariances $K_j$). Let
   $Q_i=\mathrm{Cov}(X_i\mid Y^{i-1})$ and, for $\emptyset\ne T\subsetneq\{1,2,3\}$,
   $\ell_{T,i}=I(W_T;Y_i\mid X_{T,i},Y^{i-1})\ge0$ (with $\ell_\emptyset=0$). Put
   $f(S)=\frac1{2n}\log_2\det(I+\sum_{j\in S}K_j/N)$. Then:
   - (i) $f(S)=\frac1n\sum_i\big[f_S(Q_i)-\ell_{S^c,i}\big]$ for every $S$;
   - (ii) $f$ is a polymatroid. Any rate vector $R$ of the code with error $\epsilon$ satisfies
     $(1-\epsilon)R_S-\frac1n\le f(S)$, and $\frac1n\sum_iQ_{i,jj}\le P$;
   - (iii) in particular,
     $$\textstyle\frac1n\sum_i\big[\ell_{23,i}-\ell_{2,i}-\ell_{3,i}+\sigma(Q_i)\big]=f(12)+f(13)-f(123)-f(1)=\frac1nI(W_2;W_3\mid Y^n)\ge0,$$
     where $\sigma=f_{12}+f_{13}-f_{123}-f_1$ and $\sigma(Q^*)=-s^*<0$.

   Unlike the DB constraints, (iii) carries $\ell_{23}$ with a **plus** sign. It therefore cannot
   be relaxed to a constraint on $Q_i$ alone.

3. **[proved]** **Gaussian synergy lemma.**

   Let $(X_1,X_2,X_3,U_2,U_3)$ be jointly Gaussian and zero-mean, with $Q=\mathrm{Cov}(X)\succ0$ and
   $\mathrm{Cov}(U_j,X_j)=0$. Let $Z\sim\mathcal N(0,N)$ be independent. Define:
   - $\ell_2=I(U_2;X_1+X_3+Z|X_2)$ and $\ell'_{12}=I(U_2;X_3+Z|X_1,X_2)$;
   - $\ell_3=I(U_3;X_1+X_2+Z|X_3)$ and $\ell'_{13}=I(U_3;X_2+Z|X_1,X_3)$;
   - $\ell_{23}=I(U_2,U_3;X_1+Z|X_2,X_3)$;
   - $\alpha$, the coefficient of $X_1$ in $E[X_3|X_1,X_2]$, and $\alpha'$, the coefficient of $X_1$
     in $E[X_2|X_1,X_3]$. Assume $1+\alpha\ne0\ne1+\alpha'$.

   Then:
   - **(a) Exact.** $\ell_2=\ell'_{12}=\ell_3=\ell'_{13}=0\Rightarrow\ell_{23}=0$.
   - **(b) Quantitative.** Let $\rho_T^2=1-e^{-2\ell_T}$ (nats), and let $\tau=e^2K^2/\rho_{23}^2$
     with $e$ and $K$ as in Details §3. If $\tau<\tfrac12$, then the $\ell_{23}$-optimal functional
     $L=L_2(U_2)+L_3(U_3)$ has $\mathrm{Corr}(L_2,L_3)\le-1+2\tau$. Hence
     $\rho_{\max}(U_2;U_3)\ge1-2\tau$ and $I(U_2;U_3)\ge\tfrac12\ln\frac1{4\tau}$. Here
     $e=O(\max(\ell_2,\ell'_{12},\ell_3,\ell'_{13})^{1/2})$ and $K$ depends continuously on $Q$.
   - **(c) The bound is attained in the limit.** At $Q=Q^*(1)$ there are configurations with
     $\ell_2,\ell'_{12},\ell_3,\ell'_{13}\to0$, $\ell_{23}\equiv0.2697$ nats and
     $\rho_{\max}(U_2;U_3)\to1$ (`synergy_check.py` Part 2). So the single-letter relaxation alone
     can never exclude $C^*$; only the cost of keeping $\rho_{\max}$ near 1 can.

4. **[proved]** (given the certified facts of Claim 1) **Separation for well-conditioned linear
   codes.**

   Fix $P$ from the table and $w$ in the open cone of Claim 1(b). Then:
   - **(a)** For every $\bar\rho<1$ there is $\delta=\delta(P,w,\bar\rho)>0$ with the following
     property. Every rate vector achievable (in the closure sense) by linear-feedback codes whose
     Gaussian surrogates satisfy $\rho_{\max}(W_2;W_3\mid Y^{i-1})\le\bar\rho$ for all $i$ has
     $w\cdot R\le w\cdot C^*-\delta$.
   - **(b)** Equivalently, take any sequence of linear-feedback codes with $w\cdot R\to w\cdot C^*$.
     There is $\theta>0$ such that for every $\epsilon'>0$, eventually at least $\theta n$ time
     indices have $\|Q_i-Q^*\|<\epsilon'$, $\ell_{23,i}\ge s^*/4$, and
     $\rho_{\max}(W_2;W_3|Y^{i-1})>1-\epsilon'$.
   - **(c)** In particular, no fixed multi-mode Kramer code (finitely many distinct unstable modes,
     no splitting) attains $w\cdot C^*$. Its steady-state posterior is a fixed nondegenerate
     Gaussian, so $\rho_{\max}<1$. More usefully, (a) bounds every *family* with a uniform
     $\bar\rho$.

   $\delta$ is not explicit: it comes from a compactness argument.

5. **[heuristic]** **The best known codes pay exactly this price.** For the earlier attempt's best
   6-mode codes at $P=1$, the steady state was computed in floating point (`synergy_check.py`
   Part 3):
   - $Q\approx Q^*$ (e.g. $Q_{12}=0.288$, $Q_{23}=0.327$ at $\lambda=1.5$);
   - $\ell_1=0$, $\ell_2=\ell_3=0.0027$, $\ell_{12}=\ell_{13}=0.0114$, $\ell_{23}=0.0508$;
   - $\rho_{\max}(W_2;W_3)=0.359$.

   These losses equal the cut-set slacks of those codes to all printed digits, as Claim 2(i)
   predicts. The codes buy the forced synergy $\ell_{23}$ by paying losses on $\{2\},\{3\},\{12\},\{13\}$,
   not by cancellation. My reading is that this tradeoff is the gap. That reading is not proved,
   since $\delta(0.36)$ is not computed.

6. **[sketch]** **The same necessary condition for all (nonlinear) feedback codes.**

   For any feedback code define non-Gaussianity gaps
   $\Delta_{S,i}=f_S(Q_i)-[h(Y_i|Y^{i-1},X_{S^c,i})-h(Z)]\ge0$, with $Q_i=E\,\mathrm{Cov}(X_i|Y^{i-1})$.
   The proof of Claim 4 then shows: if $w\cdot R\to w\cdot C^*$, the time averages of
   $\Delta_{1,i}+\ell_{23,i}$ have $\liminf\ge s^*$, while the averages of $\Delta_{S,i}$ and
   $\ell_{S^c,i}$ over the six tight $S$ tend to 0.

   So a code reaching $C^*$ needs per-letter synergy, or a non-Gaussian conditional output, of
   $s^*$ bits per use. Claim 3 says Gaussian codes can only do this by cancellation.

7. **[conjectural]** For nonlinear codes, synergy without cancellation is elementary: e.g. $X_1$
   correlated with a parity of $(M_2,M_3)$ and independent of each one. So $C^*$ is the natural
   target either for a nonlinear scheme beating linear feedback, or for a converse that bounds
   synergy for general codes. I conjecture that $\overline{\mathcal C_{\rm LF}}$ misses $C^*$; I have
   no argument excluding linear codes with $\rho_{\max}\to1$.

8. **[heuristic]** (dead end, documented) Direct local search over *all* $n$-letter linear-feedback
   codes ($n\le12$) converges like $1/n$ and cannot resolve a 0.009-bit question. Details §8.

## Details

### 1. The vertex (`vertex_iv.py`, `vertex_hp.py`)

**Equations.** With $v_S=\mathrm{Var}(X_S|X_{S^c})$ (rational in $a,b,P$), the two equations are
$1+v_{23}=(1+v_2)^2$ and $1+v_{123}=(1+v_{12})(1+v_2)$. After clearing denominators they are
polynomial (generated with sympy).

**Tightness is exact, by construction.**
- $R_2=R_3=f_2=f_3$ (2↔3 symmetry).
- $R_1+R_2=f_{12}=f_{13}$.
- $R_2+R_3=2f_2=f_{23}$.
- $R_1+R_2+R_3=f_{12}+f_2=f_{123}$.

**DB slacks.** The partition slacks are $g_{\rm full}=f_{12}+f_{13}+f_{23}-2f_{123}$,
$g_{2|13}=f_2+f_{13}-f_{123}$ and $g_{1|23}=f_1+f_{23}-f_{123}$. Substituting the identities gives
$g_{\rm full}=g_{2|13}=g_{3|12}=0$ and $g_{1|23}=f_1-C^*_1=s^*$. With the single covariance $Q^*$
(time-sharing weight 1), this places $C^*$ in $\mathcal{DB}_G$.

**What `vertex_iv.py` proves (precision 400 bits).**
1. Krawczyk's operator maps a box of radius $10^{-40}$ around the floating root into its interior,
   so the box contains a unique root.
2. On that box, interval arithmetic gives $Q^*\succ0$ (Sylvester), $s^*>0$ and $1+\alpha>0$.
3. **Stationarity.** Write $\partial_{ab}$ for the derivative with respect to the matrix entry $q_{ab}$,
   with exact sympy formulas evaluated in balls. The conditions are
   $\sum_Sy_S\,\partial_{ab}f_S(Q^*)=0$ for $a\ne b$. In the 2↔3-symmetric reduction they are 2
   equations in $(y_2{=}y_3,\ y_{12}{=}y_{13},\ y_{23},\ y_{123})$.
   - The null vector of each 3-column support is the cross product of the two rows. Exactly two such
     null vectors are strictly positive balls. Because the cross product is exactly orthogonal to the
     exact rows, the exact multipliers are positive and exactly stationary.
   - For the full cone (3 equations, 6 unknowns), the cofactor vectors of the 4-column supports are
     checked in the same way.
4. **Ray checks.** For every ray, $\nu_j=\partial_{jj}g_y>0$. The $6\times6$ Hessian of
   $g_y=\sum y_Sf_S$ satisfies: interval Cholesky of $-H$ succeeds. Hence every symmetric matrix in
   the enclosure, including the exact Hessian, is negative definite. Convex combinations of rays
   inherit $\nu>0$ and negative definiteness.

**Uniqueness (Claim 1(b)).**
- $g_y$ is concave on the PSD cone (the earlier attempt's Claim 4: Schur complements are
  matrix-concave and $\log$ is increasing and concave).
- $\mathrm{diag}(\nu)$ is its gradient at $Q^*$. So $D(Q):=g_y(Q^*)+\sum_j\nu_j(Q_{jj}-P)-g_y(Q)$ is
  convex, $\ge0$, and has a strict local minimum, hence a unique zero, at $Q^*$.
- The LP chain $w\cdot R=\sum_Sy_SR_S\le\sum_Sy_Sf_S(Q_t)=g_y(Q_t)\le w\cdot C^*$ for $R$ in the
  polytope of $Q_t$ then forces $Q_t=Q^*$. Because $y_S>0$ on all six sets, it forces
  $R_S=f_S(Q^*)$ there, i.e. $R=C^*$. Time sharing only averages such $R$.
- Every $\lambda$ strictly inside the symmetric interval is a positive combination of the two
  symmetric rays. Their supports $\{2,3,23,123\}$ and $\{12,13,23,123\}$ cover all six sets (at
  $P\le0.5$ the lower ray is $\{2,3,12,13,23\}$). The same holds for the full cone.

### 2. Loss identities (Claim 2)

**Setup.** As in the earlier attempt's §1, $y=(I-B)^{-1}(\sum_jw_j+z)$, so $\sigma(Y^{i-1})=\sigma(V^{i-1})$
with $V=\sum_jW_j+Z$.

**Per-time inputs.** Given $Y^{i-1}$, $X_{ji}$ equals $W_{ji}$ minus a known quantity. Hence
$Q_i=\mathrm{Cov}(W_{\cdot,i}|V^{i-1})$, which is deterministic.

**Identity (i).** We have
$nf(S)=I(W_S;Y^n|W_{S^c})=\sum_i[h(Y_i|Y^{i-1},W_{S^c})-h(Z)]$, and
$$h(Y_i|Y^{i-1},W_{S^c})=h(Y_i|Y^{i-1},X_{S^c,i})-\ell_{S^c,i}.$$
The first term minus $h(Z)$ is exactly $f_S(Q_i)$ because everything is Gaussian.

**Identity (ii).**
- Fano gives $nR_S(1-\epsilon)-1\le I(M_S;Y^n|M_{S^c})$, and Gaussian maximum entropy (given
  $M_{S^c}$, $Y^n$ is an invertible image of $\sum_Sw_j+Z$) gives $\le nf(S)$.
- $f$ is submodular because the $W_j$ are independent.
- Power: $\sum_iQ_{i,jj}\le\sum_iE X_{ji}^2\le nP$. The surrogate has the original's covariances,
  so its powers are at most the original's.

**Identity (iii).** It combines (i) for $S=12,13,123,1$. By the chain rule it equals
$\frac1nI(W_2;W_3|Y^n)$.

**Check.** `identity_check.py` verifies (i) and (iii) on 40 random codes ($n\le8$). The maximum
error is $1.8\cdot10^{-15}$.

### 3. Synergy lemma (Claim 3)

Fix $L=L_2+L_3$ ($L_j$ linear in $U_j$) attaining the multiple correlation $\rho_{23}$ of
$X_1+Z$ given $(X_2,X_3)$. Let $s_j=\mathrm{sd}(L_j)$,
$c_k=\mathrm{Cov}(L_2,X_k)$ and $d_k=\mathrm{Cov}(L_3,X_k)$. Note $c_2=d_3=0$.

**User 2.**
- **From $\ell_2$:** $\mathrm{Cov}(L_2,X_1+X_3|X_2)=c_1+c_3$, so
  $|c_1+c_3|\le\rho_2s_2\sigma_{A}$, with $\sigma_A^2=N+\mathrm{Var}(X_1+X_3|X_2)$.
- **From $\ell'_{12}$:** $\mathrm{Cov}(L_2,X_3|X_1,X_2)=c_3-\alpha c_1$, so
  $|c_3-\alpha c_1|\le\rho'_{12}s_2\sigma_B$, with $\sigma_B^2=N+\mathrm{Var}(X_3|X_1,X_2)$.
- **Solving** the $2\times2$ system (determinant $1+\alpha$):
  $|c_1|,|c_3|\le s_2e_2$, where
  $e_2=(\max(1,|\alpha|)\rho_2\sigma_A+\rho'_{12}\sigma_B)/|1+\alpha|$.

**User 3.** Likewise $|d_1|,|d_2|\le s_3e_3$ with $\alpha'$. Let $e=\max(e_2,e_3)$.

**Bounding $\mathrm{Var}(L)$.** Let $\beta=\mathrm{Var}(X_{23})^{-1}\mathrm{Cov}(X_{23},X_1)$ and
$\sigma_C^2=N+\mathrm{Var}(X_1|X_{23})$.
- $\mathrm{Cov}(L,X_1|X_{23})=c_1+d_1-\beta_2d_2-\beta_3c_3$, so
  $\mathrm{sd}(L|X_{23})\le(1+|\beta_2|+|\beta_3|)(s_2e_2+s_3e_3)/(\rho_{23}\sigma_C)$.
- $\mathrm{Var}(E[L|X_{23}])\le(s_2e_2+s_3e_3)^2/\lambda_{\min}(\mathrm{Var}X_{23})$.
- Hence $\mathrm{Var}(L_2+L_3)\le\tau(s_2+s_3)^2$ with $\tau=e^2K^2/\rho_{23}^2$ and
  $K^2=(1+|\beta_2|+|\beta_3|)^2/\sigma_C^2+1/\lambda_{\min}(\mathrm{Var}X_{23})$.

**Conclusion.** If $\tau<1$, both $s_j>0$. Writing $r=\mathrm{Corr}(L_2,L_3)$,
$$2s_2s_3(1+r)+(1-\tau)(s_2-s_3)^2\le4\tau s_2s_3,$$
so $1+r\le2\tau$.
- (a): if $e=0$, then $\mathrm{Cov}(L,X_1|X_{23})=0$ for every $L$, so $\ell_{23}=0$.
- $\rho^2\le2\ell$ (nats) gives $e=O(\sqrt{\max\ell})$.
- $I(U_2;U_3)\ge I(L_2;L_3)=-\tfrac12\ln(1-r^2)\ge\tfrac12\ln\frac1{4\tau}$.

**Checks (`synergy_check.py`).**
- Part 1: 20000 random instances (1463 with $\tau<\tfrac12$). No violation of
  $\mathrm{Corr}(L_2,L_3)\le-1+2\tau$; the smallest margin is $2.9\cdot10^{-11}\ge0$.
- Part 2: the cancellation family $U_2=V+D/2$, $U_3=-V+D/2$ with $D$ correlated with the innovation
  of $X_1$. As $\mathrm{Var}V$ goes from $1$ to $10^8$:
  - $\ell_2$ goes from $2.7\cdot10^{-3}$ to $2.8\cdot10^{-11}$;
  - $\ell_{23}=0.2697$ throughout;
  - $1-\rho_{\max}$ goes from $4.4\cdot10^{-2}$ to $4.5\cdot10^{-10}$.

### 4. Separation (Claim 4)

**Setup.** Take $y$ from Claim 1(b) for $w$ ($y_S>0$ on the six tight sets, $\nu>0$). Write
$\mathcal T=\{13,12,3,2,1\}$ for the complements of the tight sets. Claim 2 gives, up to Fano terms
that vanish in the closure,
$$w\cdot R\le\sum_Sy_Sf(S)=\tfrac1n\textstyle\sum_i\big[g_y(Q_i)-\sum_Sy_S\ell_{S^c,i}\big]\le w\cdot C^*-\tfrac1n\sum_i\big[D(Q_i)+y_{\min}\sum_{T\in\mathcal T}\ell_{T,i}\big].$$
The last step uses the supergradient and $\frac1n\sum_iQ_{i,jj}\le P$. So $w\cdot R\ge w\cdot C^*-\eta$
implies $\frac1n\sum_i[D(Q_i)+y_{\min}\sum_{\mathcal T}\ell_{T,i}]\le\eta$.

**Compactness facts.**
- $D$ has compact sublevel sets, since $\nu>0$ and $g_y$ grows logarithmically.
- $Q^*$ is the unique zero of $D$, so $d(r):=\inf_{\|Q-Q^*\|\ge r}D>0$.
- $\sigma^+$, $f_1$ and $\mathrm{tr}\,Q$ are all $\le a+bD$.

**Counting argument.**
1. By Markov's inequality, all but $n\eta/d(r)$ indices have $\|Q_i-Q^*\|<r$.
2. Claim 2(iii) gives $\frac1n\sum_i\ell_{23,i}\ge\frac1n\sum_i(-\sigma(Q_i))\to s^*$ as
   $\eta\to0$ and then $r\to0$ ($\sigma$ is continuous).
3. Since $\ell_{23,i}\le f_1(Q_i)$, a fraction $\theta\approx\tfrac34s^*/f_1(Q^*)>0$ of indices has
   $\ell_{23,i}\ge s^*/4$.
4. All but a fraction $\sqrt\eta/y_{\min}$ of indices have $\sum_{\mathcal T}\ell_{T,i}\le\sqrt\eta$.
5. On the intersection, Claim 3 applies to $(X_i,U_{2},U_{3})$, where $U_j$ is the part of the
   posterior of $W_j$ uncorrelated with $X_{ji}$. The required losses are bounded by
   $\ell'_{12}\le\ell_{12,i}$ and $\ell'_{13}\le\ell_{13,i}$ (chain rule). Its constants are uniform
   near $Q^*$ (continuity, $1+\alpha>0$). So $\rho_{\max}(W_2;W_3|Y^{i-1})\ge1-O(\sqrt\eta)$.

This gives (b). Statement (a) is the contrapositive. For (c), the posterior of a multi-mode code
is the steady-state $K^*\succ0$ on the finitely many mode coordinates, and canonical correlations
between disjoint coordinate blocks of a PD covariance are $<1$.

### 5. Best codes (Claim 5)

`synergy_check.py` Part 3 rebuilds the earlier attempt's 6-mode codes from
`../k3-kramer-vs-db/data/refine.jsonl`. The steady-state covariance is
$\eta\sim\mathcal{CN}(0,M^{-1})$, and the losses are complex conditional-variance ratios.

| $w$ | value | $Q_{12}$, $Q_{23}$ | $\ell_1$ | $\ell_2=\ell_3$ | $\ell_{12}=\ell_{13}$ | $\ell_{23}$ | $\rho_{\max}(W_2;W_3)$ |
|---|---|---|---|---|---|---|---|
| (1,1.1,1.1) | 1.3570368 | 0.29671, 0.31939 | 0 | 0.00010 | 0.01589 | 0.03728 | 0.37678 |
| (1,1.5,1.5) | 1.7019662 | 0.28803, 0.32732 | 0 | 0.00268 | 0.01141 | 0.05077 | 0.35867 |
| (1,2,2) | 2.1375675 | 0.26927, 0.33153 | 0 | 0.01193 | 0.00726 | 0.07609 | 0.35713 |

The cut-set values $w\cdot C^*$ for comparison are 1.3586118, 1.7108242 and 2.1510898. For these
pure multi-mode codes $f$ is modular, so Claim 2(iii) holds with equality:
$\ell_{23}=-\sigma(Q)+\ell_2+\ell_3$.

### 6. General codes (Claim 6)

Write $F(S)=\frac1nI(M_S;Y^n|M_{S^c})$, which is submodular. Then
$F(S)=\frac1n\sum_i[f_S(Q_i)-\Delta_{S,i}-\ell_{S^c,i}]$, and the chain of §4 holds with
$\Delta+\ell$ in place of $\ell$.

What is missing for [proved]:
- the uniqueness/compactness step must be redone with $Q_i=E\,\mathrm{Cov}(X_i|Y^{i-1})$ under the
  cut-set's Jensen step;
- I have not written it out with full care.

### 8. n-letter search (dead end)

`nletter_opt.py` parametrises all length-$n$ linear codes by $K_1,K_2,K_3$:
$f(S)$ from log-dets, and power $=\frac1n\sum_i\mathrm{Var}(W_{ji}|V^{i-1})$, i.e. $B_j$ cancels the
receiver's estimate. It maximises $w\cdot R$ (SLSQP, torch gradients, 4 starts, seed 1, $P=1$).

| $n$ | (1,1,1) | (1,0.5,0.5) | (1,1.5,1.5) |
|---|---|---|---|
| 2 | 1.05755 | 0.77793 | 1.49970 |
| 4 | 1.20314 | 0.81771 | 1.61869 |
| 6 | 1.21917 | 0.83089 | 1.64470 |
| 8 | 1.23323 | 0.83766 | 1.65728 |
| 12 | 1.24418 | 0.84368 | 1.67014 |
| known limit / best | 1.27137 (= $C_{\rm sum}$) | 0.85622 (cut-set = linear) | linear ≥ 1.70197, cut-set 1.71082 |

- **Convergence is about $c/n$.** A two-point $1/n$ extrapolation from $n=8,12$ underestimates the
  known limits by $5\cdot10^{-3}$ (sum rate) and $5\cdot10^{-4}$. For $\lambda=1.5$ it gives
  1.6959, which cannot separate 1.702 from 1.711.
- **Larger $n$ failed.** For $n\ge16$ random starts did not reach feasible points.
- Every finite-$n$ value is a rigorous inner point (super-letter coding). None exceeds the
  multi-mode value.

## Verification

All scripts were run twice: the first time while developing, the second time from a clean shell
after the final edits (outputs below are from the second run).

**`VENV/bin/python vertex_iv.py 0.3 0.5 1 2 3 5 10`**
- All seven $P$ print "CERTIFIED".
- Krawczyk succeeds; $Q^*$ is PD; $s^*>0$ and $1+\alpha>0$.
- Two positive symmetric rays, and 4 (P ≥ 1) or 5 (P ≤ 0.5) full-cone rays, each with
  "stationary: True, nu > 0: True, Hessian ND: True".
- Output in `data/vertex_iv.txt`; runtime a few seconds.

**`VENV/bin/python vertex_hp.py 1`**
- $C^*=(0.39002754641836070439,\ 0.44026556348849316398,\ \cdot)$.
- The slacks of the six tight sets are $\le10^{-50}$ in absolute value; the slack of $\{1\}$ is
  0.066986249.
- DB slacks are $[0,\ 0.06698624874,\ 0,\ 0]$.

**`python3 identity_check.py 40 0`**
- Identity error $1.78\cdot10^{-15}$.
- (iii) error $3.4\cdot10^{-15}$.
- $\min I(W_2;W_3|Y^n)$ over the random codes is $2.7\cdot10^{-4}\ge0$.

**`python3 synergy_check.py 20000 0`**
- Part 1: 0 violations; smallest margin $2.931\cdot10^{-11}$.
- Parts 2 and 3: the tables above.

**n-letter runs.** The command in the code README gives `data/nletter.jsonl`, the table in §8.

**Independent cross-checks.**
- $w\cdot C^*$ reproduces the earlier attempt's independently computed cut-set primal values
  (different code: `cs_cert.py`, SLSQP).
- The losses of Claim 5 reproduce that code family's real cut-set slacks.

**Trust base.**
- Claim 1 relies on python-flint/Arb ball arithmetic.
- It also relies on the correctness of the sympy-generated rational formulas for $v_S$, their
  gradients and their Hessians (`sympy.lambdify` of pure rational expressions evaluated on Arb
  balls).
- The gradient convention was cross-checked against the earlier attempt's closed form
  $\nabla f_S=uu^\top/(2\ln2(1+u^\top Qu))$ through the agreement of the ray values
  ($\lambda=1.0506,\,2.6126$ at $P=1$ from both `vertex_hp.py`, using that closed form, and
  `vertex_iv.py`, using sympy).

Not independently reviewed by a human.

## Dead ends

- **Direct $n$-letter optimisation over all linear codes** (§8). It converges too slowly in $n$
  ($\approx c/n$, with $c\approx0.3$ at $\lambda=1.5$) to decide a 0.009-bit question, and SLSQP
  random starts fail for $n\ge16$. A structured parametrisation (stationary state-space codes) is
  needed instead.
- **Trying to prove $C^*\notin\overline{\mathcal C_{\rm LF}}$ from single-letter constraints.** The
  natural relaxation uses cut-set terms with losses, submodularity (all DB-type constraints,
  including the new Claim 2(iii)), and per-letter Gaussian realisability of
  $(Q_i,\ell_{\cdot,i})$. It **cannot** exclude $C^*$. The configurations of Claim 3(c) lie in the
  closure of the realisable set and give exactly the required losses
  ($\ell_{\mathcal T}\to0$, $\ell_{23}$ arbitrary).
- **Bounding the "dependence stock".** I tried to bound $I(W_2;W_3|Y^{i-1})$ and failed. Its
  increments at $Q\approx Q^*$ are $\approx0$, but it can be built up to any size $T$ in $O(T)$
  initial channel uses, which is $o(n)$. So a stock argument alone gives no contradiction.
- **Bounding $I(W_2;W_3|Y^{i-1})$ instead of $\rho_{\max}$** fails for a different reason. Codes
  with white rate-splitting codewords have $I(W_2;W_3|Y^{i-1})$ growing linearly in $i$, because
  dependence among the past codeword symbols accumulates. That is why Claim 4 is stated with the
  canonical correlation $\rho_{\max}$.

## Novelty check

**Searched (web):**
- "three-user Gaussian multiple access channel feedback capacity region linear feedback cut-set
  bound not achievable";
- "linear feedback codes Gaussian MAC suboptimal capacity region dependence balance synergy
  posterior correlation Kramer Fourier MEC asymmetric rates".

**Hits:** AWKJ (arXiv:1002.1781), Sula–Gastpar–Kramer (arXiv:1811.09525), Belhadj Amor–Steinberg–Wigger
(arXiv:1404.2584), the Boostanpour–Hodtani abstract, and a noisy-feedback two-user MAC paper. None of
them addresses non-symmetric boundary points of the $K=3$ region.

**Re-checked against the earlier attempt and the problem file:**
- the earlier attempt reports the $\lambda>1$ gaps but not that they are a single cut-set vertex,
  nor any obstruction;
- AWKJ and SGK treat the symmetric sum rate only;
- in both, DB constraints enter as relaxations with $X$ in place of $W$; neither uses the
  $I(W_2;W_3|Y^n)\ge0$ constraint with its positive $\ell_{23}$ term.

**Not read in full:** Kramer 2002, Kramer–Gastpar 2006 and Boostanpour–Hodtani 2018 (paywalled).

To my knowledge Claims 1 and 3–4 are new. The loss identities of Claim 2 are routine bookkeeping
(chain rule plus Gaussianity) and may be implicit in AWKJ's Lemmas 1–2. The general
synergy/partial-information-decomposition literature (outside IT feedback) knows that Gaussian
variables realise synergy only through correlation structure. I did not find it applied to feedback
MACs.

## References

**Prior attempts**
- `attempts/gaussian-mac-feedback-linear-optimality/2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`:
  - Claim 1 ($\mathcal{DB}_G$) is used in Claim 1(c);
  - Claim 4 supplies the concavity of $f_S$;
  - Claim 7(iii) supplies the gap data;
  - `code/k3-kramer-vs-db/data/refine.jsonl` supplies the 6-mode codes used in Claim 5.

**Papers**
- E. Ardestanizadeh, M. Wigger, Y.-H. Kim, T. Javidi, "Linear-feedback sum-capacity for Gaussian
  multiple access channels," IEEE Trans. Inf. Theory 58(1), 2012, arXiv:1002.1781 (Def. 1, Lemmas 1–2).
- E. Sula, M. Gastpar, G. Kramer, "Sum-rate capacity for symmetric Gaussian multiple access channels
  with feedback," IEEE Trans. Inf. Theory 66(5), 2020, arXiv:1811.09525.
- G. Kramer, "Feedback strategies for white Gaussian interference networks," IEEE Trans. Inf. Theory
  48(6), 2002.
- L. H. Ozarow, "The capacity of the white Gaussian multiple access channel with feedback," IEEE
  Trans. Inf. Theory 30(4), 1984.
- A. P. Hekstra, F. M. J. Willems, "Dependence balance bounds for single-output two-way channels,"
  IEEE Trans. Inf. Theory 35(1), 1989.
- G. Kramer, M. Gastpar, "Dependence balance and the Gaussian multiaccess channel with feedback,"
  Proc. IEEE ITW 2006.
- S. Belhadj Amor, Y. Steinberg, M. Wigger, "MIMO MAC-BC duality with linear-feedback coding
  schemes," arXiv:1404.2584.
- R. Krawczyk, "Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken," Computing
  4, 1969 (the interval root test used in `vertex_iv.py`).

**Code:** `attempts/gaussian-mac-feedback-linear-optimality/code/k3-nletter-cutset-vertex/` (see its
README).
