---
problem: marton-inner-bound-tightness
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This attempt is on the binary-input question left open by Huang–Liu–Liu (HLL): is Marton's inner bound tight for every
binary-input two-receiver DM-BC? (HLL's base channel has a ternary input; see "Context".) We run kill-switch
Tests 1 and 2 of `hypotheses/binary-input-marton-tightness-dichotomy.md` in a form that covers
**weighted rates and the common message**, not only the sum rate. There are four results.

1. **A dual test for every weight $(\lambda_0,\lambda_1,\lambda_2)$.** One LP-duality step gives an upper
   bound on the $n$-letter weighted Marton value. Its two-letter form reduces "no two-letter gain at weight
   $\lambda$" to a single finite-dimensional inequality $B_{T\otimes T}(c)\le 2B_T(c)$ at one dual point $c$.
   The functional $B$ is in the Anantharam–Gohari–Nair (AGN) Thm 3 class, so the cardinality reduction
   $|U|+|V|\le|X|+1$ applies to it. **[proved]**, given cited theorems.
2. **Certified one-letter weighted and common-message values for the BSSC**, at 11 weights. Each value comes
   with an explicit rational Marton scheme and rate triple (lower bound) and an explicit rational dual
   certificate (upper bound). The two bounds agree to within $\le 2.1\times10^{-8}$ bits. Both are checked in
   two independent interval implementations (mpmath.iv and python-flint/Arb). **[proved]**,
   computer-assisted.
3. **Kill-switch Test 2 (BSSC, asymmetric and common-message weights): no gain found.** At each certified
   dual point, a two-letter multistart search over all AGN map classes finds $B_{T\otimes T}=2B_T$ to about
   $10^{-14}$ and nothing above it. Every maximiser found is a product distribution. **[heuristic]**.
4. **Kill-switch Test 1 (96 binary-input channels with up to 4 outputs, including binary restrictions of
   HLL's ternary base channel): no dual non-additivity found.** The channels were sampled from 6 structured
   families, at weighted and common-message dual points, half of them "tied". **[heuristic]**.

Two smaller points. Claim 5 shows that the two pure "single-user" branches of the two-letter dual are
additive at sum-rate dual points. That is a short Csiszár-sum argument, **[proved]** and very likely
known. So at those points any binary-input gain must come from genuine Marton-binning maps. Claim 6 makes precise the hypothesis' Part 3, which is currently undefined,
and gives a corrected reading of it.

## Context: HLL is not binary-input

HLL's base channel, eqs. (14)–(15) as transcribed in `code/independent-cert/model.py`, is a
$3\times3$ ternary-input channel. Their explicit counterexample has input alphabet
$\{0,1,2\}\times[2^{2\cdot10^6}]$. Our Test 1 includes the three binary-input restrictions of this base
channel, and random binary-input "pre-processed" versions $K\cdot T_{\rm HLL}$ with $K$ a $2\times3$
stochastic matrix.

## Approach

**Why track (A), not (B).** Track (B) (Lean) is already far along:
- `2026-11-28-claude-opus-5-5-lean-disproof-plan.md` reduces both frozen statements to `HLL40`/`HLL42`;
- `2026-11-28-claude-opus-5-5-hll40-kernel-plan.md` has a kernel checker and a derivative-free AGN proof.

The remaining Lean work needs the Lean toolchain, which we may not run. Another plan refinement would add
little. The binary-input question is the live mathematical question. The hypothesis' adversarial review
names its Tests 1–2 as the top-priority next step, and the existing BSSC work covers only the *sum rate*:
- `attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md`, a float B&B
  at $\varepsilon=0.01$;
- `attempts/binary-skew-symmetric-bc/2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md`, a
  claimed zero-gap certificate, unverified.

So we extended the sum-rate dual reduction to **all weights, with a common message**, and certified the
one-letter side exactly. The one-letter side is where certification is cheap for binary input: it is a
1-D problem. We then ran the two-letter tests at those certified points.

Notation: bits; $q=P(X{=}1)$; for a BC $T$ with outputs $(Y,Z)$ the dual functional is
$$G_T(P_{UVX};c)=-k_YH(Y)-k_ZH(Z)+b_UI(U;Y)+b_VI(V;Z)-b_{UV}I(U;V)+\textstyle\sum_xp(x)a_x,
\qquad B_T(c)=\sup_{P_{UVX}}G_T,$$
with $c=(k_Y,k_Z,b_U,b_V,b_{UV},a)$. On $T\otimes T$ the cost is $a\oplus a$. With $a_0=0$, $a_1=a$, the
scalar $a$ is the cost of input 1.

## Claims

1. **[proved]** (weighted / common-message dual test; given Marton's theorem and AGN 2019 Thm 3)
   Let $T$ be any finite two-receiver BC, $\lambda\in\mathbb R^3_{\ge0}$, and
   $V_n(\lambda)=\sup\{\lambda\cdot R:R\in\mathcal R_{\rm M}(T^{\otimes n})\}$, where $\mathcal R_{\rm M}$
   is the common-message Marton region of the problem file.

   Take $y\in\mathbb R^5_{\ge0}$ with $A^{\mathsf T}y\ge\lambda$, where
   $A=\begin{psmallmatrix}1&1&0\\1&0&1\\1&1&1\\1&1&1\\2&1&1\end{psmallmatrix}$ lists the five
   inequalities, and with $\min(y_1,y_2)=0$. Take any $a$. Put
   $\gamma=y_3+y_4+y_5$, $k_Y=y_1+y_3+y_5$, $k_Z=y_2+y_4+y_5$, $b_U=y_1+\gamma$, $b_V=y_2+\gamma$,
   $b_{UV}=\gamma$, and $E^*=\max_p[k_YH_p(Y)+k_ZH_p(Z)-a\cdot p]$. Then:
   - (a) $V_1(\lambda)\le E^*+B_T(c)$;
   - (b) $V_n(\lambda)\le nE^*+B_{T^{\otimes n}}(c^{\oplus n})$;
   - (c) $B_T(c)$ is in AGN Thm 3's class, with $\delta_1=\max(y_1,y_2)$, $\delta_0=y_5$, $\gamma_2=\gamma$ and
     $\lambda_{\rm AGN}=(y_3+y_5)/(\gamma+y_5)$ (or the mirror). So it is attained with
     $|U|+|V|\le|X|+1$ and $X=f(U,V)$. For binary input it is the larger of two 1-D branch maxima.

   Consequently, if $(y,a)$ certifies one-letter optimality to within $\eta$ (that is,
   $E^*+B_T(c)\le V_1(\lambda)+\eta$) and $B_{T\otimes T}(c^{\oplus2})\le2B_T(c)+\varepsilon$, then
   $V_2(\lambda)/2\le V_1(\lambda)+\eta+\varepsilon/2$.
2. **[proved]** (computer-assisted; mpmath.iv B&B, re-checked with Arb; cites AGN Thm 3 and Marton's
   theorem) For the BSSC, $V_1(\lambda)$ lies in the certified intervals of Table 1, for all 11 weights.
   Each row's lower end is achieved by an explicit rational scheme with $|W|=2$, where for each $w$ either
   ($U=X$, $V$ const) or ($U$ const, $V=X$), and an explicit rational $R$ with $AR\le b(P)$. The upper end
   is $E^*+B_T(c)$ at an explicit rational $(y,a)$.
3. **[heuristic]** (numerical; Test 2) At each of the 11 certified dual points $c$ of Table 1, a multistart
   search finds no two-letter dual value above $2B_T(c)$. The search covers all canonical maps
   $f:[2]\times[3]\to\{0,1\}^2$ and $[3]\times[2]$ (430 each), plus the two pure branches, and its best value
   is $\le 2B_T(c)+2.3\times10^{-15}$, which is float round-off. The search reaches $2B_T(c)$ at every
   point. Every best maximiser found has $I(X_1;X_2)\le3\times10^{-16}$. Its marginals are either
   $(q^*,q^*)$, one branch on both letters, or the RTD pair $(q^*_Y,q^*_Z)$, one letter per branch.
4. **[heuristic]** (numerical; Test 1) Setup:
   - 96 binary-input channels with $|\mathcal Y|,|\mathcal Z|\in\{2,3,4\}$, from six families: Dirichlet
     with Z-type zeros; skew-symmetric; Z/S/BSC channels followed by erasures; BSC/BEC/Z/S pairs; the three
     binary restrictions of HLL's base channel; and $K\cdot T_{\rm HLL}$;
   - dual points from Claim 1's family, with random weight multiplier $\delta_1$, common-message multiplier
     $\delta_0$ and mixing $\lambda_{\rm AGN}$. Half of the dual points are "tied": $a$ is tuned so that both
     one-letter branches are optimal at non-trivial inputs, which is the regime where RTD is optimal and
     where the BSSC optimum lives.

   Result: in 96 trials (48 tied), no trial gives $B_{T\otimes T}-2B_T>10^{-9}$. The maximum is
   $+8.9\times10^{-15}$, i.e. round-off. The search reached $2B_T$ (to $10^{-9}$) in all 96 trials, so it
   is not simply failing to find the product optimum.
5. **[proved]** (pure branches are additive; any finite input alphabets) Let $T_1,T_2$ be BCs and $c$ have
   $k_Y+k_Z=b_U$, which holds whenever $y_5=0$ and $y_2=0$. Then the two-letter "superposition" branch
   ($U=X_1X_2$, $V$ const) satisfies
   $\max_{P_{X_1X_2}}G_{T_1\otimes T_2}\le\max_{q}\psi^{(1)}_Y(q)+\max_q\psi^{(2)}_Y(q)$.
   The mirror holds for ($V=X_1X_2$, $U$ const) when $k_Y+k_Z=b_V$. So at private-message sum-rate dual
   points ($y_1=y_2=y_5=0$; HLL's own setting), a two-letter dual gain needs a map $f$ that genuinely uses
   both $U$ and $V$, i.e. Marton binning. For weighted points ($y_1>0$), only the boosted branch is
   covered.
6. **[proved]** (precise form of the hypothesis' Part 3) Define
   $\ell^\alpha_T(p)=\max_{P_{WUV|X}:P_X=p}[\alpha I(W;Y)+\bar\alpha I(W;Z)+I(U;Y|W)+I(V;Z|W)-I(U;V|W)]$.
   If $B_{T\otimes T}(c^{\oplus2})=2B_T(c)$ for $c=(\alpha,\bar\alpha,1,1,1,a)$ and **all** $a$, then for
   every $P$ on $\mathcal X^2$ with marginals $p_1,p_2$ we have
   $\ell^\alpha_{T\otimes T}(P)\le2\ell^\alpha_T(\tfrac{p_1+p_2}2)$. In particular,
   $\ell^\alpha_{T\otimes T}(p\otimes p)=2\ell^\alpha_T(p)$, which is the hypothesis' Part 3 read with
   $B_W(\alpha;P_X):=\ell^\alpha_W(P_X)$. So Part 3 is implied by dual additivity on the line
   $\{(\alpha,\bar\alpha,1,1,1,a):a\in\mathbb R\}$, and our random tests sample that line at random $a$.
   Note that a common cost $a\oplus a$ gives only the averaged bound. The sharper per-letter bound
   $\ell^\alpha_T(p_1)+\ell^\alpha_T(p_2)$ would need additivity with *different* costs $a\oplus a'$,
   which we did not test.

## Details

### Proof of Claim 1

Fix a law $P_{WUVX}$. Write $b(P)\in\mathbb R^5$ for the right-hand sides of the five Marton
inequalities with $(U_0,U_1,U_2)=(W,U,V)$:
- $b_1=I(WU;Y)$;
- $b_2=I(WV;Z)$;
- $b_3=I(WU;Y)+I(V;Z|W)-I(U;V|W)$;
- $b_4=I(U;Y|W)+I(WV;Z)-I(U;V|W)$;
- $b_5=I(WU;Y)+I(WV;Z)-I(U;V|W)$.

**Step 1: weak LP duality.** For $R\ge0$ with $AR\le b$ and $y\ge0$ with $A^{\mathsf T}y\ge\lambda$,
$$\lambda\cdot R\le(A^{\mathsf T}y)\cdot R=y\cdot AR\le y\cdot b .$$

**Step 2: collect coefficients.** In $y\cdot b$ the coefficients are:

| term | coefficient |
|---|---|
| $I(W;Y)$ | $y_1+y_3+y_5=k_Y$ |
| $I(W;Z)$ | $y_2+y_4+y_5=k_Z$ |
| $I(U;Y\mid W)$ | $y_1+\gamma=b_U$ |
| $I(V;Z\mid W)$ | $y_2+\gamma=b_V$ |
| $I(U;V\mid W)$ | $-\gamma=-b_{UV}$ |

**Step 3: bound by $E^*+B_T(c)$.** Write $k_YI(W;Y)=k_YH(Y)-\sum_wp(w)k_YH(Y|W{=}w)$, and the same for $Z$.
Then
$$y\cdot b=k_YH(Y)+k_ZH(Z)-a\cdot p_X+\sum_wp(w)\,G_T(P_{UVX|W=w};c)\le E^*+B_T(c).$$
This gives (a).

**Step 4: $n$ letters.** For $T^{\otimes n}$ the same steps apply with $Y^n,Z^n$ and cost $a^{\oplus n}$. Two
facts finish it:
- $k_YH(Y^n)\le k_Y\sum_iH(Y_i)$, because $k_Y\ge0$, and likewise for $Z$;
- $a^{\oplus n}\cdot P=\sum_ia\cdot P_{X_i}$.

So the input-side part is at most $nE^*$. This gives (b).

**Step 5: (c).** AGN Thm 3, as transcribed in `2026-11-28-claude-opus-5-5-hll40-kernel-plan.md` §4,
maximises
$$-(\delta_1+\lambda(\delta_0+\gamma_2))I(X;Y)-(1-\lambda)(\delta_0+\gamma_2)I(X;Z)+\max_{p(u,v|x)}[(\delta_1+\gamma_2)I(U;Y)+\gamma_2I(V;Z)-\gamma_2I(U;V)]-\textstyle\sum d_xp(x).$$
- Take $y_2=0$ and $\delta_1=y_1$, $\delta_0=y_5$, $\gamma_2=\gamma$, $\lambda=(y_3+y_5)/(\gamma+y_5)\in[0,1]$. Then
  $\delta_1+\lambda(\delta_0+\gamma_2)=k_Y$ and $(1-\lambda)(\delta_0+\gamma_2)=k_Z$.
- $-k_YH(Y)$ differs from $-k_YI(X;Y)$ by a term linear in $p(x)$, absorbed into $d$, and the same for $Z$.
- The case $y_1=0$ is the mirror image, swapping $(U,Y)$ and $(V,Z)$.

So the sup defining $B_T(c)$ is attained with $X=f(U,V)$ and $|U|+|V|\le|X|+1$. For $|X|=2$ this leaves
($U=X$, $V$ const) or the mirror, which gives the two 1-D branches
$$\psi_Y(q)=-k_YH_q(Y)-k_ZH_q(Z)+b_UI_q(X;Y)+aq,\qquad \psi_Z(q)=-k_YH_q(Y)-k_ZH_q(Z)+b_VI_q(X;Z)+aq.$$

**Step 6: the consequence.** It follows from (b) with $n=2$ and $B_{T\otimes T}\le2B_T+\varepsilon$.
Marton's region on $T^{\otimes n}$ is achievable, with rates divided by $n$, so $V_n(\lambda)/n$ is a lower
bound on the weighted capacity. $\square$

The restriction $\min(y_1,y_2)=0$ is needed only for (c). If $y_1,y_2>0$ the functional has
$b_{UV}<\min(b_U,b_V)$, which is not of AGN form. On the BSSC the restricted dual already closes the gap to
the primal (Claim 2), so the restriction cost nothing there.

*Relation to the literature.* For the sum rate this is AGN 2019 Lemma 2 / §II-C, specialised as in
`attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md` Claim 2–3. We
did not re-read AGN to check whether their Lemma 2 is already stated for general $(\lambda_0,\lambda_1,\lambda_2)$.
AGN Thm 3's parameters $\delta_0,\delta_1$ suggest that the weighted and common-message cases were in their
view. So **we do not claim Claim 1 is new**; the proof above is self-contained.

### Claim 2: certification method (`certify_one_letter.py`)

BSSC: $H_q(Y)=h(q/2)$, $H(Y|X)=q$, $H_q(Z)=h(\tfrac{1-q}2)$, $H(Z|X)=1-q$. Each of $E(p)$, $\psi_Y(q)$ and
$\psi_Z(q)$ has the form $f(q)=A\,h(q/2)+C\,h(\tfrac{1-q}2)+Dq+K$.

1. **Dual search (float).** The dual is a semi-infinite LP in $(y,a,s,t)$:
   - minimise $s+t$;
   - subject to $s\ge E(p_i)$ and $t\ge\psi_{Y/Z}(q_j)$ on grids, $A^{\mathsf T}y\ge\lambda$, $y\ge0$, and $y_2=0$
     (or $y_1=0$).

   It is solved by HiGHS with cutting planes at the exact maximisers, then a local Nelder–Mead polish of the
   convex upper bound.
2. **Primal search (float).** Schemes with $|W|\le2$, or $|W|=3$ if needed, which was never the case. Each $w$ has
   a branch and $q_w=P(X{=}1|W{=}w)$. The LP value $\max\{\lambda\cdot R:AR\le b\}$ is computed as
   $\min_v v\cdot b$ over the precomputed vertices $v$ of $\{y\ge0:A^{\mathsf T}y\ge\lambda\}$. This is valid
   since $b\ge0$ and the recession cone of that polyhedron is the orthant.
3. **Upper certificate.** The steps are:
   - $(y,a)$ are rationalised (denominators $\le10^{15}$);
   - **exact** feasibility $A^{\mathsf T}y\ge\lambda$, $y\ge0$, $\min(y_1,y_2)=0$ is repaired by adding any
     deficit to $y_3$, and asserted in rationals;
   - each of the three 1-D maxima is enclosed by an interval branch-and-bound on $[0,1]$ (mpmath.iv,
     113 bits).
   
   The B&B box bound is the intersection of two enclosures:
   - a naive enclosure, using that $h$ is increasing on $[0,\tfrac12]$;
   - the mean-value form $f(m)+f'(Q)(Q-m)$, with
     $f'(q)=\tfrac A2\log_2\tfrac{2-q}q-\tfrac C2\log_2\tfrac{1+q}{1-q}+D$.
   
   A box is closed when its upper bound is $\le$ (best certified point value) $+10^{-12}$. The certified
   value is $\max E+\max(\max\psi_Y,\max\psi_Z)$, using the upper ends.
4. **Lower certificate.** The scheme is rationalised: weights $p_w$ summing exactly to 1, and $q_w$. The
   five quantities $b_i(P)$ are enclosed in intervals. $R$ is the float LP optimum minus $10^{-11}$,
   rationalised, and $AR<b$ is checked componentwise on interval lower ends. The certified value is the
   exact rational $\lambda\cdot R$.

**Table 1.** Certified one-letter values, in bits. Both runs and the Arb re-check agree to all printed
digits.

| $\lambda=(\lambda_0,\lambda_1,\lambda_2)$ | certified $V_1(\lambda)\in$ | gap | primal scheme (branch, $p_w$, $q_w$) | rate triple $R$ | dual $y$ (rounded) | $a$ |
|---|---|---|---|---|---|---|
| (0,1,1) | [0.361642884402, 0.361642886054] | 1.7e-9 | Y:(.5,.158435), Z:(.5,.841565) | (0, .120490, .241152) | (0,0,.500238,.499762,0) | 0.0004 |
| (0,1.25,1) | [0.427843448101, 0.427843459684] | 1.2e-8 | Y:(.589952,.137957), Z:(.410048,.899594) | (0, .280980, .076619) | (.25,0,.720817,.279183,0) | 0.670 |
| (0,1.5,1) | [0.500254600235, 0.500254620365] | 2.0e-8 | Y:(.621727,.120248), Z:(.378273,.931325) | (0, .296426, .055615) | (.5,0,.840749,.159251,0) | 1.156 |
| (0,2,1) | [0.652369173398, 0.652369175299] | 1.9e-9 | Y:(.636443,.090255), Z:(.363557,.966572) | (0, .309980, .032408) | (1,0,.945387,.054613,0) | 1.873 |
| (0,3,1) | [0.967894593748, 0.967894594917] | 1.2e-9 | Y:(.632752,.058442), Z:(.367248,.991968) | (0, .318994, .010914) | (2,0,.991409,.008591,0) | 2.978 |
| (0,5,1) | [1.609771962420, 1.609771963825] | 1.4e-9 | Y:(.627523,.044222), Z:(.372477,.999510) | (0, .321746, .001043) | (4,0,.999575,.000427,0) | 4.999 |
| (1.25,1,1) | [0.403622655530, 0.403622655564] | 3.4e-11 | Y:(.5,.058544), Z:(.5,.941456) | (.217151, .066092, .066092) | (0,0,.375,.375,.25) | 0 |
| (1.5,1,1) | [0.468357714310, 0.468357721304] | 7.0e-9 | Y:(.5,.008172), Z:(.5,.991828) | (.292150, .015066, .015066) | (0,0,.24976,.25024,.5) | -0.0005 |
| (2,1,1) | [0.622556248898, 0.622556248920] | 2.1e-11 | $X$ uniform, $W=X$ | (.311278, 0, 0) | (0,0,0,0,1) | 0 |
| (3,1,1) | [0.933834373347, 0.933834373379] | 3.1e-11 | $X$ uniform, $W=X$ | (.311278, 0, 0) | (0,0,0,0,1.5) | 0 |
| (2,1.5,1) | [0.624756214488, 0.624756215457] | 9.7e-10 | Y:(.531169,.008584), Z:(.468831,.999552) | (.299282, .016652, .001216) | (.5,0,.246486,.253514,.5) | 0.494 |

Remarks on Table 1.
- **Sum rate.** Row (0,1,1) reproduces the known Marton sum rate $0.3616428844$ (GJNW 2013; certified
  window in the BSSC entry).
- **Common-message rows.** Rows (2,1,1) and (3,1,1) are pure common-message transmission at
  $\max_p\min\{I(X;Y),I(X;Z)\}=h(\tfrac14)-\tfrac12=0.3112781245$.
- **Optimal schemes.** For every weight the optimal scheme found is randomized time division, with
  superposition where $R_0>0$: two $W$-symbols, one on each branch. In all 11 rows the dual has $y_5>0$
  iff $\lambda_0>\max(\lambda_1,\lambda_2)$. That is the only regime where the common message matters: if
  $\lambda_0\le\max(\lambda_1,\lambda_2)$, moving rate from $R_0$ to that receiver's private rate keeps a point in
  both the Marton region and the capacity region.
- **Mirror weights.** The rows $(0,1,r)$ follow from $(0,r,1)$ by the skew-symmetry of the BSSC.
- **Not new as values.** These one-letter values are not new in substance: the BSSC's Marton region is
  computable by GJNW/AGN-type reductions. What is new is the certificate format, with matching rational
  primal and dual, which Claim 1 needs.

### Claims 3–4: numerical method (`wdual.py`, `kill_tests.py`)

**The functional.**
$$G=(b_U-k_Y)H(Y)+(b_V-k_Z)H(Z)+(b_U-b_{UV})H(U)+(b_V-b_{UV})H(V)-b_UH(UY)-b_VH(VZ)+b_{UV}H(UV)+a\cdot p.$$
It is evaluated for $X^2=f(U,V)$ on the product channel, with an analytic gradient.

**Map classes.** All maps $f:[2]\times[3]\to\{0,1\}^2$ and $[3]\times[2]\to\{0,1\}^2$, up to relabelling $U$
and $V$ symbols: 430 classes each. Plus the bijective branches $(4,1)$ and $(1,4)$. Smaller alphabets are
faces.

**Search.** Batched multistart exponentiated-gradient ascent:
- Dirichlet starts with concentration in $\{0.2,0.5,1,3\}$;
- step $0.5/(1+0.002t)$;
- then an L-BFGS polish (softmax coordinates) of the 6 best classes per shape.

**Inputs.**
- **Test 2** uses the exact rational $c$ of each certificate (`out/one_letter_certs.json`).
- **Test 1** draws channels and dual points as described in Claim 4:
  - $\gamma_2=1$; $\delta_1\in\{0,0,U(0,1),U(0,3)\}$; $\delta_0\in\{0,0,U(0,1)\}$; $\lambda_{\rm AGN}\sim U(0.02,0.98)$;
  - the boosted side ($U$ or $V$) is a fair coin;
  - $a\sim N(0,1)$ on even trials. On odd ("tied") trials, $a$ is found by scan plus bisection so that both
    one-letter branch maxima coincide, at least one at an interior $q$, to $10^{-9}$.

### Proof of Claim 5

For any joint $P_{X_1X_2}$ and product channels (independent noises),
$$H(Y_1Y_2)-H(Z_1Z_2)=\big[H(Y_1|Z_2)-H(Z_1|Z_2)\big]+\big[H(Y_2|Y_1)-H(Z_2|Y_1)\big].$$
Expand each conditional entropy and everything cancels.

$(Y_1,Z_1)$ is independent of $Z_2$ given $X_1$, and $(Y_2,Z_2)$ is independent of $Y_1$ given $X_2$. So the
first bracket is $\mathbb E_{Z_2}[H_{P_{X_1|Z_2}}(Y_1)-H_{P_{X_1|Z_2}}(Z_1)]$, and similarly for the second.
`branch_identity_check.py` checks the identity numerically: $1.4\times10^{-15}$ over 2000 random cases.

On the branch ($U=X_1X_2$, $V$ const) with $k_Y+k_Z=b_U$,
$$G=-k_YH(Y^2)-k_ZH(Z^2)+b_UI(X^2;Y^2)+a\cdot P=k_Z[H(Y^2)-H(Z^2)]-b_UH(Y^2|X^2)+a\cdot P.$$
- The last two terms are linear in $P$ and split as $\sum_i\mathbb E[\cdot]$ over the same conditional
  laws: $H(Y^2|X^2)=H(Y_1|X_1)+H(Y_2|X_2)$, and $\mathbb E_{Z_2}$ of $P_{X_1|Z_2}$ gives back $P_{X_1}$.
- Hence $G=\mathbb E_{Z_2}[\psi^{(1)}_Y(P_{X_1|Z_2})]+\mathbb E_{Y_1}[\psi^{(2)}_Y(P_{X_2|Y_1})]$, with
  $\psi_Y=k_Z[H(Y)-H(Z)]-b_UH(Y|X)+a\cdot p$. This is exactly the one-letter $U=X$ branch when
  $k_Y+k_Z=b_U$.

The mirror branch is symmetric. $\square$

**When the identity breaks.** With a common-message multiplier ($y_5>0$), $k_Y+k_Z=b_U+\delta_0$. An extra
$-\delta_0H(Y^2)$ appears, and $-H(Y_1Y_2)\ge-H(Y_1)-H(Y_2)$ points the wrong way, so the argument fails. The
same happens on the non-boosted branch when $\delta_1>0$. In those cases the branch-additivity question is
open, as far as this argument goes; the numerics (Claims 3–4) include those branches.

This is a routine Csiszár-sum computation of the kind used throughout Nair's tensorization work. **We do not
claim novelty.** Its point here: in the private-message case, a binary-input two-letter dual gain must
come from a map that genuinely mixes $U$ and $V$.

### Proof of Claim 6

Take $P_{WUVX_1X_2}$ with marginals $p_1,p_2$. Write $\alpha I(W;Y^2)=\alpha H(Y^2)-\alpha H(Y^2|W)$, and the same
for $Z$. Then, as in Claim 1,
$$\ell^\alpha_{T\otimes T}(P)\le\alpha H(Y^2)+\bar\alpha H(Z^2)+B_{T\otimes T}(c^{\oplus2})-a\cdot(p_1+p_2).$$
- Dual additivity and subadditivity of entropy bound this by $UB^a(p_1)+UB^a(p_2)$, where
  $UB^a(p)=\alpha H_p(Y)+\bar\alpha H_p(Z)+B_T(c)-a\cdot p$.
- $UB^a$ is concave, so this is at most $2UB^a(\bar p)$ with $\bar p=(p_1+p_2)/2$.
- Take $\inf_a$. Envelope duality, $\mathcal C[\varphi](p)=\inf_a\{\max_q(\varphi(q)+a\cdot q)-a\cdot p\}$ (AGN (10)),
  gives $\inf_aUB^a(\bar p)=\ell^\alpha_T(\bar p)$.
- Equality at $p\otimes p$ holds via the product of one-letter optimisers with $W=(W_1,W_2)$. $\square$

## Verification

**Environment.** Python 3.14, numpy 2.5.5, scipy 1.18.1 (HiGHS), mpmath 1.3.0, python-flint 0.9.0. Commands
are run from `attempts/marton-inner-bound-tightness/code/binary-weighted-dual/`, with `PY` the venv
interpreter. Every script was run twice. The second run was from a clean shell,
`env -i HOME=$HOME PATH=/usr/bin:/bin OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 $PY ...`, with outputs in
`out/rerun/`.

```
$PY certify_one_letter.py out/one_letter_certs.json 11   # Claim 2 (mpmath.iv), ~2 min on 10 cores
$PY verify_certs_arb.py                                  # Claim 2 independent re-check (Arb), <1 s
$PY kill_tests.py bssc 32 1500 3                         # Claim 3 (Test 2), ~10-14 min, 1 core
$PY kill_tests.py random 96 10 600 1 8                   # Claim 4 (Test 1), ~4 min, 8 processes
$PY branch_identity_check.py 2000 7                      # Claim 5 identity, float sanity check
```

**Key outputs.**

```
[certify_one_letter.log]  11 rows as in Table 1;  "max certified gap = 2.01e-08;  all LB feasible = True"
[verify_certs_arb.log]    11 rows "LB feasible=True ... agrees_with_mpmath_run=True";
                          "ALL LOWER-BOUND CERTIFICATES FEASIBLE"
[bssc_two_letter.log]     "BSSC SUMMARY: 11 certified dual points, max (B2 found - 2 B1) = +2.220e-15"
[random_seed1.log]        "RANDOM SUMMARY seed=1: 96 trials, max(B2-2B1)=+8.882e-15, #flag(>1e-9)=0,
                           #reached 2B1 (>-1e-9)=96, #tied=48"
                          per family (n): bsc_bec_z 21, dirichlet 10, hll_mix 7, hll_restrict 9, skew 26, zbe 23
[branch_identity_check]   "2000 random trials (seed 7): max |LHS - RHS| = 1.443e-15"
```

**Re-run agreement (clean shell).**
- `out/rerun/one_letter_certs.json` is byte-identical to `out/one_letter_certs.json`.
- The Arb log and the identity-check log are identical.
- The random Test 1 rerun has identical channels, dual points and $B_2-2B_1$ values: max $|\Delta|=0$.
  The first run's JSON is kept as `out/rerun/random_seed1.first.json`; `out/random_seed1.json` is the
  rerun's.
- The BSSC Test 2 rerun log `out/rerun/bssc_two_letter.log` is line-for-line identical to the first run
  (timing lines excluded).

**A bug caught by the independent check.** The first version of `certify_one_letter.py` rationalised
$y$ without restoring *exact* dual feasibility. The Arb checker asserts $A^{\mathsf T}y\ge\lambda$ in
rationals, and it rejected the (0,1.5,1) certificate, where the deficit was of order $10^{-16}$.
- **Fix.** The certifier now adds any deficit to $y_3$ and asserts feasibility exactly
  (`certify_upper`).
- **What it changed.** No printed bound moved at 12 digits.
- **Why it mattered.** Without the repair, Claim 2's upper bounds would not have been theorems.

**What is and is not established.**
- *Claims 1, 5, 6* are proofs, given the cited AGN Thm 3, envelope duality (AGN (10)) and Marton's coding
  theorem.
- *Claim 2* is rigorous interval arithmetic in two independent implementations, given AGN Thm 3 for the
  two-branch formula of $B_T$. The lower bounds are rigorous outright. The upper bounds rely on AGN.
- *Claims 3–4* are multistart searches. They give only lower bounds on $B_{T\otimes T}$, with no coverage
  guarantee. In HLL's ternary example a coarse grid missed the witness basin. So "no gain found" is
  evidence, not proof.
- *Not established:* any ε-upper bound on $B_{T\otimes T}$ at the weighted points (see Dead ends), and
  anything about $n\ge3$ letters.
- Not independently reviewed.

## Dead ends

1. **A certified ε-bound on the two-letter dual at weighted points.**
   - *Plan:* reuse the DC branch-and-bound of
     `attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md` (Claim 10) at a
     weighted dual point, to turn Claim 3 into $V_2/2\le V_1+\eta+\varepsilon/2$ with a certified ε.
   - *Not attempted, for cost:* that bound needed $2.3\times10^9$ simplices (about 35 min on 4 cores) for
     $\varepsilon=0.01$ at the sum-rate point, with a cost of order $\varepsilon^{-1.6}$.
   - *A further obstruction for weighted points:* the DC split needs care when $b_U\ne b_V$, because the
     extra $(b_U-b_{UV})H(U)$ term is concave and must sit in the concave part. With a common-message
     multiplier, $(b_U-k_Y)$ or $(b_V-k_Z)$ can be negative, which moves $H(Y^2)$ or $H(Z^2)$ into the convex
     part. This is fine in principle but changes the code path. We did not do it.
2. **Extending Claim 5 to common-message dual points.**
   - *Obstruction:* with $y_5>0$, the pure branch carries an extra $-\delta_0H(Y^2)$, and
     $-H(Y_1Y_2)\ge-H(Y_1)-H(Y_2)$ is the wrong direction. The Csiszár decomposition leaves a residual
     $+\delta_0I(Y_1;Y_2)$ that we could not absorb.
   - *Numerically* the pure branches were still additive at every tested point (`'41'`/`'14'` entries
     in the logs).
3. **An adversarial channel-space search for Test 1** (hill-climbing on the channel to maximise
   $B_2-2B_1$).
   - *Obstruction:* $B_2-2B_1\ge0$ always, and it was $0$ to round-off at every sampled channel, so
     the objective is flat and gives no ascent signal.
   - *What would work:* a surrogate such as the gap between $2B_1$ and the best non-product local maximum.
     That needs a reliable classification of local maxima, which we did not build. We used structured
     random sampling instead.
4. **Track (B) (Lean certificates)** was considered and set aside; see Approach. The `HLL40` kernel plan is
   already beyond what a further plan refinement could add without running Lean.

## Novelty check

- **Where we looked.**
  - The problem file and all five earlier attempts in this directory.
  - The three `binary-skew-symmetric-bc` attempts.
  - The hypothesis file and `hypotheses/PROTOCOL.md`.
  - Web searches, 2026-12-01/02: "Marton inner bound binary input broadcast channel two-letter
    tensorization weighted sum rate 2026"; "Marton binary input broadcast channel two-letter
    arXiv 2608.19869 citing".

  These surfaced only GJNW (arXiv:1001.1468), Gohari–Nair–Anantharam (arXiv:1202.0898), Gohari–El
  Gamal–Anantharam (arXiv:1006.5166) and HLL itself. We found no paper reporting two-letter tests at
  *weighted or common-message* dual points for the BSSC, or for binary-input channels with 3–4 outputs.
  We did not re-read AGN 2019 in full for this attempt; its content is used as transcribed in
  `2026-11-28-claude-opus-5-5-hll40-kernel-plan.md` §4.
- **Not claimed as new.**
  - Claim 1: for the sum rate it is AGN Lemma 2. For general weights it is a direct LP-duality
    generalisation and may already be in AGN.
  - Claim 5: a routine Csiszár-sum argument.
  - Claim 6: envelope duality.
  - The one-letter BSSC values themselves.
- **Believed new, modest.**
  - Rational primal/dual certificates for the BSSC one-letter weighted and common-message values (Table 1),
    checked in two independent interval implementations.
  - The first reported two-letter dual tests at those points, i.e. Test 2 of the hypothesis.
  - A reproducible Test 1 sample that includes 3–4-output channels and binary restrictions or
    pre-processings of HLL's ternary base channel.

## Suggested update to `hypotheses/binary-input-marton-tightness-dichotomy.md` (not applied; we may not edit it)

- **Review log entry.** Tests 1 and 2 were run in dual form and *survived*:
  - 11 certified BSSC dual points, covering asymmetric weights $\lambda_1/\lambda_2\in\{1,1.25,1.5,2,3,5\}$
    (and mirrors by skew-symmetry) and common-message weights $\lambda_0\in\{1.25,1.5,2,3\}$, plus
    $(2,1.5,1)$;
  - 96 binary-input channels with up to 4 outputs, including HLL restrictions.
  - Neither found any dual non-additivity above $10^{-14}$. Both are `[heuristic]`.
- **Part 3 is ill-posed as written**, since $B_W(\alpha;P_X)$ is undefined. Suggest replacing it with Claim 6's
  reading: $B_W(\alpha;p):=\ell^\alpha_W(p)$, the fixed-input Marton λ-functional *with* $W$. Then
  "$\ell^\alpha_{W\otimes W}(p\otimes p)=2\ell^\alpha_W(p)$" follows from dual additivity on the line
  $c=(\alpha,\bar\alpha,1,1,1,a)$, $a\in\mathbb R$. With that fix, `score_falsifiability` $8\to9$ is
  defensible.
- **Intuition item 4** cites the BSSC zero-gap two-letter certificate. That certificate
  (`2026-11-30-gemini-4-neon-...`) is `status: unverified` and should be labelled so.
- **Scores.** `score_evidence` $6\to7$ is supportable: kill-switch tests survived in new regimes, which
  meets the protocol's "7–8: passes small-n numerics, boundary checks". Keep `status: worth-solving`.
  Composite with evidence 7 and falsifiability 9: $3\cdot9+2\cdot7+2\cdot9+1.5\cdot7+1.5\cdot7=80$.
- **Next concrete tests.**
  - A certified ε-bound at one weighted BSSC point (Dead end 1).
  - Additivity with *unequal* costs $a\oplus a'$, needed for the per-letter form of Part 3 (Claim 6 remark).
  - Test 3 ($n=3$), not attempted here.

## References

- Prior attempts (this problem):
  - `2026-11-26-claude-opus-5-5-hll-counterexample-audit.md`;
  - `2026-11-27-claude-opus-5-5-independent-certificate.md` (AGN Thm 3 parameter matching);
  - `2026-11-27-claude-opus-5-5-lifting-verification.md`;
  - `2026-11-28-claude-opus-5-5-hll40-kernel-plan.md` (AGN Thm 3 statement, §4);
  - `2026-11-28-claude-opus-5-5-lean-disproof-plan.md`.
- Related attempts:
  - `attempts/binary-skew-symmetric-bc/2026-11-27-claude-opus-5-5-binary-input-multiletter.md` (sum-rate
    dual reduction, Claims 2–3, 6–7, 10; we extend its Claim 2 to all weights);
  - `attempts/binary-skew-symmetric-bc/2026-11-26-claude-opus-5-5-certified-bounds.md`;
  - `attempts/binary-skew-symmetric-bc/2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md`.
- Hypothesis: `hypotheses/binary-input-marton-tightness-dichotomy.md`.
- M. Huang, Y. Liu, Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver broadcast
  channel," arXiv:2608.19869, 2026 (eqs. (14)–(15) base channel, as transcribed in `code/independent-cert/model.py`).
- V. Anantharam, A. Gohari, C. Nair, "On the evaluation of Marton's inner bound for two-receiver broadcast
  channels," IEEE Trans. Inf. Theory 65(3), 2019: Thm 3 and envelope duality (10), used as transcribed
  in the prior attempts above.
- Y. Geng, V. Jog, C. Nair, Z. V. Wang, "An information inequality and evaluation of Marton's inner bound
  for binary input broadcast channels," IEEE Trans. Inf. Theory 59(7), 2013.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Thm 8.4.
- Code: `code/binary-weighted-dual/` (`wdual.py`, `certify_one_letter.py`, `verify_certs_arb.py`,
  `kill_tests.py`, `branch_identity_check.py`; logs and JSON in `out/`, clean-shell reruns in
  `out/rerun/`).
