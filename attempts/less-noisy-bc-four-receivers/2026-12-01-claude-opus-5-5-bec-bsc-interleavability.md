---
problem: less-noisy-bc-four-receivers
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This file studies the binary-input family $\mathcal F$: $Y_1=\mathrm{BEC}(e_1)$, $Y_2=\mathrm{BEC}(e_2)$,
$Y_3=\mathrm{BSC}(p_3)$, $Y_4=\mathrm{BSC}(p_4)$. These form a less-noisy chain iff
$e_1\le e_2\le 4p_3(1-p_3)$ and $p_3\le p_4<\tfrac12$. It is the simplest family in which the middle
pair $Y_2\succeq Y_3$ is less noisy but not degraded (whenever $e_2>2p_3$).

For this family, membership in Wang–Nair's *interleavable* class (their Theorem 2, which proves
$\mathcal C=\mathcal R_{\rm sup}$) reduces to an explicit problem about measures on $[0,1]$. The results:

1. **A closed-form sufficient threshold (proved).** The chain is interleavable when
   $e_1\le e_1^{\rm cf}(e_2,p_3,p_4)$, so $\mathcal C=\mathcal R_{\rm sup}$ there.
   - This strictly enlarges the explicit solved cases (a)–(c) of the earlier attempt.
   - In particular, the earlier attempt's test chain **A = (BEC .25, BEC .3, BSC .1, BSC .12) is
     already solved.**
2. **A matching necessary condition (proved).** It comes with an exact rational certificate.
   - The prior attempt's chain **A′ = (BEC .3, BEC .34, BSC .1, BSC .105)** and a chain
     **B = (BEC .33, BEC .35, BSC .1, BSC .105)** are provably *not* interleavable.
   - These are, to my knowledge, the first explicit, certified 4-receiver less-noisy chains outside
     every known sufficient class. Wang–Nair's Remark 2 gives only an approximate sketch.
3. **The threshold is exact where a dual certificate holds.** Numerically this covers 88% of the
   non-trivial parameter grid, including every point with $p_3<0.2079$.
4. **A two-letter probe on chain B found no violation** (numerical only). It was run at weights
   where all four rates are positive, and agreed with $2h_{\mathcal S}(W)$ to $10^{-9}$.

The problem itself is not decided.

## Approach

The earlier attempt (`2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md`, Claims 5–6)
showed that every known 4-receiver sufficient condition is Wang–Nair interleavability. Definition 3
of arXiv:1001.1799 asks for virtual receivers $V_1,V_2,V_3$ such that:

- $X\to V_1\to V_2\to V_3$ is a Markov chain;
- $Y_1\succeq V_1\succeq Y_2\succeq V_2\succeq Y_3\succeq V_3\succeq Y_4$ holds in the less-noisy sense.

Two questions follow:

- How far does this class reach inside a natural family?
- Which concrete chains are *genuinely* beyond it, and so are real candidates for a counterexample
  or a new converse?

For binary-input symmetric receivers everything can be computed:

- Less noisy becomes a pointwise inequality between explicit rational functions
  $\varphi(w)=\mathbb E[d^2/(1-d^2w)]$ on $[0,1)$.
- Degradedness implies increasing-convex order of the $|D|$-distribution.
- The BEC endpoints of the chain pin down the atom at $d=1$ and $\mathbb E[d^2]$.

## Claims

Notation for $\mathcal F$: $c_j:=(1-2p_j)^2$, $m:=1-e_2$, $\kappa_3:=c_3/(1-c_3)$, and
$$c_h:=1-\frac{c_4(1-c_3)}{c_3},\qquad d_h:=\sqrt{c_h},\qquad \theta:=\frac{c_4}{c_h}.$$
$$e_1^{\rm cf}:=\begin{cases}e_2,&\theta d_h\le m,\\[2pt] e_2-\dfrac{(\theta d_h-m)^2}{\theta-m},&\theta d_h>m.\end{cases}$$
Assume $0<p_3<p_4<\tfrac12$ and $e_1\le e_2\le 4p_3(1-p_3)$. The case $p_3=p_4$ is already solved by
Claim 3 of the earlier attempt.

1. **[proved]** (BMS reduction.) Let $Y_1,\dots,Y_4$ be binary-input output-symmetric (BMS) channels.
   If the chain is interleavable, it is interleavable with BMS virtual receivers. A BMS channel is
   equivalent to a flagged mixture of BSCs with $|D|$-law $\mu$ on $[0,1]$, where $d=1-2p$. For two
   such channels, the following hold.
   - $A\succeq B$ (less noisy) iff $\varphi_A(w)\ge\varphi_B(w)$ for all $w\in[0,1)$, where
     $\varphi_\mu(w)=\mathbb E_\mu[d^2/(1-d^2w)]$.
   - If $B$ is degraded from $A$, then $G_B\le G_A$ on $[0,1]$, where $G_\mu(\tau)=\mathbb E_\mu[(d-\tau)^+]$.
2. **[proved]** (Necessity, family $\mathcal F$.) If the chain is interleavable, then
   $1-e_1\ \ge\ J^*:=\inf_{\mu_3\in M_3}\Big[m+2\!\int_0^1\!\big(G_{\mu_3}(\tau)-m(1-\tau)\big)^+d\tau\Big]$.
   Here $M_3=\{\mu_3:\ \mathbb E[d^2]\ge c_4,\ \mathbb E[d^2/(1-d^2)]\le\kappa_3\}$.
   Moreover, $J^*\ge L(\tau_0,\lambda,\kappa):=m(1-\tau_0)^2+\lambda c_4-\kappa\kappa_3+\inf_{d\in[0,1)}F(d)$
   for every $\tau_0\in[0,1]$ and $\lambda,\kappa\ge0$, where
   $F(d)=A_{\tau_0}(d)-\lambda d^2+\kappa d^2/(1-d^2)$. Here $A_{\tau_0}(d)=d^2$ for $d<\tau_0$, and
   $2d\tau_0-\tau_0^2$ otherwise.
3. **[proved]** (Sufficiency, closed form.) If $e_1\le e_1^{\rm cf}(e_2,p_3,p_4)$, the chain is
   interleavable, so $\mathcal C(W)=\mathcal R_{\rm sup}(W)$ by Wang–Nair Theorem 2. The explicit
   virtual receivers are given in Details. When $\theta d_h\le 1-e_2$ this holds for *every* $e_1\le e_2$;
   this case contains case (c) $e_2\le 2p_4$ and case (a) $e_2\le 2p_3$.
4. **[proved]** (Second construction, "Option II".) If $e_2>2p_3$ and $e_1\le 4p_3(1-p_3/e_2)$, the
   chain is interleavable, with $V_2=V_3$ chosen as described in Details. Consequences:
   - **Chain A** $=(\tfrac14,\tfrac3{10},\tfrac1{10},\tfrac3{25})$ is interleavable (exact rational
     check). So $\mathcal C=\mathcal R_{\rm sup}$ for the chain used as a test case in the earlier
     attempt.
   - **Chain D** $=(0.29,0.34,0.1,0.105)$ is covered by Claim 3 but by neither Option II nor
     cases (a)–(c).
5. **[proved, computer-assisted, exact rational arithmetic]** Chains **A′** $=(0.30,0.34,0.1,0.105)$ and
   **B** $=(0.33,0.35,0.1,0.105)$ are **not** interleavable.
   - The certificate is rational $(\tau_0,\lambda,\kappa,\delta)$ with $L>1-e_1$ (margins $3.6\cdot10^{-3}$
     and $3.0\cdot10^{-2}$).
   - $F+\delta\ge0$ is proved by exact Bernstein expansion.
   - Consequently they also fall outside the vector-virtual-receiver conditions (a)–(e) of the
     earlier attempt, which its Claim 6 shows are interleavability.
   - No two adjacent receivers in them are mutually less noisy, and $Y_2\to Y_3$, $Y_2\to Y_4$ and
     $Y_1\to Y_3$ are not degraded.
   - To my knowledge they are explicit open instances of the problem. Claim 3 of the earlier attempt
     still settles every weight direction outside the open cone for them.
6. **[proved, computer-assisted]** (Exactness at the certified points.) For $(e_2,p_3,p_4)=(0.34,0.1,0.105)$
   the interleavability threshold in $e_1$ lies in
   $[e_1^{\rm cf},\,1-L]=[0.2963726796\pm3\cdot10^{-11},\ 0.29637278]$.
   For $(0.35,0.1,0.105)$ it lies in $[0.3000902531\pm2\cdot10^{-11},\ 0.30009036]$.
7. **[heuristic]** (Exactness region, numerical.) The *tangent dual* certificate of Claim 2 (choice of
   $\tau_0,\lambda,\kappa$ in Details) is valid on 4270 of the 4842 non-trivial grid points
   ($\theta d_h>m$), including all points with $p_3<0.2079$. Where it is valid,
   "interleavable $\iff e_1\le e_1^{\rm cf}$" holds exactly.
   - Where it fails, the LP threshold is slightly larger than $e_1^{\rm cf}$; for example 0.78661 vs.
     0.78623 at $(0.84,0.3,0.305)$.
   - The non-trivial region is small: 1.6% of the $(p_3,p_4,e_2)$ grid. It needs $p_4$ close to $p_3$
     and $e_2$ close to $4p_3(1-p_3)$.
8. **[heuristic]** (Two-letter probe, chain B.) I used weights $\lambda=(1,\tfrac{67}{65},\lambda_3,\lambda_4)$ in the
   open cone, chosen so that the single-letter optimum has $R_1,R_2,R_3,R_4>0$ for three of the four
   weights. Local optimisation over explicit auxiliaries of sizes $(4,4,4)$ on $W\otimes W$
   (41 starts per weight) never exceeded $2h_{\mathcal S}(W)$ by more than $1.3\cdot10^{-9}$, which
   is the grid error of $h_{\mathcal S}(W)$. It matched $2\times$ the best single-letter tree to
   $10^{-15}$. This is not a certificate of tensorization.

## Details

### Claim 1 (BMS reduction)

*Less noisy for binary input.* By van Dijk's criterion, $Y\succeq Z$ iff $q\mapsto I(X;Y)-I(X;Z)$ is
concave on $[0,1]$. The proof is one line: $I(U;Y)-I(U;Z)=D(p_X)-\sum_u p(u)D(p_{X|u})$ with
$D=I_Y-I_Z$, and every finite mixture is realised by some $U$.

For $q\in(0,1)$, $H(Y|X)$ is linear in $q$, so
$-\ln2\cdot I_Y''(q)=\chi_Y(q):=\sum_y (P_1(y)-P_0(y))^2/P_q(y)$. Hence $Y\succeq Z$ iff
$\chi_Y\ge\chi_Z$ on $(0,1)$; concavity on the closed interval follows by continuity.

For $\mathrm{BSC}(p)$ with $c=(1-2p)^2$ and $t=q*p$, we have $t(1-t)=(1-cw)/4$ where $w:=(1-2q)^2$.
So $\chi=4c/(1-cw)$, and a perfect component ($c=1$) gives $4/(1-w)=1/(q(1-q))$. For a flagged
mixture, $I$ is the weighted sum, so $\chi=4\varphi_\mu(w)$. Two consequences:

- $\mathrm{BEC}(e)$ has $\varphi=(1-e)/(1-w)$.
- The less-noisy order between BMS channels is $\varphi_A\ge\varphi_B$ on $w\in[0,1)$.

*Symmetrisation.* Let $V$ be any binary-input channel and $F\sim$Bern(1/2) be independent. Set
$V':=(F,V(X\oplus F))$. Then:

- $I(U;V')=\tfrac12[I(U;V(X))+I(U;V(X\oplus1))]$. If every $Y_j$ is symmetric, $I(U;Y_j(X\oplus1))=I(U;Y_j(X))$,
  so each relation $V\succeq Y_j$ or $Y_j\succeq V$ passes to $V'$. Apply the hypothesis to the pair
  $(U,X\oplus1)$.
- Applying the same kernel to the second coordinate preserves $X\to V_1'\to V_2'\to V_3'$.
- $V'$ is a flagged mixture of BSCs. The output pair $\{(0,v),(1,v)\}$ has weight
  $\tfrac12(P_V(v|0)+P_V(v|1))$, and within the pair the channel is a BSC with
  $d_v=|P_V(v|0)-P_V(v|1)|/(P_V(v|0)+P_V(v|1))$.

*Degradation.* For $\gamma\ge1$, a BSC component gives
$E_\gamma(P_0\|P_1)=\sum_y(P_0-\gamma P_1)^+=\frac{1+\gamma}2(d-\tau)^+$ with $\tau=\frac{\gamma-1}{\gamma+1}$.
For a flagged mixture this becomes $\frac{1+\gamma}2G_\mu(\tau)$. $E_\gamma$ is an $f$-divergence, so
data processing gives $G_B\le G_A$ whenever $B$ is degraded from $A$. ∎

Two identities used below: $\mathbb E_\mu[d^2]=2\int_0^1G_\mu(\tau)d\tau$, and
$G_\mu(\tau)\ge\mu(\{1\})(1-\tau)$.

### Claim 2 (necessity)

Take BMS $V_1,V_3$ from Claim 1 and write $\mu_1,\mu_3$ for their $|D|$-laws.

- *$V_1\succeq\mathrm{BEC}(e_2)$.* We have $(1-w)\varphi_1(w)=\mathbb E_1[c(1-w)/(1-cw)]$, which is
  nonincreasing in $w$ because $\partial_w\frac{c(1-w)}{1-cw}=\frac{c(c-1)}{(1-cw)^2}\le0$. As
  $w\to1$ it tends to $\mu_1(\{1\})$ by dominated convergence. So $V_1\succeq\mathrm{BEC}(e_2)$ gives
  $\mu_1(\{1\})\ge m$.
- *$\mathrm{BEC}(e_1)\succeq V_1$.* At $w=0$ this gives $\mathbb E_1[d^2]\le1-e_1$.
- *$V_3\succeq\mathrm{BSC}(p_4)$.* At $w=0$: $\mathbb E_3[d^2]\ge c_4$.
- *$\mathrm{BSC}(p_3)\succeq V_3$.* Let $w\uparrow1$ (monotone convergence): $\mathbb E_3[d^2/(1-d^2)]\le\kappa_3$.
- *$V_3$ is degraded from $V_1$* by the Markov chain, so $G_3\le G_1$.

Hence $G_1\ge\max(G_3,m(1-\tau))$, and
$1-e_1\ge \mathbb E_1[d^2]=2\!\int G_1\ge m+2\!\int(G_3-m(1-\tau))^+\ge J^*$.

*Weak duality.* For $0\le\rho\le2$ we have $2x^+\ge\rho x$. Take $\rho=2\cdot1[\tau<\tau_0]$ and use
Fubini:
$2\int(G_3-m(1-\tau))^+\ge \mathbb E_3[A_{\tau_0}(d)]-m(2\tau_0-\tau_0^2)$.
Now add the nonpositive quantities $\lambda(c_4-\mathbb E_3d^2)$ and
$\kappa(\mathbb E_3[d^2/(1-d^2)]-\kappa_3)$. This gives $J\ge m(1-\tau_0)^2+\lambda c_4-\kappa\kappa_3+\mathbb E_3F\ge L$. ∎

The obstruction never uses $V_2$ or $Y_2\succeq V_2\succeq Y_3$. It says that no channel sandwiched in
$[\mathrm{BEC}(e_2),\mathrm{BEC}(e_1)]$ can be degraded to one sandwiched in $[\mathrm{BSC}(p_4),\mathrm{BSC}(p_3)]$.
The atom at $d=1$ forced by the lower BEC costs $\mathbb E[d^2]$.

*Tangent dual (used in Claims 6–7).* Take $\tau_0=(\theta d_h-m)/(\theta-m)$, and solve
$F(d_h)=F'(d_h)=0$ for $(\lambda,\kappa)$. Then complementary slackness gives
$L=m+(\theta-m)\tau_0^2=1-e_1^{\rm cf}$ whenever $\lambda,\kappa\ge0$ and $\min F=0$.

### Claim 3 (sufficiency)

First, the inequalities $c_4<c_3<c_h<1$ and $m\ge c_3$ hold:
- $c_h>c_3$ iff $c_4<c_3$;
- $m\ge c_3$ is $e_2\le4p_3(1-p_3)$.

**$V_3$.** Let $V_3$ be the flagged mixture $\{\mathrm{BSC}$ with $d=d_h$ w.p. $\theta$; useless w.p. $1-\theta\}$.
Then $\varphi_3=c_4/(1-c_hw)$.
- $\varphi_3(1-c_4w)\ge c_4$, since $c_h\ge c_4$.
- $\varphi_3(1-c_3w)\le c_3$: the difference is linear in $w$, nonpositive at $w=0$, and zero at $w=1$
  by the choice of $c_h$.

So $\mathrm{BSC}(p_3)\succeq V_3\succeq\mathrm{BSC}(p_4)$.

**Case $\theta d_h\le m$.** Take $V_1=V_2=Y_2$. To degrade $\mathrm{BEC}(e_2)$ to $V_3$:
- non-erased: output $(\text{hi},X\oplus\mathrm{Bern}(f))$ w.p. $\alpha=\min(1,\theta/m)$, else $(\text{lo},\text{coin})$;
- erased: output $(\text{hi},\text{coin})$ w.p. $(\theta-\alpha m)/e_2$, else $(\text{lo},\text{coin})$;
- choose $f$ so that $\alpha m(1-2f)=\theta d_h$, which is possible because $\theta d_h\le\min(m,\theta)$.

All the less-noisy relations are then immediate.

**Case $\theta d_h>m$.** Here $\theta>m$, and $\tau_0:=(\theta d_h-m)/(\theta-m)\in(0,d_h]$.

- $V_1:=\{$perfect w.p. $m$; BSC with $d=\tau_0$ w.p. $\theta-m$; useless w.p. $1-\theta\}$.
- $V_1\to V_3$: merge the two informative components and forget the sub-flag. The merged $d$ is
  $(m+(\theta-m)\tau_0)/\theta=d_h$.
- $V_2:=$ flagged mixture of $V_1$ (w.p. $s$) and $V_3$ (w.p. $1-s$), with
  $s=(m-c_4)/(m+\beta-c_4)\in(0,1]$ and $\beta=(\theta-m)\tau_0^2$.
- Then $X\to V_1\to V_2\to V_3$ is Markov.

Check each less-noisy relation through $\varphi$:

- *$Y_1\succeq V_1$:* $(1-w)\varphi_1\le m+\beta=1-e_1^{\rm cf}\le1-e_1$.
- *$V_1\succeq Y_2$:* $(1-w)\varphi_1\ge m$.
- *$Y_2\succeq V_2$:* $(1-w)\varphi_2\le s(m+\beta)+(1-s)c_4=m$.
- *$V_2\succeq Y_3$:* we need $\Psi(w):=\varphi_2(w)(1-c_3w)\ge c_3$. Write
  $\Psi=\sum_k b_k f_{a_k}(w)$ with $f_a(w)=(1-c_3w)/(1-aw)$ and
  $(b,a)\in\{(sm,1),(s\beta,\tau_0^2),((1-s)c_4,c_h)\}$, so that $\sum b_k=m$.
  - For $a\ge c_3$, $f_a$ is convex. Bound it below by its tangent at 0, of slope $a-c_3$.
  - For $a<c_3$, $f_a$ is concave. Bound it below by its chord, from 1 to $(1-c_3)/(1-a)$.
  - So $\Psi(w)\ge m+w\,[(1-s)c_4(c_h-c_3)+s m(1-c_3)-s\beta\,\tfrac{c_3-\tau_0^2}{1-\tau_0^2}]$,
    where the last term is present only if $\tau_0^2<c_3$.
  - The bracket is $\ge0$: $\beta\frac{c_3-\tau_0^2}{1-\tau_0^2}\le\beta c_3\le(1-m)c_3\le(1-c_3)m$,
    using $\theta\le1$, $\tau_0\le1$ and $c_3\le m$.
  - Hence $\Psi\ge m\ge c_3$ on $[0,1]$.
- *$Y_3\succeq V_3\succeq Y_4$:* shown above. ∎

### Claim 4

**Option II.** Take
- $V_1=\{$perfect w.p. $1-e_2$; $\mathrm{BSC}(r)$ w.p. $e_2\}$ with $r=p_3/e_2<\tfrac12$;
- $V_2=Y_3$ and $V_3=Y_4$.

Checks:
- $V_1\to\mathrm{BSC}(p_3)$ by forgetting the flag, since the overall crossover is $e_2r=p_3$.
- $V_1\succeq\mathrm{BEC}(e_2)$ from the perfect mass.
- $\mathrm{BEC}(e_1)\succeq V_1$ iff $\mathbb E_1[d^2]=1-4p_3(1-p_3/e_2)\le1-e_1$.

For chain A, $\mathbb E_1[d^2]=11/15\le3/4$, checked exactly in `certify_chains.py` Part 1.

For chain D, Part 3 evaluates $e_1^{\rm cf}=0.2963726796\pm3\cdot10^{-11}>0.29$ in arb ball
arithmetic. The Option-II bound is $0.282353<0.29$, and $e_1>2p_3$ and $e_2>2p_4$, so cases
(a)–(c) do not apply.

### Claim 5

`certify_chains.py` Part 2 proceeds as follows:

1. It computes the float tangent-dual parameters.
2. It rounds them to rationals with denominators $\le10^6$, and fixes $\delta=10^{-7}$.
3. On $[0,\tau_0]$, $F\ge0$ follows from $0\le\lambda\le1$ and $\kappa\ge0$: there
   $F=(1-\lambda)d^2+\kappa d^2/(1-d^2)$.
4. On $[\tau_0,1]$ it multiplies by $1-d^2>0$. This gives the quartic
   $P(d)=(2\tau_0d-\tau_0^2-\lambda d^2+\delta)(1-d^2)+\kappa d^2$, which it proves positive by exact
   Bernstein coefficients with de Casteljau subdivision (10–11 leaves).
5. It compares $L$ with $1-e_1$ in `Fraction`.

The certified values are:

| chain | $\tau_0$ | $\lambda$ | $\kappa$ | $L$ | $1-e_1$ | margin |
|---|---|---|---|---|---|---|
| A′ | 326311/858128 | 160691/187707 | 963/20347 | 0.703627220 | 0.70 | $3.6\cdot10^{-3}$ |
| B | 350450/875817 | 825174/935633 | 44238/931811 | 0.699909647 | 0.67 | $3.0\cdot10^{-2}$ |

### Claim 6
For each of the two triples, $L$ from Claim 5 gives an upper bound $1-L$ on the threshold, and
Claim 3 gives the lower bound $e_1^{\rm cf}$.

### Claim 7 (numerical)

`family_threshold.py` computes the threshold in three ways:

- by the full discretised LP over $(\mu_1,\mu_2,\mu_3)$, which encodes *all* interleaving constraints
  including $V_2$;
- by the reduced LP over $\mu_3$ alone;
- by the closed form.

On the 7 test triples the three agree to $10^{-5}$ wherever the tangent dual is valid. Where it is
invalid, the reduced LP and the full LP agree with each other and exceed $e_1^{\rm cf}$.

The scan covers $p_3\in[0.005,0.495]$ (100 values), $p_4\in(p_3,\tfrac12)$ (100 values) and
$e_2\in(0,4p_3(1-p_3)]$ (30 values). It found:

- 4842 non-trivial points, of which 4270 have a valid tangent dual (88.2%);
- smallest $p_3$ with an invalid dual: 0.2079;
- $e_1^{\rm cf}$ never below the Option-II bound.

The grid LPs are neither inner nor outer bounds in a rigorous sense: the $w$- and $\tau$-grids relax
the problem, and the $d$-grid restricts it.

### Claim 8 (numerical)

`two_letter_chainB.py` does the following.

- **Why the weights are tied.** Both $Y_1$ and $Y_2$ are erasure channels, so single-letter
  $\lambda_1I(X;Y_1|U_2)+\lambda_2I(U_2;Y_2|U_3)$ is linear in $(H(X|U_2),I(U_2;X|U_3))$. Hence
  $R_1,R_2>0$ at the optimum only on the tie $\lambda_2/\lambda_1=(1-e_1)/(1-e_2)=67/65$. Generic
  weights put the optimum on a 3-receiver face; that is a dead end for stress-testing, recorded below.
- **Single letter.** $h_{\mathcal S}(W)$ comes from the nested-envelope formula on a 200 001-point
  grid. A $(2,2,2)$-tree optimiser reproduces it to $\le6\cdot10^{-10}$.
- **Two letter.** On $W\otimes W$ it uses auxiliary sizes $(4,4,4)$ and 41 starts per weight
  (product of the best single-letter tree, 15 perturbations of it, 25 random). The optimiser is
  torch LBFGS in float64, with seed 1.

Results, as $\text{best}_2-2h_{\mathcal S}(W)$:

| weight | $\text{best}_2-2h_{\mathcal S}(W)$ |
|---|---|
| $(1,\tfrac{67}{65},1.5,1.545)$ | $+7.8\cdot10^{-11}$ |
| $(1,\tfrac{67}{65},2.5,2.575)$ | $+1.3\cdot10^{-9}$ |
| $(1,\tfrac{67}{65},1.2,1.236)$ | $+1.3\cdot10^{-12}$ |
| $(1,\tfrac{67}{65},1.1,1.15)$ | $+2.8\cdot10^{-13}$ |

In every case $\text{best}_2-2\cdot\text{tree}_1\in[-1.6\cdot10^{-15},0]$, and the single-letter
optimum has all four rates positive in the first three directions.

## Verification

Each script was run, then re-run from a clean environment
(`env -i HOME=$HOME PATH=/usr/bin:/bin <venv>/python <script>`, working directory
`attempts/less-noisy-bc-four-receivers/code/bec-bsc-interleave/`). Both runs gave identical outputs.

Environment: Python 3.14.3 with numpy 2.5.5, scipy 1.18.1, python-flint 0.9.0 and torch 2.15.0.
To recreate it: `python3 -m venv venv && venv/bin/pip install numpy scipy python-flint torch`.

- `certify_chains.py` (0.1 s): Part 1 prints all `[ok]`. Part 2 prints `CERTIFIED NOT INTERLEAVABLE: True`
  for A′ (margin 3.627e-03) and B (margin 2.991e-02). Part 3 prints `e1 < e1_cf: True` for A and D,
  and `False` for A′ and B.
- `family_threshold.py` (2 s): the table and scan summary quoted in Claim 7.
- `two_letter_chainB.py` (140 s): `max over lam of best2 - 2*h1_env: +1.32e-09`.

Sanity checks:

- The thresholds reproduce the known BEC/BSC orderings ($\mathrm{BSC}(p)$ is degraded from
  $\mathrm{BEC}(e)$ iff $e\le2p$; $\mathrm{BEC}(e)\succeq\mathrm{BSC}(p)$ iff $e\le4p(1-p)$; see
  Nair 2010).
- $\varphi$ is consistent with $\eta_{KL}(\mathrm{BSC})=(1-2p)^2$: compare at $w=0$.
- For chain A the closed form ($0.29994$) agrees with the full LP.

The proofs of Claims 1–4 were checked by hand by the author only. Nobody has reviewed them independently.

## Dead ends

1. **"$V_2$ must be a BSC with $r\le p_3$."** My first construction restricted the BSC component of
   $V_1$ to $r\le p_3$. That gave the false impression that chain A is non-interleavable. The flag can
   be *forgotten*: a mixture with $e_2r\le p_3$ suffices, which is Option II.
2. **Option I alone and Option II alone are each insufficient.**
   - $V_1=V_2=Y_2$ fails for A, since $\theta d_h=0.703>0.7$.
   - Option II fails for D.
   - Only the three-component $V_1$ of Claim 3, together with $V_2$ as a mixture, reaches the
     threshold. A pure Blackwell join $V_2=V_3\vee\mathrm{BSC}(p_3)$ fails, because $V_1$ does not
     dominate $\mathrm{BSC}(p_3)$ when $\theta d_h<d_3$.
3. **Crude endpoint bound for $V_2\succeq Y_3$.** Replacing each $f_a$ by $\min(f_a(0),f_a(1))$ fails
   on 16% of the grid. The tangent/chord bound of Claim 3 is needed.
4. **"Factor-$c$ less noisy" merging.** The idea was to bound $\lambda_3I(U_3;Y_3^n|U_4)\le\lambda_2I(U_3;Y_2^n|U_4)$
   whenever $\lambda_3c\le\lambda_2$, where $I(U;Y_3)\le cI(U;Y_2)$ single-letter. The $n$-letter
   inequality does not follow by the hybrid telescoping: the step
   $cI(U;Y_{31},Y_{22})-I(U;Y_{31},Y_{32})$ leaves $-(1-c)I(U;Y_{31})$. If $Y_3$ is *degraded* from $Y_2$,
   then SDPI tensorization ($\eta$ of a product equals the max) works, but that case is already solved
   by (a). Abandoned.
5. **Stress-testing with generic weights.** For chain B and $\lambda$ off the BEC tie, the
   single-letter optimum always has $R_1=0$ or $R_2=0$ (27 weights tried). The 2-letter test then
   effectively probes a 3-receiver face. Hence the tie weights in Claim 8.
6. **Exactness beyond the tangent dual.** For $p_3\gtrsim0.21$ near $e_2=4p_3(1-p_3)$, the optimal $\mu_3$
   is not $\{0,d_h\}$: the LP support is roughly $\{0.19,0.46\}$ at $(0.84,0.3,0.305)$. So
   $e_1^{\rm cf}$ is only sufficient there. No closed form for the true threshold, and no explicit
   construction above $e_1^{\rm cf}$, was found in that region.

## Novelty check

Sources read:
- Wang–Nair arXiv:1001.1799v2: Definition 3, Lemma 1, Theorem 2 and Remark 2, via its HTML
  rendering; the PDF did not extract.
- The earlier attempt in this directory.

Web searches:
- "interleavable broadcast channel less noisy receivers virtual receivers BEC BSC";
- "less noisy erasure channel comparison strong data processing BEC domination binary symmetric channel degraded".

Hits:
- Nair arXiv:0901.0595 (BEC/BSC thresholds $2p$, $4p(1-p)$);
- Polyanskiy–Wu arXiv:1508.06025 ($\eta_{KL}$ as less-noisy domination by an erasure channel);
- Makur–Polyanskiy arXiv:1609.06877 (comparison of channels);
- arXiv:2401.14214 and arXiv:2504.16726 (quantitative more-capable comparison; BEC/BISO/BSC
  less-noisy sandwich);
- arXiv:1407.5572 (wiretap broadcast channels with BEC/BSC components).

None of them characterizes Wang–Nair interleavability for any family or exhibits a certified
non-interleavable 4-receiver chain. Remark 2 of Wang–Nair only sketches one, with $Y_1,Y_2\approx Z_1$ and
$Y_3,Y_4\approx Z_2$; at exact equality that sketch is solved by the earlier attempt's Claim 3.

The ingredients are standard: van Dijk's concavity criterion, the $\chi$ second derivative, the BMS
$|D|$-representation, and $E_\gamma$ data processing. Claims 2–6 (the closed-form threshold
$e_1^{\rm cf}$, the necessity bound, and the explicit certified chains) are new as far as I could find.
Claim 3 is a corollary of Wang–Nair Theorem 2 together with an explicit construction. It is new
solved instances, not a new converse technique.

## References

- Prior attempt: `2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md`. This file uses its
  Claim 1 (multi-letter form), Claim 3 (cone reduction) and Claims 5–6 (interleavability as the only
  known sufficient class). It corrects the implicit status of its chain A, which is solved, and
  certifies its chain A′ as non-interleavable.
- Z. V. Wang, C. Nair, "The capacity region of a class of broadcast channels with a sequence of less
  noisy receivers," arXiv:1001.1799 (ISIT 2010); C. Nair, Z. V. Wang, IEEE T-IT 57(7):4058–4062, 2011.
- M. van Dijk, "On a special class of broadcast channels with confidential messages," IEEE T-IT
  43(2):712–714, 1997.
- C. Nair, "Capacity regions of two new classes of two-receiver broadcast channels," IEEE T-IT 56(9),
  2010 (arXiv:0901.0595).
- Y. Polyanskiy, Y. Wu, "Strong data-processing inequalities for channels and Bayesian networks,"
  arXiv:1508.06025.
- A. Makur, Y. Polyanskiy, "Comparison of channels: criteria for domination by a symmetric channel,"
  arXiv:1609.06877.
- T. Richardson, R. Urbanke, *Modern Coding Theory*, CUP 2008, Ch. 4 (BMS channels in the $|D|$-domain).
- Code: `code/bec-bsc-interleave/certify_chains.py`, `family_threshold.py`, `two_letter_chainB.py`.
