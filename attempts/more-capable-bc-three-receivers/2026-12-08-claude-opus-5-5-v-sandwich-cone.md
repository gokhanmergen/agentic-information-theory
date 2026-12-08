---
problem: more-capable-bc-three-receivers
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The problem is not resolved. This file adds one converse and applies it to the standard
example $W_B=(X,\mathrm{BEC}(9/20),\mathrm{BSC}(11/100))$.

- **The converse.** The rate-transfer converse of `2026-12-03-codex-wave-more-capable.md`
  (Claim 1) offered two fixed comparison channels, $Y_3$ or $Y_2$. It holds with **any virtual
  channel $V$ that is less noisy than $Y_3$**, and the penalty is
  $d_V(t)=\max_p[tJ_1-J_V]+\max_p[J_V-J_2]$. The best $V$ can be strictly better than both
  fixed choices.
- **What it gives on $W_B$.** Earlier results leave every open-cone direction with
  $\alpha_1/\alpha_2<11/20$ unsettled except $\max(\alpha_1,\alpha_3)\le\frac{11}{20}\alpha_2$.
  With $V=$ "noiseless with probability $27/80$, else $\mathrm{BSC}(9/50)$", the new converse
  gives the exact value
  $$C_\alpha(W_B)=h_{23}(\alpha_2,\alpha_3)\qquad\text{whenever }0<\alpha_1\le\tfrac{27}{80}\alpha_2,$$
  for every $\alpha_3$. For example, $C_{(t,1,1)}(W_B)=11/20$ for all $t\le 27/80$.
- **Comparison with earlier bounds.** Intersecting all outer bounds recorded earlier gives at
  least $0.5533$ at $(1/3,1,1)$.
- **Verification.** The finite part (two entropy inequalities and one less-noisy certificate)
  is checked in Lean 4.
- **Limit of the method.** Over all binary-input symmetric $V$, the best exact constant for
  $W_B$ is about $0.3429$ (LP). The sliver $0.343\lesssim\alpha_1/\alpha_2<0.55$ stays open.

## Approach

The strongest open threads were the two codex exact cones:
- the rate-transfer cone $\alpha_1\le\kappa\alpha_2$ (codex-wave Claim 1);
- the erasure-middle cone $\alpha_2\le\alpha_1/\tau\le\alpha_3$ (codex-attack Claim 4).

On $W_B$, the example used by Nair–Xia and by the gemini attempt (Claims 7–8), the first is
empty:
- $\kappa_{13}=\inf_p J_3/J_1=0$, because a BSC against the noiseless channel fails the
  support test of codex-wave Claim 2;
- $Y_2=\mathrm{BEC}$ is not less noisy than $Y_3=\mathrm{BSC}$, so the $Y_2$ option is not
  available.

In the rate-transfer proof, the step $I(M_3;Y_3^n|M_2)\to I(M_3;\cdot\,|M_2)$ needs only
*some* output that is less noisy than $Y_3$. The step back to $Y_2$ then costs only a
one-letter more-capable comparison. So a virtual channel placed between them, close to $Y_2$
in profile but still less noisy than $Y_3$, can make the penalty vanish.

I also checked the sibling idea from `less-noisy-bc-four-receivers/2026-12-08-…-open-bms-instance.md`,
the proportional-profile cancellation. It uses less-noisy *history* replacement at every link
(see Dead ends). The virtual-channel sandwich is what transfers.

## Claims

Notation:
- $J_j(p)=I_p(X;Y_j)$, and $J_V$ is the profile of a finite channel $V$ on $\mathcal X$.
- $h_{23}$ is the support function of the two-receiver region $\mathcal C(Y_2,Y_3)$
  (El Gamal 1979).
- $C_2=\max_pJ_2$.

1. **[proved]** *(V-sandwich rate transfer.)* Take any 3-receiver more-capable chain, any
   $t\in[0,1]$, and any finite channel $V$ with $V\succeq_{\rm ln}Y_3$. Put
   $d_V(t)=\max_p[tJ_1-J_V]+\max_p[J_V-J_2]$.
   - Every achievable triple satisfies $([tR_1+R_2-d_V(t)]_+,R_3)\in\mathcal C(Y_2,Y_3)$, and
     in particular $tR_1+R_2+R_3\le C_2+d_V(t)$.
   - For $0<\alpha_1\le\alpha_2$ and $t=\alpha_1/\alpha_2$:
     $h_{23}(\alpha_2,\alpha_3)\le C_\alpha\le h_{23}(\alpha_2,\alpha_3)+\alpha_2 d_V(t)$.
   - **Exact cone.** If moreover $Y_2\succeq_{\rm mc}V$, then $C_\alpha=h_{23}(\alpha_2,\alpha_3)$
     for all $0<\alpha_1\le\kappa_V\alpha_2$, where $\kappa_V=\inf_pJ_V/J_1$.
   - $V=Y_3$ recovers codex-wave Claim 1 with $d=\Delta_3$. $V=Y_2$, allowed when
     $Y_2\succeq_{\rm ln}Y_3$, recovers it with $d=\Delta_2$.
2. **[proved]** *(EBSC virtual channels.)* For binary input, let $\mathrm{EBSC}(a,r)$ output
   $X$ with probability $a$ and $\mathrm{BSC}(r)$ of $X$ otherwise, with the flag observed. Put
   $u_r=(1-2r)^2$ and $0<r,p<\tfrac12$. Then:
   - (i) $\mathrm{EBSC}(a,r)\succeq_{\rm ln}\mathrm{BSC}(p)$ iff $a+(1-a)u_r\ge u_p$;
   - (ii) $\mathrm{BEC}(e)\succeq_{\rm mc}\mathrm{EBSC}(a,r)$ iff $a+(1-a)(1-h(r))\le1-e$;
   - (iii) $\inf_pJ_{\rm EBSC}/J_X=a$, where $J_X=h$ is the noiseless profile.
3. **[proved; finite part Lean-checked]** *(New exact cone on $W_B$.)* $V=\mathrm{EBSC}(27/80,9/50)$
   satisfies $V\succeq_{\rm ln}\mathrm{BSC}(11/100)$ and $\mathrm{BEC}(9/20)\succeq_{\rm mc}V$.
   Hence for all $\alpha_3>0$ and $0<\alpha_1\le\frac{27}{80}\alpha_2$,
   $C_\alpha(W_B)=h_{23}(\alpha_2,\alpha_3)$. Two special cases:
   - $C_\alpha(W_B)=\frac{11}{20}\alpha_2$ when also $\alpha_3\le\alpha_2$;
   - $C_{(t,1,1)}(W_B)=\frac{11}{20}$ for $0<t\le\frac{27}{80}$.
4. **[numerical]** *(Novelty on $W_B$.)* Take the intersection of every outer bound for $W_B$
   recorded in earlier attempts:
   - the three pairwise merges;
   - the erasure-middle (Shearer) bound;
   - the residual-MGL bound;
   - the $V=Y_3$ rate-transfer penalty.

   It allows $tR_1+R_2+R_3$ up to $0.5505$, $0.5520$, $0.5533$ and $0.5535$ at
   $t=0.25,\,0.30,\,1/3,\,27/80$. Claim 3 gives exactly $0.55$, so it is strictly stronger
   there.
5. **[numerical]** *(Limit of Claim 1 on $W_B$.)* An LP over discretised binary-input symmetric
   $V$ gives the best exact constant $\kappa^*\approx0.3429$. It is attained by an EBSC with
   $r\approx0.182$, so Claim 3's $27/80=0.3375$ is near-optimal. The best penalty $d^*(t)$ is:

   | $t$ | 0.40 | 0.45 | 0.50 | 0.55 |
   |---|---|---|---|---|
   | $d^*(t)$ | $1.3\cdot10^{-6}$ | $4.5\cdot10^{-4}$ | $4.7\cdot10^{-3}$ | $1.9\cdot10^{-2}$ |
   | $\Delta_3(t)$ with $V=Y_3$ | $0.011$ | $0.022$ | $0.038$ | $0.063$ |

   For $t\le0.36$, $d^*(t)$ is below solver tolerance. Consequences:
   - **Gemini Claim 8's point $(1/2,1,51/50)$.** Here $h_{23}(1,51/50)\approx0.55787$ by a
     symmetric-auxiliary scan, so $C_\alpha\in[0.5579,\ h_{23}+0.0047]$.
   - **The diagonal $(t,1,1)$.** $C$ lies in $[0.55,\,0.55+1.3\cdot10^{-6}]$ for $t\le0.40$.
     Superposition to receivers 1 and 3 first beats $0.55$ only at $t\approx0.527$.
6. **[conjectural]** On $W_B$, $C_{(t,1,1)}=\max\{11/20,\,h_{13}(t,1)\}$ for all
   $t\in(0,11/20]$. The bound is tight up to $t\approx0.40$ to $10^{-6}$. The threshold where
   it would switch is $t_0\approx0.527$.

## Details

### Claim 1
Fix a deterministic code with vanishing joint error. Fano terms $o(n)$ are suppressed. By
independence of the messages:
- $nR_1\le I(X^n;Y_1^n|M_2,M_3)$;
- $nR_2\le I(M_2;Y_2^n)$;
- $nR_3\le I(M_3;Y_3^n|M_2)$.

Let $V^n$ be the output of $V$ applied memorylessly to $X^n$. The tool is the scaled
comparison from codex-wave eq. (3): if $sJ_A-J_B\le c$ for all $p$, then
$sI(X^n;A^n|D)\le I(X^n;B^n|D)+nc$ for every $D$ that is a function of the messages. I
re-derived it via independent erasure (Han/submodularity) and a coordinate-by-coordinate
hybrid. Then:

$$
\begin{aligned}
n(tR_1+R_2+R_3)
&\le tI(X^n;Y_1^n|M_2M_3)+I(M_2;Y_2^n)+I(M_3;V^n|M_2) &&(V\succeq_{\rm ln}Y_3,\ \text{multi-letter, given }M_2)\\
&= I(M_2;Y_2^n)+I(X^n;V^n|M_2)+\bigl[tI(X^n;Y_1^n|M_2M_3)-I(X^n;V^n|M_2M_3)\bigr]\\
&\le I(M_2;Y_2^n)+I(X^n;Y_2^n|M_2)+n\max_p(J_V-J_2)+n\max_p(tJ_1-J_V)\\
&= I(X^n;Y_2^n)+n\,d_V(t).
\end{aligned}
$$

The equality uses $M_3\to X^n\to V^n$ given $M_2$. The two penalties are eq. (3) applied with
$D=M_2$, $s=1$, and with $D=(M_2,M_3)$, $s=t$.

This replaces codex-wave (5). Their (4) needs only $d\ge\Delta_2(t)$, which holds because
$tJ_1-J_2\le(tJ_1-J_V)+(J_V-J_2)$ pointwise. Their single-letterization, with Csiszár sum,
uniform time index and the pentagon argument, then goes through verbatim. It gives
$([r-d_V]_+,R_3)\in\mathcal C(Y_2,Y_3)$ with $r=tR_1+R_2$.

The weighted bound follows from $\alpha\cdot R=\alpha_2 r+\alpha_3R_3$ and
$r\le[r-d]_++d$. The lower bound comes from setting $R_1=0$. If $J_V\le J_2$ and
$t\le\kappa_V$, both maxima are $\le0$, and they equal $0$ at point masses, so $d_V=0$. ∎

### Claim 2
Write $s\in[-1,1]$ for the input bias. A BSC with reliability $\sigma$ has
$\partial_s^2J=-\sigma^2/(\ln2\,(1-\sigma^2s^2))$, and the noiseless channel is $\sigma=1$.
Less noisy is equivalent to concavity of the profile difference (van Dijk), and concavity in
$s$ is the same as concavity in $p$. So (i) is equivalent to $G(x)\ge0$ on $[0,1)$, where

$$
G(x)=\frac{a}{1-x}+\frac{(1-a)u_r}{1-u_rx}-\frac{u_p}{1-u_px}.
$$

Over the common denominator, the numerator $Q(x)$ has $x^2$-coefficient
$au_ru_p+(1-a)u_ru_p-u_pu_r=0$. So **$Q$ is affine**, with $Q(1)=a(1-u_r)(1-u_p)\ge0$ and
$Q(0)=a+(1-a)u_r-u_p$. Hence $Q\ge0$ on $[0,1]$ iff $Q(0)\ge0$.

For (ii) and (iii), let $\rho(s)=J_r(s)/J_X(s)$, the ratio of a BSC profile to the noiseless
one. It is nonincreasing in $|s|$:
- both profiles vanish at $|s|=1$;
- the ratio of their $s$-derivatives is $\sigma\operatorname{atanh}(\sigma v)/\operatorname{atanh}(v)$.
  This is a weighted mean of $\sigma^{2k+2}$, which decreases in $k$, with weights
  $v^{2k+1}/(2k+1)$ that shift to larger $k$ as $v$ grows. So it is decreasing;
- the tail-integral (monotone l'Hôpital) argument of codex-wave Claim 3 then applies with
  $s_a=1$.

Consequences:
- **(ii).** $J_{\rm EBSC}/J_X=a+(1-a)\rho$, which is at most its value at the uniform input,
  $a+(1-a)(1-h(r))$. Comparing with $\mathrm{BEC}(e)$, whose ratio is the constant $1-e$,
  gives (ii). Necessity is the uniform input.
- **(iii).** $\rho\ge0$, and $\rho\to0$ as $|s|\to1$, so the infimum is $a$. ∎

### Claim 3
- **Less noisy.** $a=27/80$, $u_r=256/625$, $u_p=1521/2500$. Then
  $Q(x)=\frac{23}{50000}+\frac{9696277}{125000000}x>0$.
- **More capable.** $a+(1-a)(1-h(9/50))\le11/20$ iff $h(9/50)\ge36/53$. In integers this is
  $2^{1800}\,9^{477}\,41^{2173}<50^{2650}$.
- **$W_B$ is a chain.** $h(11/100)>9/20$, so $\mathrm{BEC}(9/20)\succeq_{\rm mc}\mathrm{BSC}(11/100)$
  by Claim 2's ratio argument with $a=0$. Also $X\succeq\mathrm{BEC}$.
- **Conclusion.** Claim 1 applies with $\kappa_V=27/80$.
- **The case $\alpha_3\le\alpha_2$.** $h_{23}(\alpha_2,\alpha_3)=\alpha_2C_2$, because
  $R_2+R_3\le C_2$ and $R_2=C_2$ is achievable. ∎

The directions with $\max(\alpha_1,\alpha_3)\le\frac{11}{20}\alpha_2$ also follow from the
gemini merge $(R_1+R_3,R_2)\in\mathcal C(Y_1,Y_2)$, which gives $\frac{11}{20}(R_1+R_3)+R_2\le\frac{11}{20}$.
The new directions are $\alpha_1\le\frac{27}{80}\alpha_2$ with $\alpha_3>\frac{11}{20}\alpha_2$.
Claim 4 shows the earlier bounds do not reach these.

### Claims 4–5
The code is in `code/`:
- `prior_bounds_wb.py` / `.log`: intersection of the earlier bounds. MGL gives the exact
  $\sup_U$ frontier for $X$ vs. BSC.
- `vsandwich_wb_certificate.py` / `.log`: exact rational checks and the two LPs.
- `vsandwich_wb_brackets.py` / `.log`: $h_{13}$, $h_{23}$ scans.

Limits of the numerics:
- The LPs discretise $u\in[0,1]$ (801 points), the input bias (down to $q=10^{-60}$) and
  $x\in[0,1)$. They are not certificates.
- The value of $h_{23}$ used for the brackets is a symmetric-auxiliary lower estimate.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/MoreCapableVSandwichCertificate.lean` proves:
  - `nat_ineq_nine_fiftieths`, `nat_ineq_eleven_hundredths` (`decide +kernel`);
  - `binEntropy_nine_fiftieths` ($h(9/50)>36/53$ bits) and `binEntropy_eleven_hundredths`;
  - `ebsc_capacity_lt` ($C_V<11/20$);
  - `ln_certificate` ($G(x)\ge0$ on $[0,1)$).

  `lake build` and `lake env leanchecker` pass, and the `run_cmd` guard confirms only
  standard axioms. The information-theoretic converse (Claim 1) and the ratio monotonicity
  (Claim 2) are not formalized.
- **Python.** The same rational facts are checked in exact integer arithmetic in
  `vsandwich_wb_certificate.py`.
- **Earlier proofs reused.** I re-derived codex-wave eq. (3) and their (4)–(6) chain. I did
  not re-check their Claim 2 or 3.

## Dead ends

- **Proportional-profile cancellation** (sibling four-receiver file). It rewrites the current
  output's information through *history* comparisons $I(Y_a^{<i};L_i|B)\ge I(Y_b^{<i};L_i|B)$.
  Those need $Y_a\succeq_{\rm ln}Y_b$ at every link where they are used. In the more-capable
  chain the top link is only more-capable, and history replacement fails for it. So only the
  bottom (less-noisy) link can carry a virtual channel. That is Claim 1, where the virtual
  channel enters through the message-conditioned, history-free comparison.
- **Closing the sliver $0.343<\alpha_1/\alpha_2<0.55$ on $W_B$ with Claim 1.** This is
  impossible. $d_V=0$ needs $J_V\le J_2=\frac{11}{20}h$ and $\kappa_V=\mu_V(\{1\})\ge t$. The
  LP of Claim 5 shows that, together with $V\succeq_{\rm ln}\mathrm{BSC}(0.11)$, the
  noiseless mass cannot exceed $\approx0.3429$. ($\kappa_V=\mu_V(\{1\})$ because only the
  noiseless component of a BMS channel gives $q\log(1/q)$ behaviour at $q\to0$.) Reaching
  $11/20$ would need $V\cong Y_2$, which is not less noisy than $Y_3$.
- **Rescaling the erasure-middle cone with $(\kappa_{12},\sup J_2/J_1)$.** For non-proportional
  $Y_2$ the bound becomes $\sup_U[\alpha_3I(U;Y_3)+\alpha_1(K/\kappa)I(X;Y_1|U)]$. That is a
  continuity bound only, exact only when $K=\kappa$, which is codex Claim 4. Not pursued.

## Novelty check

Within the repo:
- I read every attempt in this folder, the problem file, and the 2026-12-08 sibling.
- Claim 1 strictly contains codex-wave Claim 1, which is its two endpoint choices of $V$.
- It differs from gemini Claim 4 (Class A+), which needs $Y_2\succeq_{\rm deg}V$ and
  $Y_1\succeq_{\rm ln}V$ to get the whole region. Here $V$ is only sandwiched by
  $Y_2\succeq_{\rm mc}V\succeq_{\rm ln}Y_3$ and the output is a cone.

Literature (from memory and the papers cited in earlier attempts; no new web search this
session):
- Nair–Xia ISIT 2012 and Nair–Wang 2011;
- Geng–Nair–Shamai–Wang (BISO broadcast);
- El Gamal–Kim Ch. 5.

I know of no statement of a virtual-receiver rate-transfer bound for three-receiver
more-capable channels, nor of an exact weighted capacity of
$(X,\mathrm{BEC}(9/20),\mathrm{BSC}(11/100))$ in directions with $\alpha_1/\alpha_2<11/20$
and $\alpha_3>\frac{11}{20}\alpha_2$. The idea of comparing against an intermediate virtual
receiver is standard (Nair–Wang interleavability, the gemini Class A+). The specific use here
is, to my knowledge, new but modest.

## References

- `2026-12-03-codex-wave-more-capable.md` (Claims 1–3, eq. (3)); `2026-12-03-codex-attack-more-capable.md`
  (Claims 1, 4); `2026-12-02-gemini-4-neon-sandwiched-capacity-and-weight-cones.md` (Claims 1, 4, 6–8);
  `2026-12-06-claude-opus-5-5-bms-moment-criteria.md`; `2026-12-02-codex-open-network.md`.
- `../less-noisy-bc-four-receivers/2026-12-08-claude-opus-5-5-open-bms-instance.md`.
- A. El Gamal, IEEE Trans. IT 25(2):166–169, 1979. C. Nair, L. Xia, ISIT 2012, pp. 378–382.
  C. Nair, Z. V. Wang, IEEE Trans. IT 57(7):4058–4062, 2011. M. van Dijk, IEEE Trans. IT 43(2), 1997.
