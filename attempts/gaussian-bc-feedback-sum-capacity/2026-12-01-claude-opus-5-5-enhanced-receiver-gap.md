---
problem: gaussian-bc-feedback-sum-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

For the symmetric BC (gain $h$, unit noises, write $P$ for $h^2P$), the problem file records only the
cut-set bound $\tfrac12\log_2(1+2P)$ as a converse. I evaluate the enhanced-receiver bound in closed
form; this is the bound one gets by giving one receiver the other's output, which makes the channel
physically degraded so feedback no longer helps. I believe it is the outer bound of Ozarow–Leung 1984,
but I could not check that paper's text. Symmetrised, it gives
$$C_{\rm FB,sum}(P)\ \le\ U(P):=\log_2\frac{\sqrt{9+8P}-1}{2}\ <\ \tfrac12\log_2(1+2P)\qquad\forall P>0 .$$
I also show $C_{\rm LF}(P)=\log_2 t$, where $t$ is the unique root $>1$ of $(t+1)^2(t-1)=2Pt$. Together:

* **$0<U-C_{\rm LF}<\log_2 e/(4P)$ bits for every $P>0$.** The constant is asymptotically sharp for
  this pair of bounds. So the open question is quantitatively closed to $O(1/P)$ at high SNR. Before,
  the gap was $\Theta(P^{-1/2})$ via the cut-set bound, and $o(1)$ in GLSW 2014.
* As a corollary, the second-order high-SNR term of the true sum capacity is pinned down:
  $C_{\rm FB,sum}=\tfrac12\log_2(2P)-\log_2e/(2\sqrt{2P})+O(1/P)$.
* **Low SNR is where the problem is most open.** There $U/C_{\rm LF}\to4/3$. Feedback can lower the
  sum-rate minimum $E_b/N_0$ by at most $1.25$ dB; the cut-set bound used in the literature allows
  $3.01$ dB.
* I conjecture that feedback gives no first-order gain at all, i.e. $C_{\rm FB,sum}(P)\le\frac P2\log_2e$.
  That would make linear feedback first-order optimal at low SNR. I give heuristic evidence, and a
  failed proof route as a dead end.

Neither direction of the Lean `Statement` is decided.

## Approach

The earlier MAC attempt (`attempts/gaussian-mac-feedback-linear-optimality/2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`)
proved linear-feedback optimality on an arc of directions. It did so by finding linear codes that
**meet** an outer bound (cut-set) exactly, and then certifying KKT conditions. Here no known outer
bound is met by $C_{\rm LF}$ at any finite $P$, so that machinery has nothing to certify (see Dead
ends). Instead I:

1. reduced both sides to algebraic numbers: $C_{\rm LF}$ via a cubic, and the enhanced-receiver bound
   via a quadratic;
2. compared the two bounds exactly, giving an explicit uniform gap bound;
3. located the regime where the relative gap is largest (low SNR) and isolated the sharpest open
   sub-question there.

Units: bits unless stated otherwise. Write $C(x)=\tfrac12\log_2(1+x)$. All statements are for
$h_1=h_2=h\neq0$, independent unit-variance noises, expected block power $P$, and average error,
exactly as in `Problems/GaussianBcFeedbackSumCapacity.lean`. They depend on $(h,P)$ only through
$h^2P$, which is written $P$ throughout.

## Claims

1. **[proved]** (Enhanced-receiver bound.) Suppose $(R_1,R_2)$ is achievable with feedback. Then for
   some $\alpha\in[0,1]$ we have $R_1\le C(2\alpha P)$ and $R_2\le C\!\big(\frac{(1-\alpha)P}{1+\alpha P}\big)$.
   The same holds with the roles of the receivers swapped, for some $\beta\in[0,1]$.
2. **[proved]** (Closed-form symmetric sum bound.) Every achievable pair satisfies
   $R_1+R_2\le U(P)=\log_2 s$, where $s=\frac{\sqrt{9+8P}-1}{2}$; equivalently $s^2+s=2P+2$. Moreover
   $U(P)<\tfrac12\log_2(1+2P)$ (the cut-set bound) and $U(P)<\log_2(1+P)$ (the two-cut bound), for
   every $P>0$.
3. **[proved]** (Linear-feedback sum rate in closed form.) $C_{\rm LF}(P)=\log_2 t$, where $t$ is the
   unique root in $(1,\infty)$ of $(t+1)^2(t-1)=2Pt$, i.e. of $t^2+t-1-\tfrac1t=2P$. The maximum is
   attained at $P_1=P_2=P/2$ and $\rho^\star=(t^2-1)/P-1\in(0,1)$. In particular
   $\sqrt{1+P}\le t\le\sqrt{1+2P}$.
4. **[proved]** (Uniform gap.) For every $P>0$:
   $$C_{\rm LF}(P)\ \le\ C_{\rm FB,sum}(P)\ \le\ U(P)\ <\ C_{\rm LF}(P)+\frac{\log_2 e}{4P}.$$
   In addition, $P\,(U(P)-C_{\rm LF}(P))\to\tfrac14\log_2e$ as $P\to\infty$, so $1/(4P)$ is the right
   constant *for this pair of bounds*. It says nothing about where $C_{\rm FB,sum}$ lies inside the
   window.
5. **[proved]** (Second-order high-SNR asymptotics.)
   $C_{\rm FB,sum}(P)=\tfrac12\log_2(2P)-\dfrac{\log_2e}{2\sqrt{2P}}+O(1/P)$. The cut-set bound
   alone gives only $C_{\rm FB,sum}=\tfrac12\log_2(2P)+O(P^{-1/2})$, and that error term cannot be
   improved using the cut-set bound.
6. **[proved]** (Certified table, python-flint ball arithmetic; `code/bounds.py`, Part A.) Some
   entries:

   | $h^2P$ | no FB | $C_{\rm LF}$ | $U$ (Claim 2) | cut-set | $U-C_{\rm LF}$ | cut-set $-C_{\rm LF}$ |
   |---|---|---|---|---|---|---|
   | 0.1 | 0.0687518 | 0.0703485 | 0.0911888 | 0.1315172 | 0.02084 | 0.06117 |
   | 1 | 0.5 | 0.5667609 | 0.6429814 | 0.7924813 | 0.07622 | 0.2257 |
   | 10 | 1.7297158 | 2.0482094 | 2.0762138 | 2.1961587 | 0.02800 | 0.1479 |
   | 100 | 3.3291057 | 3.7749278 | 3.7783624 | 3.8255258 | 0.003435 | 0.05060 |
   | 1000 | 4.9836131 | 5.4671355 | 5.4674917 | 5.4832527 | 0.0003562 | 0.01612 |

   The digits shown are truncations of certified balls of radius $<10^{-40}$. The script also asserts
   in ball arithmetic that $0<U-C_{\rm LF}<\log_2e/(4P)$, $U<$ cut-set, and $\rho^\star\in(0,1)$ at each
   listed $P$.
7. **[proved]** (Low SNR.) In nats, $C_{\rm LF}=\frac P2-\frac{P^2}{8}+O(P^3)$ and
   $U=\frac{2P}{3}-\frac{10P^2}{27}+O(P^3)$. So $\lim_{P\to0}U/C_{\rm LF}=4/3$. Feedback can lower the
   minimum energy per bit of the sum rate by at most $10\log_{10}(4/3)=1.249$ dB, i.e.
   $E_b/N_0\ge-2.84$ dB instead of $-1.59$ dB. The cut-set bound, which is what Murin et al. 2016 use
   for this channel, allows $3.01$ dB.
8. **[proved]** (Reformulation of the low-SNR question.) $C_{\rm FB,sum}$ is concave in $P$, so the
   following are equivalent:
   - (a) $\lim_{P\to0}C_{\rm FB,sum}(P)/P=\tfrac12\log_2e$;
   - (b) $C_{\rm FB,sum}(P)\le\frac P2\log_2 e$ for **every** $P>0$;
   - (c) feedback does not lower the minimum $E_b/N_0$ of the sum rate.
9. **[conjectural]** (a)–(c) of Claim 8 hold. In other words, linear feedback (and even no feedback)
   is first-order optimal at low SNR, and the true slope is $1/2$ rather than the $2/3$ allowed by
   Claim 2. Heuristic support is in Details §9; a failed proof route is under Dead ends.

## Details

### 1. Claim 1

This is El Gamal's (1978) feedback argument for physically degraded BCs, applied to the channel in
which receiver 1 is given the output of receiver 2. Any code for the original channel is a code for
this enhanced channel, with the same feedback $(Y_1^{i-1},Y_2^{i-1})$ and at least the same
decodability, so its achievable region is an outer bound. Self-contained proof (nats inside the
proof):

**Setting up the two rate bounds.** Let $U_i=(M_2,Y_1^{i-1},Y_2^{i-1})$. By Fano with $\epsilon_n\to0$:

- **Receiver 2.**
  $nR_2\le I(M_2;Y_2^n)+n\epsilon_n=\sum_iI(M_2;Y_{2i}|Y_2^{i-1})+n\epsilon_n\le\sum_iI(U_i;Y_{2i})+n\epsilon_n$.
- **Receiver 1.** Messages are independent, so
  $nR_1\le I(M_1;Y_1^n)+n\epsilon_n\le I(M_1;Y_1^n,Y_2^n|M_2)+n\epsilon_n=\sum_iI(M_1;Y_{1i},Y_{2i}|U_i)+n\epsilon_n$.
  Each term is $\le I(X_i;Y_{1i},Y_{2i}|U_i)$, because $X_i$ is a function of $(M_1,U_i)$ and the
  fresh noise $(Z_{1i},Z_{2i})$ is independent of $(M_1,M_2,U_i)$.

**Changing variables.** Put $S_i=(Y_{1i}+Y_{2i})/2=X_i+N_i$ with $N_i\sim\mathcal N(0,\tfrac12)$, and
$D_i=Y_{1i}-Y_{2i}=Z_{1i}-Z_{2i}$. For equal-variance independent Gaussians,
$Z_{1i}+Z_{2i}\perp Z_{1i}-Z_{2i}$. So $D_i$ is independent of $(X_i,U_i,S_i)$. This gives:

- $I(X_i;Y_{1i},Y_{2i}|U_i)=I(X_i;S_i|U_i)$;
- $Y_{2i}=S_i+N_i'$ with $N_i'=-D_i/2\sim\mathcal N(0,\tfrac12)$ independent of $(S_i,U_i)$.

**Time sharing.** Let $Q$ be uniform on $[n]$ and independent of everything, and set $U=(U_Q,Q)$,
$X=X_Q$, $S=S_Q$, $Y_2=Y_{2Q}$. The expected power constraint gives $\mathbb E X^2\le P$. Then
$\tfrac12\log(\pi e)=h(N)\le h(S|U)\le h(S)\le\tfrac12\log(2\pi e(P+\tfrac12))$. So there is an
$\alpha\in[0,1]$ with $h(S|U)=\tfrac12\log(2\pi e(\alpha P+\tfrac12))$.

**Gaussian evaluation.** Then:

- $R_1\le h(S|U)-h(N)+\epsilon_n=\tfrac12\log(1+2\alpha P)+\epsilon_n$.
- By the conditional EPI, $h(Y_2|U)\ge\tfrac12\log(2\pi e(\alpha P+1))$, and
  $h(Y_2)\le\tfrac12\log(2\pi e(P+1))$. So $R_2\le\tfrac12\log\frac{1+P}{1+\alpha P}+\epsilon_n$.

Let $n\to\infty$; since $[0,1]$ is compact, we may pass to a convergent subsequence of $\alpha$. The
mirror statement follows by symmetry. This is the standard degraded-Gaussian-BC converse of El
Gamal–Kim §5.5, with El Gamal's feedback auxiliary $U_i$.

### 2. Claim 2

Let $\mathcal A=\{(R_1,R_2)\ge0:\exists\alpha,\ R_1\le C(2\alpha P),\ R_2\le C(\tfrac{(1-\alpha)P}{1+\alpha P})\}$.

**$\mathcal A$ is convex.** Eliminate $\alpha=(4^{R_1}-1)/(2P)$. The upper boundary is
$R_2=\varphi(R_1)=\tfrac12\log_2(2(1+P))-\tfrac12\log_2(1+4^{R_1})$ on $[0,C(2P)]$. This is concave,
because $x\mapsto\log(1+e^{x})$ is convex. So $\mathcal A$ is the hypograph region of a concave
non-increasing function, hence convex.

**Reduction to the symmetric point.** By Claim 1, every achievable pair lies in the convex,
swap-symmetric set $\mathcal A\cap\mathrm{swap}(\mathcal A)$. With $(R_1,R_2)$, this set also
contains $(R_2,R_1)$ and hence the midpoint $(m,m)$, $m=(R_1+R_2)/2$. Now $(m,m)\in\mathcal A$ iff
$m\le\varphi(m)$, i.e. $4^m(1+4^m)\le2(1+P)$, i.e. $4^m\le s$ where $s^2+s=2P+2$. Hence
$R_1+R_2=2m\le\log_2s$.

**Comparisons.**

- $s^2<1+2P$: from $s^2+s=2P+2$ this means $s>1$, which holds for $P>0$. Since
  $\log_2 s<\tfrac12\log_2(1+2P)$ iff $s^2<1+2P$, we get $U<$ cut-set.
- $(1+P)^2+(1+P)\ge2P+2$, so $s\le1+P$, with strict inequality for $P>0$. Hence $U<\log_2(1+P)$, the
  two-cut bound.

A floating-point grid search over $(\alpha,\beta)$ confirms that the maximum sum over the
intersection equals $U$ up to grid resolution (`code/bounds.py`, Part B(ii)).

### 3. Claim 3

**Upper bound.** For fixed $(P_1,P_2,\rho)$, the region is
$\{R_1\le c_1,R_2\le c_2,R_1+R_2\le c_3\}$, so the best sum is $\min(c_1+c_2,c_3)$. By concavity of
$\log$, $c_1+c_2\le a(\rho):=\log_2(1+\tfrac P2(1-\rho^2))$. Since $2\sqrt{P_1P_2}\le P$,
$c_3\le b(\rho):=\tfrac12\log_2(1+P(1+\rho))$. Both bounds are attained at $P_1=P_2=P/2$. Now:

- $a$ decreases and $b$ increases on $[0,1]$;
- $a(0)\ge b(0)$, because $(1+P/2)^2\ge1+P$;
- $a(1)=0<b(1)$.

So $\max_\rho\min(a,b)$ is the common value at the unique crossing $\rho^\star$, and
$C_{\rm LF}=\log_2t$ with $t:=1+\tfrac P2(1-\rho^{\star2})$, $t^2=1+P(1+\rho^\star)$.

**Eliminating $\rho$.** With $q=1+\rho=(t^2-1)/P$, the first equation becomes $q(q-2)=-2(t-1)/P$.
Hence $(t^2-1)(t^2-1-2P)=-2P(t-1)$. Dividing by $t-1>0$ gives $(t+1)^2(t-1)=2Pt$. Every step is
reversible.

**Uniqueness and range of $t$.** Let $g(t)=t^2+t-1-1/t-2P$. Then $g'>0$, so the root is unique.
Also:

- $g(\sqrt{1+P})=-(r-1)^2(r+1)/r\le0$ with $r=\sqrt{1+P}$;
- $g(\sqrt{1+2P})=\sqrt{1+2P}-1/\sqrt{1+2P}\ge0$.

So $t\in[\sqrt{1+P},\sqrt{1+2P}]$, i.e. $\rho^\star\in[0,1]$.

**Consistency checks.**

- This matches BSW's statement that $\rho^\star$ is a root of a quartic.
- The LQG gain factor is $\phi=1+\rho^\star\in[1,2]$, consistent with AMF's
  $\tfrac12\log(1+P\phi)$.
- A brute-force maximisation over $(P_1,\rho)$ agrees to grid resolution (Part B(i)).

### 4. Claim 4

**Exact form of the gap.** From $s^2+s=2P+2$ and $t^2+t=2P+1+1/t$:
$$(s-t)(s+t+1)=1-\tfrac1t>0,$$
so $s>t$. Then
$$\ln\tfrac st\le\tfrac{s-t}{t}=\frac{t-1}{t^2(s+t+1)}<\frac{t-1}{t^2(2t+1)} .$$

**Bounding it by $1/(4P)$.** Using $2P=t^2+t-1-1/t$, we get $4P(t-1)=2t^3-4t+2/t$. So
$t^2(2t+1)-4P(t-1)=t^2+4t-2/t>0$ for $t\ge1$. Hence $\ln(s/t)<1/(4P)$, which in bits is the claim.

**Sharpness of the constant.** As $P\to\infty$, $t,s\sim\sqrt{2P}$, so
$P\ln(s/t)\sim P\,\frac{t-1}{t^2(s+t+1)}\sim\frac{P}{2t^2}\to\frac14$.

### 5. Claim 5

We have $s=\sqrt{2P+9/4}-\tfrac12$ exactly. Hence
$\log_2s=\tfrac12\log_2(2P)+\log_2\!\big(\sqrt{1+\tfrac{9}{8P}}-\tfrac1{2\sqrt{2P}}\big)=\tfrac12\log_2(2P)-\frac{\log_2e}{2\sqrt{2P}}+O(1/P)$.
By Claim 4, $\log_2 t$, and therefore $C_{\rm FB,sum}$, lies within $\log_2e/(4P)$ of $\log_2 s$.

The cut-set value is $\tfrac12\log_2(2P)+O(1/P)$. It sits $\sim\log_2e/(2\sqrt{2P})$ above
$C_{\rm LF}$, so the cut-set bound cannot resolve the $P^{-1/2}$ term.

### 6. Claim 6

The code is `code/bounds.py` and its output is `code/bounds_output.txt`. The root $t$ is enclosed
by bisection with exact sign tests of $g$ on arb midpoints, using 400 steps at 200-bit precision.
This is valid because $g$ is strictly increasing with $g(1)<0<g(1+P)$. $s$ and the cut-set value are
closed forms evaluated in arb.

### 7. Claim 7

**$C_{\rm LF}$.** Put $t=1+x$: then $4x+4x^2+x^3=2P+2Px$, so $x=P/2+0\cdot P^2+O(P^3)$, and
$\ln t=x-x^2/2+\dots=P/2-P^2/8+O(P^3)$.

**$U$.** Put $s=1+y$: then $3y+y^2=2P$, so $y=2P/3-4P^2/27+O(P^3)$, and
$\ln s=2P/3-10P^2/27+O(P^3)$.

Part B(iii) checks both expansions numerically: the cubic remainders divided by $P^3$ stay bounded.

**Energy per bit.** With unit noise variance per real symbol ($N_0=2$), the minimum $E_b/N_0$ is
$\ln2/(2\cdot\text{slope})$ with the slope in nats per unit $P$. This gives $-1.59$ dB at slope
$1/2$, $-2.84$ dB at slope $2/3$, and $-4.60$ dB at slope $1$ (cut-set).

Murin–Kaspi–Dabora–Gündüz (2016) note that for this channel the LQG code gives no gain in minimum
energy per bit. Their converse is the cut-set bound.

### 8. Claim 8

$C_{\rm FB,sum}$ is concave in $P$ by time sharing: concatenating codes with expected powers
$P_a,P_b$ in proportions $\lambda,1-\lambda$ meets expected power $\lambda P_a+(1-\lambda)P_b$. It is
also finite (cut-set bound) and $\ge C(P)$, so it tends to $0$ as $P\to0$. A concave function
vanishing at $0^+$ has $C(P)/P$ non-increasing, which gives (a)$\Leftrightarrow$(b); (c) is a
restatement of (a).

### 9. Heuristic support for Claim 9

**(i) Linear schemes.** The linear-feedback gain is second order: $C_{\rm LF}-C_{\rm noFB}=P^2/8+O(P^3)$
nats.

**(ii) Continuous-time picture.** The discrete channel embeds into the continuous-time channel
$dY_k=X\,dt+dW_k$ with feedback, by holding each symbol for unit time. By Brownian scaling,
continuous-time sum capacity is exactly linear in $P$. So (b) would follow from "continuous-time
feedback sum capacity $\le P/2$ nats per unit time" **[sketch]**. In continuous time, receiver $k$'s
information rate is
$$\tfrac12\mathbb E\big(\mathbb E[X_t|M_k,Y_k^t]-\mathbb E[X_t|Y_k^t]\big)^2$$
(Kadota–Zakai–Ziv / Duncan). At $t=0$ the two rates sum to at most
$\tfrac12(\mathrm{Var}\,\mathbb E[X|M_1]+\mathrm{Var}\,\mathbb E[X|M_2])\le\tfrac12\mathrm{Var}X$, by
Efron–Stein for independent messages.

**(iii) Compress-and-XOR scheme.** This is the natural nonlinear way to exploit overheard outputs,
in the spirit of the erasure-BC feedback schemes:

- phase 1 sends $M_1$, and phase 2 sends $M_2$, with Gaussian codebooks at per-symbol SNR $p$;
- the transmitter then sends, at low SNR (efficiency $\tfrac12$ nat per unit energy), the XOR of
  Wyner–Ziv indices of $\hat Y_2=Y_2+Q$ from phase 1 (useful to receiver 1) and the corresponding
  phase-2 index for receiver 2.

The marginal benefit per unit of phase-3 energy is
$\partial_q R/\partial_q c\to p/(1+2p)<\tfrac12$, with
$R=\tfrac12\ln(1+p+\tfrac p{1+q})$ and $c=\tfrac12\ln(1+\frac{1+p/(1+p)}{q})$. Phases 1–2 have
efficiency $\tfrac12\ln(1+p)/p<\tfrac12$. So the scheme's overall efficiency stays below $1/2$
**[heuristic]**: I did not optimise over all phase structures.

**(iv) Pulse-position scheme.** PPM with threshold detection turns the channel into an erasure BC
with independent erasures $\epsilon$. Its feedback sum rate per unit energy is
$(1-\epsilon^2)/(2+\epsilon)\le\tfrac12$, with equality only at $\epsilon=0$. This uses the
two-user erasure-BC feedback capacity region of Georgiadis–Tassiulas and Wang.

None of this is a proof.

## Verification

- Claims 1–5, 7, 8 are pen-and-paper and self-contained above. The only external tools are Fano,
  the conditional EPI, and El Gamal's choice of auxiliary.
- **Claim 6.** Certified with python-flint arb at 200 bits (`code/bounds.py`, Part A). It reproduces
  in about 2 s with
  `/private/tmp/claude-501/research-venvs/two-pauli/bin/python attempts/gaussian-bc-feedback-sum-capacity/code/bounds.py`.
- **Floating-point cross-checks** (Part B, not rigorous):
  - (i) the brute-force maximum over the BSW region matches $\log_2 t$ to $\le4\cdot10^{-5}$, which
    is the grid resolution;
  - (ii) the maximum over the intersection of the two enhanced regions is $\le U$, with equality up
    to grid resolution;
  - (iii) the low-SNR expansions hold.
- No independent human or agent review yet.

**Things a reviewer should check.**

1. That the outer bound of Ozarow–Leung 1984 is indeed the enhanced-receiver bound. I could not
   access the paper; Claim 1 is proved here independently either way.
2. Whether $U(P)$ or the $O(1/P)$ gap already appears somewhere, e.g. in Ozarow's 1979 MIT thesis or
   Elia 2004 (see Novelty).

## Dead ends

1. **Transferring the MAC method** (interval KKT + Poincaré–Miranda from the 11-30 MAC attempt).
   That method certifies that a linear code *meets* an outer bound. Here $U-C_{\rm LF}>0$ for every
   $P$ (Claim 4), and the cut-set bound is even looser. So there is no tight point to certify and no
   KKT system to solve.
2. **Dependence balance for the BC.** For the MAC, dependence balance works because separate
   encoders cannot create dependence between the messages beyond what the feedback induces. In the
   BC the single encoder sees both messages. The identity
   $I(M_1;M_2|Y^n)=\sum_i[I(M_1M_2;Y_i|V_i)-I(M_1;Y_i|V_i)-I(M_2;Y_i|V_i)]$ (with
   $V_i=(Y_1^{i-1},Y_2^{i-1})$) therefore holds but constrains nothing: the left side is not forced
   to stay small. Per-letter bounds conditioned on the common past $V_i$ also pick up "leakage"
   terms $I(Y_2^{i-1};Y_{1i}|Y_1^{i-1})$, which carry exactly the feedback gain and have no obvious
   bound.
3. **Instantaneous projection inequality** for Claim 9, in continuous time: trying to show
   $\mathbb E(A_t-a_t)^2+\mathbb E(B_t-b_t)^2\le\mathbb EX_t^2$ pointwise in $t$, where
   $A_t=\mathbb E[X_t|M_1,Y_1^t]$, $a_t=\mathbb E[X_t|Y_1^t]$, and $B_t,b_t$ are the receiver-2
   analogues. This is **false**, even without feedback. Take $X=\sigma_1\sigma_2$ with independent
   uniform signs $\sigma_k=\sigma_k(M_k)$, at a time when each receiver has already decoded the other
   message. The left side is $\mathbb E\,\mathrm{Var}(X|M_2)+\mathbb E\,\mathrm{Var}(X|M_1)=2>1=\mathbb EX^2$.
   Any proof must be global in time, like the no-feedback argument
   $I(M_1;Y)+I(M_2;Y)\le I(M_1M_2;Y)$. Efron–Stein works only at $t=0$.
4. **Weaker genies.** None of these gives a valid bound better than Claim 2:
   - Giving receiver 1 a *noisier* copy $Y_2+V$ instead of $Y_2$ breaks El Gamal's argument. The
     feedback $(Y_1,Y_2)$ is no longer a function of the enhanced receiver's output, so the auxiliary
     $U_i$ cannot be built and the EPI step fails.
   - Giving both receivers $W_1-W_2$ collapses the BC to the cooperative channel (cut-set).
   - Giving both receivers $W_1+W_2$ leaves a non-degraded pair with doubled SNR, which is worse
     than cut-set.

## Novelty check

I searched the web on 2026-12-01 for: Ozarow–Leung outer bound; Gaussian BC feedback outer bound /
sum-capacity / dependence balance 2018–2024; minimum energy per bit for the BC with feedback. What
I read:

- **GLSW 2014** (arXiv:1003.6082, via ar5iv). Its converses are the full-cooperation (cut-set) bound
  and the two-cut bound. Its high-SNR result is $o(1)$ with no rate.
- **AMF 2012** abstract (arXiv:1102.3214). Its only converse is the pre-log bound $k-r+1$.
- **Murin–Kaspi–Dabora–Gündüz 2016** (arXiv:1605.00204, full text). Their energy lower bound is from
  cut-set arguments. They note that the LQG code gives no minimum-energy-per-bit gain over
  orthogonal transmission.
- **The problem file** lists only cut-set-type converses as certified or known-tight.

I could not access Ozarow–Leung 1984, Ozarow's 1979 thesis, Elia 2004 or BSW 2015 full text.

My belief: the enhanced-receiver bound itself is classical, very likely OL's. But I found no source
giving:

- its symmetric sum value $\log_2\frac{\sqrt{9+8P}-1}2$;
- the cubic form of $C_{\rm LF}$;
- the uniform gap $\log_2e/(4P)$ and the resulting second-order asymptotics;
- the low-SNR $4/3$ / 1.25 dB statement.

All of these are elementary once one thinks to compare the two bounds exactly, so they may be
folklore.

**Suggestion for the Lean side** (not done here; owners of `Known/`): Claim 2 should be within reach
of the existing `Bridge` EPI material (`gaussianBC_single_letter_converse`) plus the feedback chain
rule already used for `gaussian_bc_feedback_sum_rate_converse`. It would sharpen the certified
converse `bcFbSumCapacity_symm_le` from the cut-set value to $U$.

## References

- Prior attempt consulted: `attempts/gaussian-mac-feedback-linear-optimality/2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`
  (method; see Dead end 1). There were no earlier attempts on this problem.
- A. El Gamal, "The feedback capacity of degraded broadcast channels," IEEE Trans. IT 24(3), 1978.
- L. H. Ozarow, S. K. Leung-Yan-Cheong, "An achievable region and outer bound for the Gaussian
  broadcast channel with feedback," IEEE Trans. IT 30(4), 1984 (not accessed).
- M. Gastpar, A. Lapidoth, Y. Steinberg, M. Wigger, IEEE Trans. IT 60(1), 2014, arXiv:1003.6082.
- E. Ardestanizadeh, P. Minero, M. Franceschetti, IEEE Trans. IT 58(8), 2012, arXiv:1102.3214.
- S. Belhadj Amor, Y. Steinberg, M. Wigger, IEEE Trans. IT 61(11), 2015, arXiv:1404.2584
  (via the problem file).
- Y. Murin, Y. Kaspi, R. Dabora, D. Gündüz, "Energy-distortion tradeoff for the Gaussian broadcast
  channel with feedback," arXiv:1605.00204, 2016.
- T. Kadota, M. Zakai, J. Ziv, "Mutual information of the white Gaussian channel with and without
  feedback," IEEE Trans. IT 17(4), 1971.
- L. Georgiadis, L. Tassiulas, "Broadcast erasure channel with feedback — capacity and algorithms,"
  NetCod 2009; C.-C. Wang, "On the capacity of 1-to-K broadcast packet erasure channels with
  channel output feedback," IEEE Trans. IT 58(2), 2012.
- A. El Gamal, Y.-H. Kim, *Network Information Theory*, 2011, §5.5 and Ch. 17.
