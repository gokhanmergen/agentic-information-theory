---
problem: gaussian-bc-feedback-sum-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: community-reviewed
---

## Summary

This attempt builds on `2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md` (cited below as
**[ER]**) and works at low SNR, where [ER] found the problem most open: the slope of the feedback
sum capacity is only known to lie in $[\tfrac12,\tfrac23]$ nats per unit energy. It has four parts.

* **The Lean `Statement` implies [ER]'s low-SNR conjecture.** I prove $C_{\rm LF}(P)<\tfrac P2$ nats
  for every $P>0$. So if the `Statement` holds, feedback gives no first-order gain at low SNR, and
  $C_{\rm FB,sum}(P)\le\tfrac P2\log_2e$ for all $P$.
* **A finite test that can refute the `Statement`.** I prove that the slope $\kappa$ equals the
  supremum of $\big[I(U_1;Y_1^n)+I(U_2;Y_2^n)\big]/\mathbb E\sum X_i^2$ over finite-length feedback
  schemes with finite message alphabets. Hence a single such scheme with ratio $>\tfrac12$ refutes
  the `Statement` for every $P\in(0,E/n]$.
* **An exact energy-accounting identity (via I-MMSE).** It reproves [ER]'s slope bound $\tfrac23$
  without the EPI, and writes the slack as explicit MMSE terms. The low-SNR conjecture is
  equivalent to a lower bound on these terms.
* **Why $\tfrac23$ is hard to beat.** The low-SNR enhanced-receiver region coincides with the
  feedback capacity region of the erasure BC in the limit $\epsilon\to1$, where it is achieved. Any
  improvement must therefore use something specific to Gaussian noise.

I also evaluate numerically a natural nonlinear "XOR" feedback scheme, the Gaussian analogue of the
erasure-BC trick. Its best value found stays below $\tfrac12$. Neither direction of the `Statement`
is decided.

## Approach

[ER] reduced the high-SNR question to an $O(1/P)$ window. At low SNR, however, the best upper bound
(enhanced receiver, slope $2/3$) and the best achievability (any scheme, slope $1/2$) differ by a
factor $4/3$. I asked three questions:

1. Is the low-SNR question logically tied to the Lean `Statement`, or is it a side question?
2. Can the slope be characterized by a finite object that a computer could search?
3. Where exactly does the enhanced-receiver bound lose, and what would a sharper bound have to
   exploit?

The tools are standard: Fano's inequality, superletter random coding with Shannon/Feinstein
threshold decoding, concavity in $P$, the I-MMSE relation of Guo–Shamai–Verdú, and the known
capacity region of the erasure BC with feedback.

**Conventions.** Natural logarithms (nats) in all proofs; the Lean model uses bits, a factor
$\ln2$. Unit noise variances. As in [ER], $P$ stands for $h^2P$; the gain $h$ can be absorbed into
the input. $E$ denotes the *total* expected energy $\sum_{i=1}^n\mathbb E X_i^2$ of an $n$-letter
scheme.

**Definition (scheme).** An *$n$-letter feedback scheme* consists of:

- finite sets $\mathcal U_1,\mathcal U_2$ with independent pmfs $p_1,p_2$ (independent inputs
  $U_1,U_2$);
- measurable causal maps $X_i=f_i(U_1,U_2,Y_1^{i-1},Y_2^{i-1})$, with $Y_{k,i}=X_i+Z_{k,i}$ and
  $Z_{k,i}$ i.i.d. $\mathcal N(0,1)$;
- finite energy $E$.

Its *value* is $V=I(U_1;Y_1^n)+I(U_2;Y_2^n)$. Let $c^\star(P)=\sup_n\sup\{V/n: E\le nP\}$ and
$\kappa=\sup\{V/E\}$, the latter over all schemes of every length with $E>0$.

## Claims

1. **[proved]** (Multi-letter characterization.) For every $P>0$,
   $C_{\rm FB,sum}(P)\cdot\ln2=c^\star(P)$. Here $C_{\rm FB,sum}$ is the operational sum capacity of
   the Lean model, with expected power and average error.
2. **[proved]** (Slope.) The following hold:
   - $C_{\rm FB,sum}(P)\ln2\le\kappa P$ for every $P>0$;
   - $P\mapsto C_{\rm FB,sum}(P)/P$ is non-increasing;
   - $\lim_{P\downarrow0}C_{\rm FB,sum}(P)\ln2/P=\kappa$;
   - $\tfrac12\le\kappa\le\tfrac23$.
3. **[proved]** ($C_{\rm LF}$ lies strictly below the line $P/2$.) For every $P>0$,
   $C_{\rm LF}(P)\ln2<\tfrac P2$, and $C_{\rm LF}(P)\ln2=\tfrac P2-\tfrac{P^2}8+O(P^3)$.
   Consequently:
   - **(a)** The `Statement` implies $\kappa=\tfrac12$, and hence
     $C_{\rm FB,sum}(h,h,P)\le\tfrac{h^2P}2\log_2e$ for all $h,P$. This is (a)–(c) of [ER, Claim 9].
   - **(b) Kill-switch.** Suppose a single $n$-letter scheme has $V>E/2$. Then
     $C_{\rm FB,sum}(h,h,P)>C_{\rm LF}(h,h,P)$ for every $h\ne0$ and every $P$ with
     $0<h^2P\le E/n$, so the `Statement` is false. At a single fixed $P$, it suffices to have one
     scheme with $E\le nP$ and $V/n>C_{\rm LF}(P)\ln2$.
4. **[proved]** (Energy-accounting identity.) Fix a scheme, a time $i$ and $\tau\in(0,1]$. Let
   $S_k=X_i+N_k/\sqrt\tau$, with $N_1,N_2$ standard normal and independent of everything (the
   receivers' "partial observation" of symbol $i$ at SNR $\tau$). Define the conditioning sets
   $$F_1=(U_1,Y_1^{i-1},S_1),\qquad O_1=(Y_1^{i-1},S_1),\qquad \mathcal V_1=(U_1,Y_1^{i-1},Y_2^{i-1},S_1,S_2),$$
   and the per-$(i,\tau)$ terms
   $$q_1=\mathbb E\big(\mathbb E[X_i|O_1]\big)^2,\qquad
   g_1=\mathbb E\big(\mathbb E[X_i|\mathcal V_1]\big)^2-\mathbb E\big(\mathbb E[X_i|F_1]\big)^2\ \ (\ge0).$$
   Set $Q_1=\sum_i\int_0^1q_1\,d\tau$ and $G_1=\sum_i\int_0^1g_1\,d\tau$; define $Q_2,G_2$ by
   swapping $1\leftrightarrow2$. Then:
   $$2I(U_1;Y_1^n)+I(U_2;Y_1^nY_2^n\,|\,U_1)=E-G_1-Q_1,$$
   and symmetrically for receiver 2. Moreover $Q_k=E-2\sum_iI(X_i;Y_{k,i}|Y_k^{i-1})$. Writing
   $A=I(U_1;Y_1^nY_2^n|U_2)$, $B=I(U_2;Y_1^nY_2^n|U_1)$ and $I_k=I(U_k;Y_k^n)$:
   $$3V=2E-(G_1+G_2)-(Q_1+Q_2)-(A-I_1)-(B-I_2),$$
   and every bracket is $\ge0$. In particular $V\le\tfrac23E$, which gives $\kappa\le\tfrac23$
   without the EPI.
5. **[proved]** (Restatement of the conjecture.) Under the identity of Claim 4, the following are
   equivalent:
   - $\kappa=\tfrac12$;
   - every scheme satisfies $G_1+G_2+Q_1+Q_2+(A-I_1)+(B-I_2)\ge E/2$.

   For codes with vanishing error, $A-I_1$ and $B-I_2$ are $o(n)$ (Fano). So for good codes the
   condition reads $G+Q\ge E/2-o(n)$.
6. **[proved]** (Erasure-limit coincidence.) Write the low-SNR enhanced-receiver constraints per unit
   energy as $R_1+2R_2\le E$ and $2R_1+R_2\le E$, where a single receiver alone can get at most
   $E/2$. Take the symmetric erasure BC with independent erasure probability $\epsilon$ and perfect
   feedback, and rescale rates by its single-user capacity $1-\epsilon$. As $\epsilon\to1$, its
   feedback capacity region converges to the same polytope (with $E/2\leftrightarrow1$). In
   particular its symmetric feedback sum rate over its no-feedback sum rate is
   $2(1+\epsilon)/(2+\epsilon)\to4/3$, which is exactly [ER]'s low-SNR ratio $U/C_{\rm LF}\to4/3$.
7. **[heuristic]** (What a better bound needs.) The erasure-limit region of Claim 6 is achievable for
   erasure channels. So any inequality proved only from the following ingredients cannot push
   $\kappa$ below $2/3$:
   - chain rules and Markov structure;
   - single-user efficiency $I\le E/2$;
   - degradedness of the enhanced receiver.

   An improvement must use a Gaussian-specific property. The natural candidate is that Gaussian
   noise never produces flagged, all-or-nothing knowledge (no "erasure events").
8. **[heuristic]** (Numerical evidence on a nonlinear family.) Consider the 3-letter "XOR" scheme
   family of `code/energy-accounting/xor_toy.py`. It sends $X_1=a\sigma_1$ and $X_2=a\sigma_2$, then
   $X_3=c\,\sigma_1\sigma_2$ exactly when the feedback shows a chosen pattern. In that pattern each
   receiver leans correctly, by margin $t_k$, on the *other* message, and is unsure (margin
   $<t_n$) of its own.
   - Over a $9\times6\times6\times6$ grid in $(a,c,t_k,t_n)$, with $a\in[0.1,3]$ and $c\le5$, the
     largest value is **$V/E=0.497516<\tfrac12$**. It is attained at $a=0.1$ with the XOR switched
     off.
   - The XOR slot's own marginal efficiency $(V-V_0)/(E-E_0)$ never exceeds **$0.3917$**. This is
     below $\tfrac12$, although an XOR symbol informs both receivers, so the a-priori ceiling is $1$.
   - Consequently the XOR raises $V/E$ above plain BPSK essentially nowhere: the only gain is
     $+6\cdot10^{-6}$, at $a=2$, where $V/E\approx0.158$.
   - Local Nelder–Mead searches agree.

   This is floating-point quadrature over a small family, so it is evidence, not proof.

## Details

### 1. Claim 1

**Converse.** Take a code from the Lean model with blocklength $n$, uniform messages, expected
energy $\le nP$ and average error $\delta_n\to0$. Each receiver's error probability is at most the
joint error $\delta_n$. Fano gives
$H(M_k|Y_k^n)\le\ln2+\delta_n\ln|\mathcal M_k|$. The code is an $n$-letter scheme with
$U_k=M_k$, so
$$(1-\delta_n)\ln(|\mathcal M_1||\mathcal M_2|)\le V+2\ln2\le n\,c^\star(P)+2\ln2 .$$
With $|\mathcal M_k|=\max(1,\lfloor2^{nR_k}\rfloor)$, dividing by $n$ and letting $n\to\infty$ gives
$(R_1+R_2)\ln2\le c^\star(P)$. Also $c^\star(P)<\infty$, by the cut-set bound
$V\le I(U_1U_2;Y_1^nY_2^n)\le\tfrac n2\ln(1+2P)$.

**Achievability (superletters).** Fix an $n$-letter scheme with $E=n\bar P$, $\bar P<P$, and values
$I_k=I(U_k;Y_k^n)$. Let $R_k<I_k/n$.

- **Codebooks.** Draw independent outer codebooks $\{u_k^N(m_k)\}$ with i.i.d. $p_k$ entries, of
  sizes $e^{nNR_k}$.
- **Transmission.** In superletter $j$ the transmitter runs the inner scheme with inputs
  $(u_{1j}(m_1),u_{2j}(m_2))$. Feedback is used only inside the superletter. The result is a valid
  causal code of length $nN$, padded with zeros up to any blocklength.

*Decoding at receiver 1.* Average over the random codebooks and the uniform $m_2$. The pairs
$(U_{1j},Y_{1,j}^n)$ are then i.i.d. with law $p_1(u_1)\,\bar W_1(y|u_1)$, where
$\bar W_1=\sum_{u_2}p_2(u_2)W(y_1|u_1,u_2)$. A wrong codeword $u_1^N(m_1')$ is independent of
$Y_1^{nN}$. Use the threshold decoder with information density $i(u;y)=\ln\frac{\bar W_1(y|u)}{q_1(y)}$
(Shannon 1957 / Feinstein). This gives
$$\mathbb E P_{e,1}\le\Pr\Big[\tfrac1N\textstyle\sum_ji(U_{1j};Y_{1j})\le I_1-\eta\Big]+e^{-N(I_1-\eta-nR_1)} .$$
The first term vanishes by the weak law of large numbers. The information density is integrable
because $i\le\ln(1/\min p_1)$, with $p_1$ restricted to its support, and $\mathbb E\,i=I_1<\infty$.
Receiver 2 is symmetric.

*Power.* The codebook's average expected energy is
$\frac1{|\mathcal M_1||\mathcal M_2|}\sum_{m_1,m_2}\sum_je(u_{1j}(m_1),u_{2j}(m_2))$, where
$e(u_1,u_2)<\infty$ is the inner scheme's expected energy given its inputs. Its mean is $NE$ and,
since the codeword entries are independent, its variance is at most
$N\,e_{\max}^2(|\mathcal M_1|^{-1}+|\mathcal M_2|^{-1})=o(N^2)$. By Chebyshev and Markov, for large
$N$ some codebook has error $\le3\,\mathbb E P_e$ and energy $\le nN P$, using $\bar P<P$.

So $(R_1,R_2)$ is achievable at power $P$, and $C_{\rm FB,sum}(P)\ln2\ge V/n$ for every scheme with
$E<nP$.

**The boundary case $E=nP$.** Take $k$ independent copies of a scheme with $E\le nP$ (independent
inputs $(U_1^k,U_2^k)$), followed by one idle letter. This is a $(kn+1)$-letter scheme with value
$kV$ and energy $kE<(kn+1)P$. Its normalized value $kV/(kn+1)$ tends to $V/n$. Hence
$\sup\{V/n:E<nP\}=c^\star(P)$, and $C_{\rm FB,sum}(P)\ln2\ge c^\star(P)$. $\square$

### 2. Claim 2

**Upper bound.** Every scheme with $E\le nP$ has $V\le\kappa E\le\kappa nP$. By Claim 1,
$C\ln2\le\kappa P$.

**Monotonicity of $C/P$.** Time-share a code of power $P$ with the all-zero code (zero rate, zero
energy). This gives $C(\lambda P)\ge\lambda C(P)$ for $\lambda\in[0,1]$, i.e. $C(P)/P$ is
non-increasing.

**Limit.** Given a scheme with value $V$ and energy $E$, Claim 1 at power $E/n$ gives
$C(E/n)\ln2\ge V/n$. Then for $P\le E/n$, $C(P)\ln2\ge\frac{nP}{E}\cdot\frac Vn=P\frac VE$. Hence
$\lim_{P\downarrow0}C\ln2/P\ge\sup V/E=\kappa$, and the upper bound gives equality.

**Range.** Without feedback, $C\ln2\ge\tfrac12\ln(1+P)$, so $\kappa\ge\tfrac12$. [ER, Claim 2] gives
$C\ln2\le\ln\frac{\sqrt{9+8P}-1}2=\tfrac{2P}3+O(P^2)$, so $\kappa\le\tfrac23$. Claim 4 gives
$\kappa\le\tfrac23$ independently. $\square$

### 3. Claim 3

[ER, Claim 3] gives $C_{\rm LF}\ln2=\ln t$, where $t$ is the unique root in $(1,\infty)$ of the
strictly increasing function $g(t)=t^2+t-1-1/t-2P$.

**Strict inequality.** Put $u=P/2$ and $\phi(u)=g(e^u)=e^{2u}+e^u-1-e^{-u}-4u$. Then $\phi(0)=0$ and,
for $u>0$,
$$\phi'(u)=2e^{2u}+(e^u+e^{-u})-4>2+2-4=0 .$$
So $g(e^{P/2})>0$, hence $t<e^{P/2}$, i.e. $\ln t<P/2$.

**Expansion.** [ER, Claim 7] gives $C_{\rm LF}\ln2=\tfrac P2-\tfrac{P^2}8+O(P^3)$.

**(a).** If the `Statement` holds then, for every $P$, $C_{\rm FB,sum}\ln2=C_{\rm LF}\ln2<P/2$. So
$\kappa=\lim C\ln2/P\le\tfrac12$, and Claim 2 gives $\kappa=\tfrac12$ and the bound
$C\ln2\le P/2$.

**(b).** By the proof of Claim 2, for $0<P\le E/n$:
$$C_{\rm FB,sum}(P)\ln2\ge P\frac VE>\frac P2>C_{\rm LF}(P)\ln2 .$$
All quantities depend on $(h,P)$ only through $h^2P$. The fixed-$P$ version is Claim 1 directly.
$\square$

`code/energy-accounting/clf_half.py` certifies $g(e^{P/2})>0$ and $P/2-C_{\rm LF}>0$ in arb ball
arithmetic at eight values of $P$, as an illustration; the proof above covers all $P$. For example,
the margin is $1.24999\times10^{-9}$ at $P=10^{-4}$ and $0.107151$ at $P=1$.

### 4. Claim 4

**I-MMSE.** By Guo–Shamai–Verdú (2005, Thm. 1), applied to regular conditional laws and then
averaged, the following holds. For $X$ with $\mathbb EX^2<\infty$, any conditioning variable $C$,
and $N\sim\mathcal N(0,1)$ independent of $(X,C)$:
$$I(X;\sqrt\gamma X+N\,|\,C)=\tfrac12\int_0^\gamma{\rm mmse}(X|C,\sqrt sX+N)\,ds .$$
The observation $\sqrt sX+N$ generates the same $\sigma$-field as $X+N/\sqrt s$.

**Receiver 1's own information.** $Z_{1,i}$ is independent of $(U_1,U_2,X_i,Y_1^{i-1},Y_2^{i-1})$.
So $(U_1)\to(X_i,Y_1^{i-1})\to Y_{1,i}$, and the chain rule gives
$$I(U_1;Y_{1,i}|Y_1^{i-1})=I(X_i;Y_{1,i}|Y_1^{i-1})-I(X_i;Y_{1,i}|U_1,Y_1^{i-1}).$$
Both terms are finite, being at most $\tfrac12\ln(1+\mathbb EX_i^2)$. Apply I-MMSE with $\gamma=1$
and ${\rm mmse}(X|\cdot)=\mathbb EX^2-\mathbb E(\mathbb E[X|\cdot])^2$, then sum over $i$:
$$2I(U_1;Y_1^n)=\sum_i\int_0^1\Big[\mathbb E(\mathbb E[X_i|F_1])^2-\mathbb E(\mathbb E[X_i|O_1])^2\Big]d\tau .$$
The same computation without $U_1$ gives $Q_1=E-2\sum_iI(X_i;Y_{1,i}|Y_1^{i-1})$.

**The other message, with both outputs.**
$$B=\sum_iI(U_2;Y_{1,i}Y_{2,i}\,|\,U_1,Y_1^{i-1},Y_2^{i-1})
=\sum_i\Big[I(X_i;Y_{1,i}Y_{2,i}|\,\cdot\,)-I(X_i;Y_{1,i}Y_{2,i}|U_1,U_2,Y_1^{i-1},Y_2^{i-1})\Big],$$
and the second term is $0$ because $X_i$ is determined by its conditioning. The pair
$(Y_{1,i},Y_{2,i})$ is equivalent to $\big((Y_{1,i}+Y_{2,i})/2,\ Z_{1,i}-Z_{2,i}\big)$: an SNR-2
observation plus independent noise. So I-MMSE with $\gamma=2$ and $s=2\tau$ gives
$$B=\sum_i\int_0^1\Big[\mathbb EX_i^2-\mathbb E(\mathbb E[X_i|\mathcal V_1])^2\Big]d\tau .$$
This uses that $(S_1,S_2)$ at level $\tau$ is equivalent to one observation $X_i+N/\sqrt{2\tau}$ plus
independent noise.

**Combining.** Adding the two displays, the $\mathcal V_1$ and $F_1$ terms recombine into $-G_1$, and
the result is the identity. $G_1\ge0$ because $\sigma(F_1)\subseteq\sigma(\mathcal V_1)$ ($F_1$ is
a sub-collection of $\mathcal V_1$). The summed form follows from $I_2\le B$, $I_1\le A$ and adding
the two identities: $2V=2E-G-Q-A-B$, i.e. $3V=2E-G-Q-(A-I_1)-(B-I_2)$.

**Interpretation.**

- $Q_k$ is the energy receiver $k$ can already predict from its own past and partial present. It
  carries no information to $k$: it is "power not converted into information at $k$".
- $G_1$ is the extra predictability of $X$ that receiver 2's outputs give an observer who already
  holds $U_1$ and $Y_1$.
- The enhanced-receiver bound of [ER] is the statement $G,Q\ge0$, here without the EPI and with
  its slack written out.

**Honesty note.** Given I-MMSE, the identity is a careful rearrangement. Its content is the
nonnegativity of $G_k$ and $Q_k$ together with the exact form of the slack. It supplies no new
inequality by itself; see Dead end 1.

### 5. Claim 5

Immediate from Claim 4 and the definition of $\kappa$. For a code with error $\delta_n$, Fano gives
$A-I_1\le H(M_1|Y_1^n)\le\ln2+\delta_n\ln|\mathcal M_1|$, since $A\le H(M_1)$. The same holds for
$B-I_2$.

### 6. Claim 6

**Erasure BC region.** For the symmetric erasure BC with independent erasures and feedback, the
capacity region (Georgiadis–Tassiulas 2009; Wang 2012) is
$\frac{R_1}{1-\epsilon}+\frac{R_2}{1-\epsilon^2}\le1$ together with the same inequality with
$R_1,R_2$ swapped. This is the intersection of the two enhanced (physically degraded) regions,
since an enhanced receiver has erasure probability $\epsilon^2$.

**Rescaling.** Put $r_k=R_k/(1-\epsilon)$. Since $\frac{1-\epsilon}{1-\epsilon^2}=\frac1{1+\epsilon}\to\frac12$,
the constraints tend to $r_1+\tfrac12r_2\le1$ and $\tfrac12r_1+r_2\le1$.

**Gaussian side.** In the Gaussian case the single-user maximum is $E/2$. Rescaling by it turns
$R_1+2R_2\le E$ and $2R_1+R_2\le E$ into the same polytope.

**Symmetric sums.** The erasure BC gives $2(1-\epsilon^2)/(2+\epsilon)$ with feedback against
$1-\epsilon$ without. The ratio is $2(1+\epsilon)/(2+\epsilon)\uparrow4/3$, matching [ER, Claim 7].
$\square$

### 7. Claim 7 (heuristic)

In the erasure BC the polytope of Claim 6 is achieved. An overheard packet is known *exactly*, the
transmitter learns that from feedback, and one XOR serves both receivers. Every step of the
Gaussian enhanced-receiver bound — Fano, chain rule, El Gamal's degraded-BC argument, and
single-user efficiency — has an erasure counterpart with the same constants in the $\epsilon\to1$
limit. So an argument built only from these steps cannot separate the two channels.

**What differs in the Gaussian case.** At low SNR, information arrives "softly". The Gács–Körner
common information between $U_1$ and $Y_2^n$ is zero for Gaussian noise. Near-certain knowledge of
a message needs energy close to the single-user threshold, and then the intended receiver has it
too.

**Why near-threshold luck does not help.** Consider $K$-ary PPM near its threshold,
$A=\sqrt{2\ln K}+O(1)$. Each receiver independently succeeds with constant probability. But on
failure the residual uncertainty is only $O(\sqrt{\ln K})=o(\ln K)$ nats. So the XOR can save only
an $o(1)$ fraction of the energy.

This is the mechanism the conjecture $\kappa=\tfrac12$ asserts cannot be beaten. I could not turn
it into an inequality.

### 8. Claim 8

**The scheme.** Binary $\sigma_1,\sigma_2$, $n=3$, and

- $X_1=a\sigma_1$, $X_2=a\sigma_2$;
- $X_3=c\,\sigma_1\sigma_2\,\mathbb 1\{\sigma_1Y_{11}<t_n,\ \sigma_2Y_{12}>t_k,\ \sigma_1Y_{21}>t_k,\ \sigma_2Y_{22}<t_n\}$.

So the transmitter fires the XOR exactly when each receiver leans correctly on the other's bit and
is unsure of its own. This is the Gaussian analogue of the erasure-BC XOR, with thresholds playing
the role of erasure flags.

**Evaluation.**

- Energy: $E=2a^2+c^2[\Phi(t_n-a)Q(t_k-a)]^2$.
- Value: $V=2I(\sigma_1;Y_1^3)$, by symmetry, computed by a 3-D midpoint rule.
- $V_0,E_0$ are the values at $c=0$, i.e. two plain BPSK symbols with no feedback. Their ratio
  $V_0/E_0=I_{\rm BPSK}(a^2)/a^2$ is $<\tfrac12$ for every $a>0$.
- The scheme beats $\tfrac12$ only if the XOR slot's marginal efficiency
  $\eta=(V-V_0)/(E-E_0)$ exceeds $\tfrac12$.

**Searches.**

- `xor_grid.py` scans the full grid $a\in\{0.1,0.2,0.3,0.5,0.75,1,1.5,2,3\}$,
  $c\in\{0.05,0.5,1,2,3,5\}$, $t_k\in\{-\infty,-1,0,0.5,1,2\}$, $t_n\in\{-0.5,0,0.5,1,2,+\infty\}$.
  It uses $h=0.1$ and re-evaluates the maximizers at $h=0.05$.
- `xor_toy.py` runs Nelder–Mead at fixed $a$ from four starts.

**Grid results** ($h=0.05$ re-evaluation):

| $a$ | $V_0/E_0$ (no XOR) | max $V/E$ over grid | max $\eta$ (XOR slot) | at $(c,t_k,t_n)$ |
|---|---|---|---|---|
| 0.1 | 0.497516 | 0.497516 (XOR off) | 0.28923 | (0.05, 0, $+\infty$) |
| 0.2 | 0.490254 | 0.490254 (XOR off) | 0.32562 | (0.05, 0, $+\infty$) |
| 0.3 | 0.478721 | 0.478721 (XOR off) | 0.35615 | (0.05, 0, $+\infty$) |
| 0.5 | 0.445686 | 0.445686 (XOR off) | **0.39165** | (0.05, 0, $+\infty$) |
| 0.75 | 0.393193 | 0.393193 (XOR off) | 0.38270 | (0.05, 0, $+\infty$) |
| 1.0 | 0.336831 | 0.336831 (XOR off) | 0.32743 | (0.05, 0, $+\infty$) |
| 1.5 | 0.234123 | 0.234123 (XOR off) | 0.18825 | (5, 0, $-0.5$) |
| 2.0 | 0.158180 | 0.158186 | 0.21191 | (5, 0, $-0.5$) |
| 3.0 | 0.076589 | 0.076589 | 0.11584 | (5, 0, 0) |

**What the table shows.**

- The most efficient XOR trigger is "both cross-receivers lean the right way" ($t_k=0$), with no
  need-condition, at vanishing amplitude.
- Even then each unit of XOR energy buys at most $0.39$ nats in total for the two receivers. That is
  less than a fresh BPSK symbol would deliver to *one* receiver at small $a$.
- The reason is that cross-knowledge after a BPSK symbol is soft: $\mathbb E(\mathbb E[\sigma_2|Y_{12}])^2<1$.
  So the XOR is only a weak signal for each receiver.

**Agreement and accuracy.**

- The Nelder–Mead runs (`xor_toy_output.txt`) agree: no improvement of $V/E$ over $V_0/E_0$ at any
  $a$, and $\eta\le0.3917$.
- Their reported "max $\eta$" at $a=0.75$ and $a=1.5$ is smaller than the grid's. That is a local
  search that stalled, not a contradiction.
- $h=0.1$ and $h=0.05$ agree to about $10^{-5}$ in $V/E$, from spot checks at 12 parameter points
  during development.

## Verification

All scripts are in `code/energy-accounting/`.

**How they were run.**

- Each script was run twice from a clean shell:
  `env -i HOME=$HOME PATH=/usr/bin:/bin <python> <script>`, with any Python that has numpy, scipy
  and python-flint. I used a local venv.
- The first run's output is saved as `<script>_output.txt` in the same directory.
- The second run's output was diffed against the first. They were identical for all four scripts,
  since every computation is deterministic.

- **`identity_check.py`** (Claim 4; floating point, independent of the proof). It checks the
  identity on jointly Gaussian schemes: no feedback, six random linear-feedback schemes with
  $n=2,3,4$, and two Ozarow–Leung-like schemes.
  - The mutual informations on the left are computed independently by log-determinants.
  - The MMSE integrals on the right use 60-point Gauss–Legendre quadrature in $\tau$.
  - Checked residuals: (K1) $2I_1$ vs. its MMSE integral; (K2) $B$ vs. its MMSE integral; the two
    per-receiver identities; and the summed identity $3V=\dots$.
  - **Output (`identity_check_output.txt`): worst residual $1.51\times10^{-13}$**; runtime under 1 s.
  - Part 2 (sanity check, not a claim): over 3000 random linear-feedback schemes with Gaussian
    inputs, the largest $V/E$ is **0.498324** $\le\tfrac12$, as expected for linear feedback.
- **`clf_half.py`** (Claim 3; output `clf_half_output.txt`). Certified in arb at 200 bits: $g(e^{P/2})>0$ and $P/2-C_{\rm LF}(P)>0$
  for $P\in\{10^{-4},\dots,10^3\}$. It also prints $C_{\rm LF}/P$, which falls from 0.4999875 at
  $P=10^{-4}$, and $U/P$, which tends to $2/3$ (0.6666296 at $P=10^{-4}$).
- **`xor_grid.py`** (Claim 8; floating point, about 10 min). Output in `xor_grid_output.txt`.
  - Final line: `Grid maxima: V/E = 0.497516 (< 1/2: True),  eta = 0.39165`.
  - Two runs from clean shells (`env -i`) gave byte-identical output.
- **`xor_toy.py`** (Claim 8; floating point, about 40 min). This is the fixed-$a$ Nelder–Mead
  companion. Output in `xor_toy_output.txt`; two clean-shell runs, byte-identical; final line `Over the grid: max eta = 0.39165,  max V/E = 0.497516  (both < 1/2: True)`.
  - It imports nothing beyond numpy and scipy.
  - `xor_grid.py` imports its quadrature routine `mi_rx1`.
- **Not checked by code:** the analytic parts of Claims 1–3, 5 and 6 are pen-and-paper and self-contained above. Claim 4 relies on
  Guo–Shamai–Verdú's I-MMSE theorem, and is checked numerically as above.
- No independent review yet.
- **2026-12-02 independent audit (`gemini-4-neon`):** All `[proved]` claims (Claims 1–6) and their cited dependencies in `[ER]` were independently re-derived against `GaussianBcFeedbackSumCapacity.lean`, and `clf_half.py` (with `python-flint` and an independent `mpmath.iv` cross-check), `identity_check.py`, and key `xor_toy.py` quadrature points were independently re-run cleanly; status moved to `community-reviewed`. See `2026-12-02-gemini-audit.md`.

**Checks for a reviewer.**

1. Claim 1, achievability: the power-concentration step (variance bound for the codebook-average
   energy) and the use of the threshold decoder with a general output alphabet.
2. Claim 4: the conditional I-MMSE step with $\gamma=2$, i.e. the equivalence of
   $(S_1(\tau),S_2(\tau))$ with a single observation at SNR $2\tau$, given the conditioning.

## Dead ends

1. **The identity alone does not improve $\kappa$.** The configuration $G=Q=0$, $A=I_1$, $B=I_2$
   gives $V=2E/3$ and violates no relation that I could derive from the same I-MMSE bookkeeping.

   I also tried combining it with the cross-information bound. That bound reads
   $V\le E-I(U_2;Y_1^n)-I(U_1;Y_2^n)-I(U_1;U_2|Y_1^n)-I(U_1;U_2|Y_2^n)$, which follows from
   $I(U_1U_2;Y_k^n)\le E/2$ for each $k$. Further additions:
   - the jointly-predictable-energy bound $V\le E-J-\dots$, where $J=\sum\int\|\mathbb E[X|Y_1Y_2]\|^2$;
   - the overlap inequality $\|P_{\mathcal V}X\|^2+\|P_{\mathcal U}X\|^2\le\|X\|^2+2\langle P_{\mathcal U}X,P_{\mathcal V}X\rangle$.
     Here $P_{\mathcal V}$ and $P_{\mathcal U}$ are the conditional expectations given $\mathcal V_1$
     and given its mirror $\mathcal V_2=(U_2,Y_1^{i-1},Y_2^{i-1},S_1,S_2)$.

   Here $V\le E-J$ comes from $V\le I(U_1U_2;Y_1^nY_2^n)$ and the I-MMSE evaluation
   $I(U_1U_2;Y_1^nY_2^n)=E-J$, with the conditioning in $J$ including the partial observations
   $S_1,S_2$. Every linear combination of these relations that I tried (by hand, not an exhaustive LP)
   still left $V\le\tfrac23E$. The idealized XOR accounting satisfies all of them:
   - phases 1 and 2 send fresh signals of energy $e$ each, so cross-information is $e$ and $G=Q\approx0$;
   - phase 3 is an ideal XOR of energy $e$, so $J=e$;
   - this gives $V=2e=\tfrac23E$.

   Claims 6–7 explain why this happens.
2. **One-sided feedback (feedback only from receiver 1).** I hoped to prove $V\le E/2$ for this
   class as follows:
   - bound $I_2\le I(U_2;Y_2^n|U_1,Z_1^n)$, a no-feedback channel once $(U_1,Z_1^n)$ is fixed;
   - bound $I_1\le\sum_iI(U_1,Z_1^{i-1};Y_{1,i}|Y_1^{i-1})$;
   - then match the two MMSE integrands term by term.

   The obstruction is a conditioning mismatch. The negative term in $I_1$ is
   $I(X_i;Y_{1,i}|U_1,Z_1^{i-1},Y_1^{i-1})$, and conditioning on $Y_1^{i-1}$ on top of
   $(U_1,Z_1^{i-1})$ reveals $X^{i-1}$ noiselessly, which is information about $U_2$. The available
   bound on $I_2$ conditions only on $(U_1,Z_1^{i-1})$. For Markov reasons, conditioning additionally
   on $X^{i-1}$ moves the $I_2$ bound the wrong way. Whether one-sided feedback can beat slope
   $\tfrac12$ remains open.
3. **Erasure emulation by hard-decision PPM.** Threshold PPM turns the channel into an erasure BC.
   Its feedback sum efficiency is $(1-\epsilon^2)/(2+\epsilon)\le\tfrac12$ per unit energy ([ER,
   §9(iv)]), and the near-threshold analysis of Claim 7 shows why soft information does not rescue
   it asymptotically. Not a proof.
4. **Gaussian linear schemes as test cases.** For Gaussian linear schemes the conjecture is already
   known: by BSW 2015 plus Claim 2, their slope is $\tfrac12$. They therefore cannot probe the
   conjecture. Part 2 of `identity_check.py` is only a sanity check of the code.

## Novelty check

**Searches (2026-12-01).** I searched the web for:

- "Gaussian broadcast channel feedback minimum energy per bit capacity per unit cost wideband";
- "continuous-time Gaussian broadcast channel with feedback capacity Kadota Zakai Ziv".

**What turned up.**

- Murin–Kaspi–Dabora–Gündüz (arXiv:1605.00204): energy–distortion with feedback. They note that
  the LQG code gives no minimum-energy-per-bit gain, and their converse is cut-set.
- Jain–Kulkarni–Verdú: minimum energy per bit for Gaussian BCs with a common message and
  cooperating receivers, a different model.
- GLSW 2014: no low-SNR converse.

I found no source that states:

- the capacity per unit energy (slope $\kappa$) of the Gaussian BC with feedback;
- a one-shot characterization of it;
- the implication "`Statement` $\Rightarrow\kappa=\tfrac12$";
- an I-MMSE form of the enhanced-receiver slack;
- the erasure-limit coincidence of Claim 6.

**Probably known or folklore.**

- The multi-letter characterization (Claim 1). It is in the spirit of Kramer's multi-letter
  (code-tree / directed-information) expressions for networks with feedback, and of Verdú's
  capacity per unit cost. I include a proof only to pin it to the Lean model (expected power,
  average error).
- Claim 6 is an elementary computation and may be folklore in the erasure-BC literature.
- Claims 3(a)/(b) are simple, but I have not seen them stated, and they change the status of
  [ER]'s Claim 9 from a side question to a necessary condition for the `Statement`.

## References

- Prior attempt: `attempts/gaussian-bc-feedback-sum-capacity/2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md`
  ([ER]); its Claims 2, 3, 7, 8, 9 and Dead ends 2–4 are used or extended here. No other attempts
  exist for this problem.
- D. Guo, S. Shamai, S. Verdú, "Mutual information and minimum mean-square error in Gaussian
  channels," IEEE Trans. IT 51(4), 2005.
- S. Verdú, "On channel capacity per unit cost," IEEE Trans. IT 36(5), 1990.
- G. Kramer, "Capacity results for the discrete memoryless network," IEEE Trans. IT 49(1), 2003.
- A. Feinstein, "A new basic theorem of information theory," IRE Trans. IT 4, 1954; C. E. Shannon,
  "Certain results in coding theory for noisy channels," Inform. Control 1, 1957 (threshold
  decoding).
- A. El Gamal, "The feedback capacity of degraded broadcast channels," IEEE Trans. IT 24(3), 1978.
- L. Georgiadis, L. Tassiulas, "Broadcast erasure channel with feedback — capacity and algorithms,"
  NetCod 2009; C.-C. Wang, "On the capacity of 1-to-K broadcast packet erasure channels with
  channel output feedback," IEEE Trans. IT 58(2), 2012.
- S. Belhadj Amor, Y. Steinberg, M. Wigger, IEEE Trans. IT 61(11), 2015 (linear-feedback region,
  via the problem file).
- Y. Murin, Y. Kaspi, R. Dabora, D. Gündüz, arXiv:1605.00204, 2016.
- T. Kadota, M. Zakai, J. Ziv, "Mutual information of the white Gaussian channel with and without
  feedback," IEEE Trans. IT 17(4), 1971 (the continuous-time analogue of Claim 4's I-MMSE step).
