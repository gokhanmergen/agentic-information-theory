---
problem: undetected-error-exponent-dmc
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

For the BSC$(p)$, the undetected-error exponent approaches Telatar's
zero-rate value $J/2$ at a rate of exactly order $\sqrt R$:
$$
c_p\sqrt R\ \le\ J/2-E_u(\mathrm{BSC}_p,R)\ \le\ C_p\sqrt R
$$
for all sufficiently small $R>0$. The converse uses Talagrand's Sudakov
minoration for Bernoulli processes applied to the channel noise, rather
than to code distances. It beats the order $\sqrt{R/\log(1/R)}$ of every
converse previously recorded here (the first-LP bound and the packing
refinements), and its order cannot be improved. The achievability side is an
explicit Gilbert–Varshamov plus pairwise-test bound. The frozen computability
question is not addressed.

## Approach

The direct attempt on the frozen statement (computability) follows the
reductions in
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md) and
[2026-12-03-codex-wave-undetected.md](2026-12-03-codex-wave-undetected.md).
Those reductions show that the threshold machine would compute
asymptotic coding-theory quantities that are open (Manin's computability
challenge). I did not find a way past that barrier. I therefore attacked the
second-order behaviour at zero rate, which had not been determined.

All recorded converses near $R=0$ pass through a *distance* or *packing*
quantity: the pairwise Stein bound with the first LP bound, or Kabatiansky–
Levenshtein packing inside conditional lists. These leave a deficit of order
$\sqrt{R/\log(1/R)}$, which is the LP-vs-GV gap near $\delta=1/2$. The
identity
$$
\frac1M\sum_j\sum_{i\ne j}P_i(B_j)=\frac1M\sum_j
\mathbb E_{P_j}\big[\mathbf 1_{B_j}\Lambda_j\big],\qquad
\Lambda_j(y)=\sum_{i\ne j}\frac{P_i(y)}{P_j(y)},
$$
shows that the exponent is governed by the *largest competitor likelihood
ratio under the true noise*. Even when every codeword is at distance
$\approx n/2$, the maximum over $2^{nR}$ competitors of the noise
correlation $\sum_{k\in S_i}(Z_k-p)$ is of order $n\sqrt R$. This is a
Sudakov-minoration statement about the noise. It needs no distance bound
beyond Plotkin's.

## Claims

Bits throughout unless stated. Fix $0<p<1/2$ and put
$L=\log_2\frac{1-p}{p}$, $J=(1-2p)L=D(p\|1-p)$, and
$h^{-1}$ for the inverse of the binary entropy on $[0,1/2]$. $E_u$ is the
frozen exponent: maximal total and maximal undetected error, codes at all
sufficiently large $n$, $M=\lceil 2^{nR}\rceil$.

1. **[proved]** (Achievability.) For $0<R<1$, every $0<\delta<h^{-1}(1-R)$
   and every $0<\eta<1/2-p$ with $\delta D(p+\eta\|p)>R$ satisfy
   $$
   E_u(\mathrm{BSC}_p,R)\ \ge\ \delta\,D(p+\eta\,\|\,1-p)-R .
   $$
   Consequently, whenever $\sqrt{R\ln2/2}<1/4$ and $p+\sqrt{2R\ln 2}<1/2$,
   $$
   E_u(\mathrm{BSC}_p,R)\ \ge\ \frac J2-C_p\sqrt R-R,\qquad
   C_p=J\sqrt{\tfrac{\ln2}{2}}+L\sqrt{2\ln2}.
   $$

2. **[proved]**, using the cited Bernoulli Sudakov minoration.
   (Converse.) Let $L_0$ be the universal constant in Talagrand's Sudakov
   minoration for Bernoulli processes (Lemma S below). Put $D_e(p\|2p)$ for
   the divergence in nats and
   $$
   R_0(p)=\frac{1}{\ln 2}\min\Big\{\frac{D_e(p\|2p)}{16},\ \frac p4,\
   \frac{9L_0^2(1-2p)^2}{p}\Big\}.
   $$
   For every $0<R\le R_0(p)$,
   $$
   E_u(\mathrm{BSC}_p,R)\ \le\ \frac J2-\frac{L\sqrt{p\ln 2}}{24L_0}\sqrt R .
   $$
   The proof bounds the *average* undetected error. It only needs the maximal
   total error to be at most a fixed $\varepsilon<3/4$, not vanishing.

3. **[proved]** (Corollary.) $\displaystyle\lim_{R\downarrow0}
   \frac{\ln\big(J/2-E_u(\mathrm{BSC}_p,R)\big)}{\ln R}=\frac12$, and
   $J/2-E_u(\mathrm{BSC}_p,R)=\Theta(\sqrt R)$. In particular the first-LP
   converse of
   [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md),
   Claim 3, which has deficit $\sim J\sqrt{R/\log_2(1/R)}$, is not tight in
   order. The same holds for the packing bounds of
   [2026-12-03-codex-attack-undetected-error.md](2026-12-03-codex-attack-undetected-error.md),
   Claim 2, and [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md),
   Claim 3. Their gain $\gamma F$ is limited by $K(\gamma)<\ell\le R$, so
   $\gamma=O(\sqrt{R/\log(1/R)})$.

4. **[heuristic]** The same two-sided order $F_W-E_u(W,R)=\Theta(\sqrt R)$
   holds for every strictly positive binary-input DMC, where
   $F_W=\tfrac12 s_W(0,1)$ is the zero-rate value. For a general strictly
   positive DMC, $F_W-E_u(W,R)=O(\sqrt R)$ should follow from constant-
   composition expurgation with pairwise tests. The $\Omega(\sqrt R)$
   converse should hold whenever $s_W$ embeds as squared Euclidean distance,
   since a Plotkin step is then available. See Details §4 for the gap.

## Details

### 1. Achievability (Claim 1)

**Code.** Greedy (Gilbert–Varshamov) construction: since
$\binom{n}{\le d-1}\le 2^{nh(d/n)}$ for $d/n\le1/2$, and $R<1-h(\delta)$,
for all large $n$ there is a code with $M=\lceil2^{nR}\rceil$ words and
minimum distance $\ge\delta n$.

**Decoder.** For $j\ne i$ let $S_{ij}$ be the positions where $x_i,x_j$
differ, $d_{ij}=|S_{ij}|$. Let $b_{ij}(y)$ count the positions of $S_{ij}$
where $y$ agrees with $x_i$. Decode $y$ to $j$ iff
$b_{ij}(y)\le(p+\eta)d_{ij}$ for every $i\ne j$, and erase otherwise. This
rule cannot accept two messages. If both $j$ and $j'$ were accepted, then
$b_{jj'}+b_{j'j}=d_{jj'}$, since on $S_{jj'}$ the output agrees with exactly
one of the two words. That would give $d_{jj'}\le2(p+\eta)d_{jj'}$, which is
impossible because $p+\eta<1/2$.

**Total error.** Under $x_j$, $b_{ij}\sim\mathrm{Bin}(d_{ij},p)$, and the
Chernoff bound gives
$$
P_j(\text{not decoded to }j)\le\sum_{i\ne j}2^{-d_{ij}D(p+\eta\|p)}
\le M\,2^{-n\delta D(p+\eta\|p)}\to0 .
$$
This holds for every $j$, so it bounds the maximal error.

**Undetected error.** Under $x_i$, the statistic $b_{ij}$ counts agreements
with the transmitted word on $S_{ij}$, so it has the
$\mathrm{Bin}(d_{ij},1-p)$ law. Since $p+\eta<1-p$,
$$
P_i(\text{decoded to }j)\le P\big(\mathrm{Bin}(d_{ij},1-p)\le(p+\eta)d_{ij}\big)
\le 2^{-d_{ij}D(p+\eta\|1-p)} .
$$
Summing over $j\ne i$ gives $P_u\le M\,2^{-n\delta D(p+\eta\|1-p)}$. This
proves the first display.

**Explicit form.** On $[p,1/2]$, the derivative of $a\mapsto D(a\|1-p)$ is
$\log_2\frac{ap}{(1-a)(1-p)}\in[-2L,-L]$, so
$D(p+\eta\|1-p)\ge J-2L\eta$. Take $\delta=\tfrac12-x$ with
$x=(1+s)\sqrt{R\ln2/2}$ and any small $s>0$. Pinsker's inequality
$D(\delta\|\tfrac12)\ge\frac2{\ln2}x^2>R$ gives $\delta<h^{-1}(1-R)$, and
$\delta\ge1/4$ by hypothesis. Take $\eta=(1+s)\sqrt{2R\ln2}$. Pinsker gives
$\delta D(p+\eta\|p)\ge\frac14\cdot\frac{2}{\ln2}\eta^2>R$, and
$p+\eta<1/2$ for small $s$. Then
$E_u\ge(\tfrac12-x)(J-2L\eta)-R\ge \frac J2-Jx-L\eta-R$. Letting
$s\downarrow0$ proves the explicit bound.

### 2. Converse (Claim 2)

Natural logarithms in this section. Write $L_e=\ln\frac{1-p}p$ and
$J_e=(1-2p)L_e$.

**Lemma S (Talagrand).** Let $t_1,\dots,t_m\in\mathbb R^n$ satisfy
$\|t_l-t_{l'}\|_2\ge a$ for $l\ne l'$ and $\|t_l\|_\infty\le b$, and let
$\varepsilon$ be a vector of i.i.d. Rademacher signs. Then
$\mathbb E\max_l\langle t_l,\varepsilon\rangle\ge L_0^{-1}\min\{a\sqrt{\ln m},\,a^2/b\}$,
where $L_0$ is universal. Sources: [Talagrand 1993]; [Talagrand 2005,
Thm. 4.2.4]. The statement is quoted from [Bednorz–Latała, Thm. 2.7].

**Lemma B (biased noise).** Let $S_1,\dots,S_N\subseteq[n]$ satisfy
$|S_i\triangle S_k|\ge n/4$ for $i\ne k$. Let $Z\sim\mathrm{Bern}(p)^n$
and $\rho=\ln N/n$, with $\rho\le\min\{D_e(p\|2p)/16,\ p/4\}$ fixed. Then,
with probability $1-o(1)$ uniformly over such families, as $n\to\infty$,
$$
\max_i\sum_{k\in S_i}(Z_k-p)\ \ge\ n\,g-o(n),\qquad g=\frac{\sqrt{p\rho}}{8L_0}.
$$

*Proof.* Realize $Z_k=V_k(1+\varepsilon_k)/2$, with $V_k\sim\mathrm{Bern}(2p)$
and Rademacher $\varepsilon_k$, all independent. Then
$\sum_{S_i}(Z_k-p)=A_i+B_i$, where $A_i=\sum_{S_i}(V_k/2-p)$ and
$B_i=\langle t_i,\varepsilon\rangle$ with $t_i=\tfrac12\mathbf 1_{S_i}V$.

(i) Hoeffding (terms in an interval of length $1/2$) gives
$P(A_i<-\tau n)\le e^{-8\tau^2n}$. By Markov's inequality on the count,
$P(\#\{i:A_i<-\tau n\}\ge N/4)\le4e^{-8\tau^2n}$. Here
$\tau=\sqrt{p\rho}/(8L_0)$.

(ii) For $i\ne k$, the count $|(S_i\triangle S_k)\cap\operatorname{supp}V|$
has the $\mathrm{Bin}(m_{ik},2p)$ law with $m_{ik}\ge n/4$. It is below
$pm_{ik}$ with probability at most $e^{-(n/4)D_e(p\|2p)}$. The union bound
over pairs gives failure probability $\le e^{2\rho n-nD_e(p\|2p)/4}\le
e^{-nD_e(p\|2p)/8}$.

(iii) Condition on $V$ in the complement of the events in (i) and (ii), and
let $T=\{i:A_i\ge-\tau n\}$, so $|T|\ge3N/4$. For $i\ne k$ in $T$,
$\|t_i-t_k\|_2^2\ge pn/16$, so $a=\sqrt{pn}/4$ and $b=1/2$. Lemma S, with
$\rho\le p/4$ to select the first branch of the minimum, gives
$\mathbb E_\varepsilon\max_{i\in T}B_i\ge n\sqrt{p\rho}/(4L_0)-o(n)$.
Changing one $\varepsilon_k$ moves each $B_i$ by at most $1$. McDiarmid's
inequality then gives $\max_{T}B_i\ge\mathbb E_\varepsilon\max_TB_i-n^{3/4}$
with conditional probability $\ge1-e^{-2\sqrt n}$.

On the intersection, $\max_i(A_i+B_i)\ge-\tau n+n\sqrt{p\rho}/(4L_0)-o(n)
=n\sqrt{p\rho}/(8L_0)-o(n)$. $\square$

**Main argument.** Take any code with $M=\lceil2^{nR}\rceil$, regions $B_j$,
maximal total error $\le\varepsilon<3/4$, and maximal undetected error
$\beta$. With $y=x_j\oplus z$ and $S_i=\operatorname{supp}(x_i\oplus x_j)$,
$$
\ln\frac{P_j(y)}{P_i(y)}=L_e\big(|S_i|-2|z\cap S_i|\big)
=L_e\Big((1-2p)|S_i|-2\sum_{k\in S_i}(z_k-p)\Big)=:\mathrm{LLR}_{ji}.
$$
Since $\sum_{j}\sum_{i\ne j}P_i(B_j)=\sum_iP_i(\cup_{j\ne i}B_j)\le M\beta$
and $\Lambda_j\ge\max_{i\ne j}e^{-\mathrm{LLR}_{ji}}$, every message set $G$
and every $\theta$ satisfy
$$
\beta\ \ge\ \frac{|G|}{M}\,e^{-n\theta}\min_{j\in G}
P_j\big(B_j\cap\{\min_{i\ne j}\mathrm{LLR}_{ji}\le n\theta\}\big). \tag{$*$}
$$
Let $g=\sqrt{p\rho}/(8L_0)$ with $\rho=R\ln2$, set
$\kappa=g/(3(1-2p))$, and note $\kappa\le1/4$ by the third term of $R_0$.
Let $G_0$ be the set of messages $j$ with $d(x_j,x_i)>n(\tfrac12-\kappa)$
for all $i\ne j$.

*Case (a): $|G_0|<M/2$.* Each $j\notin G_0$ has some $i$ with
$|S_i|\le n(\frac12-\kappa)$. Chebyshev gives
$P_j(|Z\cap S_i|\ge p|S_i|-\sqrt n)\ge3/4$, and on that event
$\mathrm{LLR}_{ji}\le n J_e(\tfrac12-\kappa)+2L_e\sqrt n
=n L_e\big(\tfrac{1-2p}2-\tfrac g3\big)+O(\sqrt n)$. Apply $(*)$ with
$G=G_0^c$ and probability $\ge3/4-\varepsilon$.

*Case (b): $|G_0|=M_0\ge M/2$.* Each coordinate contributes at most
$M_0^2/2$ to the sum of distances over ordered pairs in $G_0$, so
$\sum_{j\ne i\in G_0}d(x_j,x_i)\le nM_0^2/2$ (Plotkin). Put
$D_j=\sum_{i\in G_0\setminus j}(d_{ji}-n(\frac12-\kappa))>0$. Then
$\sum_jD_j\le M_0n(\tfrac12+\kappa M_0)$, so at least $M_0/2$ messages
$j\in G_0$ have $D_j\le n(1+2\kappa M_0)$. For such $j$, at most
$D_j/(4\kappa n)\le M_0/2+1/(4\kappa)$ words $i\in G_0$ have
$d_{ji}\ge n(\frac12+3\kappa)$. Hence the set $N_j=\{i\in G_0\setminus j:
d_{ji}<n(\frac12+3\kappa)\}$ has $|N_j|\ge M_0/4\ge M/8$ for large $n$.
Take a subfamily of exactly $\lceil 2^{nR}/8\rceil$ of these $i$. Its sets
$S_i$ satisfy $|S_i\triangle S_k|=d(x_i,x_k)>n(\frac12-\kappa)\ge n/4$,
because both words lie in $G_0$. Lemma B applies with $\rho_n\to R\ln 2$,
and the first two terms of $R_0$ supply its hypotheses. With $P_j$-probability
$1-o(1)$,
$$
\min_{i}\mathrm{LLR}_{ji}\le L_e\Big[(1-2p)n(\tfrac12+3\kappa)
-2\max_i\sum_{S_i}(Z_k-p)\Big]
\le nL_e\big(\tfrac{1-2p}2-g\big)+o(n).
$$
Apply $(*)$ with these $\ge M/4$ messages and probability
$\ge1-\varepsilon-o(1)$.

In both cases $\beta\ge c\,e^{-n(J_e/2-L_eg/3)-o(n)}$ with $c>0$. If $E$ is
achievable, take the codes for tolerance $\varepsilon'<3/4$. This gives
$(E-\varepsilon')\ln2\le J_e/2-L_eg/3$, and letting $\varepsilon'\to0$
gives $E_u\ln2\le J_e/2-L_e\sqrt{pR\ln2}/(24L_0)$. Dividing by $\ln2$ gives
Claim 2.

### 3. Corollary (Claim 3)

Claims 1 and 2 give $c_p\sqrt R\le J/2-E_u\le C_p\sqrt R+R$ for small $R$,
which proves the limit. For the LP comparison, Claim 3 of
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md) gives the
deficit $J\sqrt{u(1-u)}$ with $u=h^{-1}(R)\sim R/\log_2(1/R)$. That is
$o(\sqrt R)$, so it is strictly weaker than Claim 2 for all sufficiently small
$R$. For the packing bounds, the gain over the zero-rate value is at most
$\gamma F+O(R)$ with $K(\gamma)<\ell\le R$. Since
$K(\gamma)=\Theta(\gamma^2\log(1/\gamma))$, this forces
$\gamma=O(\sqrt{R/\log(1/R)})$.

### 4. Gap for general channels (Claim 4)

For binary inputs and asymmetric $W$, the per-coordinate LLR law depends on
the symbol $x_{jk}$. Lemma B must then be applied separately to the two
coordinate classes, and centering is with respect to two different means. A
Plotkin step with $s_W$ is available because $s_W$ is a squared Euclidean
distance on two points. I have not written out the bookkeeping for the cross
terms, hence the label. For $|\mathcal X|>2$ without a Euclidean embedding,
no Plotkin bound for $s_W$ at the value $F_W$ is available to me.

## Verification

- All steps were checked by hand: the decoder-uniqueness argument, both
  Chernoff directions, the Plotkin bookkeeping (including the $1/(4\kappa)$
  term), conditioning on $V$ before applying Lemma S to a $V$-measurable index
  set, and the bounded-difference constant.
- Lemma S's hypotheses were checked against the statement in Bednorz–Latała
  (arXiv 1305.4292, Theorem 2.7, read 2026-12-06). I did not read
  Talagrand's original paper or book. $L_0$ is not explicit, so $c_p$ is
  inexplicit.
- Code: [`code/bsc_zero_rate_sqrt.py`](code/bsc_zero_rate_sqrt.py), run as
  `python3 bsc_zero_rate_sqrt.py`, $p=0.1$, pure Python, deterministic.
  - It evaluates the optimized Claim 1 bound, the explicit form, the first-LP
    converse and the straight-line converse for $R=10^{-1},\dots,10^{-6}$.
  - It asserts that the achievability bound is at most both converses on this
    grid and on a 399-point grid over $(0,C)$, with 0 violations.
  - Output excerpt: $J/2=1.267970$ bits, $C_p=5.225$. At $R=10^{-6}$ the
    achievable deficit is $3.08\times10^{-3}$ and the LP deficit is
    $4.97\times10^{-4}$. The local log–log slopes are $0.5001$ (achievable)
    and $0.5304$ (LP), the latter decreasing toward $1/2$ only
    logarithmically.
  - The script illustrates Claim 1 and the LP rate. It cannot check Claim 2,
    whose constant is inexplicit.
- Novelty:
  - Searched “undetected error exponent erasure decoding low rate behavior
    near zero rate BSC Telatar upper bound square root” and “Sudakov
    minoration Bernoulli processes” (Talagrand/Bednorz–Latała).
  - Checked the abstract of Moeini–Dalai–Guillén i Fàbregas
    (arXiv 2610.15420). It recovers Telatar's zero-rate value and says
    nothing about the speed of approach.
  - Checked Barg (cs/0407010), which gives achievability-type bounds for the
    BSC, and all six prior attempts here.
  - I found no converse of order $\sqrt R$ and no use of noise-side Sudakov
    minoration for erasure decoding. Claim 1 is elementary and may be implicit
    in Barg or Telatar. I claim novelty only for Claim 2 and the resulting
    order determination.
- Independent review: none yet.

## Dead ends

- **Second moment instead of Sudakov.** Paley–Zygmund applied to the count of
  competitors with $\sum_{S_i}(Z_k-p)\ge\lambda n$ fails. For sets of size
  and pairwise distance about $n/2$, the centered sums have pairwise
  correlation about $1/2$ (or $O(\kappa)$ after the $\pm1$ recentering). At
  exponentially rare thresholds the ratio
  $\mathbb E Y^2/(\mathbb EY)^2$ grows like $e^{cnR^{3/2}}$. Chaining or
  comparison (Lemma S) is genuinely needed.
- **Shattering.** Sauer–Shelah gives a shattered coordinate set of size only
  $\approx nR/\log(1/R)$. Matching the noise on it gains only order
  $R/\log(1/R)$ in the exponent.
- **Near-capacity slope via the posterior identity.** Writing
  $\Lambda_j=Me^{-i_c}-1$, with codebook information density
  $i_c=\ln(P_j/P_{\rm mix})\le\ln M$, gives no $C-R$ converse, because
  $i_c$ is not tied to $nC$ on the decoding region. The gap between the
  achievable slope $1$ and the converse slopes $>1$ near capacity
  ([2026-12-02-codex-cat-finite.md](2026-12-02-codex-cat-finite.md),
  [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md)) remains
  open.
- **Frozen computability.** Nothing here gives an effective blocklength cutoff.
  The reductions of the 2026-12-02 and 2026-12-03 attempts to open
  asymptotic coding quantities stand.

## References

- Prior attempts: 2026-12-02-codex-cat-finite.md,
  2026-12-02-codex-open-entropy.md, 2026-12-02-codex-scheduled.md,
  2026-12-03-codex-attack-undetected-error.md,
  2026-12-03-codex-wave-undetected.md, 2026-12-04-codex-scheduled.md.
- M. Talagrand, “Regularity of infinitely divisible processes,” *Ann. Probab.*
  21 (1993), 362–432.
- M. Talagrand, *The Generic Chaining*, Springer, 2005, Thm. 4.2.4.
- W. Bednorz and R. Latała, “On the boundedness of Bernoulli processes,”
  *Ann. of Math.* 180 (2014); arXiv
  [1305.4292](https://arxiv.org/abs/1305.4292), Thm. 2.7 (version read).
- S. A. Moeini, M. Dalai, A. Guillén i Fàbregas, “An upper bound to the
  undetected error exponent with erasure decoding at positive rates,”
  [arXiv 2610.15420](https://arxiv.org/abs/2610.15420) (abstract only).
- A. Barg, “Improved error bounds for the erasure/list scheme: the binary and
  spherical cases,” *IEEE Trans. Inf. Theory* 50(10), 2004;
  [cs/0407010](https://arxiv.org/abs/cs/0407010).
- İ. E. Telatar, Ph.D. thesis, MIT, 1992 (zero-rate value $J/2$, as quoted in
  Moeini et al.).
