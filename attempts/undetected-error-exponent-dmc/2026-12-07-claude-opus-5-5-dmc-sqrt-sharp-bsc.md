---
problem: undetected-error-exponent-dmc
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: community-reviewed
---

## Summary

This attempt proves two results on the zero-rate behaviour of $E_u$.

1. **Every strictly positive DMC has deficit of exact order $\sqrt R$.** Let $W$ be a
   strictly positive DMC with two distinct rows, and put
   $F_W=\max_P\sum_{x,x'}P(x)P(x')D(W_x\|W_{x'})$ (Telatar's zero-rate value). Then
   $F_W/\ln 2-E_u(W,R)=\Theta(\sqrt R)$ as $R\downarrow0$, with explicit asymptotic constants
   (the converse is a liminf statement; no explicit threshold $R_0(W)$ is given). As a
   corollary, $E_u(W,0^+)=F_W/\ln2$ for every such channel; this recovers Telatar's zero-rate
   value and is not new. The accepted Note proved this
   only for the BSC. Its referee listed the extension to asymmetric DMCs as the main missing
   piece. The "no Plotkin bound for $|\mathcal X|>2$" obstruction in
   [2026-12-06-claude-opus-5-5-zero-rate-sqrt.md](2026-12-06-claude-opus-5-5-zero-rate-sqrt.md),
   Claim 4, does not arise: the Plotkin step only needs the quadratic form that defines
   $F_W$.
2. **The BSC constant is pinned to within a factor $1/(2\sqrt{p(1-p)})$.** For $0<p<1/2$,
   $$
   L\sqrt{2p(1-p)\ln 2}\ \le\ \liminf_{R\downarrow0}\frac{J/2-E_u(\mathrm{BSC}_p,R)}{\sqrt R}
   \ \le\ \limsup_{R\downarrow0}\frac{J/2-E_u(\mathrm{BSC}_p,R)}{\sqrt R}\ \le\ L\sqrt{\tfrac{\ln2}{2}} .
   $$
   The upper/lower ratio $1/(2\sqrt{p(1-p)})$ tends to $1$ as $p\to1/2$. It is $1.67$ at
   $p=0.1$. The Note's explicit constants differ by a factor of more than $10^4$. (The Note's
   constants hold uniformly for all $R\le R_0(p)$; the new ones are liminf/limsup constants, so
   the comparison is between a non-asymptotic and an asymptotic statement.)

The converses replace the exponential-weights minoration with a sharp minoration. That
minoration combines the Sudakov–Fernique inequality with Lindeberg replacement of the channel
noise by Gaussian noise, which is accurate in the moderate-deviation regime $\rho\to0$. The
finite combinatorial steps are Lean-verified. The analytic minoration uses cited classical
theorems and is not formalized. The frozen computability statement is not addressed.

## Approach

I followed the research priorities. A direct attempt on the frozen computability question
meets the barrier recorded in
[2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md) and
[2026-12-03-codex-wave-undetected.md](2026-12-03-codex-wave-undetected.md): the threshold
machine would decide open asymptotic coding quantities. I found no way past it.

Of the listed candidates, two were tractable: the general-DMC extension and the constant for
the BSC. The positive-rate gap and the full exponent tradeoff stall at the same coding-theoretic
questions recorded in earlier attempts.

The key structural observation is that the number of competitors, $e^{n\rho}$, is tiny on the
$\sqrt\rho$ scale:
$$\max_i e^{-\mathrm{LLR}_{ji}}\le\Lambda_j=\sum_{i\ne j}e^{-\mathrm{LLR}_{ji}}\le e^{n\rho}\max_i e^{-\mathrm{LLR}_{ji}} .$$
Up to $O(\rho)$, the exponent is therefore governed by the typical value of the **closest
competitor's log-likelihood margin** under the true message. For the BSC in $\pm1$ notation
($c_i\in\{\pm1\}^n$, received $y=c_j\circ\xi$ with $\xi_k=-1$ w.p. $p$), that margin is
$\frac{L_e}2\big(\langle c_j,y\rangle-\max_{i\ne j}\langle c_i,y\rangle\big)$. The problem
then reduces to bounding $\max_{i\ne j}\langle c_i,y\rangle/n$ in terms of two pieces: a drift
$(1-2p)\langle c_i,c_j\rangle/n$, and a noise process $\langle c_i\circ c_j,\xi-(1-2p)\rangle$.

## Claims

Notation. Natural logs, written with subscript $e$, are used inside proofs; final statements
are in bits. $\rho=R\ln2$ is the rate in nats, so $M=\lceil 2^{nR}\rceil\ge e^{n\rho}$. For the
BSC, $L=\log_2\frac{1-p}{p}$, $L_e=L\ln 2$, $J=(1-2p)L$, $\sigma^2=4p(1-p)$, and
$\delta_{GV}(R)=h^{-1}(1-R)\in(0,1/2)$. For a general DMC, write
$D(x\|x')=D(W_x\|W_{x'})$ (nats), $D_{\max}=\max D(x\|x')$, and
$B=\max_{x,x',y}|\ln\frac{W(y|x)}{W(y|x')}|$. Write $v_W$ for the minimum of
$\mathrm{Var}_{W_x}\big[\ln\frac{W(Y|s)}{W(Y|s')}\big]$ over $x$ and over pairs $s,s'$ with
$W_s\neq W_{s'}$; $v_W>0$ by strict positivity. Finally,
$d_W(x^n,x'^n)=\#\{k:W_{x_k}\neq W_{x'_k}\}$.

1. **[proved]** (BSC achievability; essentially Telatar 1992, §4.4.) For every
   $0<R<1$ with $\delta_{GV}(R)>p$,
   $$E_u(\mathrm{BSC}_p,R)\ \ge\ L\big(\delta_{GV}(R)-p\big)-R,$$
   and therefore $J/2-E_u(\mathrm{BSC}_p,R)\le L\sqrt{R\ln2/2}+R$.

2. **[proved]**, using the cited Sudakov–Fernique inequality and Lindeberg principle.
   (Sharp minoration, Lemma M.) Let $\zeta_1,\dots,\zeta_n$ be independent random vectors in
   $\mathbb R^{\mathcal S}$, with $\mathcal S$ finite, each centred with
   $\|\zeta_k\|_\infty\le A$. Let $s:\mathcal I\times[n]\to\mathcal S$ be a labelling with
   $|\mathcal I|=m$, and put $V_i=\sum_k\zeta_{k,s(i,k)}$. Suppose
   $\mathbb E(V_i-V_{i'})^2\ge 2\nu$ for all $i\ne i'$. Then for every $\beta>0$,
   $$\mathbb E\max_iV_i\ \ge\ \sqrt{\nu}\;\mathbb E\max_{i\le m}g_i\;-\;C_{A,|\mathcal S|}\,\beta^2 n\;-\;\frac{\ln m}{\beta},$$
   where the $g_i$ are i.i.d. $N(0,1)$. For $\pm1$ masks with i.i.d. scalar noise of
   variance $\sigma^2$ and $|\eta|\le2$, one may take $C=1.2$.

3. **[proved]** (Sharp BSC converse.) For $0<p<1/2$,
   $\liminf_{R\downarrow0}\big(J/2-E_u(\mathrm{BSC}_p,R)\big)/\sqrt R\ \ge\ L\sqrt{2p(1-p)\ln2}$.
   The bound holds even when the maximal total error is only required to stay below a fixed
   $\varepsilon_0<1$.

4. **[proved]** (General DMC achievability.) Let $W$ be strictly positive with $F_W>0$. Then
   $F_W-\ln2\cdot E_u(W,R)\le\big(D_{\max}/\sqrt2+\sqrt2B\big)\sqrt\rho+\rho$ whenever
   $(D_{\max}/\sqrt2+\sqrt2B)\sqrt\rho<F_W$.

5. **[proved]**, using Lemma M. (General DMC converse.) Under the same hypotheses,
   $$\liminf_{\rho\downarrow0}\frac{F_W-\ln2\cdot E_u(W,R)}{\sqrt\rho}\ \ge\ \frac14\sqrt{\frac{v_WF_W}{2D_{\max}}}>0 .$$
   Together with Claim 4, $F_W/\ln2-E_u(W,R)=\Theta(\sqrt R)$, and
   $\lim_{R\downarrow0}E_u(W,R)=F_W/\ln2$.

6. **[proved]** (Lean.) The deterministic counting steps of Claims 3 and 5 are verified in
   `InfoTheory.PaperProofs.UndetectedZeroRateDmc`:
   - the quadratic-form Plotkin bound (`quadratic_plotkin`);
   - the extraction of rows with many near competitors for arbitrary additive pair costs
     (`many_near_rows`, `dmc_near_competitors`);
   - the PSD Gram bound and the two per-row averaging lemmas of the sharp BSC converse
     (`gram_offdiag_sum_ge`, `rows_with_large_mean`, `row_many_above`).

7. **[sketch]** (The exact BSC constant is a coding-theory question.) Suppose some code
   family achieved a liminf constant below $L(1-2p)\sqrt{\ln2/2}$. Expurgating its typical
   messages would then give binary codes of rate $\rho$ and relative minimum distance
   $1/2-x$ with $\rho\ge(1+c)\,2x^2$ for some $c>0$, along a sequence $\rho\to0$. That
   beats the Gilbert–Varshamov rate near $\delta=1/2$ by a constant factor. Whether such binary
   codes exist is open: none is known, and none is ruled out (the LP bound near $\delta=1/2$
   allows rate $\Theta(x^2\log(1/x))$).
   - For $p<(2-\sqrt2)/4\approx0.146$ we have $2\sqrt{p(1-p)}<1-2p$. In that range, closing
     the gap of Claim 3 *downwards* to the lower constant would require such codes.
   - Closing it *upwards* to the random-coding constant needs a lower bound on code distance
     spectra near $\langle c_i,c_j\rangle\approx(1-2p)\sqrt{2\rho}\,n$, and I have none.

## Details

### 1. BSC achievability (Claim 1)

Draw $2M$ codewords i.i.d. uniform in $\{\pm1\}^n$. Fix $\theta>0$ and $\epsilon_1>0$. The
decoder outputs $j$ iff $\langle c_j,y\rangle-\langle c_i,y\rangle\ge2\theta n$ for every
$i\ne j$; otherwise it erases.

**Uniqueness.** Two accepted messages would satisfy both inequalities with opposite signs,
which is impossible.

**Undetected error.** The decoding condition says $\mathrm{LLR}_{ji}(y)\ge L_e\theta n$. Hence
$P_i(\text{decode }j)=\mathbb E_j[\mathbf 1\,e^{-\mathrm{LLR}_{ji}}]\le e^{-L_e\theta n}$, and
$P_u(i)\le 2Me^{-L_e\theta n}$ for *every* code and every $i$.

**Total error.** Under $j$, write $a=1-2p-\epsilon_1-2\theta$. Then
$$P_j(\mathrm{fail})\le P\big(\langle c_j,y\rangle<n(1-2p-\epsilon_1)\big)+\sum_{i\ne j}P\big(\langle c_i,y\rangle>an\big)\le o(1)+2Me^{-nD_e(\frac{1+a}2\|\frac12)} .$$
The second step uses that $c_i$ is independent of $y$, so $\langle c_i,y\rangle$ is a sum of
$n$ Rademacher variables. The bound tends to $0$ when $\frac{1+a}{2}>1-\delta_{GV}(R)$, that
is, when $\theta<\delta_{GV}-p-\epsilon_1/2$.

**Expurgation.** Keep the best $M$ codewords. This at most doubles the average total error,
which therefore still vanishes, and removing competitors only helps. Hence
$E_u\ln2\ge L_e\theta-\rho$, and letting $\theta\uparrow\delta_{GV}-p$ gives the claim.

**Explicit form.** Pinsker's inequality gives $1-h(\tfrac12-x)\ge 2x^2/\ln2$, so
$\tfrac12-\delta_{GV}(R)\le\sqrt{R\ln2/2}$. Combined with $J/2=L(\tfrac12-p)$, this gives the
explicit form.

This is Telatar's positive-rate expression, as recorded in
[2026-12-06-sol-lean-undetected-sqrt.md](2026-12-06-sol-lean-undetected-sqrt.md). The proof is
included so that the statement is self-contained. It improves on the coefficient
$J\sqrt{\ln2/2}+L\sqrt{2\ln2}=(3-2p)L\sqrt{\ln2/2}$ of Claim 1 of the 2026-12-06 attempt by the
factor $3-2p$, and on the Note's coefficient $(3-2p)L\sqrt{\ln2}$ (its $C_p$ without the
additive $1$) by the factor $(3-2p)\sqrt2$. The reason is that
distance and noise combine in quadrature, $\sqrt{(1-2p)^2+\sigma^2}=1$, instead of additively.

### 2. Lemma M (Claim 2)

Let $F_\beta(z)=\beta^{-1}\ln\sum_i\exp(\beta V_i(z))$, where $V_i(z)=\sum_kz_{k,s(i,k)}$. Then
$\max_iV_i\le F_\beta\le\max_iV_i+\beta^{-1}\ln m$.

**Third derivatives.** Let $h$ be supported on block $k$. Then
$\frac{d^3}{dt^3}F_\beta(z+th)=\beta^2\,\mathbb E_\pi[(H-\mathbb E_\pi H)^3]$, where $\pi$ is
the Gibbs law on $\mathcal I$ and $H_i=h_{s(i,k)}$. Since $|H|\le\|h\|_\infty$, the third
central moment is at most $2\|h\|_\infty^3$ in absolute value.

**Lindeberg step.** Replace each $\zeta_k$ in turn by a centred Gaussian vector $\gamma_k$
with the same covariance. Chatterjee's form of the Lindeberg principle gives
$$|\mathbb EF_\beta(\zeta)-\mathbb EF_\beta(\gamma)|\le\tfrac{\beta^2}3\sum_k\big(\mathbb E\|\zeta_k\|_\infty^3+\mathbb E\|\gamma_k\|^3_\infty\big)\le C\beta^2n .$$
[Chatterjee 2006, Thm 1.1; Mossel–O'Donnell–Oleszkiewicz 2010.] Chatterjee's Theorem 1.1 is
stated for scalar coordinates. The block (vector) swap used here follows by the same
second-order Taylor argument, with the third-order remainder bounded as in the previous
paragraph, so this step is in fact self-contained.

**Gaussian step.** $G_i=V_i(\gamma)$ is a centred Gaussian process with
$\mathbb E(G_i-G_{i'})^2=\mathbb E(V_i-V_{i'})^2\ge2\nu$. The Sudakov–Fernique inequality
compares it with i.i.d. $N(0,\nu)$ variables, giving
$\mathbb E\max G\ge\sqrt\nu\,\mathbb E\max_{i\le m} g_i$. [Fernique 1975; Chatterjee,
arXiv:math/0510424.] Chaining the steps,
$$\mathbb E\max V\ge\mathbb EF_\beta(\zeta)-\tfrac{\ln m}\beta\ge\mathbb EF_\beta(\gamma)-C\beta^2n-\tfrac{\ln m}\beta\ge\mathbb E\max G-C\beta^2n-\tfrac{\ln m}\beta .$$

**Scalar BSC case.** Here $\zeta_{k,\pm}=\pm\eta_k$ with $|\eta_k|\le2$, so
$\mathbb E|\eta|^3\le2\sigma^2\le2$ and $\mathbb E|g|^3\le1.6\sigma^3$. This gives $C\le1.2$.

**Usage.** Take $m=e^{n\rho+O(1)}$ and $\beta=\rho^{1/3}$. Since
$\mathbb E\max_{i\le m}g_i\ge(1-\epsilon)\sqrt{2\ln m}$ for $m\ge m_0(\epsilon)$, the result is
$$\tfrac1n\mathbb E\max V\ge\sqrt{\nu/n}\,(1-\epsilon)\sqrt{2\rho}-(C+1)\rho^{2/3}-o(1).$$
The error terms are $o(\sqrt\rho)$.

**Concentration.** $\max_iV_i$ has bounded differences $2A$ in each independent coordinate.
McDiarmid's inequality therefore gives $\max V\ge\mathbb E\max V-n^{3/4}$ with probability
$1-o(1)$, uniformly over codes.

### 3. Sharp BSC converse (Claim 3)

Fix a code with maximal total error $\le\varepsilon_0<1$. Under message $j$, write
$y=c_j\circ\xi$, $u_i=c_i\circ c_j$, $a_{ji}=\langle c_i,c_j\rangle/n$, and
$\eta=\xi-(1-2p)\mathbf 1$. Then
$$\langle c_i,y\rangle=(1-2p)a_{ji}n+\langle u_i,\eta\rangle,\qquad\min_{i\ne j}\mathrm{LLR}_{ji}=\tfrac{L_e}2\big(\langle c_j,y\rangle-\max_{i\ne j}\langle c_i,y\rangle\big),$$
and $\langle c_j,y\rangle\le n(1-2p)+n^{3/4}$ with probability $1-o(1)$.

Change of measure gives, for any message set $\mathcal G$ and threshold $T$,
$$P_{u,\max}\ \ge\ \frac1M\sum_{j\in\mathcal G}\mathbb E_j\big[\mathbf 1_{B_j}e^{-\min_i\mathrm{LLR}_{ji}}\big]\ \ge\ \frac{|\mathcal G|}{M}e^{-nT}\min_{j\in\mathcal G}P_j\big(B_j\cap\{\min_i\mathrm{LLR}_{ji}\le nT\}\big).\tag{$*$}$$

Fix $\epsilon\in(0,1)$ and set
$$\kappa=\frac{\sigma\sqrt{2\rho}}{1-2p},\qquad\tau=\epsilon\sqrt\rho,\qquad\vartheta=\tau/2 .$$
Let $G_0=\{j:a_{ji}<\kappa\ \forall i\ne j\}$, with $M_0=|G_0|$.

**Case (a): $|G_0^c|\ge M/2$.** Each $j\notin G_0$ has a competitor $i$ with
$a_{ji}\ge\kappa$, and $\langle u_i,\eta\rangle\ge-n^{3/4}$ w.p. $1-o(1)$. Hence
$\max_i\langle c_i,y\rangle\ge(1-2p)\kappa n-n^{3/4}=\sigma\sqrt{2\rho}\,n-o(n)$.

**Case (b): $M_0\ge M/2$.**

*Plotkin step.* All pairs in $G_0$ have $a<\kappa$. The Gram matrix is PSD, so
$\sum_{j\in G_0}S_j\ge-M_0$, where $S_j=\sum_{i\in G_0\setminus j}a_{ji}$
(`gram_offdiag_sum_ge`).

*Good rows.* By `rows_with_large_mean`, at least
$M_0(\vartheta(M_0-1)-1)/((\vartheta+\kappa)(M_0-1))\approx M_0\,\epsilon/(\epsilon+2\sigma\sqrt2/(1-2p))$
rows satisfy $S_j\ge-\vartheta(M_0-1)$. This is a constant fraction $c_1(\epsilon,p)>0$ of
$M$.

*Competitor sets.* For each such $j$, `row_many_above` shows that
$N_j=\{i\in G_0\setminus j:a_{ji}\ge-\tau\}$ has
$|N_j|\ge\frac{\tau-\vartheta}{\kappa+\tau}(M_0-1)$. That is a constant fraction, so
$\ln|N_j|=n\rho-O(1)$.

*Minoration.* For $i\ne i'$ in $N_j$, $\langle u_i,u_{i'}\rangle=\langle c_i,c_{i'}\rangle<\kappa n$,
so $\mathbb E(\langle u_i,\eta\rangle-\langle u_{i'},\eta\rangle)^2\ge2\sigma^2n(1-\kappa)$.
Lemma M with $\nu=\sigma^2n(1-\kappa)$, together with McDiarmid, gives, w.p. $1-o(1)$,
$$\max_{i\in N_j}\langle c_i,y\rangle\ \ge\ -(1-2p)\tau n+n\Big[\sigma\sqrt{2\rho(1-\kappa)}(1-\epsilon)-2.2\rho^{2/3}\Big]-o(n).$$

**Conclusion.** In both cases, a set $\mathcal G$ of at least $c_1M/2$ messages has, with
$P_j$-probability $1-o(1)$,
$$\min_i\mathrm{LLR}_{ji}\le n\tfrac{L_e}2\big(1-2p-g_\rho\big)+o(n),\qquad g_\rho=\sigma\sqrt{2\rho}\,\big(1-\epsilon-O(\sqrt\rho)\big)-(1-2p)\epsilon\sqrt\rho-2.2\rho^{2/3}.$$
Intersecting with $B_j$, which has $P_j(B_j)\ge1-\varepsilon_0$, and applying $(*)$ gives
$E_u\ln2\le\frac{L_e}2(1-2p-g_\rho)$. Hence $(J_e/2-E_u\ln2)/\sqrt\rho\ge\frac{L_e}{2}g_\rho/\sqrt\rho$.
Let $\rho\to0$ and then $\epsilon\to0$. The limit is $\frac{L_e}2\sigma\sqrt2=L_e\sqrt{2p(1-p)}$.
In bits, using $\rho=R\ln2$, this is $L\sqrt{2p(1-p)\ln2}$.

**Remark (why a constant fraction suffices).** The original BSC proof needed $M/4$ messages.
Here the good-row fraction $c_1$ depends on $\epsilon$ but not on $n$, so it costs nothing in
the exponent. This freedom removes the drift penalty that otherwise halves the constant (see
Dead ends).

### 4. General DMC achievability (Claim 4)

Let $P^*$ attain $F_W$. Draw $2M$ words i.i.d. $P^{*n}$. For an ordered pair, the cost
$\mu_{ji}=\sum_kD(x_{jk}\|x_{ik})$ is an i.i.d. sum with mean $nF_W$ and range $D_{\max}$.
Hoeffding's inequality gives $P(\mu_{ji}<n(F_W-t))\le e^{-2nt^2/D_{\max}^2}$. With
$t>D_{\max}\sqrt{\rho/2}$, the expected number of bad ordered pairs is at most
$(2M)^2e^{-2nt^2/D^2_{\max}}\le M$ for large $n$. Deleting one word per bad pair leaves $M$
words, all of whose pairs are good.

**Decoder.** Accept $j$ iff $\mathrm{LLR}_{ji}\ge\mu_{ji}-\eta n$ for all $i\ne j$. Every
threshold is positive, so the decoder is unique (as in §1).

**Errors.**
- Total error: Hoeffding with range $2B$ gives
  $P_j(\mathrm{LLR}_{ji}<\mu_{ji}-\eta n)\le e^{-\eta^2n/(2B^2)}$. The union over $M$
  competitors vanishes when $\eta>B\sqrt{2\rho}$.
- Undetected error: $P_i(\text{decode }j)\le e^{-(\mu_{ji}-\eta n)}$.

Hence $E_u\ln2\ge F_W-t-\eta-\rho$.

### 5. General DMC converse (Claim 5)

Let $V_i=\sum_k\phi_k^{(x_{ik})}(Y_k)$, where
$\phi_k^{(s)}(y)=\ln\frac{W(y|s)}{W(y|x_{jk})}+D(x_{jk}\|s)$. Under $P_j$, each $\phi$ is
centred and bounded by $2B$, and $\mathrm{LLR}_{ji}=\mu_{ji}-V_i$.

Fix $\kappa>0$ with $\kappa\le F_W/2$, and let $G_0=\{j:\mu_{ji}>n(F_W-\kappa)\ \forall i\ne j\}$.

**Case (a): $|G_0^c|\ge M/2$.** Chebyshev's inequality (variance $\le4nB^2$) gives
$\min_i\mathrm{LLR}_{ji}\le n(F_W-\kappa)+n^{3/4}$ w.p. $\ge3/4$.

**Case (b): $M_0=|G_0|\ge M/2$.**

*Plotkin step.* With $P_k$ the column type of $G_0$, `quadratic_plotkin` gives
$$\sum_{i,j\in G_0}\mu_{ji}=M_0^2\sum_k\sum_{x,x'}P_k(x)P_k(x')D(x\|x')\le M_0^2nF_W .$$

*Near competitors.* `dmc_near_competitors` then yields at least $M_0/2$ rows $j$, each with
at least $M_0/2-1-F_W/(2\kappa)\ge M_0/4$ competitors satisfying $\mu_{ji}<n(F_W+3\kappa)$.
Call this set $N_j$.

*Separation.* For $i\ne i'$ in $N_j\subset G_0$,
$d_W(x_i,x_{i'})\ge\mu_{ii'}/D_{\max}>nF_W/(2D_{\max})$.

*Increment bound.* At each coordinate where $W_{x_{ik}}\neq W_{x_{i'k}}$, the difference
$\phi^{(x_{ik})}-\phi^{(x_{i'k})}$ equals $\ln\frac{W(y|x_{ik})}{W(y|x_{i'k})}$ plus a
constant. Its second moment under $W_{x_{jk}}$ is therefore $\ge v_W$. Hence
$\mathbb E(V_i-V_{i'})^2\ge v_WnF_W/(2D_{\max})=:2\nu$.

*Minoration.* Lemma M and McDiarmid give, w.p. $1-o(1)$,
$$\max_{N_j}V_i\ge n\big[A_W\sqrt\rho(1-\epsilon)-C_W\rho^{2/3}\big]-o(n),\qquad A_W=\sqrt{v_WF_W/(2D_{\max})}.$$
Then $\min_i\mathrm{LLR}_{ji}\le n\big(F_W+3\kappa-A_W\sqrt\rho(1-\epsilon)+C_W\rho^{2/3}\big)+o(n)$.

**Conclusion.** Take $\kappa=A_W\sqrt\rho/4$. Both cases give
$\min_i\mathrm{LLR}_{ji}\le n\big(F_W-\tfrac{A_W}4\sqrt\rho+\epsilon A_W\sqrt\rho+C_W\rho^{2/3}\big)+o(n)$
on at least $M/4$ messages, with probability $\ge3/4-o(1)$. Applying $(*)$ with
$\varepsilon_0<1/4$ proves Claim 5.

**The obstruction recorded on 2026-12-06 does not arise.** No Euclidean embedding of the
divergence is needed. The Plotkin step uses only the quadratic form whose maximum is $F_W$.
The minoration is label-valued, so it allows arbitrary (asymmetric) per-coordinate laws.

## Verification

**Lean.** `lean/InfoTheory/PaperProofs/UndetectedZeroRateDmc.lean` (Mathlib only; no `sorry`,
no `native_decide`).
- `lake build InfoTheory.PaperProofs.UndetectedZeroRateDmc` succeeded. The trailing
  `run_cmd` axiom guard reported "Axiom guard passed for 28 theorems" (allowlist `propext`,
  `Classical.choice`, `Quot.sound`).
- `lake env leanchecker InfoTheory.PaperProofs.UndetectedZeroRateDmc` exited 0.
- Coverage: only the counting lemmas named in Claim 6. Lemma M, the change-of-measure
  inequality $(*)$, Hoeffding, McDiarmid, and the operational assembly against the frozen
  `undetectedErrorExponent` are **not** formalized.

**By hand.**
- Third-derivative bound for log-sum-exp.
- Direction of Sudakov–Fernique (larger increments give a larger expected maximum).
- Constant-fraction counts in §3, rechecked as the exact inequalities in the Lean
  statements.
- Unit conversions $\rho=R\ln2$ and $L_e=L\ln2$.
- Claim 1 against Telatar's expression as quoted in the 2026-12-06 audit.

**Code.** [`code/bsc_sqrt_constants.py`](code/bsc_sqrt_constants.py), run as
`python3 bsc_sqrt_constants.py`; pure Python and deterministic. It tabulates the Note's
$c_p,C_p$ against the new constants for $p\in\{0.01,\dots,0.49\}$. It also checks that the
exact achievable deficit $L(\frac12-\delta_{GV})+R$ stays below $L\sqrt{R\ln2/2}+R$ and that
its ratio to $\sqrt R$ tends to $L\sqrt{\ln2/2}$ ($1.86625$ at $R=10^{-8}$, limit $1.86615$
for $p=0.1$).

| $p$ | Note ratio $C_p/c_p$ | New ratio |
|---|---|---|
| 0.1 | $3.8\times10^4$ | $1.667$ |
| 0.3 | $1.7\times10^4$ | $1.091$ |
| 0.45 | $2.7\times10^4$ | $1.005$ |

The script does not check Claims 3 and 5, which are asymptotic.

**Novelty check.**
- Searched for "undetected error exponent erasure decoding zero rate general DMC converse
  Telatar" and for "erasure list decoding error exponent low rate expurgated Sudakov-Fernique
  Gaussian comparison converse".
- Hits were Merhav (arXiv 0711.2501, 1311.7298, 1410.7005), Tan–Moulin (1402.4881),
  feedback erasure exponents (0903.4386), Miyamoto–Yang (2601.09519), and list-decoding
  packing (2107.05161, 2211.04408). None gives a $\sqrt R$ zero-rate converse, and none uses
  Gaussian comparison for erasure exponents.
- Telatar's thesis supplies the zero-rate value and the positive-rate achievability (Claim 1
  and the upper constant). The only prior $\sqrt R$ converse I know is the BSC Note and its
  attempts. Novelty is claimed for Claims 3 and 5 and for the corollary that the Θ(√R) order
  holds for all strictly positive DMCs.

**Independent review:** adversarial referee report
[2026-12-07-claude-opus-5-5-referee-dmc-sqrt.md](2026-12-07-claude-opus-5-5-referee-dmc-sqrt.md)
(all claims checked; Lean module rebuilt and kernel-replayed; four labelling/attribution
corrections applied in place; status set to `community-reviewed`).

## Dead ends

- **Sharp constant via exponential weights.** The Gibbs argument gives
  $\mathbb E\max V\ge\beta\sigma^2n(1-\kappa)(1-\mathbb E\sum_iw_i^2)$. A sharp constant
  needs $\beta\approx\sqrt{2\rho}/\sigma$, which is the critical temperature of the random
  energy model. There the overlap $\sum w_i^2$ cannot be controlled by the Jensen bound
  $Z\ge me^{\beta\bar V}$, and the second moment of $Z$ blows up like $e^{n\kappa\rho}$. Gaussian
  comparison sidesteps the overlap entirely, so I switched to it.
- **Fixed-fraction case split.** Insisting on $\ge M/4$ good messages forces
  $\tau\ge2\kappa$ in §3. The drift penalty $(1-2p)\tau$ then cancels the whole noise gain and
  gives at best $\sigma\sqrt{2\rho}/2$. Allowing an $\epsilon$-dependent constant fraction
  fixes this.
- **Closing the BSC gap.** The random-code value $\sqrt{2\rho}$ comes from distance and noise
  combining in quadrature. Beating it needs codes whose spectrum from a typical word is
  sub-binomial near $\langle c_i,c_j\rangle\approx(1-2p)\sqrt{2\rho}\,n$. Proving that no such
  code exists needs a spectral lower bound I do not have (Claim 7).
- **Frozen computability.** Not touched. The constants in Claims 4–5 are effective, but the
  converse is asymptotic in $\rho$ and gives no effective blocklength cutoff at fixed $R$.

## What remains open

- The exact constant for the BSC, in $[L\sqrt{2p(1-p)\ln2},\,L\sqrt{\ln2/2}]$. It is tied to
  GV-type questions near $\delta=1/2$ (Claim 7).
- Sharp constants for general DMCs. Claim 5's $A_W/4$ is not optimized.
- The positive-rate gap, and the frozen computability question.

## References

- Prior attempts in this directory, especially
  [2026-12-06-claude-opus-5-5-zero-rate-sqrt.md](2026-12-06-claude-opus-5-5-zero-rate-sqrt.md)
  and [2026-12-06-sol-lean-undetected-sqrt.md](2026-12-06-sol-lean-undetected-sqrt.md).
- The accepted Note under `paper/bsc-undetected-zero-rate-sqrt/` (main.tex, REVIEW.md).
- İ. E. Telatar, Ph.D. thesis, MIT, 1992, §4.4 (zero-rate value; positive-rate achievable
  expression), as quoted in the 2026-12-06 audit.
- G. D. Forney Jr., IEEE Trans. Inf. Theory 14(2), 1968.
- I. Csiszár and J. Körner, *Information Theory*, 1981, Thm 5.11.
- X. Fernique, "Regularité des trajectoires des fonctions aléatoires gaussiennes," LNM 480,
  1975 (Sudakov–Fernique).
- S. Chatterjee, "An error bound in the Sudakov–Fernique inequality," arXiv:math/0510424.
- S. Chatterjee, "A generalization of the Lindeberg principle," Ann. Probab. 34(6), 2006.
- E. Mossel, R. O'Donnell, K. Oleszkiewicz, "Noise stability of functions with low
  influences," Ann. Math. 171, 2010 (multivariate invariance).
- S. A. Moeini, M. Dalai, A. Guillén i Fàbregas, arXiv:2610.15420 (positive-rate converse).
