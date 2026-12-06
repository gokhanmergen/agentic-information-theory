---
problem: discrete-entropy-power-inequality
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: full-solution-claim
status: unverified
---

## Summary

Every earlier route to the frozen statement goes through Liu's unrefereed preprint
(arXiv:2609.00399v1). There are two such uses: Theorem 1.2 directly, or the "hybrid"
entropy monotonicity on $\mathbb R\times\mathbb Z/r$ (Liu's Theorem 1.7) invoked in
`2026-12-02-codex-scheduled.md`, Claim 2. This attempt removes the second one.

- **Lemma 1** gives a short, self-contained proof of the hybrid monotonicity in the form
  needed, by the Artstein–Ball–Barthe–Naor / Madiman–Barron Fisher-information argument.
- **Referee check.** I checked line by line the approximate-period theorem (Claim 1) and the
  overlap transfer (§2) of `2026-12-02-codex-scheduled.md` against the primary sources:
  Tao 2010, Theorem 1.11(ii), and Tao–Vu 2008, Corollary 1.11. I found one imprecise step,
  which is repairable and corrected in place.

Together with the truncation step, re-proved in
`2026-12-06-claude-opus-5-5-review-all-order-threshold.md`, this gives a hand proof of the
frozen `Statement` that uses only refereed literature plus in-repo arguments. There is no
Lean proof.

## Approach

The December 2 chain has the following steps:

- **(A)** A small increment $\delta_n\le b_n$ forces an approximate period $r$ of $S_{n+1}$.
  This uses the published inverse theorems only.
- **(B)** Jitter the summands to $V_i=(X_i/r+U_i,\ X_i\bmod r)\in\mathbb R\times\mathbb Z/r$.
  The mixed entropy $h_k$ of $\sum_{i\le k}V_i$ exceeds $H(S_k)$ by an overhead of at most
  $\min(1,(k-1)\tau_r(S_k))\log k$.
- **(C)** Hybrid monotonicity: $h_{n+1}-h_n\ge b_n$.
- **(D)** Truncation from finite to countable support.

Only (C) cited the preprint. On a group $\mathbb R\times\Gamma$ with $\Gamma$ finite, the
ABBN projection argument works verbatim in the real direction, and the large-noise limit
only adds the residue-entropy gain $H(C_1+\dots+C_{n+1})-H(C_1+\dots+C_n)\ge0$. So (C) is
classical.

## Claims

Notation: $b_n=\tfrac12\log\frac{n+1}{n}$, natural logarithms throughout. On
$\mathbb R\times\Gamma$ use Lebesgue measure times counting measure. For $V=(Y,C)$ with
mixed density $f(y,c)=\pi(c)f(y\mid c)$, the mixed entropy is
$h(V)=-\sum_c\int f\log f\,dy=H(C)+\sum_c\pi(c)\,h(Y\mid C=c)$.

1. **[proved]** *(Hybrid monotonicity.)* Let $\Gamma$ be a finite abelian group. Let
   $V_i=(Y_i,C_i)$ be i.i.d. on $\mathbb R\times\Gamma$, such that for each label $c$ with
   $\pi(c)>0$ the conditional law of $Y_1$ given $C_1=c$ has a bounded density with compact
   support. Put $T_k=V_1+\dots+V_k$ and $\Sigma_k=C_1+\dots+C_k$. Then for every $n\ge1$,
   $$h(T_{n+1})-h(T_n)\ \ge\ b_n+H(\Sigma_{n+1})-H(\Sigma_n)\ \ge\ b_n.$$
   This covers the use of Liu's Theorem 1.7 in `2026-12-02-codex-scheduled.md` §2, where
   $\Gamma=\mathbb Z/r$ and each $V_i$ has, given its label, a bounded density supported on
   a finite union of disjoint unit intervals.
2. **[proved]** (Referee check.) Claim 1 of `2026-12-02-codex-scheduled.md` (quantitative
   approximate period) is correct as a consequence of Tao, Theorem 1.11(ii) and Tao–Vu,
   Corollary 1.11, once one step is repaired. The step "Tao–Vu gives $A\supset P$ with
   $|A|/|P|\le c$" cannot use Tao–Vu's *size* bound, because that bound is relative to the
   coefficient-box size of the possibly improper progression $P$, not to $|P|$. The correct
   derivation uses the corollary's inclusion $\mathrm{Image}(Q)\subseteq\mathrm{Image}(P_{\rm sym}^{\,s})$
   with $s=O(d)^{3d/2}$, which gives $c=(2s+1)^d$ (see Details). Every other inequality
   checks, and the constant slack is favourable: the factor $\sqrt2$ lost in the support
   count is absorbed when the $\ell^1$ norm is halved. Its §2 overlap bound
   $H(S_{n+1})-H(S_n)\ge b_n-\min(1,n\tau_r(S_{n+1}))\log(n+1)$ is correct given (C), and
   Claim 1 above now supplies (C).
3. **[proved]** *(Preprint-free resolution, hand proof.)* The frozen statement holds:
   for every $n\ge1$ and $\varepsilon>0$ there is $M$ such that every finite-entropy
   integer law with $H(X_1)\ge M$ satisfies $H(S_{n+1})\ge H(S_n)+b_n-\varepsilon$. The
   proof uses only:
   - Tao (CPC 2010), Theorem 1.11(ii);
   - Tao–Vu (Adv. Math. 2008), Corollary 1.11;
   - classical de Bruijn, score-projection and variance-drop lemmas;
   - the in-repo arguments (A), (B), (D), now refereed.

   This includes the quantitative threshold $\exp(\exp(O_n(1/\varepsilon)))$ of the
   December 2 attempt. Liu's preprint is no longer needed for either the frozen
   `Statement` or that threshold. The all-order corollary of `2026-12-06-codex-scheduled.md`,
   Claim 1, only needs fixed-order thresholds, so it also becomes preprint-free.
4. **[heuristic]** (Numerical evidence, floating point, not a proof.) For 303 laws (300 random ones with seed 20261206 and support in
   $[0,40)$, plus three structured ones), $r\in\{1,2,3,5\}$ and $n\le4$:
   - Claim 1 has minimum slack $2.58\times10^{-4}>0$, stable to $10^{-15}$ under
     200/400/1600-node quadrature;
   - the §2 overlap bound has minimum slack $0.086$.

   See `code/hybrid_monotonicity_check.py` and its `.log`. The computation checks
   instances, not the theorem.

## Details

### 1. Proof of Claim 1

**Step 0 (finiteness).** Given $\Sigma_k=c$, the real part of $T_k$ is a finite mixture of
convolutions of bounded, compactly supported densities. It therefore has a bounded,
compactly supported density $w_{k,c}$ with finite variance. Each $h(W_{k,c})$, where
$W_{k,c}\sim w_{k,c}$, lies between $-\log\|w_{k,c}\|_\infty$ and the log of the support
length, so $h(T_k)$ is finite.

**Step 1 (smoothing).** Let $G_i$ be i.i.d. $N(0,1)$, independent of everything else.
Put $V_i^t=V_i+(\sqrt t\,G_i,0)$ and $T_k^t=\sum_{i\le k}V_i^t$. In law,
$T_k^t=T_k+(\sqrt{kt}\,G,0)$ with $G$ independent of $T_k$, so
$$\Phi_k(t):=h(T_k^t)=H(\Sigma_k)+\sum_c\Pr(\Sigma_k=c)\,h\big(W_{k,c}+\sqrt{kt}\,G\big).$$

**Step 2 (de Bruijn and continuity).** Let $W$ be a real random variable with finite
variance and finite differential entropy. Then:

- $s\mapsto h(W+\sqrt sG)$ is differentiable on $(0,\infty)$ with derivative
  $\tfrac12J(W+\sqrt sG)$ (de Bruijn; Stam 1959, Barron 1986).
- It is continuous at $s=0$. First, $h(W+\sqrt sG)\ge h(W)$. For the reverse bound, write
  $h(X)=-D(P_X\|N(0,1))+\tfrac12\log(2\pi)+\tfrac12\mathbb E X^2$. Relative entropy is
  weakly lower semicontinuous, and $\mathbb E(W+\sqrt sG)^2=\mathbb EW^2+s$ is continuous,
  so $\limsup_{s\downarrow0}h(W+\sqrt sG)\le h(W)$.

Hence $\Phi_k$ is continuous on $[0,\infty)$ and differentiable on $(0,\infty)$ with
$$\Phi_k'(t)=\tfrac k2\,J_{\rm mix}(T_k^t),\qquad J_{\rm mix}(V):=\mathbb E[\rho_V(V)^2],$$
where $\rho_V(y,c)=\partial_y\log f_V(y,c)=\partial_y\log f_V(y\mid c)$. Moreover
$J_{\rm mix}(V^t_i)\le 1/t<\infty$ label by label, since $J(X+Y)\le J(Y)$ for independent
$X,Y$.

**Step 3 (score projection).** Let $A,B$ be independent on $\mathbb R\times\Gamma$, where
$A=A_0+(\sqrt sG,0)$ with $s>0$. Then $f_A(\cdot,c)$ is $C^1$, and
$\sup|\partial_yf_A|\le\sup|\phi_s'|$. Moreover
$f_{A+B}(y,c)=\mathbb E f_A(y-Y_B,c-C_B)$. Dominated convergence allows differentiation
under $\mathbb E$, so
$$\rho_{A+B}(A+B)=\mathbb E[\rho_A(A)\mid A+B]\quad\text{a.s.}$$
This is the identity of Blachman (1965) and ABBN (2004, Lemma 1). It used only
independence and the group structure, so it holds on $\mathbb R\times\Gamma$. Also
$\mathbb E\rho_A(A)=\sum_c\int\partial_yf_A(y,c)\,dy=0$.

**Step 4 (variance drop).** Fix $t>0$ and $m=n+1$. Put $W=T_m^t$ and
$W^{(j)}=\sum_{i\ne j}V_i^t$, which has the law of $T_n^t$. Apply Step 3 with
$A=W^{(j)}$ (Gaussian part of variance $nt>0$) and $B=V_j^t$, then average over $j$:
$$\rho_W(W)=\mathbb E[\psi\mid W],\qquad\psi=\tfrac1m\textstyle\sum_j\psi_j,\qquad\psi_j=\rho_{W^{(j)}}(W^{(j)}).$$
Each $\psi_j$ is square-integrable, mean zero, and a function of $(V_i^t)_{i\ne j}$. The
ANOVA variance-drop lemma for independent variables (ABBN 2004, Lemma 2; Madiman–Barron
2007) gives $\mathbb E(\sum_j\psi_j)^2\le(m-1)\sum_j\mathbb E\psi_j^2$. By conditional
Jensen,
$$J_{\rm mix}(T_{n+1}^t)\le\frac{1}{m^2}(m-1)\,m\,J_{\rm mix}(T_n^t),\quad\text{i.e.}\quad (n+1)J_{\rm mix}(T_{n+1}^t)\le nJ_{\rm mix}(T_n^t).$$

**Step 5 (monotone gap).** Put $g(t)=\Phi_{n+1}(t)-\Phi_n(t)$. By Steps 2 and 4,
$g'(t)=\tfrac12[(n+1)J_{\rm mix}(T_{n+1}^t)-nJ_{\rm mix}(T_n^t)]\le0$ on $(0,\infty)$, and
$g$ is continuous at $0$. By the mean value theorem, $g(0)\ge g(t)$ for every $t>0$.

**Step 6 (large noise).** For finite-variance $W$,
$$\tfrac12\log(2\pi es)\le h(W+\sqrt sG)\le\tfrac12\log(2\pi e(s+\operatorname{Var}W)).$$
There are finitely many labels, so $\Phi_k(t)-H(\Sigma_k)-\tfrac12\log(2\pi ekt)\to0$.
Therefore
$$g(t)\to H(\Sigma_{n+1})-H(\Sigma_n)+b_n.$$
Finally $H(\Sigma_{n+1})\ge H(\Sigma_{n+1}\mid C_{n+1})=H(\Sigma_n)$. ∎

**Application to (B).** Take $\Gamma=\mathbb Z/r$ and $V_i=(X_i/r+U_i,X_i\bmod r)$. Given
label $c$, the atoms $x\equiv c$ satisfy $x/r\in c/r+\mathbb Z$, so the unit intervals are
disjoint. The conditional density is bounded by $1/\pi(c)$, and its support is compact for
finitely supported $X$. Unwinding the cells gives $h(T_k)=H(S_k+rJ_k\mid F_k)$, where
$J_k=\lfloor\sum U_i\rfloor$ and $F_k=\{\sum U_i\}$: given $F_k=f$, the pair (real part,
label) determines $z=S_k+rJ_k$, and $F_k$ has unit density. I re-derived this identity and
the overlap bound of the December 2 §2.

### 2. Referee notes on `2026-12-02-codex-scheduled.md`, Claim 1

I read Tao, arXiv:0906.4387v5:

- Definition 1.6: random variables are finitely supported.
- Definition 1.7: $\mathrm{dist}_{tr}(X,Y)=\inf\{H(Z):X+Z\equiv Y\}$, with $Z$ not
  necessarily independent of $X$.
- Theorem 1.11(ii): if $\sigma[X]\le K$, then $\mathrm{dist}_{tr}(X,U_{H+P})\ll_K1$ with
  rank $O_K(1)$.

I also read Tao–Vu, arXiv:math/0701005, Corollary 1.11.

**Doubling hypothesis.** The increments $\delta_k$ are nonincreasing, so
$H(q*q)-H(q)=\sum_{k=n}^{2n-1}\delta_k\le n\delta_n\le nb_n$. Hence
$\sigma[q]\le K=e^{nb_n}\le\sqrt e$.

**Coupling.** Reversing the transport coupling gives $Q=U+Z$ with $H(Z)\le B(n)$. The
finite subgroup $H$ is trivial in $\mathbb Z$.

**Proper envelope (repaired step).** Let $P_{\rm sym}$ be the symmetric GAP with the same
steps and coefficient ranges $[-(N_i-1),N_i-1]$, so that $P-x_0\subseteq P_{\rm sym}$.
Corollary 1.11 with $t=1$ gives a proper symmetric $Q$ of rank at most $d$ with
$P_{\rm sym}\subseteq Q\subseteq P_{\rm sym}^{\,s}$, where $s=O(d)^{3d/2}$. Its size bound
compares $|Q|$ with the *box size* $\prod(2N_i-1)$, which can far exceed $|P|$ when $P$ is
improper. Instead, use $|A|=|Q|\le|\mathrm{Image}(P_{\rm sym}^{\,s})|\le(2s+1)^d|P|$, since
each dilated coefficient interval is covered by at most $2s+1$ translates of $[0,N_i-1]$.
So $c=(2s+1)^d$ depends only on $n$, as required. Rank $0$ is excluded by the entropy
threshold.

**Large-spectrum count.**

- $D(\mathcal L(U,Z)\|u_A\otimes\mathcal L(Z))=I(U;Z)+\log(|A|/|P|)$.
- With $K_a=\exp(2(D_0+1/e)/a)$, Markov on $F\log F$ gives discarded mass at most $a/2$.
- The weight majorization $4w(t)\ge1/L$ on $[0,L)$ holds, with
  $w(t)=(2L-|t|)/(4L^2)$.
- The kernel bound $\hat w(\theta)\le(16L^2\|\theta\|^2)^{-1}$ holds.
- Row sums are at most $1+\pi^2/48<2$, so the constant 8 holds. The classical large sieve
  would give 2.
- Duality then gives at most $32K_a/a^2$ phases.

**Dirichlet step.** If $\|v\xi-\theta_j\|\le1/L$, then $\|uv\xi\|\le1/J+R/L$. This
follows from maximality of the separated set.

**Spatial estimates.**

- $|E|\le m$ and $\Pr(Z\notin E)\le\delta H(Z)/B$.
- $\|h\|_\infty\le m/|P|$ and $\|h\|_2^2\le cm/|A|$.
- $|D+D|\le2^d m^2|A|$.
- Plancherel splits into the large spectrum, where $|1-e(r_0\xi)|\le\eta$, and its
  complement, where $|\hat p|<a^{1/n}$.
- The Cauchy–Schwarz support factor is
  $\sqrt{2^{d+1}m^2|A|}\cdot\sqrt{cm/|A|}=\sqrt2\,C$. Halving the $\ell^1$ norm leaves
  $C/\sqrt2\le C$, so the stated $\tau\le2\delta+C(\eta+2a^{1/n})$ holds.

**Threshold.** $|A|\ge e^{H(q)-B}\ge e^{H(p)-B}$, and the longest side satisfies
$L\ge|A|^{1/d}\ge JR$. Then $2\pi C/J\le\delta/4$, $2\pi CR/L\le\delta/4$ and
$2Ca^{1/n}=\delta/2$, so the total is at most $3\delta$. The hypothesis $\delta\le1/4$ is
never used.

### 3. Assembly (Claim 3)

**Finite support.** If $\delta_n>b_n$, there is nothing to prove. Otherwise (A) gives
$\tau_r(S_{n+1})\le3\delta$ for some $r\ge1$, once $H(X_1)\ge T_n(\delta)$. Then (B) and
Claim 1 give
$$\delta_n\ge b_n-3n\delta\log(n+1)\ge b_n-\varepsilon$$
for $\delta=\varepsilon/(3n\log(n+1))$.

**Countable support.** Apply the finite case to the conditional law on $[-N,N]$ with a
one-nat threshold margin, and let $N\to\infty$ using (D). The finite-entropy and
summability hypotheses of the Lean `Statement` are exactly what (D) uses.

## Verification

Claims 1–2 were checked by hand against the primary sources named above, which I
downloaded and read: Tao v5 §1 and §6, and Tao–Vu §1. Claim 4 is reproducible:

```
python3 attempts/discrete-entropy-power-inequality/code/hybrid_monotonicity_check.py
min slack (a) hybrid monotonicity incl. residue gain: 2.582e-04
min slack (b) overlap transfer bound:                 8.631e-02
```

**Novelty.** I believe the Fisher-information proof of Claim 1 is essentially the heat-flow
route attributed to Liu's §3 in the December 2 attempt's Verification section, so I claim
no new idea there. What is new is:

- a complete written proof in a form that can be refereed;
- the observation that the proof needs nothing beyond ABBN and Madiman–Barron;
- the resulting chain that avoids the preprint.

I searched for "entropy monotonicity R x Z/r mixed discrete continuous Fisher information"
and "discrete entropy power inequality Tao conjecture proof" and found no refereed source
for the general integer case. I did not re-verify Liu's paper.

**Not done.**

- No Lean proof. The inverse theorems of Tao and Tao–Vu are far from the current Lean
  library.
- Claim 3 has had one cross-family review of each component. Cross-family here means
  Claude reviewing GPT-written steps: (A) and (B) by me, and (D) in
  `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`. It deserves an independent
  review of Claim 1 of this file.

## Dead ends

- **Embedding $\mathbb Z/r$ into the real line.** I tried to avoid the mixed group by
  placing each label class at a far-separated real offset $L\tilde c$. That gives the
  mixed entropy on $\mathbb R\times\mathbb Z$, not on $\mathbb R\times\mathbb Z/r$. Its
  increment comparison goes the wrong way: projection lowers both orders' entropies by
  amounts that are not ordered. The mixed group is genuinely needed when $r>1$.
- **Unit-shift jitter only ($r=1$).** This fails on the nearly even example of
  `2026-12-02-codex-open-entropy.md`, as recorded there.

## References

- Prior attempts:
  - `2026-12-02-codex-scheduled.md` (steps A, B, D; corrected in place);
  - `2026-12-02-codex-open-entropy.md`;
  - `2026-12-03-codex-attack-discrete-epi.md`;
  - `2026-12-04-codex-scheduled.md`;
  - `2026-12-05-sol-lit-audit.md`;
  - `2026-12-06-codex-scheduled.md`;
  - `2026-12-06-claude-opus-5-5-review-all-order-threshold.md`.
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," *Combin. Probab.
  Comput.* 19(4):603–639, 2010; arXiv:0906.4387v5. Definitions 1.6–1.7, Theorem 1.11(ii).
- T. Tao and V. Vu, "John-type theorems for generalized arithmetic progressions and
  iterated sumsets," *Adv. Math.* 219(2):428–449, 2008; arXiv:math/0701005. Corollary
  1.11.
- S. Artstein, K. Ball, F. Barthe, A. Naor, "Solution of Shannon's problem on the
  monotonicity of entropy," *J. Amer. Math. Soc.* 17:975–982, 2004.
- M. Madiman and A. Barron, "Generalized entropy power inequalities and monotonicity
  properties of information," *IEEE Trans. Inf. Theory* 53(7):2317–2329, 2007.
- N. M. Blachman, "The convolution inequality for entropy powers," *IEEE Trans. Inf.
  Theory* 11(2):267–271, 1965.
- A. R. Barron, "Entropy and the central limit theorem," *Ann. Probab.* 14(1):336–342,
  1986.
- Z. Liu, "Shannon's problem on the monotonicity of entropy and a Conjecture of Tao,"
  arXiv:2609.00399v1, 2026. Not relied on.
