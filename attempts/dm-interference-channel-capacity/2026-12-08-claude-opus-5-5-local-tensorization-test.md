---
problem: dm-interference-channel-capacity
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen question asks whether the $k$-letter Han–Kobayashi (HK) hierarchy reaches
$\mathcal C(W)$ at some finite $k$. A natural way to prove that it does *not* is to show that
the doubled optimum $P^*\otimes P^*$ of level $k$ can always be improved locally at level $2k$,
by adding a small correlation between the two blocks. This attempt makes that test exact and
checks it on the Nair–Xia–Yazdanpanah (NXY) channel.

- **[proved]** If the product law is perturbed in a direction that keeps every block marginal
  fixed, every entropy in the objective has zero first variation. The second variation is an
  explicit $2\times2$ (more generally, tensor) quadratic form built from $\chi^2$ norms.
  So: positive form $\Rightarrow$ strict gain from $k$ to $2k$. Contrapositive: stabilization at
  $k$ forces the form to be negative semidefinite at every $k$-letter optimizer. The analytic
  core is kernel-checked in Lean (`InfoTheory.PaperProofs.IcTensorSecondVariation`).
- **[numerical]** On the NXY channel, the local test first fires at
  $\lambda_{\rm loc}=2.41769$. The true two-letter treating-interference-as-noise (TIN) gain
  starts at $\lambda_2^*=1.8343538$, the point where a *repetition-code branch*
  ($T_1=T_2$) overtakes one-letter TIN. That branch lies a finite distance from
  $P^*\otimes P^*$, so the transition is first order. Throughout
  $(\lambda_2^*,\lambda_{\rm loc})$ the doubled one-letter optimizer is a strict local
  maximum but not the global one.

So perturbative (local) arguments cannot see the first part of the known multi-letter gain.
A non-stabilization proof along these lines would have to control non-local branches such as
repetition coding. The frozen question stays open.

## Approach

The earlier attempts certify $\mathcal R^{(1)}_{\rm HK}\subsetneq\mathcal R^{(2)}_{\rm HK},
\mathcal R^{(3)}_{\rm HK}$ on NXY-type channels, and one-letter optimality for
$\lambda\le1.22$ (`2026-12-05-gemini-4-neon-three-level-concave-converse.md`). The window
$(1.22,\approx1.834)$ is still open (`2026-12-06-claude-opus-5-5-tin-lambda-window.md`).
To settle the *finite-$k$* question one needs a mechanism that works at every $k$. The
cleanest candidate is local: show that the $2k$-letter objective at $P^*_k\otimes P^*_k$
has a positive second variation in an inter-block correlating direction. I derived that
second variation exactly, verified it against finite differences, and compared the threshold
it predicts with the true global onset.

## Claims

Notation. Throughout, $\Phi$ is a finite linear combination $\sum_A c_A H(P_A)$ of entropies
of sub-collections $A$ of the block variables (inputs, auxiliaries, outputs). The user-controlled
law of one block is $\pi=\mu\otimes\nu$ (user 1 law $\mu$, user 2 law $\nu$, independent). The
outputs come from a fixed kernel. Two independent blocks give
$\Phi(\pi\otimes\pi)=2\Phi(\pi)$. Write $\|F\|_P^2=\sum F^2/P$ and
$\langle F,G\rangle_P=\sum FG/P$ (in nats).

1. **[proved]** (Tensor first/second variation; Lean.) Let $P_1,P_2>0$ be weights on finite
   sets, and let $F_1,F_2$ be zero-sum. Set $h(\varepsilon)=\sum\operatorname{negMulLog}
   (P_1\otimes P_2+\varepsilon F_1\otimes F_2)$. Then $h'(0)=0$, and the derivative at $0$
   of $\varepsilon\mapsto\sum F_1F_2(-\log(P_1P_2+\varepsilon F_1F_2)-1)$ (which is $h'$
   near $0$) equals $-\|F_1\|^2_{P_1}\|F_2\|^2_{P_2}$.
2. **[proved]** (Local tensorization test.) Let $g$ and $f$ be zero-sum signed measures on
   $\operatorname{supp}\mu$ and $\operatorname{supp}\nu$. Perturb the two-block law to
   $(\mu\otimes\mu+a\,g\otimes g)\otimes(\nu\otimes\nu+b\,f\otimes f)$, pushed through the
   kernel. Write $G$ and $F$ for the one-block joint signed measures obtained by replacing
   $\mu$ by $g$, respectively $\nu$ by $f$. Then $\Phi_{2}(a,b)$ has zero gradient at
   $(0,0)$, and Hessian
   $$\mathsf H=-\sum_A c_A\begin{pmatrix}\|G_A\|^4&\langle G_A,F_A\rangle^2\\
   \langle G_A,F_A\rangle^2&\|F_A\|^4\end{pmatrix}.$$
   Consequently, suppose $\pi^*$ maximizes the $k$-letter objective and $\mathsf H$ has a
   positive eigenvalue for some $(g,f)$. Then the normalized $2k$-letter maximum is strictly
   larger. This applies to $k$-letter TIN on any DM-IC (weights $\lambda_1,\lambda_2$). It
   also applies to the $k$-letter HK support of a clean-Z channel (CZI) in directions
   $\lambda\ge1$, where the support is the fixed functional
   $\lambda I(T;Y|U)+H(S)-I(U;S|Y)$. **Contrapositive:** if the hierarchy stabilizes at $k$,
   $\mathsf H\preceq0$ at every $k$-letter optimizer, for all $(g,f)$.
3. **[sketch]** (General DM-IC HK.) For a general DM-IC the HK support in a fixed direction is
   the value $v(c)$ of a linear program (LP) whose right-hand side $c$ holds the seven HK
   functionals. Each is an entropic combination that is additive over independent blocks
   when the auxiliaries are taken in pairs. Hence $c(\varepsilon)=2c^*+\tfrac{\varepsilon^2}2
   \delta+o(\varepsilon^2)$ with $\delta_j$ given by Claim 2's form for constraint $j$. By LP
   sensitivity, the gain is positive iff $\min_{y\in D^*}y\cdot\delta>0$, where $D^*$ is the
   set of optimal dual multipliers.
4. **[numerical]** (NXY, local test.) For $\Pr(Y=0|t,s)=\left[\begin{smallmatrix}1&1/2\\1&0
   \end{smallmatrix}\right]$, receiver 2 sees $S$, and the TIN objective is
   $\lambda I(T^2;Y^2)+H(S^2)$. At the doubled one-letter optimizer the correlating Hessian is
   $$\mathsf H=\begin{pmatrix}-\lambda\alpha^2&-\lambda\beta^2\\-\lambda\beta^2&
   -n^2-\lambda m^2+\lambda c^2\end{pmatrix},$$
   with $\alpha=\|W_gq\|^2_{P_Y}$, $\beta=\langle W_gq,\bar W f\rangle_{P_Y}$,
   $n=\|f\|^2_{P_S}$, $m=\|\bar Wf\|^2_{P_Y}$, $c=\sum_tP_T(t)\|W_tf\|^2_{P_{Y|t}}$, and
   $f=g=(1,-1)$. Correlating $S$ alone never helps: $\mathsf H_{bb}\approx-13$, because
   $c/n\approx0.65$ makes $\lambda(c^2-m^2)/n^2\approx0.2\lambda<1$. Correlating $T$ alone
   never helps either ($-\lambda\alpha^2<0$). Only the joint direction helps, through the
   cross term, and only for $\lambda>\lambda_{\rm loc}=2.41768967$.
5. **[numerical]** (NXY, global onset.) For $\lambda\in[1.80,2.0]$ the two-letter TIN optimum
   is $\max\{s_1,R\}$, where $R(\lambda)$ is the repetition branch: $P_{T^2}$ supported on
   $\{00,11\}$ and $P_{S^2}$ arbitrary, with the optimizer symmetric. $R=s_1$ at
   $\lambda_2^*=1.8343538$. This sharpens the bracket $(1.83,1.84)$ and the extrapolation
   $\approx1.834$ of the 2026-12-06 attempt. At $\lambda=1.84$ and $\lambda=2$ the full
   multistart optimum agrees with $R$ to $4\times10^{-9}$ bits. The optimizer has
   $P_{T^2}(01)=P_{T^2}(10)=0$, against $\approx0.25$ each in $P^*\otimes P^*$, so the
   transition is first order. Consistently, the gain grows linearly from the onset at about
   $3.3\times10^{-3}$ bits per unit $\lambda$.
6. **[numerical]** (Consequence.) On $(\lambda_2^*,\lambda_{\rm loc})\approx(1.8344,2.4177)$,
   one-letter TIN is strictly beaten at two letters, yet $P^*\otimes P^*$ is a strict local
   maximum of the two-letter problem. Correlating directions are negative definite by Claim 4.
   Mixed marginal/correlating second derivatives vanish (same zero-sum factorization). The
   marginal block is the one-letter Hessian, which is negative definite at the optimizer.
   Also, one-letter HK with $|U|=3$ equals one-letter TIN to $10^{-14}$ on
   $\lambda\in\{1.5,1.8,1.9,2.0,2.2\}$, which reproduces the earlier finding
   $\max_{\mathcal R^{(1)}_{\rm HK}}=1.1075163$ at $\lambda=2$. Hence
   $\mathcal R^{(1)}_{\rm HK}\subsetneq\mathcal R^{(2)}_{\rm HK}$ in direction $\lambda$ from
   $\lambda_2^*$ on: rigorous at $\lambda=2$ by the 2026-11-26 certificate, numerical
   elsewhere. Neither the HK nor the TIN gain is visible to the local test below
   $\lambda_{\rm loc}$.
7. **[conjectural]** For every $k$, the onset of $\mathcal R^{(k)}_{\rm HK}\subsetneq
   \mathcal R^{(k+1)}_{\rm HK}$-type gains on CZI channels comes from non-local
   (code-structured) branches, not from the local second variation. If so, a
   non-stabilization proof must be global, for example a family of explicit structured codes
   whose gain is strictly increasing in $k$.

## Details

### 1. Lean core (Claim 1)

`lean/InfoTheory/PaperProofs/IcTensorSecondVariation.lean`, namespace
`InfoTheory.PaperProofs.IcTensorSecondVariation`:

- `tensor_firstOrder_zero`: $\sum_{a,b}F_1(a)F_2(b)\,(-\log(P_1(a)P_2(b))-1)=0$ for
  $P_i>0$ and $\sum F_i=0$;
- `hasDerivAt_tensor_perturb_zero`: `HasDerivAt (ε ↦ ∑ negMulLog (P₁P₂ + ε F₁F₂)) 0 0`;
- `tensor_chiSq_mul`: $\sum (F_1F_2)^2/(P_1P_2)=\|F_1\|^2\|F_2\|^2$;
- `hasDerivAt_firstVariation`: the first-variation expression has derivative
  $-\|F_1\|^2\|F_2\|^2$ at $0$.

The module ends with a `run_cmd` guard rejecting non-standard axioms.
`lake build InfoTheory.PaperProofs.IcTensorSecondVariation` succeeds with 0 errors.
`lake env leanchecker InfoTheory.PaperProofs.IcTensorSecondVariation` exits with 0. The
restriction to $P_i>0$ is the support restriction used in Claim 2. All perturbations there
are supported inside the support of the base law.

### 2. Proof of Claim 2

The two-block joint law is
$J_{a,b}=J\otimes J+a\,G\otimes G+b\,F\otimes F+ab\,K\otimes K$, where $K$ replaces both
$\mu$ by $g$ and $\nu$ by $f$. The first term is the product of the one-block joint law with
itself. Each of $G,F,K$ has total mass $0$, because $g$ or $f$ appears as a factor and the
kernel preserves mass. Marginalizing to a sub-collection $A$ (in each block) commutes with
the tensor structure, so $P_A$ is perturbed by $aG_A\otimes G_A+bF_A\otimes F_A+ab
K_A\otimes K_A$ with zero-mass factors. Every perturbing term is absolutely continuous with
respect to $P_A\otimes P_A$: a nonzero entry needs $g(\cdot)\ne0$ or $f(\cdot)\ne0$, hence
positive base mass. So $H(P_A(\cdot))$ is $C^\infty$ near $(0,0)$ and
$J_{a,b}\ge0$ for small $(a,b)$. The first-order term of $H$ in any zero-mass tensor
direction $X_1\otimes X_2$ is $-\sum X_1X_2(\log P+\log P)=0$ (Claim 1). This handles the
$a$ and $b$ terms and the $ab$ term, which enters the second-order expansion only linearly.
The quadratic term is $-\tfrac12\|aG_A\otimes G_A+bF_A\otimes F_A\|^2_{P_A\otimes P_A}
=-\tfrac12(a^2\|G_A\|^4+2ab\langle G_A,F_A\rangle^2+b^2\|F_A\|^4)$, using Claim 1's
product identity and its polarization. Summing with weights $c_A$ gives $\mathsf H$. If
$v^\top\mathsf Hv>0$ then $\Phi_2(tv)>\Phi_2(0)=2\Phi(\pi^*)$ for small $t$, so the
$2k$-letter maximum exceeds twice the $k$-letter maximum. For CZI in directions $\lambda\ge1$
the HK support is $\max[\lambda I(T;Y|U)+H(S|U)+I(U;Y)]$. This uses NXY Prop. 1 and the
pentagon-vertex computation, recorded as Claim 4 of
`2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`. Time sharing does not help, since
the vertex value is linear in the time-sharing law. This is a fixed entropic combination, so
the argument applies verbatim with $(U,S)$ as user 2's controlled variable.

### 3. NXY specialization (Claim 4)

The terms of $\lambda[H(Y)-H(T,Y)+H(T)]+H(S)$ give:

- $H(S)$: $G_S=0$, $\|F_S\|^2=n$;
- $H(Y)$: $G_Y=W_gq$, $F_Y=\bar Wf$;
- $H(T)$ and $H(T,Y)$: $\|G_T\|^2=\|G_{TY}\|^2=\|g\|^2$ (they cancel),
  $\langle G_{TY},F_{TY}\rangle=\sum_tg(t)\sum_y(W_tf)(y)=0$, and $\|F_{TY}\|^2=c$.

This yields the displayed $\mathsf H$. The script checks it against central finite
differences of the exact two-letter objective; the maximum deviation is $2.6\times10^{-7}$
at step $10^{-4}$.

| $\lambda$ | $p^*$ | $q^*$ | $s_1$ (bits) | $\mathsf H_{bb}$ | $\lambda_{\max}(\mathsf H)$ |
|---:|---:|---:|---:|---:|---:|
| 1.2 | 0.509594 | 0.464512 | 1.0619094 | −14.35 | −5.90e−2 |
| 1.8344 | 0.508245 | 0.442699 | 1.0977432 | −13.41 | −5.24e−2 |
| 2.0 | 0.507849 | 0.436547 | 1.1075163 | −13.15 | −4.32e−2 |
| 2.4 | 0.506800 | 0.420726 | 1.1319311 | −12.49 | −2.53e−3 |
| 2.5 | 0.506514 | 0.416529 | 1.1382273 | −12.32 | +1.28e−2 |
| 3.0 | 0.504895 | 0.393744 | 1.1710172 | −11.39 | +1.33e−1 |

### 4. Global onset (Claim 5)

$R(\lambda)-s_1(\lambda)$ in bits:

| $\lambda$ | $R-s_1$ |
|---|---|
| 1.80 | $-1.05\times10^{-4}$ |
| 1.83 | $-1.37\times10^{-5}$ |
| 1.835 | $+2.04\times10^{-6}$ |
| 1.84 | $+1.795\times10^{-5}$ |

Brent root: $\lambda_2^*=1.8343538$. At $\lambda=1.84$ the full two-letter optimum is
$P_{T^2}=(0.49685,0,0,0.50315)$ and $P_{S^2}=(0.16442,0.27821,0.27821,0.27917)$. At
$\lambda=2.5$ the full optimizer is still a repetition code, but now with $P_{S^2}(00)=0$. The
script's restricted `rep` multistart is stuck at a worse point there ($4.5\times10^{-3}$ vs
$7.9\times10^{-3}$), so `rep` values are lower bounds on the branch. Near the onset they agree
with the full optimizer.

## Verification

- Lean: build and leanchecker clean (see Details §1). The Lean core does not cover the
  multivariate assembly in Claim 2 or the LP step in Claim 3.
- `code/tensor_second_variation_nxy.py` (log: `code/tensor_second_variation_nxy.log`; seeds
  0/1; numpy and scipy; about 2 min). It recomputes every number above. The analytic Hessian
  matches finite differences, and the one-letter values reproduce the 2026-12-06 log to 7
  digits.
- Claims 4–6 are floating-point optimizations without interval certification. The location
  of $P^*$ and the threshold digits are numerical. Only the $\lambda=2$ separation is
  independently certified (2026-11-26 file).
- No independent reviewer yet.

## Dead ends

- **Local (second-variation) proof of the onset of two-letter gains.** It fails on the NXY
  channel: the local test is silent on $(\lambda_2^*,\lambda_{\rm loc})=(1.8344,2.4177)$,
  although two-letter TIN strictly wins there. The gain comes from a repetition-code branch at
  finite distance from $P^*\otimes P^*$. So no Taylor or perturbation argument around the
  doubled optimizer can prove the separation in this range, and an inductive local argument
  ("the $k$-letter optimizer is always locally improvable at $2k$") cannot start at $k=1$
  there.
- **Higher tensor powers do not rescue the local test.** With $F^{\otimes m}$ across $m$ blocks
  of the same optimizer, the same computation gives the form
  $-\sum_Ac_A\|F_A\|^{2m}$. For TIN on CZI this is $-(n^m+\lambda m_Y^m-\lambda c^m)$, where
  $c/n<1$ ($\chi^2$ contraction). The positive part therefore decays geometrically in $m$:
  correlating many blocks infinitesimally is weaker, not stronger. [sketch]
- **Correlating only the interferer's codeword** (the natural "make $S$ structured" move) is
  locally strictly harmful on NXY at every tested $\lambda\le3$ ($\mathsf H_{bb}\approx-11$
  to $-14$). The local gain needs joint $T$–$S$ correlation.

## Novelty check

Second-order ($\chi^2$) expansions of entropy, and perturbation arguments around product
distributions, are standard in Marton/broadcast-channel evaluations by Gohari, Anantharam,
Nair and coauthors (Geng–Gohari–Nair–Yu 2014; Anantharam–Gohari–Nair). The tensor first-order
cancellation in Claim 1 is elementary. I claim no novelty for Claims 1–3 as techniques. The new
content is their use as a stabilization test for the HK/TIN hierarchy, and the NXY-specific
findings (Claims 4–6): the exact local threshold, the sharpened onset $\lambda_2^*$, the
repetition-branch identification, and the first-order (non-perturbative) nature of the
transition. Sources checked: the problem file, all eight prior attempts in this directory, and
the references they cite (NXY ISIT 2015 Props. 1–2 and Table 1; Gohari–Nair 2022;
Gohari–Nair–Zhao 2024; Zhao–Nair–Gohari 2026). No new live literature search was done in this
session (time budget). I know of no paper that reports the NXY onset $\lambda_2^*$ or
$\lambda_{\rm loc}$.

## References

- C. Nair, L. Xia, M. Yazdanpanah, "Sub-optimality of Han–Kobayashi achievable region for
  interference channels," ISIT 2015 (arXiv:1502.02589).
- Y. Geng, A. Gohari, C. Nair, Y. Yu, "On Marton's inner bound and its optimality for classes
  of product broadcast channels," IEEE Trans. Inf. Theory 60(1), 2014.
- Prior attempts: `2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`,
  `2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`, `2026-12-02-codex-open-network.md`,
  `2026-12-02-codex-solve-wave2.md`, `2026-12-02-gemini-audit.md`, `2026-12-03-codex-attack-dmic.md`,
  `2026-12-05-gemini-4-neon-three-level-concave-converse.md`,
  `2026-12-06-claude-opus-5-5-tin-lambda-window.md`.
