---
problem: conditional-entropy-power-conjecture
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt targets the subcase that
`2026-12-05-gemini-4-neon-equality-manifold-and-smoothing.md` lists as open: Gaussian
outer summands $X\sim\mathcal N(0,A)$, $Y\sim\mathcal N(0,B)$ with **non-proportional**
covariances in $d\ge2$, and an arbitrary common summand $W$.

1. **Small common summand.** For every $d$, all $A,B\succ0$ and every non-Gaussian $W_0$
   with finite entropy and second moment, the strong EPI holds strictly for
   $(G_A,G_B,\varepsilon W_0)$ for all small $\varepsilon>0$. Equivalently, it holds for
   $(G_{tA},G_{tB},W_0)$ for all large $t$. The leading coefficient is explicit
   (Claim 1, proved).
2. **Two Courtade instances.** Two of the three choices of common summand in the triple
   $(W,G_A,G_B)$ are covered by Courtade's theorem. Combined with Shannon's EPI they imply
   the third choice exactly when $A\propto B$. This gives a Costa-free proof of the
   proportional case and an explicit sufficient condition for the non-proportional case
   (Claim 2, proved). At non-proportional Gaussian equality points the argument provably
   loses, so it cannot settle the open subcase (Dead Ends).
3. **Search in $d=2$.** An optimizer-driven search used Gaussian $X,Y$ with free
   covariances and $W$ a strongly non-Gaussian 2D mixture. It also tested the first-order
   ($Y\to0$) Fisher condition. It found no violation (Claims 4–5, numerical).

The unrestricted inequality, and the non-proportional Gaussian-outer subcase at
intermediate scales, remain open.

## Approach

With Gaussian outer summands every term is the entropy of $W$ plus Gaussian noise. That
makes two regimes accessible: the I–MMSE expansion when $W$ is small, and Courtade's
theorem applied with $G_A$ or $G_B$ as the common summand. Earlier attempts cover the
opposite regimes. `2026-12-03-codex-attack-conditional-epi.md` (Claim 2) treats small outer
summands. `2026-12-05-gemini-…` (Claim 3) treats $W$ smoothed by large isotropic noise.
`2026-12-02-codex-open-entropy.md` (Claim 1) treats proportional Gaussian outer summands
at all scales.

## Claims

Notation: $G_M\sim\mathcal N(0,M)$, independent. Put $\alpha=\det A^{1/d}$,
$\beta=\det B^{1/d}$ and $\gamma=\det(A+B)^{1/d}$, so $\gamma\ge\alpha+\beta$ by Minkowski,
with equality iff $A\propto B$. Write $\Delta=N(X+W)N(Y+W)-N(X+Y+W)N(W)-N(X)N(Y)$.

1. **[proved] Small common summand / large Gaussian outer summands.** Let $d\ge1$ and
   $A,B\succ0$ be arbitrary. Let $W_0$ have a density with finite differential entropy,
   finite second moment and covariance $\Sigma_0$. Then, as $\varepsilon\downarrow0$,
   $$
   \frac{\Delta(G_A,G_B,\varepsilon W_0)}{\varepsilon^2}\ \longrightarrow\
   \frac{\alpha\beta}{d}\operatorname{Tr}\big((A^{-1}+B^{-1})\Sigma_0\big)-\gamma N(W_0)
   \ \ge\ \gamma\big(\det\Sigma_0^{1/d}-N(W_0)\big)\ \ge 0 .
   $$
   The middle term is strictly positive when $W_0$ is non-Gaussian. So the strong EPI holds
   strictly for all small $\varepsilon$. By scaling ($N(cV)=c^2N(V)$, so
   $\Delta$ scales by $c^4$), the same holds for $(G_{tA},G_{tB},W_0)$ for all
   $t\ge t_0(W_0,A,B)$. Gaussian $W_0$ is covered by Courtade's theorem.
2. **[proved] Two Courtade instances and EPI imply the proportional case.** For Gaussian
   $X=G_A$, $Y=G_B$ and arbitrary $W$ (finite entropy and second moment), write
   $n_0=N(W)$, $n_A=N(W+G_A)$, $n_B=N(W+G_B)$ and $n_V=N(W+G_A+G_B)$. Then
   $$
   \gamma^2\big(n_An_B-n_0n_V-\alpha\beta\big)\ \ge\
   \alpha\beta\big[(n_V-n_0)^2-\gamma^2\big]-\big(\gamma^2-(\alpha+\beta)^2\big)n_0n_V .
   $$
   If $A\propto B$, the right side is $\ge0$, which reproves `2026-12-02-codex-open-entropy.md`
   Claim 1 in every $d$ without Costa's concavity. For non-proportional $A,B$, the right side
   being $\ge0$ is a sufficient condition.
3. **[sketch] Non-Gaussian outer summands, small common summand.** Let $X_0,Y_0$ satisfy
   $h(U+\delta W)=h(U)+\tfrac{\delta^2}{2}\operatorname{Tr}(J(U)\Sigma_W)+o(\delta^2)$ for
   $U\in\{X_0,Y_0\}$ and the given $W$. This holds, for example, when $U$ is a bounded vector
   plus a nondegenerate Gaussian and $W$ is too, by the smoothness argument of
   `2026-12-03-codex-attack-conditional-epi.md` §2. Assume also that the same expansion holds
   for the Gaussian $W^*\sim\mathcal N(0,\Sigma_W)$, and that $N(X_0+Y_0+\delta W)\to N(X_0+Y_0)$.
   Then for non-Gaussian $W$ the strong EPI holds strictly for $(X_0,Y_0,\delta W)$ for all
   small $\delta$.
4. **[numerical, not certified] Full inequality, $d=2$, Gaussian outer summands.** Take $W$ to
   be an equal-weight 2-, 3- or 4-component mixture at fixed well-separated means, with free
   component covariances whose eigenvalues lie in $[0.005,0.25]$. Let $A,B$ be free with
   eigenvalues in $[e^{-5},e^4]$. Over 13 Powell runs the minimum of the ratio
   $\mathrm{LHS}/\mathrm{RHS}$ was $1+5.2\times10^{-4}$. Every run ended on the box boundary:
   tiny $A,B$ (the regime of `2026-12-03` Claim 2) or huge $A,B$ (Claim 1 here). None ended at
   an interior point.
5. **[numerical, not certified] First-order (Fisher) condition, $d=2$.** For the same frozen
   $W$ and free $A$, the necessary condition
   $F=N(W)N(W+G_A)\det(J(W)-J(W+G_A))^{1/2}/\det A^{1/2}\ge1$ (Gemini Claim 4.2) had minimum
   $F=1.617$ over 10 runs. This is far from violation. With $W$ unconstrained, every run
   collapses to Gaussian $W$, where $F\equiv1$.

## Details

### Claim 1

Fix $M\succ0$ and put $S=G_M+\varepsilon W_0$. Then $h(S)=h(G_M)+I(W_0;S)$. Whitening gives
$I(W_0;S)=I(U;\sqrt{\gamma'}\,U+Z)$ with $U=M^{-1/2}W_0$, $Z\sim\mathcal N(0,I)$ and
$\gamma'=\varepsilon^2$. The I–MMSE relation (Guo–Shamai–Verdú 2005; it holds for any input
with finite second moment) gives $I(\gamma')=\tfrac12\int_0^{\gamma'}\mathrm{mmse}(s)\,ds$.

*Continuity of mmse at $0$.* Here is a self-contained proof. Write $V=U-\mathbb EU$ and
$Y_s=\sqrt sU+Z$. We have $\operatorname{Tr}\operatorname{Cov}U-\mathrm{mmse}(s)=\|\mathbb E[V\mid Y_s]\|_2^2$.
Split $V=V\mathbf 1\{|V|\le R\}+V\mathbf 1\{|V|>R\}$, with $L^2$ norm of the second part at
most $\eta_R\to0$. For the bounded part, $|\mathbb E[V_R\mid Y_s]-\mathbb EV_R|\le
2R\,\mathrm{TV}(P_{U\mid Y_s},P_U)$. Pinsker's inequality and $\mathbb E\,D(P_{U\mid Y_s}\|P_U)=I(U;Y_s)\le
s\operatorname{Tr}\operatorname{Cov}U/2$ give
$\|\mathbb E[V_R\mid Y_s]-\mathbb EV_R\|_2^2\le 4R^2\cdot\tfrac12 I(U;Y_s)\to0$. Also
$|\mathbb EV_R|\le\eta_R$. Hence $\mathrm{mmse}(s)\to\operatorname{Tr}\operatorname{Cov}U=\operatorname{Tr}(M^{-1}\Sigma_0)$.

Therefore $h(G_M+\varepsilon W_0)=h(G_M)+\tfrac{\varepsilon^2}{2}\operatorname{Tr}(M^{-1}\Sigma_0)+o(\varepsilon^2)$
and
$$
N(G_M+\varepsilon W_0)=\det M^{1/d}\Big(1+\tfrac{\varepsilon^2}{d}\operatorname{Tr}(M^{-1}\Sigma_0)+o(\varepsilon^2)\Big).
$$
Apply this with $M=A,B,A+B$, and use $N(\varepsilon W_0)=\varepsilon^2N(W_0)$ exactly:
$$
\Delta=\alpha\beta\tfrac{\varepsilon^2}{d}\operatorname{Tr}\big((A^{-1}+B^{-1})\Sigma_0\big)
-\varepsilon^2\gamma N(W_0)+o(\varepsilon^2).
$$
For the lower bound, AM–GM on the eigenvalues of $\Sigma_0^{1/2}(A^{-1}+B^{-1})\Sigma_0^{1/2}$
gives $\tfrac1d\operatorname{Tr}((A^{-1}+B^{-1})\Sigma_0)\ge\det(A^{-1}+B^{-1})^{1/d}\det\Sigma_0^{1/d}$.
Next, $\alpha\beta\det(A^{-1}+B^{-1})^{1/d}=\det\!\big(A(A^{-1}+B^{-1})B\big)^{1/d}=\det(A+B)^{1/d}=\gamma$.
Finally, $N(W_0)\le\det\Sigma_0^{1/d}$, with equality iff $W_0$ is Gaussian. (A density forces
$\Sigma_0\succ0$.) $\square$

The limit vanishes iff $W_0$ is Gaussian with $(A^{-1}+B^{-1})\Sigma_0\propto I$. This is the
$C\to0$ limit of the Gaussian equality manifold $AC^{-1}B=\kappa(A+B+C)$ of `2026-12-05-gemini-…`
Claim 1, as it should be. `code/check_small_common_summand.py` (log alongside) confirms the
expansion numerically. It uses $A=\operatorname{diag}(3,0.3)$, $B$ a $0.6$-rad rotation of
$\operatorname{diag}(0.2,2.5)$, and a 3-component $W_0$. The values of $\Delta/\varepsilon^2$ are
$1.5441,1.5146,1.5013,1.4992$ at $\varepsilon=0.5,0.25,0.1,0.05$, against the predicted
$1.4985$.

### Claim 2

The strong EPI with Gaussian common summand is Courtade's theorem (2018). Apply it to the
same triple with common summand $G_A$, outer summands $W,G_B$, and also with common summand
$G_B$, outer summands $W,G_A$:
$$
(\mathrm{C}_A)\ \ n_A\gamma\ \ge\ n_V\alpha+n_0\beta,\qquad
(\mathrm{C}_B)\ \ n_B\gamma\ \ge\ n_V\beta+n_0\alpha .
$$
Multiply them: $\gamma^2n_An_B\ge\alpha\beta(n_0^2+n_V^2)+(\alpha^2+\beta^2)n_0n_V$. Subtracting
$\gamma^2(n_0n_V+\alpha\beta)$ and regrouping gives the displayed inequality. If $A\propto B$,
then $\gamma=\alpha+\beta$, and Shannon's EPI $n_V\ge n_0+\gamma$ (applied to $W+G_{A+B}$) makes
the right side $\ge0$. That EPI is strict for non-Gaussian $W$, which gives strictness.
$\square$

The same algebra holds for any independent triple $(W,X,Y)$, with $N(X+Y)$ in place of
$\gamma$. Two strong-EPI instances (common $X$, common $Y$) together with $N(X+Y)=N(X)+N(Y)$
imply the third (common $W$).

### Claim 3 (sketch)

The expansion gives
$\Delta/\delta^2\to\tfrac{N(X_0)N(Y_0)}{d}\operatorname{Tr}((J(X_0)+J(Y_0))\Sigma_W)-N(X_0+Y_0)N(W)$.
The same limit with $W$ replaced by $W^*\sim\mathcal N(0,\Sigma_W)$ is $\ge0$ by Courtade's
theorem. The first term depends on $W$ only through $\Sigma_W$. So the limit for $W$ exceeds
the one for $W^*$ by $N(X_0+Y_0)(\det\Sigma_W^{1/d}-N(W))>0$. The only unproved input is the
expansion for a non-Gaussian perturbation, which is why the label is `[sketch]`.

## Dead Ends

1. **The two-Courtade route cannot reach non-proportional equality points.** Take
   $A=\operatorname{diag}(2,\tfrac12)$, $B=\operatorname{diag}(\tfrac12,2)$, $W\sim\mathcal N(0,I_2)$.
   This triple is on the equality manifold: $n_An_B=\tfrac92=n_0n_V+\alpha\beta$, with
   $\alpha=\beta=n_0=1$, $\gamma=\tfrac52$, $n_A=n_B=\sqrt{9/2}$, $n_V=\tfrac72$. But
   $(\mathrm C_A)$ is strict: $\tfrac52\sqrt{9/2}\approx5.30>4.5$. The product bound then
   gives only $n_An_B\ge(4.5)^2/(2.5)^2=3.24<4.5$. Any argument that only combines
   $(\mathrm C_A)$, $(\mathrm C_B)$ and EPI loses near this manifold. The first-order
   ($B\to0$) versions of $(\mathrm C_A)$, $(\mathrm C_B)$ fail the same way. Each is tight only
   when $\operatorname{Tr}(A^{-1}B)/d=\beta/\alpha$, that is, $A\propto B$.
2. **Additive concavity / mixed second derivative.** The 1D proof (`2026-12-02-codex-open-entropy.md`)
   splits off $N(W)[g(a)+g(b)-g(0)-g(a+b)]$ and uses Costa. In $d\ge2$ the mixed derivative
   of $M\mapsto N(W+G_M)$ in directions $A,B$ is
   $\tfrac{N}{d}\big[\operatorname{Tr}(AJ)\operatorname{Tr}(BJ)/d-\mathbb E\operatorname{Tr}(AHBH)\big]$.
   It is positive for Gaussian $W=\mathcal N(0,I)$ with $A=e_1e_1^{\mathsf T}$, $B=e_2e_2^{\mathsf T}$,
   where it equals $N/d^2$. So this split fails even when $W$ is Gaussian. This is consistent
   with Gemini's dead end 3.
3. **Stein/Cauchy–Schwarz reduction of the Fisher condition to an mmse inequality.** Conditional
   Stein gives $J(W)-J(W+G_A)\succeq\mathbb E[(\Sigma_s^{-1}-A^{-1})\Sigma_s(\Sigma_s^{-1}-A^{-1})]$,
   where $\Sigma_s=\operatorname{Cov}(W\mid W+G_A=s)$. This is exact for Gaussian $W$. Jensen
   then replaces $\mathbb E\Sigma_s^{-1}$ by $(\mathbb E\Sigma_s)^{-1}$. That loses everything
   for near-lattice $W$, where $\Sigma_s$ is tiny on most of the space, and the resulting
   sufficient condition fails as $N(W)\to0$. Abandoned.
4. **Unconstrained searches collapse.** In both searches, letting the weights, means and
   covariances of $W$ vary freely drives the optimizer to a single Gaussian component, where
   the gap or $F-1$ is $0$ to $10^{-12}$. This repeats the 2026-11-28 dead end in $d=2$. The
   frozen-means mode is the remedy.

## Verification

- Claims 1–2 are analytic. Claim 1 uses the I–MMSE identity and an elementary continuity proof.
  Claim 2 uses Courtade's published Gaussian-common-summand theorem and Shannon's EPI.
- Code (in `attempts/conditional-entropy-power-conjecture/code/`):
  - `sepi_gaussian_outer_2d_search.py SEED NSTARTS K [free|frozen]` and its log. Runs: free mode
    with seeds 0,1 at $K=2$ and seeds 2,3 at $K=3$; frozen mode with seeds 22,23,24 at $K=2,3,4$.
  - `sepi_fisher_boundary_2d_search.py SEED NSTARTS K [free|frozen]` and its log. Runs: free mode
    with seeds 10,11 at $K=2$ and seeds 12,13 at $K=3$; frozen mode with seeds 32,33,34.
  - `check_small_common_summand.py` and its log.
- Entropies and Fisher matrices of 2D Gaussian mixtures use a $700^2$ tensor grid over a box
  of $\pm9$ standard deviations. A deliberately hard case was checked: three narrow components
  plus a rotated covariance with eigenvalues $0.007$ and $54.6$. There the grid entropy is
  unchanged to $10^{-9}$ at $1400^2$ and $2000^2$ points. It agrees with a $4\times10^5$-sample
  Monte Carlo estimate within its standard error $1.5\times10^{-3}$. Masses are 1 to $10^{-8}$
  in all logged runs. The searches were stopped at the time budget, and not every requested
  start finished.
- **What the numerics do not establish:** anything outside the frozen mixture family, in $d\ge3$,
  or with non-Gaussian outer summands.

## Novelty check

I read every earlier attempt in this directory and the problem file. Claim 1 is new relative to
them. `2026-12-03` Claim 2 has small *outer* summands with $W$ fixed, which by scaling is large
$W$. Gemini Claim 3 smooths $W$ by large isotropic noise, so $W$ becomes Gaussian-like.
`2026-12-02-codex-open-entropy.md` needs $A\propto B$. Claim 1 instead keeps $W$ arbitrary and
lets the outer Gaussian covariances be arbitrary and large. It closes the large-scale end of
Gemini's open item 2. The algebra of Claim 2 is elementary, and I claim no priority for the
proportional-case conclusion. I searched (from memory of the literature; no new web search was
made in this session) Courtade (2018), Courtade–Han–Wu (2018) on vector Costa, Guo–Shamai–Verdú
(2005), and Payaró–Palomar (2009). None of them states the small-common-summand limit for the
strong EPI.

## What remains open

- The full statement.
- Gaussian outer summands with non-proportional covariances at intermediate scales in $d\ge2$.
  The proved regimes are now: small outer summands (`2026-12-03`), large outer summands
  (Claim 1), $W$ near Gaussian (`2026-12-02/04`, Gemini), and $A\propto B$ at all scales.
- The $d\ge2$ Fisher condition $N(W)N(W+G_A)\det(J(W)-J(W+G_A))^{1/d}\ge\det A^{1/d}$ for
  arbitrary $W$ and anisotropic $A$. Its $d=1$ case follows from Costa. It holds at both scale
  ends and numerically has a large margin.

## References

- T. A. Courtade, "A strong entropy power inequality," *IEEE Trans. Inf. Theory*, 64(4):2173–2192, 2018.
- D. Guo, S. Shamai, S. Verdú, "Mutual information and minimum mean-square error in Gaussian
  channels," *IEEE Trans. Inf. Theory*, 51(4):1261–1282, 2005.
- T. A. Courtade, G. Han, Y. Wu, "Counterexample to the vector generalization of Costa's entropy
  power inequality, and partial resolution," *IEEE Trans. Inf. Theory*, 64(7):5453–5454, 2018.
- M. H. M. Costa, "A new entropy power inequality," *IEEE Trans. Inf. Theory*, 31(6):751–760, 1985.
- Prior attempts cited above by filename.
