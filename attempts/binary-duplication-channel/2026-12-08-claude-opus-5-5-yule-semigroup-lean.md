---
problem: binary-duplication-channel
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I machine-checked, on the frozen kernel `dupRunTrans`, the Yule-semigroup identities that
several earlier attempts use: the Chapman–Kolmogorov composition law, the birth equation
in $p$ and in logarithmic time $t=-\ln(1-p)$, and the second $p$-derivative formula. The
2026-12-07 curvature certificate uses these through its forward differences $U_s,T_s$.
The Lean module is `InfoTheory.PaperProofs.DuplicationYuleSemigroup`. It has no `sorry`
and no `native_decide`, passes `lake build` and `leanchecker`, and its `run_cmd` guard
allows only the standard axioms.

From the composition law I also give a short proof that $C_{\mathrm{dup}}$ is
nonincreasing. The proof needs no optimizer theorem. I also restate convexity as a decay
condition on the information dissipation. The underlying mathematics is classical. The
new part is the formal certificate on the frozen objects, together with a quantified
analysis of why the existing interval-certification route cannot cover $[p_*,1)$. Global
convexity remains open.

## Approach

The research priorities ask for a direct attack first. The strongest open thread is
convexity on $[p_*+\epsilon,1)$. The 2026-12-07 file certifies it only on cells of
half-width $10^{-12}$–$10^{-15}$ around six centres. Analysing why those cells are so
narrow (Dead ends §1) convinced me that a continuum certificate is far beyond this
session's budget. I therefore took the complementary option the instructions allow: put
the shared analytic foundation on a machine-checked footing.

The forward equations had been checked only on finitely many exact rational cases: 9,000
in the 2026-12-07 checker, plus finite-difference checks in the 2026-12-06 Gemini file.
They are inputs to the derivative formula of `2026-12-02-codex-open-entropy.md` and to
formula (3) of `2026-12-07-codex-scheduled.md`. I also wanted to see whether the
semigroup structure gives any route to convexity. It gives monotonicity, but by itself it
cannot give convexity (Dead ends §2).

## Claims

Notation, zero-indexed as in the frozen file: $W_p(s\mid r)=\binom{s}{r}q^{r+1}p^{s-r}$
for $s\ge r$, and $0$ otherwise. This means input run $r+1$ and output run $s+1$, with
$q=1-p$.

1. **[proved]** (Lean: `dupRunTrans_comp`, `dupRunTrans_comp_tsum`.) For all real
   $p_1,p_2$ and all $r,s\in\mathbb N$:
   $$\sum_{u} W_{p_1}(u\mid r)\,W_{p_2}(s\mid u)=W_{p}(s\mid r),\qquad 1-p=(1-p_1)(1-p_2).$$
   This is the Chapman–Kolmogorov law. As a polynomial identity it needs no hypothesis
   on $p_1,p_2$.
2. **[proved]** (Lean: `hasDerivAt_dupRunTrans`.) For $p\ne1$,
   $\partial_pW_p(s\mid r)=\big(sW_p(s-1\mid r)-(s+1)W_p(s\mid r)\big)/(1-p)$.
3. **[proved]** (Lean: `hasDerivAt_dupRunTrans_yule`.) Put $p=1-e^{-t}$. Then
   $\partial_tW(s\mid r)=sW(s-1\mid r)-(s+1)W(s\mid r)$, the forward equation of a
   Yule process with unit splitting rate.
4. **[proved]** (Lean: `hasDerivAt_dupRunTrans_deriv`.) For $p\ne1$, the
   $p$-derivative of the right-hand side of Claim 2 is
   $\big(s(s-1)W(s-2)-2s^2W(s-1)+s(s+1)W(s)\big)/(1-p)^2$. In one-indexed notation,
   Claims 2 and 4 are exactly the $U_s$ and $T_s$ formulas of
   `2026-12-07-codex-scheduled.md` §2. By linearity they hold for the output law of any
   finitely supported prior. The extension to infinite priors needs the domination
   argument given there. That extension is not formalized.
5. **[proved]** For $0<p_1\le p_2<1$ we have $C_{\mathrm{dup}}(p_2)\le C_{\mathrm{dup}}(p_1)$.
   More strongly, $I(R;S_{p_2})\le I(R;S_{p_1})$ for every finite-mean prior. The proof is
   unconditional: it does not use the attainment, uniqueness or $C^1$ results of the
   2026-12-02 files. Strict decrease is already recorded in
   `2026-12-02-codex-open-entropy.md`, conditional on the optimizer theorem.
6. **[proved]** (A reformulation.) Assume $C$ (in nats) is $C^1$ on an interval, as
   `2026-12-02-codex-open-entropy.md` proves conditionally. Let
   $J(t)=-\tfrac{d}{dt}C(1-e^{-t})$, the optimal "information dissipation"
   $\sum_s sQ(s)D(\pi_s\Vert\pi_{s+1})/\mathbb E R$. Then $C$ is convex in $p$ on the
   interval iff $e^{t}J(t)$ is nonincreasing in $t$. Convexity in $p$ implies strict
   convexity in $t$, but not conversely.
7. **[heuristic]** The Hellinger-transfer certificate of 2026-12-07 has a fixed trial law
   per cell. With it, the admissible half-width of a cell scales at best like the square
   root of the target output distance. Covering $[0.422,0.8]$ would need on the order of
   $10^4$–$10^5$ Arb cells even with an optimal (quadratic) gap transfer. At the widths
   actually used there ($d\le10^{-12}$), the linear Lipschitz transfer would need about
   $10^{11}$ cells (Dead ends §1).

## Details

**Claim 1.** For $s<r$ every summand vanishes: if $u<r$ the first factor is zero, and
otherwise $u>s$ makes the second factor zero. For $s=r+n$, split
$\sum_{u\le s}=\sum_{u<r}+\sum_{j\le n}(u=r+j)$; the first block vanishes. Use
$\binom{r+n}{r+j}\binom{r+j}{r}=\binom{r+n}{r}\binom{n}{j}$ (Mathlib `Nat.choose_mul`).
The $j$-th summand becomes $\binom{r+n}{r}(q_1q_2)^{r+1}\binom nj(p_1q_2)^jp_2^{n-j}$.
The binomial theorem then gives $(p_1q_2+p_2)^n=(1-q_1q_2)^n$. The `tsum` form follows
because $W_{p_2}(s\mid u)=0$ for $u>s$.

**Claims 2–4.** We use three cases. For $s<r$ both sides vanish. For $s=r$ the left
side is $-(r+1)q^r$. For $s=r+n+1$, use the identity
$(r+n+1)\binom{r+n}{r}=(n+1)\binom{r+n+1}{r}$ (Mathlib `Nat.choose_mul_succ_eq`); the
rest is ring arithmetic. Claim 3 is the chain rule with $dp/dt=e^{-t}=q$. For Claim 4,
apply Claim 2 at indices $s-1$ and $s$ and use the quotient rule. Then

$$s\,[(s-1)W(s-2)-sW(s-1)]-(s+1)[sW(s-1)-(s+1)W(s)]+sW(s-1)-(s+1)W(s)$$
$$=s(s-1)W(s-2)-2s^2W(s-1)+s(s+1)W(s).$$

The case $s=0$ is handled separately because of natural-number subtraction. There the
function is $-W(0\mid r)/(1-x)$, which is constant: it equals $-1$ if $r=0$ and $0$
otherwise.

**Claim 5.** Fix $p_1\le p_2$ and define $p'$ by $1-p_2=(1-p_1)(1-p')$, so
$p'\in[0,1)$. By Claim 1, $R\to S_{p_1}\to S_{p_2}$ is a Markov chain: feed $S_{p_1}$
through $W_{p'}$. Both mutual informations are finite, since
$I(R;S)\le H(R)<\infty$ for finite-mean $R$. Data processing for countable alphabets gives
$I(R;S_{p_2})\le I(R;S_{p_1})$. The denominator $\mathbb E R$ does not depend on $p$, so
taking suprema gives the claim. At $p'=0$ the kernel is the identity (certified as
`dupRunTrans_zero_dup`).

**Claim 6.** We have $C'(p)=\tfrac{d}{dt}C\cdot\tfrac{dt}{dp}=-J(t)/q=-e^{t}J(t)$. A
$C^1$ function is convex iff its derivative is nondecreasing, and here that is equivalent
to $e^tJ(t)$ being nonincreasing. Conversely,
$\tfrac{d^2}{dt^2}C=q^2C''(p)-qC'(p)$. When $C''\ge0$ this is at least $-qC'>0$, so
convexity in $p$ gives strict convexity in $t$. Convexity in $t$ only says $J$ is
nonincreasing. That is weaker than the required decay $J'\le-J$.

## Verification

```sh
export PATH="$HOME/.elan/bin:$PATH"; cd lean
lake build InfoTheory.PaperProofs.DuplicationYuleSemigroup     # Build completed successfully
lake env leanchecker InfoTheory.PaperProofs.DuplicationYuleSemigroup   # exit 0
```

The file ends with a `run_cmd` guard over all five theorems. It rejects any axiom other
than `propext`, `Classical.choice` and `Quot.sound`, and it passes. The statements are
about the frozen `InfoTheory.Problems.BinaryDuplicationChannel.dupRunTrans`, imported
unchanged. The frozen statement file was not modified.

The Lean statements agree, after the index shift $s\mapsto s+1$, with
`2026-12-07-codex-scheduled.md` §2 ($U_s,T_s$) and with the $t$-equation in
`2026-12-02-codex-open-entropy.md`. No correction to those files is needed.

Claims 5 and 6 are pen-and-paper proofs and are not formalized. Formalizing Claim 5 on the
frozen `dupRate` would require countable-alphabet data processing with the frozen
`tsum`/`negPLogP` conventions. Neither `Known/` nor `Bridge/` has that yet. The
certificate file also lists boundedness of the rate set as not certified.

## Dead ends

1. **Extending the 2026-12-07 cells to a continuum** (the direct attack on convexity
   over $[p_*,1)$).
   - That certificate controls the curvature at the unknown optimizer through the bound
     $\delta=\mu_{P_0}(c(p)-F(P_0,p))$ on the Hellinger distance. The finite-part error
     in its (5) is of order $\sqrt\delta$.
   - On a cell of half-width $d$ it bounds $c(p)-F(P_0,p)$ by
     $(u-\ell)+dM_0$ with $M_0=\sup(-\ln p)/q^2$, which is linear in $d$. At $p=0.6$,
     $M_0\approx3.2$. The certified gap $u-\ell$ is about $10^{-11}$ nats. The run actually
     used there has $d=10^{-12}$, so the $dM_0$ term stays below the gap. I did not
     determine the largest $d$ its margin would tolerate. Since the error grows like
     $\sqrt{dM_0}$, increasing $d$ by a factor $k$ costs a factor $\sqrt k$ in the
     error.
   - A sharper transfer would compare $c$ with the fixed trial rate to second order. That
     still leaves a gap of size $\tfrac12(c''-\partial_p^2F(P_0,\cdot))d^2$ plus a
     first-order term of order $\sqrt\delta\,d$. Here $c''-\partial_p^2F(P_0,\cdot)$ is
     the curvature lost by freezing the prior, and is $O(1)$ when the optimizer moves.
     So $d\lesssim\sqrt\delta\approx10^{-5}$, i.e. about $4\times10^4$ cells on
     $[0.422,0.8]$. Each cell is a full Arb evaluation with output cutoffs of a few
     hundred.
   - I did not attempt it. The heuristic scaling is Claim 7.
   - A realistic route needs trial laws that depend on $p$ within a cell, with Taylor-model
     arithmetic, so that the gap is $O(d^3)$ or better. The failing cells at 0.85 and 0.90
     also need sharper tail control.
2. **Semigroup / strong-data-processing route to convexity.**
   - Claim 1 makes $\{W_{1-e^{-t}}\}$ a Markov semigroup. This suggests entropy-dissipation
     arguments of de Bruijn or Costa type: show that $J$ decays.
   - Claim 6 shows what is needed: the *rate* condition $J'\le-J$, not just monotonicity
     of $J$.
   - Fixed-prior versions fail. The prior $\tfrac12\delta_1+\tfrac12\delta_3$ has a
     nonconvex rate near $p=0$ (`2026-12-02-codex-open-entropy.md`). Hence any semigroup
     inequality valid for all priors cannot give convexity, and an argument must use
     optimality of the prior.
   - The strong-data-processing constant of a positive-time Yule kernel is $1$ over
     finite-mean inputs, since inputs with large runs are nearly noiseless in relative
     terms. So no uniform contraction is available.
   - I abandoned this route.

## References

- Prior attempts read in full or in their claims and dead-ends sections:
  - `2026-11-28-claude-opus-5-5-convexity-numerics.md`
  - `2026-11-30-claude-opus-5-5-certified-bounds.md`
  - `2026-12-02-codex-open-entropy.md` (birth equation and $C^1$ derivative)
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-02-codex-sync-duplication.md`
  - `2026-12-03-codex-attack-duplication.md`
  - `2026-12-03-codex-scheduled.md`
  - `2026-12-05-codex-scheduled.md`
  - `2026-12-06-claude-opus-5-5-cr-threshold-vs-certified.md`
  - `2026-12-06-gemini-4-neon-exact-regime-convexity.md` (shifted-Poisson birth derivative)
  - `2026-12-07-codex-scheduled.md` ($U_s,T_s$ and the Hellinger certificate)
- M. Mitzenmacher, "Capacity bounds for sticky channels," *IEEE Trans. Inf. Theory*
  54(1):72–77, 2008.
- M. Cheraghchi and J. Ribeiro, "Sharp analytical capacity upper bounds for sticky and
  related channels," *IEEE Trans. Inf. Theory* 65(11):6950–6974, 2019 (arXiv:1806.06218).
- **Novelty check.**
  - I searched the web for "geometric sticky channel duplication channel capacity 2026
    arXiv" (2026-12-08).
  - Besides the references already in the problem file, I found arXiv:2606.06808,
    "Information Rate Decomposition for Noisy Nanopore Channels with Geometric
    Duplication" (June 2026). Its title says it concerns noisy channels with geometric
    duplication, not the noiseless binary capacity or its convexity. I did not read its
    body.
  - The Chapman–Kolmogorov property is classical. A geometric sum of independent
    geometric variables is geometric, and the negative binomial family is the
    distribution of a linear pure-birth (Yule) process. Claims 1–5 are therefore not new
    mathematics.
  - I found no prior *formal* (Lean) verification of these kernel identities. This
    repository had none: the only duplication Lean file was the certificate
    `Known/Certificates/BinaryDuplicationChannel.lean`, which proves row normalisation
    and the $p=0$ identity.
