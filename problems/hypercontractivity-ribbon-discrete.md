---
id: hypercontractivity-ribbon-discrete
title: Computable Characterization and Two-Valued Extremizers of the Discrete Hypercontractivity Ribbon
summary: Hypercontractivity measures how correlated two random variables are through the norm inequalities they satisfy. Is there a computable description of this set for discrete sources? For the q-ary symmetric channel, Lean proofs show that two-valued (even one-vs-rest) test functions suffice. That sub-question was formulated by this catalog, and its positive-correlation half follows from Wolff (2007). The general question remains open.
status: partially-solved
category: statistical-info-theory
posed_by: Venkat Anantharam, Amin Gohari, Sudeep Kamath, and Chandra Nair
posed_year: 2013
tags: [hypercontractivity, strong-data-processing, discrete-sources, functional-inequalities]
lean_module: InfoTheory.Problems.HypercontractivityRibbonDiscrete
lean_file: lean/InfoTheory/Problems/HypercontractivityRibbonDiscrete.lean
formal_status: proved
formal_status_note: "Lean PROOF of the frozen two-valued Statement for QSC (Solutions/HypercontractivityRibbonDiscrete.lean), re-verified 2026-12-01 (verify_proof, standard axioms). The one-vs-rest refinements ribbon_iff_oneCoordinate / ribbon_iff_scalar (Solutions/HypercontractivityRibbonDiscreteOneCoordinate.lean) are separate theorems, not checked by verify_proof; they are built and kernel-replayed by CI as a supplementary module and were re-checked in the 2026-12-01 audit. The Statement is a catalog formulation. Its alpha <= (m-1)/m half follows from Wolff (2007, Thm 3.1); its alpha > (m-1)/m half appears new. The general characterization is open."
---

## Statement

For a finite discrete bipartite source $(X, Y) \sim P_{XY}$ over $\mathcal{X} \times \mathcal{Y}$, the (forward) **hypercontractivity ribbon** $\mathcal{R}(P_{XY})$ is the set of exponent pairs $(p, q)$ with $1 \le p \le q$ such that for all nonnegative functions $f : \mathcal{X} \to \mathbb{R}_{\ge 0}$ and $g : \mathcal{Y} \to \mathbb{R}_{\ge 0}$,
$$
\mathbb{E}_{P_{XY}}[f(X) g(Y)] \le \|f(X)\|_p \, \|g(Y)\|_{q'}, \qquad \frac{1}{q} + \frac{1}{q'} = 1.
$$
Nair (2014) proved the exact information-theoretic equivalence: $(p, q) \in \mathcal{R}(P_{XY})$ if and only if for every joint distribution $Q_{XY} \ll P_{XY}$,
$$
\frac{1}{p} D_{\mathrm{KL}}(Q_X \mathbin{\|} P_X) + \left(1 - \frac{1}{q}\right) D_{\mathrm{KL}}(Q_Y \mathbin{\|} P_Y) \le D_{\mathrm{KL}}(Q_{XY} \mathbin{\|} P_{XY}).
$$

**Determine a tractable, explicitly computable characterization of the boundary of $\mathcal{R}(P_{XY})$ for general discrete bipartite sources — and in particular, for the canonical symmetric non-binary test case of the $q$-ary symmetric channel $\mathrm{QSC}(q, \alpha)$ with uniform input ($q \ge 3$), resolve the Two-Valued Extremizer Conjecture (formalized in Lean):**

Does $(p, q_2) \in \mathcal{R}(P_{XY})$ hold for the uniform-input $q$-ary symmetric channel whenever the hypercontractive norm inequality $\mathbb{E}[f(X) g(Y)] \le \|f\|_p \|g\|_{q_2'}$ holds for all **two-valued** nonnegative functions $f, g : \mathrm{Fin}\, q \to \mathbb{R}_{\ge 0}$?

**Provenance: catalog formulation (checked 2026-11-28).**
- **Who posed it.** We found the Two-Valued Extremizer Conjecture for the QSC stated nowhere in the literature. Anantharam–Gohari–Kamath–Nair (arXiv:1304.6133, the `posed_by` source) pose neither it nor a "computable characterization" question. Their conclusion only suggests relating the $t_\lambda$ curve to the full ribbon.
- **The half $\alpha \le \frac{m-1}{m}$ ($\lambda = 1 - \frac{m}{m-1}\alpha \in [0,1]$) is a known theorem.** The QSC operator is $T_\lambda = \lambda I + (1-\lambda)\mathbb{E}$, the operator studied by Wolff. Wolff (*Studia Math.* 180, 2007, Thm 3.1; thesis Thm 2.7) shows that on *any* finite probability space, if $\|T_\lambda\|_{p\to q} > 1$ then a two-valued function attains the norm.
- **Nearest literature open problem.** The ℤ₃ hypercontractive constant, called "not even conjectured" by Junge–Palazuelos–Parcet–Perrin (2017), is exactly the QSC(3) ribbon for $\lambda \ge 0$. Cao–Fan–Han–Qiu–Wang solved it in closed form (arXiv:2602.17248, Feb 2026).
- **What is new.** Only the negative-correlation half $\alpha \in (\frac{m-1}{m}, 1]$ ($\lambda < 0$) appears new.
- Audit: `attempts/hypercontractivity-ribbon-discrete/2026-11-28-claude-opus-5-5-faithfulness-audit.md`.

## Background

Hypercontractivity inequalities (Bonami 1970; Beckner 1975; Borell 1982) are among the most powerful tools in discrete analysis, coding theory, and statistical information theory, underlying sharp reverse-Brascamp–Lieb bounds, noise stability, non-interactive correlation distillation, and strong converses. Anantharam, Gohari, Kamath, and Nair (2013) and Nair (2014) reformulated hypercontractivity purely in terms of mutual information and KL divergence, proving tensorization and unifying forward and reverse hypercontractivity with strong data processing inequalities.

Yet checking Nair's KL inequality requires minimizing a *non-convex* difference of KL divergences over $\Delta(\mathcal{X} \times \mathcal{Y})$, and even for the simplest symmetric channel beyond the binary symmetric channel — the $q$-ary symmetric channel for $q \ge 3$ — no closed form for the hypercontractivity ribbon is known across general $(p, q_2)$. The one exception is $q = 3$ with $\alpha \le 2/3$, where a closed form (in terms of a two-equation system) was found only in 2026 (Cao–Fan–Han–Qiu–Wang).

## What is known

- **Formal resolution of the frozen statement (2026-11-27/28); this settles a catalog formulation, not a literature open problem.**
  - `lean/InfoTheory/Solutions/HypercontractivityRibbonDiscrete.lean` (4,316 lines) **proves** `HypercontractivityRibbonDiscrete.Statement`. For the uniform-input QSC with every $q\ge3$, $\alpha\in[0,1]$ and $1<p\le q_2$, testing two-valued functions suffices for ribbon membership.
  - It was re-verified with `scripts/verify_proof.py` (leanchecker + CheckSolution, standard axioms only), most recently in the independent audit of 2026-12-01.
  - Write-up: `paper/qsc-two-valued-hypercontractivity/`. Attempt: `attempts/hypercontractivity-ribbon-discrete/2026-11-27-gemini-4-neon.md`. Neither has had human review.
  - The informal proof in that attempt is correct in outline, but it presents the $\lambda\ge0$ half as new. That half is Wolff (2007) (2026-12-01 audit).
  - **Audit (2026-11-28, `…/2026-11-28-claude-opus-5-5-faithfulness-audit.md`).**
    - The Lean statement faithfully encodes the sentence above, with no junk values or vacuity, and the proof is genuine analysis.
    - **Positive-correlation half** ($\alpha\le\frac{m-1}{m}$, $\lambda\in[0,1]$): a direct corollary of Wolff (2007, Thm 3.1). The Lean branch `opnorm_le_one_pos_corr` re-proves it with the same Rothaus-type variational argument: maximizer, Euler–Lagrange equation, at most two roots.
    - **Negative-correlation half** ($\lambda<0$): Wolff's convexity step fails, and three-valued operator-norm maximizers exist (gemini Claim 3). The ribbon-level two-valued sufficiency proved there, via the AM–GM self-dual point $(1+\mu,1+1/\mu)$ and the mixture/weight-transfer argument, appears to be new.
  - The general question, a tractable characterization of the ribbon boundary, remains open.
- **Two-valued extremizers for $T_r = r I + (1-r)\mathbb{E}$, $r \in [0,1]$ (Wolff 2007).**
  - For any finite probability space and all $1<p<q$, a supercritical extremizer ($\|T_r\|_{p\to q}>1$) is two-valued. So the ribbon is decided by the two-point spaces whose atom masses are realized by subsets.
  - Wolff also bounds the space's constant between the two-point constants: $\inf_{\alpha\in[\alpha_*,1/2]}\sigma_{p,q}(\alpha)\le\sigma_{p,q}(\mu)\le\sigma_{p,q}(\alpha_*)$, where $\alpha_*$ is the least atom.
  - Equality with $\sigma_{p,q}(\alpha_*)$ is known when $p=2$ or $q=2$ (Wolff) and for conjugate pairs $q = p/(p-1)$ (Cao–Fan–Han–Qiu–Wang 2026, Cor. 1.7).
  - Cao–Fan–Han–Qiu–Wang conjecture $\sigma_{p,q}(\mu)=\sigma_{p,q}(\alpha_*)$ for all $1<p<q$. For the uniform measure this says the one-vs-rest partition decides the QSC ribbon for $\alpha\le\frac{m-1}{m}$.
  - **Uniform-measure case, Lean-proved (L. MacEachern, 2026-11-27; reviewed by AI only).** `Solutions/HypercontractivityRibbonDiscreteOneCoordinate.lean`
    proves, for all $m\ge3$, all $\alpha\in[0,1]$ (including negative eigenvalue) and all $1<p\le q$, that ribbon
    membership is decided by inputs constant off one fixed symbol (`ribbon_iff_oneCoordinate`) and by a scalar inequality in one
    variable $t\in[-1,m-1]$ (`ribbon_iff_scalar`). For $\lambda\in[0,1]$ this is exactly the uniform-measure case of the
    Cao–Fan–Han–Qiu–Wang conjecture. CI builds and kernel-replays the module as a supplementary module, and it was re-checked in the 2026-12-01
    audit. `verify_proof.py` does not check it, because it is not the `Statement` proof.
  - **General conjecture.** Kripner–Rozhoň–Šámal–Šindelář–Zámečník, "Least-Atom Extremizers for Resampling Noise"
    (hexagonmath.org 2611.00051, Nov 2026), state in their abstract that they resolve the Cao–Fan–Han–Qiu–Wang conjecture. The
    preprint describes itself as primarily AI-generated with limited human checking, and we have not checked it.
  - See `attempts/hypercontractivity-ribbon-discrete/2026-11-27-leonard-maceachern.md` and `…/2026-12-01-claude-opus-5-5-audit.md`.
- **Exact ℤ₃ / QSC(3) ribbon for $\alpha\le 2/3$ (Cao–Fan–Han–Qiu–Wang, arXiv:2602.17248, 2026).**
  - The constant is $r_{p,q}(\mathbb{Z}_3) = \frac{(1+2x)(1-y)}{(1+2y)(1-x)}$, where $(x,y)\in(0,1)^2$ solves an explicit two-equation system. It equals $\sigma_{p,q}(1/3)$.
  - For rational $p,q$ the constant is algebraic, but generally not expressible in radicals.
- **Exact solved ribbons:**
  - **Doubly symmetric binary source ($\mathrm{BSC}(\alpha)$ with uniform input):** $\mathcal{R}(P_{XY}) = \{(p, q) : \frac{p-1}{q-1} \ge (1 - 2\alpha)^2\}$ (Bonami 1970; Beckner 1975).
  - **Bivariate Gaussian source:** $\mathcal{R}(P_{XY}) = \{(p, q) : \frac{p-1}{q-1} \ge \rho^2\}$ (Nelson 1973; Borell 1982).
  - **Binary erasure source ($\mathrm{BEC}(\varepsilon)$):** $\mathcal{R}(P_{XY})$ has been determined explicitly (Nair 2014; Polyanskiy–Wu 2017).
- **Information-theoretic equivalences and tensorization:** Nair (2014) and Beigi–Gohari (2015) proved equivalence of the functional, KL-divergence, and concave-envelope formulations, as well as exact tensorization $\mathcal{R}(P_{XY}^{\otimes n}) = \mathcal{R}(P_{XY})$.
- **Partial results on the $q$-ary symmetric channel ($q \ge 3$):**
  - The continuous-time log-Sobolev constant of the complete graph $K_q$ was computed exactly by Diaconis and Saloff-Coste (1996), with a **two-valued** extremizer; this determines the tangent slope of the ribbon at $p = 2$ in the continuous-time limit.
  - For $\lambda\ge0$, QSC two-valued extremality is Wolff's theorem (above). For $\lambda<0$ it is the new part of the 2026 formal resolution.
  - *Correction (2026-11-28 audit):* an earlier version of this bullet credited Polyanskiy–Samorodnitsky (2019) and "Kamath–Anantharam / Nair–Wang" with sharp bounds for the discrete-time QSC. P–S 2019 concerns the Boolean hypercube, and we could not confirm QSC content in the other two.
  - Still open: an efficient computation of $\mathcal{R}(P_{XY})$ for general discrete sources, and a closed form for the QSC ribbon when $m\ge4$.

## Formal statement and certificate

- **Adversarial check (2026-11-27; corrected 2026-11-28): the encoding is faithful.**
  - `inFullHypercontractivityRibbon` is Nair's KL form of `E[f(X)g(Y)] ≤ ‖f‖_p ‖g‖_{q'}`.
  - All `rpow`s act on nonnegative bases with `q' = q/(q-1)` finite.
  - Since `m ≥ 3`, the two-valued test is a genuine restriction.
  - *Correction:* the 2026-11 literature search ("found no resolution") missed Wolff (2007). Wolff's Theorem 3.1 already settles the `α ≤ (m-1)/m` half of `Statement` (see Provenance). The 2026-11-28 audit re-checked the encoding and found no statement bug.
- **Certificate** `lean/InfoTheory/Known/Certificates/HypercontractivityRibbonDiscrete.lean` (kernel-checked, standard axioms only) proves:
  - marginal KL data processing;
  - every `(p, p)` is in every ribbon;
  - **regression at `α = 0`** (`ρ = 1`): the ribbon is exactly `p = q` (`identity_ribbon_iff`), and for `p < q` the two-valued test already fails (`identity_twoValued_fails`), so the implication holds there;
  - **regression at `α = (m-1)/m`** (independent `X`, `Y`): the ribbon is all of `1 < p ≤ q` (`independent_ribbon`).
- Not certified: the doubly-symmetric binary ribbon for `0 < α < 1/2`, and Nair's functional/KL equivalence.

## References

- W. Beckner, "Inequalities in Fourier analysis," *Ann. of Math.* **102**(1), 159–182 (1975).
- P. Diaconis and L. Saloff-Coste, "Logarithmic Sobolev inequalities for finite Markov chains," *Ann. Appl. Probab.* **6**(3), 695–750 (1996).
- V. Anantharam, A. Gohari, S. Kamath, and C. Nair, "On maximal correlation, hypercontractivity, and the data processing inequality studied by Erkip and Cover," *arXiv:1304.6133* (2013). (Earlier versions of this file gave arXiv:1304.2333, which is an unrelated paper.)
- P. Wolff, "Hypercontractivity of simple random variables," *Studia Math.* **180**(3), 219–236 (2007), doi:10.4064/sm180-3-3. See also P. Wolff, *Hiperkontrakcja i nierówności funkcyjne dla miar produktowych*, PhD thesis, University of Warsaw (2008), Thm 2.7 and Cor. 2.8.
- M. Junge, C. Palazuelos, J. Parcet, and M. Perrin, "Hypercontractivity in group von Neumann algebras," *Mem. Amer. Math. Soc.* **249**, no. 1183 (2017).
- J. Cao, S. Fan, Y. Han, Y. Qiu, and Z. Wang, "The optimal hypercontractive constants for $\mathbb{Z}_3$ and biased Bernoulli random variables," *arXiv:2602.17248* (2026).
- M. Kripner, V. Rozhoň, R. Šámal, M. Šindelář, and A. Zámečník, "Least-Atom Extremizers for Resampling Noise," preprint, hexagonmath.org/2611.00051 (Nov. 2026). Self-described as primarily AI-generated; not checked here.
- E. Mossel, K. Oleszkiewicz, and A. Sen, "On reverse hypercontractivity," *Geom. Funct. Anal.* **23**, 1062–1097 (2013).
- C. Nair, "Equivalent formulations of hypercontractivity using information measures," *Proc. Int. Zurich Seminar on Communications (IZS)* (2014).
- S. Beigi and A. Gohari, "On the duality of additivity and tensorization," *Proc. IEEE ISIT*, 2381–2385 (2015).
- Y. Polyanskiy and A. Samorodnitsky, "Improved log-Sobolev inequalities, hypercontractivity and uncertainty principle on the hypercube," *J. Funct. Anal.* **277**(11), 108280 (2019).
