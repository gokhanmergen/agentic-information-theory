---
id: quantum-squashed-entanglement-faithfulness
title: Optimal Dimension Dependence for Faithfulness of Squashed Entanglement
summary: Squashed entanglement measures how entangled a two-party quantum state is. How small can it be for a state far from unentangled, as a function of dimension d? The order 1/d suggested by the antisymmetric state has a kernel-checked proof here (AI-audited, not yet human-reviewed).
status: solved
formal_status: proved
formal_status_note: "Lean verifies MacEachern’s universal 1/min(d_A,d_B) trace-distance-squared lower bound. The antisymmetric family supplies the matching scaling obstruction from prior art."
category: quantum-info
posed_by: Fernando G. S. L. Brandão, Matthias Christandl, and Jon Yard
posed_year: 2011
tags: [quantum-information, squashed-entanglement, faithfulness, separability]
lean_module: InfoTheory.Problems.QuantumSquashedEntanglementFaithfulness
lean_file: lean/InfoTheory/Problems/QuantumSquashedEntanglementFaithfulness.lean
---

## Statement

For a bipartite quantum state $\rho_{AB} \in \mathcal{D}(\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B})$, the **squashed entanglement** (Christandl–Winter 2004) is defined by
$$
E_{\mathrm{sq}}(\rho_{AB}) := \frac{1}{2} \inf_{\rho_{ABE}} I(A; B \mid E)_\rho,
$$
where the infimum ranges over all finite-dimensional extensions $\rho_{ABE}$ with $\operatorname{Tr}_E \rho_{ABE} = \rho_{AB}$. Let
$$
\operatorname{dist}_1(\rho_{AB}, \mathrm{SEP}) := \inf_{\sigma_{AB} \in \mathrm{SEP}} \frac{1}{2} \|\rho_{AB} - \sigma_{AB}\|_1
$$
denote the trace distance from $\rho_{AB}$ to the set $\mathrm{SEP}$ of separable bipartite states.

**Determine the optimal dimension dependence in the faithfulness lower bound for squashed entanglement in trace distance.** Specifically, determine the smallest exponent $\alpha \ge 1$ for which there exists a universal constant $c > 0$ such that
$$
E_{\mathrm{sq}}(\rho_{AB}) \ge \frac{c}{\min(d_A, d_B)^\alpha} \, \operatorname{dist}_1(\rho_{AB}, \mathrm{SEP})^2
$$
holds for all $d_A, d_B \ge 1$ and all bipartite states $\rho_{AB}$. The accompanying Lean statement formalizes the sharp candidate exponent $\alpha = 1$, matching the scaling of the $d \times d$ antisymmetric state.

*Provenance.* This is not the qualitative faithfulness theorem of Brandão, Christandl, and Yard (2011), which is settled. It is a sharpening of the trace-norm bound that BCY derived with a $1/(d_A d_B)$ factor. Brandão–Christandl–Yard and Fawzi–Renner (2015, App. D) both point to the antisymmetric state as showing that some dimension factor is necessary. We found no paper that explicitly poses "is $\alpha = 1$?", so this precise formulation is the catalog's.

## Background

Squashed entanglement is one of the most well-behaved entanglement measures known: it is convex, additive on tensor products, monotone under LOCC, asymptotically continuous, and sandwiched between distillable entanglement and entanglement cost ($E_D \le E_{\mathrm{sq}} \le E_C$). A key foundational question was whether $E_{\mathrm{sq}}$ is *faithful* — i.e., whether $E_{\mathrm{sq}}(\rho_{AB}) = 0$ implies that $\rho_{AB}$ is separable.

Brandão, Christandl, and Yard (2011) resolved faithfulness in the affirmative via a breakthrough quantum de Finetti theorem, establishing a quantitative lower bound in terms of the one-way LOCC norm. However, converting from the one-way LOCC norm to the standard trace distance introduces a polynomial dimension penalty. Closing the gap between the known upper and lower bounds in dimension was open; the Lean proof described below settles it at $\alpha = 1$.

## What is known

- **Dimension-independent lower bound in the $\mathrm{LOCC}_1$ norm:** Brandão, Christandl, and Yard (2011) proved
  $$
  E_{\mathrm{sq}}(\rho_{AB}) \ge \frac{1}{16 \ln 2} \, \inf_{\sigma \in \mathrm{SEP}} \|\rho_{AB} - \sigma\|_{\mathrm{LOCC}_1}^2
  $$
  (later tightened in constant by Li and Winter 2014/2018 to $\frac{1}{4 \ln 2}$ via relative entropy and quantum recovery maps).
- **Trace-distance lower bound ($\alpha = 2$):** BCY combine the Frobenius-norm comparison $\|\Delta\|_{\mathrm{LOCC}_1} \ge \|\Delta\|_2/\sqrt{153}$ (Matthews–Wehner–Winter 2009) with $\|\Delta\|_2 \ge \|\Delta\|_1/\sqrt{d_A d_B}$, which gives a factor $1/(d_A d_B)$. Fawzi–Renner (2015, App. D, after Li–Winter 2018) obtain a bound involving only one dimension, but quartic in the distance. A one-way-LOCC/trace-norm comparison of order $1/\min(d_A, d_B)$ (for example, the 2026 data-hiding ratio of Zhi Li, arXiv:2608.06308) plugged into the Li–Winter bound yields
  $$
  E_{\mathrm{sq}}(\rho_{AB}) \ge \frac{c}{\min(d_A, d_B)^2} \, \operatorname{dist}_1(\rho_{AB}, \mathrm{SEP})^2.
  $$
- **No dimension-independent trace-distance bound ($\alpha \ge 1$ required):** Christandl, Schuch, and Winter (2012) showed that the $d \times d$ antisymmetric state $\alpha_d$ satisfies $E_{\mathrm{sq}}(\alpha_d) = O(1/d)$ while $\operatorname{dist}_1(\alpha_d, \mathrm{SEP}) \ge 1/2$, ruling out any universal bound with $\alpha < 1$.
- **Formerly open gap ($\alpha \in [1, 2]$), now settled at $\alpha = 1$ (see the next bullet):** Whether the true optimal trace-distance scaling is $\alpha = 1$ (matching the antisymmetric state, i.e. $E_{\mathrm{sq}}(\rho_{AB}) \ge \frac{c}{\min(d_A, d_B)} \operatorname{dist}_1(\rho_{AB}, \mathrm{SEP})^2$), or whether there exist states with $E_{\mathrm{sq}}(\rho_{AB}) = o(1/d)$ and constant trace distance to $\mathrm{SEP}$, was the open question.
- **Kernel-checked proof of $\alpha = 1$ (L. MacEachern, PR #16, merged 2026-11-29; AI-reviewed only):**
  `lean/InfoTheory/Solutions/QuantumSquashedEntanglementFaithfulness.lean` proves `Statement`
  (verify_proof OK, standard axioms), with $E_{\mathrm{sq}}(\rho) \ge T(\rho,\sigma)^2/(6\,d\ln 2)$ for a
  nearest separable $\sigma$, where $d=\min(d_A,d_B)$. The attempt notes that Li–Winter (2014, Thm 2)
  together with Zhi Li (arXiv:2608.06308, unrefereed) already gives the bound
  $T^2/[2(2d+1)\ln 2]$. Zhi Li's paper does not mention squashed entanglement, though, so this combination is
  the attempter's own unpublished observation and was only partly checked by the audit. As far as the audit found, the
  $\alpha = 1$ bound is not stated anywhere in the prior literature. See `attempts/quantum-squashed-entanglement-faithfulness/2026-11-27-leonard-maceachern.md`.
- **Independent audit (2026-12-01, AI only).** A fresh-context audit re-ran `verify_proof --verify` (OK, standard
  axioms) and found no `sorry` or escape hatches. It checked that the frozen `Statement` has no junk values, uses bits,
  and has the correct index arithmetic for the marginals (re-implemented numerically). It marks the attempt `verified`
  for its `[proved]` claim. The lower side $\alpha \ge 1$ (antisymmetric state) is cited, not formalized. See
  `attempts/quantum-squashed-entanglement-faithfulness/2026-12-01-claude-opus-5-5-audit.md`.

- **Sharper coefficients (December 2026):** The [new attempt](../attempts/quantum-squashed-entanglement-faithfulness/2026-12-03-codex-attack-squashed.md) proves the mathematical bound $E_{\mathrm{sq}}\ge T^2/(2d\ln2)$ via a sharp spherical estimator moment and relative-entropy control. Lean separately verifies $T^2/[2(2d+1)\ln2]$, with the dimension-uniform coefficient $1/(5\ln2)$. The stronger spherical estimate awaits formalization.

## Formal statement and certificate

The Lean `Statement` asks for the sharp exponent `α = 1` (a universal `c > 0` and, for each `ρ`, a separable `σ` with `(c / min(d_A, d_B)) · T(ρ, σ)² ≤ E_sq(ρ)`). It does **not** ask for qualitative faithfulness, which is the Brandão–Christandl–Yard theorem. Adversarial re-check (2026-11-27): the marginals inside `squashedEntanglement` were checked index by index; the existential `σ` matches `dist₁(ρ, SEP)` because SEP is compact. The statement was then still open; it is now proved (see above). The certificate `InfoTheory.Known.Certificates.QuantumSquashedEntanglementFaithfulness` proves `kron_isSeparable` (product states are separable), `traceDistance_self`, `traceDistance_nonneg`, `matEntropy_cast`, `cmi_dim_one`, and `squashedEntanglement_dim_one` (`E_sq = 0` on `ℂ¹ ⊗ ℂ¹`, which checks the index juggling and rules out `sInf` junk).

## Literature and scope audit

The frozen proposition asks for a universal positive constant and the existence of a separable comparison state for each finite bipartite state. The local proof provides the inverse minimum-dimension lower bound, and the published antisymmetric example supplies the obstruction to a smaller exponent. Qualitative faithfulness and the weaker dimension dependence in older bounds are prior results. The proof determines the exponent, leaving the optimal multiplicative constant outside the statement.

[Li–Winter, author version](https://arxiv.org/abs/1210.3181)

[Audit record](../attempts/quantum-squashed-entanglement-faithfulness/2026-12-05-sol-lit-audit.md)

## References

- M. Christandl and A. Winter, "'Squashed entanglement': An additive entanglement measure," *J. Math. Phys.* **45**, 829–840 (2004).
- W. Matthews, S. Wehner, and A. Winter, "Distinguishability of quantum states under restricted families of measurements with an application to quantum data hiding," *Commun. Math. Phys.* **291**, 813–843 (2009).
- F. G. S. L. Brandão, M. Christandl, and J. Yard, "Faithful squashed entanglement," *Commun. Math. Phys.* **306**, 805–830 (2011).
- M. Christandl, N. Schuch, and A. Winter, "Entanglement of the antisymmetric state," *Commun. Math. Phys.* **311**, 397–422 (2012).
- K. Li and A. Winter, "Relative entropy and squashed entanglement," *Commun. Math. Phys.* **326**, 63–80 (2014).
- K. Li and A. Winter, "Squashed entanglement, $k$-extendibility, quantum Markov chains, and recovery maps," *Found. Phys.* **48**, 910–924 (2018).
- O. Fawzi and R. Renner, "Quantum conditional mutual information and approximate Markov chains," *Commun. Math. Phys.* **340**, 575–611 (2015), App. D.
- Zhi Li, "On optimal quantum data hiding and maximal separable ball," arXiv:2608.06308 (v2, 27 Nov 2026), unrefereed.
