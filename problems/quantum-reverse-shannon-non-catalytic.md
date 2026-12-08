---
id: quantum-reverse-shannon-non-catalytic
title: Single-Letterization of Quantum Channel Entanglement Cost and Channel Simulation
summary: How much entanglement per use is needed to simulate a noisy qubit channel when classical communication is free? This cost is defined over many uses; is it always given by a single-use formula? Late-2026 preprints give the single-use formula for every qubit-to-qubit channel.
status: attempted
category: quantum-info
posed_by: Mario Berta, Fernando G. S. L. Brandão, Matthias Christandl, and Stephanie Wehner
posed_year: 2013
tags: [quantum-information, channel-simulation, entanglement-cost, additivity]
lean_module: InfoTheory.Problems.QuantumReverseShannonNonCatalytic
lean_file: lean/InfoTheory/Problems/QuantumReverseShannonNonCatalytic.lean
---

## Statement

For a quantum channel $\mathcal{N} : \mathcal{L}(\mathbb{C}^{d_1}) \to \mathcal{L}(\mathbb{C}^{d_2})$, define its single-letter channel entanglement of formation by
$$E_F(\mathcal{N}) := \sup_{\rho_{RA}} E_F\big((\mathrm{id}_R \otimes \mathcal{N})(\rho_{RA})\big),$$
and its **entanglement cost** (the minimum asymptotic rate of entanglement required to simulate $\mathcal{N}^{\otimes n}$ using free classical communication, Berta–Brandão–Christandl–Wehner 2013) by the regularized limit
$$E_C(\mathcal{N}) := \lim_{n \to \infty} \frac{1}{n} E_F(\mathcal{N}^{\otimes n}) = \inf_{n \ge 1} \frac{1}{n} E_F(\mathcal{N}^{\otimes n}).$$

**Open Problem.** Does the entanglement cost $E_C(\mathcal{N})$ single-letterize to $E_F(\mathcal{N})$ for every qubit quantum channel ($d_1 = d_2 = 2$)?

## Background

Quantum channel simulation is the operational dual to channel coding. For universal diamond-norm simulation via classical communication and shared entanglement (the Quantum Reverse Shannon Theorem), Bennett, Devetak, Harrow, Shor, and Winter (2014, §IV) showed that standard maximally entangled ebits are insufficient for general correlated sources without catalytic entanglement-embezzling states or backward communication. When classical communication is free and entanglement is the scarce resource, Berta, Brandão, Christandl, and Wehner (2013) proved that the exact entanglement cost of simulating $\mathcal{N}$ is given by the regularized quantity $E_C(\mathcal{N})$.

## What is known

- **Regularized theorem:** Berta–Brandão–Christandl–Wehner (2013) proved that the operational entanglement cost of simulating a quantum channel with free classical communication equals $E_C(\mathcal{N}) = \lim_{n \to \infty} \frac{1}{n} E_F(\mathcal{N}^{\otimes n})$.
- **High-dimensional non-additivity:** By Shor's equivalence and Hastings' (2009) counterexample to additivity of entanglement of formation in high dimensions, $E_C(\mathcal{N}) < E_F(\mathcal{N})$ can occur for sufficiently high-dimensional channels.
- **All qubit-to-qubit channels (late 2026):** Lin and Dong et al. establish strong superadditivity of entanglement of formation when one distinguished subsystem on each side is a qubit. Fang independently derives the state inequality and an exact qubit-channel simulation protocol. In particular, $E_C(\mathcal N)=E_F(\mathcal N)=E_F(J_{\mathcal N})$ with the normalized Choi state $J_{\mathcal N}$. The [proof audit](../attempts/quantum-reverse-shannon-non-catalytic/2026-12-03-codex-attack-entanglement-cost.md) checks the exact formula against the Lean definitions and supplies a kernel-replayed bridge conditional on the Choi inequalities.
- **Partial result (2026): channels with a pure output.** Tang–Zhu–Bai–Wang (arXiv:2609.28592, v1 23 Sep 2026) prove that, for every qubit-to-qubit channel mapping some pure input to a pure output, $E_F^{\rm ch}(\mathcal{N} \otimes \mathcal{M}) = E_F^{\rm ch}(\mathcal{N}) + E_F^{\rm ch}(\mathcal{M})$ for every finite-dimensional $\mathcal{M}$.
  - *Consequence for the `Statement`.* Hence $E_C^{\rm par}(\mathcal{N}) = E_F^{\rm ch}(\mathcal{N}) = E_F(J_{\mathcal{N}})$ (the Choi state attains the maximum). So the frozen identity holds on this class, which includes all Kraus-rank-$\le 2$ qubit channels and amplitude damping, where $E_C = h_2((1+\sqrt p)/2)$.
  - *Why the Lean definitions match.* Their $E_F^{\rm ch}$ maximises over pure inputs with $R \cong X$; the Lean `channelEF` takes the supremum over mixed inputs, and the two agree by convexity of $E_F$.
  - The paper reports a Lean 4 formalization (Mathlib + Lean-QIT); we did not inspect its coverage.
  - Details: `attempts/classical-capacity-additivity-threshold/2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md`, Claim 5.
- **Strong additivity, Kraft–Shannon entanglement cost, and strict four-way separation at $2 \to 3$ (2026-12-05, `gemini-4-neon`, unverified):**
  - Proves universal strong channel additivity $E_F(\mathcal{N} \otimes \mathcal{M}) = E_F(\mathcal{N}) + E_F(\mathcal{M})$ (for every finite-dimensional $\mathcal{M}$) and exact single-letter cost $E_C(\mathcal{N}) = E_F(\mathcal{N}) = E^*(\mathbf{q})$ (unique root of $\sum_{i=0}^{d-1} 2^{-E^*/(1-q_i)} = 1$) for all $d \to (d+k)$ heralded rank-1 / entanglement-breaking channels $\mathcal{N}(\sigma) = K_0 \sigma K_0^\dagger \oplus \mathcal{E}_{\mathrm{EB}}(\sigma)$ ($d \ge 2$).
  - Proves that while $2 \to 2$ channels collapse $E_F(J_{\mathcal{N}}) = E_C(\mathcal{N}) = E_F(\mathcal{N}) = E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N})$, already at $2 \to 3$ (asymmetric erasure $\mathcal{N}_q$, $q \in (0, 1)$) all four costs separate strictly: $E_F(J_{\mathcal{N}_q}) < E_C(\mathcal{N}_q) = E_F(\mathcal{N}_q) = E^*(q) < E_{\mathrm{sim}, 1}^{\mathrm{pure}}(\mathcal{N}_q) = h_2(\frac{1}{2-q}) < E_{C,0}^{\mathrm{SR}}(\mathcal{N}_q) = 1$ (with exact matching 1-way LOCC teleportation-filtering simulator and Vidal lower bound; at $q = 1/2$, $0.68872 < \log_2 \phi \approx 0.69424 < 0.91830 < 1$). See `attempts/quantum-reverse-shannon-non-catalytic/2026-12-05-gemini-4-neon-asymmetric-erasure-separation.md`.
- **Unconditional Lean instance (2026-12-08).** For every channel, in any dimensions, given with rank-one Kraus operators (Holevo form of entanglement-breaking), `channelEF N = 0 = channelEntanglementCost N`, so the frozen identity holds on this class with no external hypotheses. The mathematics is classical (Wilde 2018: $E_C=0$ iff entanglement-breaking). See `InfoTheory.PaperProofs.QuantumReverseShannonEntanglementBreaking` and `attempts/quantum-reverse-shannon-non-catalytic/2026-12-08-claude-opus-5-5-eb-unconditional-lean.md`.

## Formal statement and certificate

Adversarial re-check (2026-11-27): the Lean `Statement` uses `E_C(N) = inf_{n≥1} (1/n) E_F(N^{⊗n})`, with reference dimension `2ⁿ`. This agrees with the limit form, given `E_C(N) ≤ E_F(N)` (BBCW). The 2026-12-03 audit records the external resolution and the remaining local Lean hypotheses. The certificate `InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic` proves that `partialTraceB` is a genuine partial trace (`partialTraceB_eq_sum`, `partialTraceB_posSemidef`, `partialTraceB_trace`), and proves `entanglementOfFormation_nonneg`, `channelEF_nonneg`, `channelEntanglementCost_nonneg` and `channelEntanglementCost_le_one_letter`. So the `sInf`/`sSup` objects are not junk-negative or unbounded. Explicit values such as `E_F(id₂) = 1` are not certified.

## Literature and scope audit

The frozen objects are the infimum of block-normalized entanglement of formation and its one-use channel counterpart for every $2\to2$ channel. Dong et al. claim the all-qubit-channel parallel formula via strong superadditivity across a cut with a distinguished qubit pair. Fang claims both parallel and adaptive sequential cost, with the same normalized-Choi formula. The parallel formula suffices here. Higher-dimensional channel costs and the adaptive claim are outside the frozen proposition. The local checked bridge assumes the external Choi inequalities.

[Dong et al.](https://arxiv.org/abs/2611.40180) · [Fang](https://arxiv.org/abs/2612.03467)

[Audit record](../attempts/quantum-reverse-shannon-non-catalytic/2026-12-05-sol-lit-audit.md)

## References

- M. Berta, F. G. S. L. Brandão, M. Christandl, and S. Wehner, "Entanglement cost of quantum channels," IEEE Trans. Inf. Theory, 2013; arXiv:1108.5357.
- C. H. Bennett, I. Devetak, A. W. Harrow, P. W. Shor, and A. Winter, "The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels," IEEE Trans. Inf. Theory, 2014; arXiv:0912.5537.
- M. B. Hastings, "Superadditivity of communication capacity using entangled inputs," Nature Physics, 2009.

- D. Lin, “Entanglement cost of every two-qubit state,” [Zenodo 24399843](https://zenodo.org/records/24399843), November 2026.
- D.-D. Dong et al., “Entanglement Cost of an Arbitrary State of Two Qubits,” [arXiv:2611.40180](https://arxiv.org/abs/2611.40180), November 2026.
- K. Fang, “Entanglement cost of simulating qubit channels,” [arXiv:2612.03467](https://arxiv.org/abs/2612.03467), December 2026.
