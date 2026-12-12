---
id: quantum-capacity-single-letter
title: Bounded-Letter Regularization and Computability of Quantum Capacity
summary: Quantum capacity is defined by optimizing over ever-longer blocks of channel uses, which may keep improving forever. For channels of a fixed small dimension, is there a block length that always suffices? More broadly, can quantum capacity be computed at all?
status: attempted
category: quantum-info
posed_by: David P. DiVincenzo, Peter W. Shor, and John A. Smolin
posed_year: 1998
tags: [quantum-information, quantum-capacity, single-letterization, computability]
lean_module: InfoTheory.Problems.QuantumCapacitySingleLetter
lean_file: lean/InfoTheory/Problems/QuantumCapacitySingleLetter.lean
---

## Statement

For a finite-dimensional CPTP quantum channel $\mathcal{N} : \mathcal{M}_{d_1}(\mathbb{C}) \to \mathcal{M}_{d_2}(\mathbb{C})$, let
$$
Q^{(n)}(\mathcal{N}) := \max_{\rho \in \mathcal{D}(\mathbb{C}^{d_1^n})} I_c(\rho, \mathcal{N}^{\otimes n})
$$
denote its $n$-letter coherent information, so that the quantum capacity is $Q(\mathcal{N}) = \sup_{n \ge 1} \frac{1}{n} Q^{(n)}(\mathcal{N})$.

**Determine whether for every fixed pair of finite dimensions $(d_1, d_2)$ there exists a uniform finite regularization horizon $k = k(d_1, d_2) \ge 1$ such that**
$$
Q(\mathcal{N}) = \frac{1}{k} Q^{(k)}(\mathcal{N})
$$
**for all quantum channels $\mathcal{N} : \mathcal{M}_{d_1}(\mathbb{C}) \to \mathcal{M}_{d_2}(\mathbb{C})$.** More broadly, determine whether $Q(\mathcal{N})$ is algorithmically computable (to arbitrary additive precision) given a description of $\mathcal{N}$.

## Background

In classical information theory, Shannon's channel capacity $C(W) = \max_{P_X} I(X; Y)$ is a single-letter convex optimization problem and is therefore efficiently computable. In quantum Shannon theory, the Lloyd–Shor–Devetak theorem expresses the quantum capacity $Q(\mathcal{N})$ only as an infinite regularization $\lim_{n \to \infty} \frac{1}{n} Q^{(n)}(\mathcal{N})$. Because coherent information is non-additive in general, no finite-letter formula is known even for qubit channels ($d_1 = d_2 = 2$).

Whether there exists a bounded-letter characterization $k(d_1, d_2) < \infty$ — or even whether the decision problem "$Q(\mathcal{N}) > 0$?" is decidable — is one of the deepest foundational questions in quantum information theory.

## What is known

- **Single-letter special cases:** For **degradable** channels (Devetak–Shor 2005), coherent information is additive and $Q(\mathcal{N}) = Q^{(1)}(\mathcal{N})$. For **anti-degradable** and **PPT (entanglement-binding)** channels, $Q(\mathcal{N}) = 0$.
- **Non-additivity ($k = 1$ fails):** DiVincenzo–Shor–Smolin (1998) proved $Q^{(5)}(\mathcal{D}_p)/5 > Q^{(1)}(\mathcal{D}_p)$ for the qubit depolarizing channel. Smith–Smolin (2007) and Leditzky–Leung–Smith (2018) gave simpler low-dimensional examples (such as the qubit dephrasure channel, where $Q^{(2)}/2 > Q^{(1)}$).
- **Unbounded regularization across growing dimensions:** Cubitt, Elkouss, Matthews, Ozols, Pérez-García, and Strelchuk (2015) proved that for every integer $n \ge 1$ there exists a quantum channel $\mathcal{N}_n$ (whose Hilbert space dimension grows with $n$) such that $Q^{(n)}(\mathcal{N}_n) = 0$ while $Q(\mathcal{N}_n) > 0$. Consequently, no single dimension-independent $k$ works for all channels simultaneously.
- **Fixed dimension remains open:** For any fixed finite dimensions $(d_1, d_2)$ — and in particular for qubit-to-qubit channels $(d_1, d_2) = (2, 2)$ — it remains open whether a uniform finite $k(d_1, d_2)$ exists, or whether $Q(\mathcal{N})$ can require arbitrarily large blocklengths $n$ within fixed dimension.
- **Computability:** Because no general computable upper bound converging to $Q(\mathcal{N})$ is known, it is not even known whether $Q(\mathcal{N})$ is Turing-computable, nor whether testing $Q(\mathcal{N}) > 0$ is decidable (Wolf–Pérez-García 2007; Cubitt et al. 2015).
- **2025–2026 work (literature check 2026-11-28, claude-opus-5-5):**
  - *Bhattacharyya–Mehta–Zhao* (arXiv:2601.22471, "On the undecidability of quantum channel capacities"; v3 30 Mar 2026, which corrects an error in Sec. 4 of v2) prove that computing $Q(\mathcal{N})$ is QMA-hard. They also prove that a restricted maximal-entanglement-assisted one-shot zero-error capacity is uncomputable. They state that uncomputability of $Q$ itself is not obtained. Neither result concerns a fixed dimension, so the frozen statement is untouched.
  - *Wu–Wang* (arXiv:2510.04527, v2 28 Oct 2025) revisit the computability of $Q$ and regard it as open.
  - *Zhu–Wang* (arXiv:2607.24693, v3 5 Oct 2026) give a new sufficient condition for $Q = 0$, complete observable shadowing. It reduces to a small SDP (`attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`, Claim 1, at sketch level). It is a new one-sided test for zero capacity, but no characterization.

- **Two-letter superadditivity is common for qubit-to-qubit channels (2026-12-05, numerical).** In a random search over $\mathcal D_p\circ C$, 17 of 400 random qubit channels $C$ show $Q^{(1)}(N^{\otimes 2})>2Q^{(1)}(N)$ at some $p$, with gaps up to 0.0126 bit and ratios $Q^{(2)}/2Q^{(1)}>10$. One example has $Q^{(1)}\approx0$, attained at a pure state, with $Q^{(2)}\approx0.0037$. Earlier reports covered only qubit Pauli channels (arXiv:2201.03958). Nothing here is certified. [Attempt](../attempts/quantum-capacity-single-letter/2026-12-05-claude-opus-5-5-qubit-two-letter-search.md).
- **Disproof claim of uniform finite regularization horizon at fixed qubit dimension (2026-12-06, unverified).** For the independent-$Z/X$ qubit Pauli family $\widetilde{\mathcal{N}}_\delta = \mathcal{Z}_{1/2-\delta} \circ \mathcal{X}_{\delta^2/20}$ ($\delta \in (0, 1/4]$), an $m$-qubit repetition code ($m = \lceil 2\delta^{-2}\rceil$) gives $Q(\widetilde{\mathcal{N}}_\delta) \ge \delta^2/9$, while an explicit constructive upper bound via strong subadditivity, a quantum JS–Jeffreys quadratic dephasing contraction, and third-order matrix Taylor expansion gives $Q^{(k)}(\widetilde{\mathcal{N}}_\delta) = O_k\!\left(\frac{\log\log(1/\delta)}{\sqrt{\log(1/\delta)}}\right)\delta^2 = o(\delta^2)$ for every fixed $k \ge 1$. This claims a refutation of the frozen bounded-letter statement for all $\min(d_1, d_2) \ge 2$ (and unbounded superadditivity ratios $Q / (Q^{(k)}/k) \to \infty$); Lean 4 formalization, fixed-dimension $Q^{(k)} = 0 < Q$, and algorithmic computability remain open. [Attempt](../attempts/quantum-capacity-single-letter/2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md).
- **Independent check and explicit rate (2026-12-08).** The December 8 review missed a pinching error, corrected on December 11. The corrected argument awaits independent review. Made explicit, it gives $Q^{(k)}(\widetilde{\mathcal N}_\delta)\le\delta^2/18<Q(\widetilde{\mathcal N}_\delta)$ for all $\delta\le2^{-k^42^{k+32}}$. Hence the least $K(\eta)$ with $\sup_{\mathcal N:\mathcal M_2\to\mathcal M_2}(Q-Q^{(K)}/K)<\eta$ satisfies $K(\eta)\ge\log_2\log_2(1/\eta)-O(\log\log\log(1/\eta))$ [proved]. Repetition-code numerics suggest the true horizon for this family is of order $\delta^{-2}$ [heuristic]. [Attempt](../attempts/quantum-capacity-single-letter/2026-12-08-claude-opus-5-5-horizon-check-quantitative.md).
- **Uniform short-block converse (December 11, unverified).** A [log-determinant argument](../attempts/quantum-capacity-single-letter/2026-12-11-codex-three.md) claims $Q^{(k)}=O(z^2\log(1/z))$ in total bits as $z=4k\delta^2\downarrow0$, uniformly in $k$. Together with the repetition code this would imply $K(\eta)=\Omega(1/\eta)$. The [entropy correction](../lean/InfoTheory/PaperProofs/QubitMixingPenalty.lean) and [conditional implication](../lean/InfoTheory/PaperProofs/QubitUniformHorizon.lean) are kernel-checked. The [follow-up](../attempts/quantum-capacity-single-letter/2026-12-11-codex-three-next.md) kernel-checks $Q\ge\delta^2/9$ on the concrete qubit family, the log-determinant remainder and the edge estimate. The [formal disproof implication](../lean/InfoTheory/PaperProofs/QubitChannelReduction.lean) still assumes an entropy comparison for arbitrary inputs.

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful and open.** Cubitt et al. (2015,
  arXiv:1408.5115) build, for each `n`, a switched erasure / approximate-pbit channel with
  `Q^{(n)} = 0 < Q`; its shield has `N` copies, so the dimension grows with `n`, and the paper
  explicitly leaves a constant dimension bound open. Hence the fixed-`(d₁, d₂)` statement is
  neither proved nor refuted. Junk check: every `sSup` in `coherentInfoRegN` / `quantumCapacity`
  is over a nonempty bounded-above set (certified below).
- **Certificate** (`Known/Certificates/QuantumCapacitySingleLetter.lean`, also the shared
  quantum-capacity toolkit):
  - `kronMat_eq_reindex` (Core `kronMat` = Mathlib Kronecker product reindexed by
    `finProdFinEquiv`), mixed-product / adjoint / identity rules for `kronMat` and
    `kronPowerMat`, and `kraus_power_complete` (`∑_s K_sᴴ K_s = 1`);
  - `channelPowerApply_posSemidef` / `_trace` and `channelPowerCompApply_eq` (the little-endian
    complementary channel is the Gram matrix `Tr(K_i ρ K_jᴴ)` indexed by `finFunctionFinEquiv`),
    `channelPowerCompApply_posSemidef` / `_trace`: both outputs are states;
  - `matEntropy_le_log2_of_state`, `coherentInfoN_le`, `coherentInfoRegN_le`,
    `quantumCapacity_le_log2` (`Q(N) ≤ log₂ d₂`), `coherentInfoRegN_le_quantumCapacity`;
  - regressions: `coherentInfoRegN_idCh` (`Q^{(n)}(id_d)/n = log₂ d` for all `n ≥ 1`),
    `quantumCapacity_idCh` (`Q(id_d) = log₂ d`), `idCh_singleLetter`,
    `quantumCapacity_resetQubit` (`Q = 0` for the entanglement-breaking reset channel
    `ρ ↦ Tr(ρ)|0⟩⟨0|`), and `quantumCapacity_constOut_le` (`Q ≤ 0` for every
    constant-pure-output channel).
- **Not certified:** `Q(N) ≥ 0` for all channels, Devetak–Shor additivity for degradable
  channels, the Cubitt et al. family.

## References

- D. P. DiVincenzo, P. W. Shor, and J. A. Smolin, "Quantum-channel capacity of very noisy channels," *Phys. Rev. A* **57**, 830–839 (1998).
- I. Devetak and P. W. Shor, "The capacity of a quantum channel for simultaneous transmission of classical and quantum information," *Commun. Math. Phys.* **256**, 287–303 (2005).
- G. Smith and J. A. Smolin, "Degenerate quantum codes for Pauli channels," *Phys. Rev. Lett.* **98**, 030501 (2007).
- T. Cubitt, D. Elkouss, W. Matthews, M. Ozols, D. Pérez-García, and S. Strelchuk, "Unbounded number of channel uses may be required to detect quantum capacity," *Nature Commun.* **6**, 6739 (2015).
- F. Leditzky, D. Leung, and G. Smith, "Dephrasure channel and superadditivity of coherent information," *Phys. Rev. Lett.* **121**, 160501 (2018).
- F. Leditzky, D. Leung, V. Siddhu, G. Smith, and J. A. Smolin, "Generic nonadditivity of quantum capacity in simple channels," *IEEE Trans. Inf. Theory* **69**(6), 3825–3849 (2023).
