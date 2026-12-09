---
id: superactivation-qubit-channels
title: Superactivation of Quantum Capacity for Qubit Channels
summary: Can two qubit channels that each have zero quantum capacity transmit quantum information when used together? This superactivation happens in higher dimensions. For qubits it is open, and would require a kind of zero-capacity qubit channel not known to exist.
status: attempted
category: quantum-info
posed_by: Graeme Smith and Jon Yard
posed_year: 2008
tags: [quantum-information, quantum-capacity, superactivation, qubit-channels]
lean_module: InfoTheory.Problems.SuperactivationQubitChannels
lean_file: lean/InfoTheory/Problems/SuperactivationQubitChannels.lean
---

## Statement

Two quantum channels $\mathcal{N}_1, \mathcal{N}_2$ exhibit **superactivation** of quantum capacity if each individually has zero quantum capacity, yet their tensor product has strictly positive quantum capacity:
$$
Q(\mathcal{N}_1) = 0, \qquad Q(\mathcal{N}_2) = 0, \qquad Q(\mathcal{N}_1 \otimes \mathcal{N}_2) > 0.
$$

**Determine whether superactivation of quantum capacity can occur for a pair of qubit-to-qubit channels $\mathcal{N}_1, \mathcal{N}_2 : \mathcal{M}_2(\mathbb{C}) \to \mathcal{M}_2(\mathbb{C})$.**

## Background

In classical information theory, Shannon capacity is strictly additive: two channels of capacity zero can never transmit information when used in parallel. Smith and Yard (2008) stunned the field by demonstrating that quantum capacity can be *superactivated*: combining a zero-capacity PPT (Horodecki) channel with a zero-capacity 50% erasure channel yields strictly positive quantum capacity.

However, the Smith–Yard construction requires PPT-entangled (bound entangled) states, which do not exist in $2 \times 2$ or $2 \times 3$ systems by the Peres–Horodecki criterion. Thus all known mechanisms for superactivation fail for qubit-to-qubit channels, making the qubit superactivation problem closely linked to the characterization of zero-capacity qubit channels and the existence of NPT bound entanglement.

## What is known

- **Higher-dimensional superactivation:** Smith and Yard (2008) constructed superactivating pairs by tensoring a 4-dimensional Horodecki PPT channel (which has $Q = 0$ and private capacity $P > 0$) with a 50%-erasure channel (which is anti-degradable, hence $Q = 0$).
- **Further constructions:** Brandão, Oppenheim, and Strelchuk (2012) proved that superactivation occurs even with channels whose coherent information is zero for all single-letter inputs using random constructions; Smith, Smolin, and Yard (2011) demonstrated superactivation for Gaussian (bosonic) quantum channels.
- **Obstructions for qubit channels ($d_1 = d_2 = 2$):**
  - Every PPT bipartite state on $\mathbb{C}^2 \otimes \mathbb{C}^2$ is separable (Horodecki–Horodecki–Horodecki 1996), so every PPT qubit channel is entanglement-breaking.
  - Tensoring an entanglement-breaking channel with any other channel cannot increase quantum capacity ($Q(\mathcal{N}_{\text{EB}} \otimes \mathcal{N}) = Q(\mathcal{N})$), so entanglement-breaking channels cannot participate in superactivation.
  - Tensoring two anti-degradable channels is again anti-degradable, hence has $Q = 0$.
  - Therefore, superactivation of qubit channels can occur **only if** there exists a qubit channel with $Q(\mathcal{N}) = 0$ that is *neither* entanglement-breaking *nor* anti-degradable (for instance, a depolarizing channel $\mathcal{D}_p$ with $p < 1/4$ if $p_0 < 1/4$, or a non-degradable qubit channel with $Q = 0$ and $P > 0$). Whether any such zero-capacity qubit channel exists — let alone superactivates — remains completely open.
- **2026 zero-capacity mechanisms beyond AD and PPT, and why they miss qubits** (literature check 2026-11-28; details in `attempts/superactivation-qubit-channels/2026-11-28-claude-opus-5-5-zero-capacity-mechanisms-survey.md`):
  - *Complete observable shadowing.* Zhu–Wang (arXiv:2607.24693, v3 5 Oct 2026) introduce this criterion. It forces $P = Q = 0$, and the qutrit channel $\Lambda(X) = \tfrac12 X + \tfrac14[\operatorname{Tr}(X)\mathbb{1} - X^{\mathsf T}]$ meets it while being neither antidegradable nor PPT. Hirche (arXiv:2610.03706, v1 2 Oct 2026) gets NPT, non-antidegradable *qubit-to-qutrit* channels with $P = Q = 0$. So the precondition above now holds for $(d_{\rm in}, d_{\rm out}) = (3,3)$ and $(2,3)$, but not yet for $(2,2)$.
  - *Why the qutrit example has no qubit analogue.* For $2\times 2$ matrices $\operatorname{Tr}(X)\mathbb{1} - X^{\mathsf T} = \sigma_y X \sigma_y$, so the qubit version of this family is a dephasing channel with $Q = 1 - h(x)$, which vanishes only where the channel is entanglement-breaking.
  - *Transpose-antidegradability* (arXiv:2609.20133) implies PPT, so for qubit channels it implies entanglement-breaking.
  - *Shadowing on random qubit channels.* An SDP form of the shadowing condition finds that it coincides with antidegradability on 15 random Kraus-rank-2 qubit channels (30 runs) and on the depolarizing and two-Pauli families (numerical; `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`).
- **Exclusions proved for two qubit construction routes (2026-12-03):** Complete observable shadowing is equivalent to antidegradability for every unital qubit channel. Arbitrary single-use qubit encoding and decoding of the noisy Werner–Holevo qutrit family in its certified zero-capacity range gives an antidegradable qubit channel. Every qubit-output compression of Hirche’s certified qubit-to-qutrit region is also antidegradable. The unrestricted existence question remains open.
- **A concrete qubit dichotomy (2026-12-05, unrefereed, computer-assisted).** Let $D_p$ be the qubit depolarizing channel and $A_{1/2}$ the symmetric amplitude-damping channel ($Q = 0$).
  - *Certificates.* Ball-arithmetic certificates give $Q^{(1)}(D_p \otimes A_{1/2}^{\otimes k}) > 0$ for every $p \le 0.2035$ ($k=1$), $p \le 0.2215$ ($k=2$) and $p \le 0.225$ ($k=3$).
  - *Dichotomy.* Since $Q(N_1\otimes N_2) \ge \tfrac1k Q^{(1)}(N_1 \otimes N_2^{\otimes k})$, for every $p \le 0.225$ either $Q(D_p) > 0$, or the qubit pair $(D_p, A_{1/2})$ superactivates. The best published positivity threshold for $D_p$ alone is $0.2029161$ (arXiv:2609.39747v3, numerical). So a proof that $Q(D_p)=0$ at any $p \le 0.225$ would resolve this problem affirmatively.
  - See `attempts/superactivation-qubit-channels/2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md`.
  - *Two-Pauli analogue.* For the two-Pauli channel $\mathcal N_p$ the same mechanism gives: for every $p \le 0.28$, either $Q(\mathcal N_p) > 0$ or $(\mathcal N_p, A_{1/2})$ superactivates. This rests on an interval certificate on $[0.262, 0.28]$ with $k = 3$; see `attempts/quantum-capacity-two-pauli/2026-12-05-claude-opus-5-5-side-channel-dichotomy.md`.
- **$Q=0<P$ suffices, with a universal qubit partner (2026-12-08, unrefereed).** On its single-excitation subspace, $A_{1/2}^{\otimes m}$ is exactly the 50% erasure channel with input dimension $m$. With the Smith–Yard lemma this gives $Q(\mathcal N\otimes A_{1/2})\ge \tfrac{1}{2m}(I(X;B)-I(X;E))$ for any ensemble whose ranks sum to $m$, and hence $P(\mathcal N)>0 \Rightarrow Q(\mathcal N\otimes A_{1/2})>0$ for every channel $\mathcal N$. So any qubit channel with $Q=0<P$ superactivates with $A_{1/2}$. Equivalently, if qubit superactivation is impossible, every zero-capacity qubit channel has zero private capacity. See `attempts/superactivation-qubit-channels/2026-12-08-claude-opus-5-5-private-implies-activation.md`.
- **Private-capacity superactivation (2026).** Zhu–Wang (arXiv:2609.10520) pair a four-level channel with the qubit 50% erasure channel. Uthirakalyani–Halder–Elkouss (arXiv:2609.20133) pair a two-qubit Pauli channel with an antidegradable channel or the 50% erasure channel. These are superactivations of $P$, not $Q$, and neither pair is qubit-to-qubit (the erasure channel has a 3-dimensional output).

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful and open.** The Smith–Yard construction uses a PPT channel of dimension at least four. The higher-dimensional constructions discussed in the latest attempt also lie outside the frozen dimensions. No qubit-to-qubit pair or general impossibility proof has been found.
- **Certificate** (`Known/Certificates/SuperactivationQubitChannels.lean`):
  - `tensorCh`, `tensorCh_apply`, `exists_tensor_realisation`: a CPTP realisation `N₁₂` of
    `tensorChannelApply N₁ N₂` always exists (the existential is never vacuous);
  - `quantumCapacity_tensor_le_two`: `Q(N₁₂) ≤ 2`;
  - regression `reset_pair_not_superactivating`: the reset pair satisfies `Q(N₁) = Q(N₂) = 0`
    and the realisation clause, but `Q(reset₂ ⊗ reset₂) ≤ 0`, so the target `0 < Q(N₁₂)` is not
    automatic; `tensorCh_idCh_apply` checks `id₂ ⊗ id₂ = id₄`.
- **Not certified:** additivity of `Q` for anti-degradable or entanglement-breaking pairs.

## References

- M. Horodecki, P. Horodecki, and R. Horodecki, "Separability of mixed states: necessary and sufficient conditions," *Phys. Lett. A* **223**, 1–8 (1996).
- G. Smith and J. Yard, "Quantum communication with zero-capacity channels," *Science* **321**, 1812–1815 (2008).
- G. Smith, J. A. Smolin, and J. Yard, "Quantum communication with Gaussian channels of zero quantum capacity," *Nature Photonics* **5**, 624–627 (2011).
- F. G. S. L. Brandão, J. Oppenheim, and S. Strelchuk, "When does noise increase the quantum capacity?," *Phys. Rev. Lett.* **108**, 040501 (2012).
- G. Smith and J. A. Smolin, "Detecting incapacity of a quantum channel," *Phys. Rev. Lett.* **108**, 230507 (2012).
