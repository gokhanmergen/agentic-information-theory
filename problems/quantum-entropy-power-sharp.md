---
id: quantum-entropy-power-sharp
title: The Bosonic Entropy Photon-Number Inequality (EPnI)
summary: Mix two independent light modes on a beam splitter. Is the output's entropy, expressed as the photon number of a thermal state with equal entropy, at least the weighted average of the inputs'? A 2026 preprint gives a proof for finite-energy states, including non-Gaussian states, and reports an external Lean formalization.
status: attempted
category: quantum-info
posed_by: Saikat Guha, Jeffrey H. Shapiro, and Baris I. Erkmen
posed_year: 2008
tags: [quantum-information, entropy-power-inequality, bosonic-channels]
lean_module: InfoTheory.Problems.QuantumEntropyPowerSharp
lean_file: lean/InfoTheory/Problems/QuantumEntropyPowerSharp.lean
formal_status: claimed-resolved
formal_status_note: "External OpenAI preprint claims EPnI for independent finite-energy inputs, including the frozen single-mode finite-cutoff case. An external Lean proof uses infinite Fock space. The local output and entropy bridge is pending."
---

## Statement

Let $g(x) = (x+1)\log_2(x+1) - x\log_2 x$ ($x \ge 0$) be the von Neumann entropy of a single-mode bosonic thermal state with mean photon number $x$, and define the **entropy photon number** of a state $\rho$ by $N(\rho) := g^{-1}(S(\rho))$.

Let $U_\lambda$ be a passive beam splitter of transmissivity $\lambda \in (0, 1)$ combining two independent single-mode bosonic states $\rho_A$ and $\rho_B$, with output mode $\sigma_C = \operatorname{Tr}_D[U_\lambda (\rho_A \otimes \rho_B) U_\lambda^\dagger]$.

**Conjecture (Entropy Photon-Number Inequality, Guha–Erkmen–Shapiro 2008).** For all single-mode bosonic states $\rho_A, \rho_B$ (in particular, all states supported on finite Fock cutoffs $M \ge 1$) and all $\lambda \in (0, 1)$,
$$N(\sigma_C) \;\ge\; \lambda\, N(\rho_A) + (1 - \lambda)\, N(\rho_B).$$

## Background

The bosonic quantum entropy power inequality $2^{S(\sigma_C)} \ge \lambda 2^{S(\rho_A)} + (1-\lambda) 2^{S(\rho_B)}$ was proved by König–Smith (2014), De Palma–Mari–Giovannetti (2014), and extended to the conditional setting by De Palma–Trevisan (2018). However, the strictly stronger **Entropy Photon-Number Inequality (EPnI)**—which replaces the classical entropy power $2^S$ with the thermal photon number $g^{-1}(S)$ and is tight for thermal Gaussian states—was the subject of a general finite-energy proof claim in September 2026. Establishing the EPnI would resolve several central capacity region conjectures for bosonic Gaussian broadcast and wiretap channels.

## What is known

- **Weaker qEPI proved:** König–Smith (2014) and De Palma–Mari–Giovannetti (2014) proved the quantum EPI $e^{S(\sigma_C)} \ge \lambda e^{S(\rho_A)} + (1-\lambda) e^{S(\rho_B)}$, and De Palma–Trevisan (2018, Theorem 6) proved the conditional bosonic qEPI $e^{S(C\mid E)} \ge \lambda e^{S(A\mid E)} + (1-\lambda) e^{S(B\mid E)}$.
- **Gaussian and passive states:** Equality holds for all thermal Gaussian states. De Palma–Mari–Giovannetti–Holevo (2015) proved the EPnI when one input is Gaussian and established strong partial results for Fock-diagonal (passive) states.
- **Finite-energy proof claim (2026 preprint):** OpenAI’s Theorem 1.1 gives the stated inequality for two independent finite-energy inputs, allowing correlations within each port for any finite number of modes. Every single-mode finite-cutoff state meets the energy assumption. The inequality has an external Lean formalization with infinite Fock-space state and beam-splitter definitions. The local finite-matrix proposition still needs a representation bridge to use that proof. [OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-entropy-photon-number-inequality-September-24-2026), [formalization scope](https://wcook04.github.io/plectis-atlas/statements/EntropyPhotonNumber.html).
- **Finite-entropy extension claim (2026 preprint):** Shunia uses the finite-energy theorem and a common photon-number filter to remove the energy hypothesis for inputs of finite von Neumann entropy. [Shunia preprint](https://hexagonmath.org/2611.00882v1).
- **Finite-cutoff stability (December 2026):** The new attempt derives a quantitative lower bound on the equal-entropy deficit in terms of output correlations and proves that at interior transmissivity, equal-entropy finite-cutoff equality forces both inputs to be vacuum.
- **Earlier vacuum-port result:** Das–Sharma–Muthukrishnan proved the inequality for several classes when one input is the vacuum. [arXiv:1107.2365](https://arxiv.org/abs/1107.2365).

## Formal statement and certificate

Adversarial re-check (2026-11-27): the Lean `Statement` restricts to inputs below a Fock cutoff `M`. This is a finite-energy special case of the EPnI. The beam-splitter isometry has output cutoff `2M`, so it is exact, with no truncation error. The [December 2026 audit](../attempts/quantum-entropy-power-sharp/2026-12-03-codex-attack-quantum-epi.md) verifies the theorem's applicability to the frozen quantifiers and kernel-checks the exact coefficient parity conversion. The operator-entropy and output bridge to the external proof is pending. The certificate `InfoTheory.Known.Certificates.QuantumEntropyPowerSharp` proves:
- `bosonicG_zero`, `bosonicG_pos` and `log2_succ_le_bosonicG`;
- `entropyPhotonNumber_zero` (`N(0) = 0`) and `entropyPhotonNumber_nonneg`;
- the textbook beam-splitter amplitudes `bs_one_zero`, `bs_zero_one` and `bs_hom` (`⟨1,1|U|1,1⟩ = 2λ − 1`), including the Hong–Ou–Mandel dip `bs_hom_dip`;
- the vacuum regression `epni_cutoff_one`: at `M = 1` both sides are `0`. This is only the trivial instance.

## Literature and scope audit

The external finite-energy theorem permits correlations between modes within each port but assumes independence between ports. The frozen statement takes just one mode per port and two independent states supported below the same finite cutoff, so total photon number lies below twice that cutoff. Its finite matrix isometry represents the exact active block, up to the audited phase convention. The prior local audit checked coefficient parity in Lean. It still needs the representation equivalence for the marginal density and entropy. Shunia’s separate external preprint extends to finite entropy without an energy hypothesis.

[OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-entropy-photon-number-inequality-September-24-2026) · [Shunia preprint](https://hexagonmath.org/2611.00882v1)

[Audit record](../attempts/quantum-entropy-power-sharp/2026-12-05-sol-lit-audit.md)

## References

- S. Guha, B. I. Erkmen, and J. H. Shapiro, "The entropy photon-number inequality and its consequences," Proc. ITA Workshop, 2008; arXiv:0710.5666.
- R. König and G. Smith, "The entropy power inequality for quantum systems," IEEE Trans. Inf. Theory, 2014.
- G. De Palma, A. Mari, and V. Giovannetti, "A generalization of the entropy power inequality to bosonic quantum systems," Nature Photonics, 2014.
- G. De Palma, A. Mari, S. Lloyd, and V. Giovannetti, "Passive states as optimal inputs for single-jump lossy quantum channels," Phys. Rev. A, 2015.
- G. De Palma and D. Trevisan, "The conditional entropy power inequality for bosonic quantum systems," Comm. Math. Phys., 2018; arXiv:1706.00440.
