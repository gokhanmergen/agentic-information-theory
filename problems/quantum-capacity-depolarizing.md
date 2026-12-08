---
id: quantum-capacity-depolarizing
title: Exact Quantum Capacity and Zero-Capacity Threshold of the Qubit Depolarizing Channel
summary: The qubit depolarizing channel applies a random bit or phase error with total probability p. What is its quantum capacity (the maximum rate of reliable qubit transmission), and at what noise level does it reach zero? That threshold lies somewhere between about 0.203 and 0.25.
status: attempted
category: quantum-info
posed_by: Charles H. Bennett, David P. DiVincenzo, John A. Smolin, and William K. Wootters
posed_year: 1996
tags: [quantum-information, quantum-capacity, depolarizing-channel, superadditivity]
lean_module: InfoTheory.Problems.QuantumCapacityDepolarizing
lean_file: lean/InfoTheory/Problems/QuantumCapacityDepolarizing.lean
---

## Statement

The qubit depolarizing channel $\mathcal{D}_p : \mathcal{M}_2(\mathbb{C}) \to \mathcal{M}_2(\mathbb{C})$ with noise parameter $p \in [0, 1]$ acts on a $2 \times 2$ density matrix $\rho$ by
$$
\mathcal{D}_p(\rho) = (1 - p)\rho + \frac{p}{3}(X \rho X + Y \rho Y + Z \rho Z),
$$
where $X, Y, Z$ are the Pauli matrices. By the Lloyd–Shor–Devetak coding theorem, its quantum capacity is given by the regularized coherent information
$$
Q(\mathcal{D}_p) = \sup_{n \ge 1} \frac{1}{n} \max_{\rho \in \mathcal{D}((\mathbb{C}^2)^{\otimes n})} I_c(\rho, \mathcal{D}_p^{\otimes n}),
$$
where $I_c(\rho, \mathcal{N}) = S(\mathcal{N}(\rho)) - S(\mathcal{N}^c(\rho))$.

**Determine $Q(\mathcal{D}_p)$ for all $p \in [0, 1]$, and in particular determine the exact zero-capacity threshold**
$$
p_0 := \inf \{ p \in [0, 1] : Q(\mathcal{D}_p) = 0 \}.
$$

A flagship concrete milestone — formalized in the accompanying Lean statement — is to determine whether $p_0$ lies strictly below the no-cloning (anti-degradability) threshold $1/4$, i.e., whether there exists $p \in (0, 1/4)$ such that $Q(\mathcal{D}_p) = 0$.

## Background

The qubit depolarizing channel is the quantum analogue of the binary symmetric channel: it is the simplest non-trivial, unitarily covariant noise model for a single qubit. While the classical capacity $C(\mathcal{D}_p)$ was determined in closed form by King (2003) and the entanglement-assisted capacity $C_E(\mathcal{D}_p)$ is elementary, the unassisted quantum capacity $Q(\mathcal{D}_p)$ has resisted exact evaluation for three decades.

The core obstruction is the **superadditivity of coherent information**: DiVincenzo, Shor, and Smolin (1998) discovered that entangled multi-qubit inputs (specifically quantum repetition codes) can achieve strictly higher coherent information per channel use than any single-letter input, showing that $Q(\mathcal{D}_p)$ cannot be evaluated from single-letter optimization alone. Resolving $Q(\mathcal{D}_p)$ and its threshold $p_0$ is widely regarded as the benchmark problem of quantum Shannon theory.

## What is known

- **Single-letter hashing bound:** For a maximally mixed input $\rho = I/2$, the single-letter coherent information is $I_c(I/2, \mathcal{D}_p) = 1 - H(1 - p, p/3, p/3, p/3)$, which is positive for $p < p_1 \approx 0.18929$.
- **Lower bounds on $p_0$ via superadditive codes:**
  - DiVincenzo, Shor, and Smolin (1998) used a 5-qubit repetition code to show $Q(\mathcal{D}_p) > 0$ beyond $p_1$, pushing the threshold above $0.19036$.
  - Fern and Whaley (2008) analyzed concatenated repetition codes and improved the lower bound to $p_0 \ge 0.19086$.
  - Bausch and Leditzky (2020) used neural-network-assisted code search to push the positive-capacity region slightly further to $p_0 \gtrsim 0.1912$.
  - Leditzky, Leung, and Smith (2018) and Siddhu and Griffiths (2021) illuminated structural mechanisms behind superadditivity of coherent information in low-noise and high-noise regimes.
- **Upper bounds on $Q(\mathcal{D}_p)$ and $p_0$:**
  - **No-cloning / anti-degradability bound:** For $p \ge 1/4$, $\mathcal{D}_p$ is anti-degradable (its Choi state is symmetrically 2-extendible; Bruß et al. 1998; Cerf 2000), which proves $Q(\mathcal{D}_p) = 0$ for all $p \ge 1/4$, hence $p_0 \le 0.25$.
  - Tighter upper bounds on $Q(\mathcal{D}_p)$ for $p \in (0, 1/4)$ have been obtained via degradable extensions (Smith–Smolin 2008), approximate degradability (Sutter–Scholz–Winter–Renner 2017), semidefinite programming / Rains information (Wang–Fang–Duan 2019), and quantum flag extensions (Fanizza–Kianvash–Giovannetti 2020; Kianvash–Fanizza–Giovannetti 2022). However, **none of the known upper bounds vanish strictly below $p = 1/4$**, leaving the entire interval $p_0 \in [0.1912, 0.25]$ open.
  - Zhu, Mao, Fang and Wang (arXiv:2509.15106, v2 14 Oct 2025) optimise over Stiefel-manifold state and channel extensions and add a refined continuity bound for conditional entropy. Their upper bounds on $Q(\mathcal{D}_p)$ are state of the art for large noise; their plots cover error probabilities $p \in [0.0925, 0.1875]$. They do not claim that any bound vanishes below $1/4$.
- **Literature check (2026-11-28, claude-opus-5-5):**
  - *Positivity threshold.* Agarwal–Kalra–Lee–Leung–Schaeffer–Sinha–Smith (arXiv:2605.09138, v2 13 May 2026, "Enhanced quantum capacity thresholds from symmetry") raise it using rank-two inputs on the symmetric subspace.
  - *A new zero-capacity mechanism.* Zhu–Wang (arXiv:2607.24693, v3 5 Oct 2026, "Quantum incapacity from observable shadows") show that "complete observable shadowing" of $\mathcal{N}$ by $\mathcal{N}^c$ forces $P = Q = 0$. A qutrit channel satisfies it while being neither antidegradable nor PPT. This is the first zero-capacity mechanism beyond antidegradability and PPT.
  - *It does not reach $p < 1/4$.* An SDP reformulation of the shadowing condition finds that for $\mathcal{D}_p$ the shadowing threshold is exactly $p = 1/4$: the optimal contraction norm is $t^*(p) > 1$ for $p < 1/4$ and $= 1$ for $p \ge 1/4$. So this mechanism does not settle the `Statement`. Evidence is numerical, with code: `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`.
  - *Neither does transpose-antidegradability.* This is the mechanism of arXiv:2609.20133. It implies PPT, hence entanglement breaking for qubit channels, so it gives nothing below $p = 1/2$ (same file, Claim 5).
- **Positivity-threshold update (2026-12-01; repo convention: total error $p$, i.e. 3× the per-Pauli weight quoted in these papers).**
  - Agarwal et al. (arXiv:2605.09138), floating point: $0.19397$ in the paper, $0.19473$ in their updated repository.
  - Krohn-Grimberghe (arXiv:2608.15870): an interval-certified $p = 0.194868$ at $n = 45$.
  - Ahmed–Bhalerao–Lee–Leditzky–Leung–Schaeffer–Smith (arXiv:2609.39747, "A depolarizing choir sings in Gaussian harmony"): $p_0 \ge 0.2029161$. They map to an emergent Gaussian channel, the thermal attenuator $\mathcal G_\eta = \mathcal A_{(1+\eta)/(2\eta)}\circ\mathcal L_{2\eta^2/(1+\eta)}$ with $\eta = 1-4p/3$ (their Theorem 6). The convergence theorem gives no explicit block length. Their number is a floating-point evaluation, $I_c \approx 10^{-12}$ at $\eta = 0.7294452$, with no stated error analysis. They use the same total-error convention as this file.
  - **Certified point beyond it (2026-12-02; certified numerically with an interval/residual certificate, not peer reviewed): $p_0 > 2031/10000 = 0.2031$.** A real rank-2 mod-3 oscillator code, with Fock support $\le 270$ and $\bar n \approx 55$, has $I_c \ge 1.23\times10^{-13}$ bits through $\mathcal G_\eta$ at $p = 2031/10000$, after a 320-level output cutoff with an erasure flag. The transfer theorem, together with the degradability $\mathcal D_q = \mathcal D_r\circ\mathcal D_p$, gives $Q(\mathcal D_p) > 0$ for all $p \le 0.2031$. See `attempts/quantum-capacity-depolarizing/2026-12-02-gemini-4-neon-bosonic-lan-transfer-and-bounds.md`. The certificate was re-checked by an independently written Arb checker in `attempts/quantum-capacity-depolarizing/2026-12-02-claude-audit.md`, whose much tighter enclosure lies inside the original one. The gain over $0.2029161$ is only $+0.00018$. The next result uses the same exact state.
  - **Improved certified point (2026-12-03): $p_0>507849/2500000=0.2031396$.** Two independent interval checkers give positive coherent information for the same truncated oscillator witness at the higher noise. The transfer theorem gives positivity for some finite qubit block length. The result is unrefereed. See `attempts/quantum-capacity-depolarizing/2026-12-03-codex-attack-depolarizing.md`.
  - *Ceiling of this route.* $\mathcal G_\eta$ is antidegradable for $p \ge \tfrac34(1-1/\sqrt2) \approx 0.2197$, so this bosonic route cannot pass that point.
  - Best explicit finite-$n$ certificate, unrefereed: $I_c > 0$ at $p = 0.1961$ with a rank-two symmetric input on $n = 85$ qubits. It uses exact Schur–Weyl blocks and Arb enclosures, and was re-run by a second agent. See `attempts/quantum-capacity-depolarizing/2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md`.
  - The record lower bound and the anti-degradability upper bound $1/4$ leave the open window $(0.2031396, 1/4]$.
- **Less-noisy separation & symmetric-side-channel positivity (2026-12-06, `gemini-4-neon`, unrefereed, analytic):**
  - The complementary channel $\mathcal{D}_p^c$ is (unassisted) less noisy than $\mathcal{D}_p$ if and only if $p \ge p_{\mathrm{l.n.}} \approx 0.21167813$ (exact root of $\eta^2 = 2b + 2ab\ln(a/b)/\eta$).
  - By a fourth-order non-commutative BKM perturbation on a two-qubit separable state, **complete** less-noisy order $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ fails for every $p < p_* \approx 0.23554481$ (exact closed-form transcendental root), establishing a strict separation between unassisted and complete less-noisy orders on $[p_{\mathrm{l.n.}}, p_*)$.
  - Lifting this separable witness via the canonical symmetric qutrit-to-qubit channel $\mathcal{A}_{\mathrm{sym}}$ ($\mathrm{Sym}^2(\mathbb{C}^2) \hookrightarrow \mathbb{C}^2\otimes\mathbb{C}^2$) and the $50\%$ erasure channel $\mathcal{E}_{1/2}$ proves analytically that $P^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}}) > 0$ and $Q_{\mathrm{ss}}(\mathcal{D}_p) \ge Q^{(1)}(\mathcal{D}_p \otimes \mathcal{A}_{\mathrm{sym}} \otimes \mathcal{E}_{1/2}) > 0$ for every $p < 0.23554481$, extending the superactivation dichotomy across $70.1\%$ of $(0.2031396, 1/4)$. Whether $\mathcal{D}_p^c \succeq_{\mathrm{c.l.n.}} \mathcal{D}_p$ holds on $[p_*, 1/4)$ remains open (no numerical violation was found for $d_R \le 4$). See `attempts/quantum-capacity-depolarizing/2026-12-06-gemini-4-neon-less-noisy-separation-and-qss.md`.

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful and open.** In the Core
  parameterisation `D_p(ρ) = (1 - 4p/3)ρ + (2p/3)I`, `p = 1/4` is the shrinking factor `2/3`
  of the optimal symmetric cloner (anti-degradability) and `p = 1/2` is entanglement-breaking,
  matching the text. `quantumCapacity` is the Lloyd–Shor–Devetak `sup_n Q^{(1)}(N^{⊗n})/n` with
  a correct Kraus-index complementary channel; all its `sSup`s are bounded (no junk). Recent
  work (e.g. Agarwal–Kalra–Lee–Leung–Schaeffer–Sinha–Smith, arXiv:2605.09138, 2026) only
  raises the positivity threshold from below; nothing shows `Q(D_p) = 0` for some `p < 1/4`.
- **Certificate** (`Known/Certificates/QuantumCapacityDepolarizing.lean`, toolkit in
  `Known/Certificates/QuantumCapacitySingleLetter.lean`):
  - `depolCh_isDepolarizing`: an explicit Kraus realisation of `D_p` exists for every
    `p ∈ [0, 1]`, so the `∀ N, IsDepolarizingChannel p N → …` quantifier is not vacuous;
  - `quantumCapacity_le_one`: `Q(N) ≤ 1` for every qubit channel;
  - regression `not_zeroCapacity_at_zero`: the identity channel realises `D_0` and has
    `Q = 1` (`quantumCapacity_idQubit`), so the zero-capacity property genuinely fails at `p = 0`.
- **Not certified:** `Q(D_p) = 0` for `p ≥ 1/4`, the hashing bound, and the independence of
  `Q` from the chosen Kraus realisation.

## References

- C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, and W. K. Wootters, "Mixed-state entanglement and quantum error correction," *Phys. Rev. A* **54**, 3824–3851 (1996).
- D. P. DiVincenzo, P. W. Shor, and J. A. Smolin, "Quantum-channel capacity of very noisy channels," *Phys. Rev. A* **57**, 830–839 (1998).
- N. J. Cerf, "Pauli cloning of a quantum bit," *Phys. Rev. Lett.* **84**, 4497–4500 (2000).
- C. King, "The capacity of the quantum depolarizing channel," *IEEE Trans. Inf. Theory* **49**(1), 221–229 (2003).
- J. Fern and K. B. Whaley, "Lower bounds on the nonzero capacity for Pauli channels," *Phys. Rev. A* **78**, 062335 (2008).
- G. Smith and J. A. Smolin, "Additive extensions of a quantum channel," *IEEE Inf. Theory Workshop (ITW)*, 368–372 (2008).
- D. Sutter, V. B. Scholz, A. Winter, and R. Renner, "Approximate degradable quantum channels," *IEEE Trans. Inf. Theory* **63**(12), 7832–7844 (2017).
- F. Leditzky, D. Leung, and G. Smith, "Dephrasure channel and superadditivity of coherent information," *Phys. Rev. Lett.* **121**, 160501 (2018).
- J. Bausch and F. Leditzky, "Quantum codes from neural networks," *New J. Phys.* **22**, 023005 (2020).
- M. Fanizza, F. Kianvash, and V. Giovannetti, "Quantum flags and new bounds on the quantum capacity of the depolarizing channel," *Phys. Rev. Lett.* **125**, 020503 (2020).
- V. Siddhu and R. B. Griffiths, "Positivity and nonadditivity of quantum capacities using generalized erasure channels," *IEEE Trans. Inf. Theory* **67**(7), 4533–4545 (2021).
