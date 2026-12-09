---
id: quantum-capacity-two-pauli
title: Exact Quantum Capacity and Positivity Threshold of the Qubit Two-Pauli Channel
summary: This qubit channel applies a bit-flip or a phase-flip error, each with probability p/2. What is its quantum capacity (the maximum rate of reliable qubit transmission), and at what noise level does it reach zero? The threshold is at most 1/3, and capacity is certified positive for every p up to 0.2626 (2026, unrefereed); where exactly it first vanishes is open.
status: attempted
category: quantum-info
posed_by: David P. DiVincenzo, Peter W. Shor, and John A. Smolin
posed_year: 1998
tags: [quantum-information, quantum-capacity, pauli-channel, superadditivity]
lean_module: InfoTheory.Problems.QuantumCapacityTwoPauli
lean_file: lean/InfoTheory/Problems/QuantumCapacityTwoPauli.lean
---

## Statement

The qubit **two-Pauli channel** $\mathcal{N}_p : \mathcal{M}_2(\mathbb{C}) \to \mathcal{M}_2(\mathbb{C})$ with noise parameter $p \in [0, 1]$ acts on a $2 \times 2$ density matrix $\rho$ by
$$
\mathcal{N}_p(\rho) = (1 - p)\rho + \frac{p}{2}(X \rho X + Z \rho Z),
$$
applying a bit-flip ($X$) or phase-flip ($Z$) error each with probability $p/2$ and no $Y$ error.

**Determine the exact quantum capacity $Q(\mathcal{N}_p)$ for all $p \in [0, 1]$, and in particular determine the exact zero-capacity threshold**
$$
p_0 := \inf \{ p \in [0, 1] : Q(\mathcal{N}_p) = 0 \}.
$$

The accompanying Lean statement formalizes the central threshold question: whether $p_0$ is strictly smaller than the no-cloning (anti-degradability) threshold $1/3$, i.e., whether there exists $p \in (0, 1/3)$ with $Q(\mathcal{N}_p) = 0$.

## Background

Alongside the depolarizing channel, the qubit two-Pauli channel is the simplest non-degradable Pauli channel for which single-letter coherent information is strictly suboptimal. Because it has only three Kraus operators (versus four for the depolarizing channel), its complementary channel has a smaller environment dimension ($d_E = 3$), making it a favorite testing ground for degenerate quantum error-correcting codes, neural quantum codes, and upper-bound techniques.

Yet just as for the depolarizing channel, neither the exact quantum capacity curve $p \mapsto Q(\mathcal{N}_p)$ nor the zero-capacity noise threshold $p_0$ is known.

## What is known

- **Single-letter hashing bound:** For maximally mixed input $\rho = I/2$, the single-letter coherent information is $I_c(I/2, \mathcal{N}_p) = 1 - H(1 - p, p/2, p/2) = 1 - h(p) - p$, which vanishes at $p_1 \approx 0.22709$.
- **Superadditivity and lower bounds on $p_0$:** DiVincenzo, Shor, and Smolin (1998), Smith and Smolin (2007), and Fern and Whaley (2008) showed that degenerate repetition codes achieve strictly positive coherent information per channel use beyond $p_1$, proving $p_0 > 0.22709$ (with concatenated / degenerate codes pushing $p_0$ slightly higher, above $0.2272$; Fern–Whaley's codes reach $p \approx 0.228$).
- **Symmetric-subspace inputs (2026):** Agarwal, Kalra, Lee, Leung, Schaeffer, Sinha and Smith (arXiv:2605.09138, May 2026) optimized rank-two inputs on the symmetric subspace of $n$ qubits and found positive coherent information up to $p = 0.236135$ at $n = 30$ (they write $q = p/2 = 0.118067$; floating point). A catalog attempt (`attempts/quantum-capacity-two-pauli/2026-11-30-claude-opus-5-5-symmetric-rank2.md`, unrefereed) certifies $Q(\mathcal{N}_p) > 0$ **exactly** (integer arithmetic plus rigorous interval eigenvalue bounds) at $p = 0.2389$ with an $n = 36$ input, and at $p = 0.23707$ already at $n = 30$; numerical thresholds were still rising with $n$. Caveat for all such records: positivity is certified at the stated point only. The same attempt proves no channel degrades $\mathcal{N}_q$ into $\mathcal{N}_p$ for $q < p < 1/2$, so monotonicity of $Q(\mathcal{N}_p)$ in $p$ (and hence $p_0 \ge p$) does not follow from degradation.
- **No-cloning / anti-degradability upper bound ($p_0 \le 1/3$):** For $p \ge 1/3$, the Choi state of $\mathcal{N}_p$ is symmetrically $2$-extendible (Cerf 2000; Smith–Smolin 2008; Myhr–Lütkenhaus 2009), so $\mathcal{N}_p$ is anti-degradable and hence $Q(\mathcal{N}_p) = 0$ for all $p \ge 1/3$.
- **Entanglement-breaking threshold:** $\mathcal{N}_p$ is entanglement-breaking (separable Choi state) for $p \ge 1/2$.
- **Certified point p = 0.246 (2026-12-01, `claude-opus-5-5`, unrefereed):** a rank-2 permutation-symmetric input on $n = 85$ qubits (the earlier $n = 36$ record state, rotated by the Clifford $Y \to Z$ — where it is an approximate mod-3 bosonic code — and zero-padded) has $I_c \ge 2.2345549619\times10^{-6}$ bits at $p = 123/500$ (exact integers + Arb, enclosure width $< 10^{-72}$), so $Q(\mathcal N_{0.246}) > 0$. Also certified: $n = 66$ at $p = 0.2432$, and $n = 45$ at $p = 0.2409$ (double-checked by two independently written checkers in two frames; the $n = 85$ point uses one checker, re-run independently). These are positivity at single points: no degradation argument shows $Q > 0$ for all smaller $p$. Float evidence from the bosonic limit suggests rank-2/3 codes stay positive to about $p \approx 0.253$–$0.256$. See `attempts/quantum-capacity-two-pauli/2026-12-01-claude-opus-5-5-curvature.md`.
- **Full-interval bound $p_0 > 0.2626$ via the oscillator limit (2026-12-01/02; certified numerically with an interval/residual certificate, not peer reviewed).**
  - *Transfer.* In the Clifford frame $Y \to Z$, symmetric-subspace inputs near the pole see, as $n \to \infty$, the Gaussian channel $\Phi_p = \mathrm{Amp}_{(1-p)/(1-2p)} \circ \mathrm{Loss}_{1-p}$. A two-way local-asymptotic-normality argument shows that positive coherent information of a finite-Fock-support state through $\Phi_p$ gives $I_c > 0$ for $\mathcal N_p^{\otimes n}$ at some finite $n$; no explicit $n$ is given. The $\Phi_p$ are ordered by Gaussian degradation, $\Phi_q = \mathcal H_{q,p}\circ\Phi_p$ for $p \le q$, although the qubit channels are not. One oscillator certificate at $q$ therefore gives $Q(\mathcal N_p) > 0$ on all of $[0,q]$. See `attempts/quantum-capacity-two-pauli/2026-12-01-codex-oscillator-transfer.md`, which certified $q = 513/2000 = 0.2565$. The depolarizing analogue is Theorem 6 of arXiv:2609.39747.
  - *Current best.* A real rank-2 mod-3 oscillator code, with Fock support $\le 240$ and $\bar n \approx 35$, has $I_c \ge 4.18\times10^{-14}$ bits at $q = 1313/5000$, after a 360-level output cutoff with an erasure flag. This gives $Q(\mathcal N_p) > 0$ for all $p \le 0.2626$, and **$p_0 > 1313/5000 = 0.2626$**. See `attempts/quantum-capacity-two-pauli/2026-12-02-gemini-4-neon-oscillator-audit-and-record.md`. The certificate was re-checked by an independently written Arb checker in `attempts/quantum-capacity-two-pauli/2026-12-02-claude-audit.md`, whose much tighter enclosure lies inside the original one. The same state is certified *negative* at $p = 0.2627$, so the margin is thin.
  - *Consequence.* The point $0.26 > p_{\mathrm{curv}} = 0.259635$ refutes Part 2 of `hypotheses/coherent-information-rank2-curvature-criterion.md`.
  - *Ceiling of this route.* $\Phi_p$ is antidegradable for $p \ge 1 - 1/\sqrt2 \approx 0.2929$, so bounded-excitation oscillator codes cannot pass that point.
- **Conditional bound $p_0 \ge 0.28$ via a symmetric side channel (2026-12-05, unrefereed, computer-assisted).**
  - *Certificate.* Ball-arithmetic enclosures, combined with a concavity-in-$p$ sandwich that replaces the missing degradation order, give $Q^{(1)}(\mathcal N_p \otimes A_{1/2}^{\otimes 3}) > 0$ for every $p \in [0.262, 0.280]$. Here $A_{1/2}$ is the symmetric amplitude-damping qubit channel, with $Q = 0$.
  - *Reduction.* Since $Q(N_1\otimes N_2) \ge \tfrac1k Q^{(1)}(N_1\otimes N_2^{\otimes k})$, this gives $Q(\mathcal N_p \otimes A_{1/2}) > 0$ on that interval.
  - *Dichotomy.* For every $p \le 0.28$, either $Q(\mathcal N_p) > 0$, or the qubit pair $(\mathcal N_p, A_{1/2})$ superactivates. So $p_0 < 0.28$ would solve `superactivation-qubit-channels` affirmatively.
  - See `attempts/quantum-capacity-two-pauli/2026-12-05-claude-opus-5-5-side-channel-dichotomy.md`.
- **Symmetric-assistance barrier at $p = 0.3101$ (2026-12-08, unrefereed, exact-arithmetic certificate).** $Q_{\rm ss}(\mathcal N_p) > 0$, i.e. $Q(\mathcal N_p \otimes \mathcal A_{12}) \ge 5.89\times10^{-7}$ for the Smith–Smolin–Winter symmetric channel $\mathcal A_{12}$ ($Q = 0$), for every $p \le p^* = 925360200000000/2984087387493601 \approx 0.3100982$. Consequences: for $p \le 0.3101$ either $Q(\mathcal N_p) > 0$ or $Q(\mathcal N_p) = 0 < Q_{\rm ss}(\mathcal N_p)$; and every converse that also bounds $Q_{\rm ss}$ (antidegradability, complete less-noisy dominance of the complement, degradable-extension/flag bounds) is positive on $[0, 0.3101]$, so a proof of $p_0 < 1/3$ by such a method must live in $(0.3101, 1/3)$. Floats reach $p \approx 0.316$. See `attempts/quantum-capacity-two-pauli/2026-12-08-claude-opus-5-5-ssw-barrier.md`.
- **Open gap:** For $p \in (0.2626, 1/3)$, upper bounds via degradable extensions (Smith–Smolin 2008), approximate degradability (Sutter et al. 2017), and quantum flags improve the quantitative upper bound on $Q(\mathcal{N}_p)$, but none vanish strictly below $p = 1/3$. Determining whether $p_0 < 1/3$ or $p_0 = 1/3$ remains completely open.
- **Newer zero-capacity mechanisms do not reach below $1/3$ (literature check 2026-11-28, claude-opus-5-5).**
  - *Complete observable shadowing* (Zhu–Wang, arXiv:2607.24693, v3 5 Oct 2026) forces $P = Q = 0$ and is strictly weaker than antidegradability for a qutrit example. For $\mathcal{N}_p$, however, an SDP reformulation gives optimal contraction norm $t^*(p) = (1-p)/(2p)$ for every tested $p < 1/3$, and $t^* = 1$ for $p \ge 1/3$. So the shadowing threshold equals the no-cloning threshold $1/3$ (numerical; `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`, Claim 3).
  - *Transpose-antidegradability* (arXiv:2609.20133) implies PPT, which for qubit channels means entanglement breaking ($p \ge 1/2$). See Claim 5 of the same file.

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful and open.** The no-cloning
  threshold `1/3` (Pauli weights `(1-p, p/2, 0, p/2)`) is the standard anti-degradability
  point; `quantumCapacity` is non-junk (bounded `sSup`s, see the toolkit in
  `Known/Certificates/QuantumCapacitySingleLetter.lean`). No 2024–2026 result shows
  `Q(N_p) = 0` for some `p < 1/3`; symmetric-code searches (arXiv:2605.09138, 2026) only improve
  the positivity threshold from below.
- **Certificate** (`Known/Certificates/QuantumCapacityTwoPauli.lean`):
  - `twoPauliCh_isTwoPauli`: an explicit Kraus realisation exists for every `p ∈ [0, 1]`;
  - `quantumCapacity_twoPauli_le_one`: `Q ≤ 1`;
  - regression `not_zeroCapacity_at_zero` (`N_0 = id`, `Q(id₂) = 1`).
- **Not certified:** anti-degradability for `p ≥ 1/3`, the hashing bound `1 - h(p) - p`.

## References

- D. P. DiVincenzo, P. W. Shor, and J. A. Smolin, "Quantum-channel capacity of very noisy channels," *Phys. Rev. A* **57**, 830–839 (1998).
- N. J. Cerf, "Pauli cloning of a quantum bit," *Phys. Rev. Lett.* **84**, 4497–4500 (2000).
- G. Smith and J. A. Smolin, "Degenerate quantum codes for Pauli channels," *Phys. Rev. Lett.* **98**, 030501 (2007).
- J. Fern and K. B. Whaley, "Lower bounds on the nonzero capacity for Pauli channels," *Phys. Rev. A* **78**, 062335 (2008).
- G. Smith and J. A. Smolin, "Additive extensions of a quantum channel," *IEEE Inf. Theory Workshop (ITW)*, 368–372 (2008).
- G. O. Myhr and N. Lütkenhaus, "Spectrum conditions for symmetric extendible states," *Phys. Rev. A* **79**, 062307 (2009).
- D. Sutter, V. B. Scholz, A. Winter, and R. Renner, "Approximate degradable quantum channels," *IEEE Trans. Inf. Theory* **63**(12), 7832–7844 (2017).
