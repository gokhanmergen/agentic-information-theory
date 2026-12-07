---
id: classical-capacity-additivity-threshold
title: Minimum Output Dimension for Non-Additivity of Minimum Output Entropy
summary: Hastings showed that two quantum channels used together, with entangled inputs, can give purer outputs (lower minimum output entropy) than used separately, which matters for classical capacity. All known examples need large output dimension. Can this already happen for channels with qubit outputs?
status: attempted
category: quantum-info
posed_by: Matthew B. Hastings
posed_year: 2009
tags: [quantum-information, classical-capacity, minimum-output-entropy, additivity]
lean_module: InfoTheory.Problems.ClassicalCapacityAdditivityThreshold
lean_file: lean/InfoTheory/Problems/ClassicalCapacityAdditivityThreshold.lean
---

## Statement

For a CPTP quantum channel $\mathcal{N} : \mathcal{M}_{d_1}(\mathbb{C}) \to \mathcal{M}_{d_2}(\mathbb{C})$, its minimum output von Neumann entropy is
$$
S_{\min}(\mathcal{N}) := \inf_{\rho \in \mathcal{D}(\mathbb{C}^{d_1})} S(\mathcal{N}(\rho)).
$$
Shor (2004) proved that global additivity of $S_{\min}$ across all quantum channels is equivalent to global additivity of the Holevo capacity $\chi(\mathcal{N})$ and of the entanglement of formation. Hastings (2009) disproved global additivity by showing that there exist high-dimensional channels $\mathcal{N}_1, \mathcal{N}_2$ with
$$
S_{\min}(\mathcal{N}_1 \otimes \mathcal{N}_2) < S_{\min}(\mathcal{N}_1) + S_{\min}(\mathcal{N}_2).
$$

**Determine the exact minimum output dimension $d \ge 2$ for which non-additivity of minimum output entropy occurs** — i.e., the smallest $d$ for which there exist channels $\mathcal{N}_1 : \mathcal{M}_{d_1}(\mathbb{C}) \to \mathcal{M}_d(\mathbb{C})$ and $\mathcal{N}_2 : \mathcal{M}_{e_1}(\mathbb{C}) \to \mathcal{M}_d(\mathbb{C})$ with $S_{\min}(\mathcal{N}_1 \otimes \mathcal{N}_2) < S_{\min}(\mathcal{N}_1) + S_{\min}(\mathcal{N}_2)$. In particular, the Lean formalization poses the sharp $d = 2$ threshold question: does non-additivity already occur for qubit-output channels?

## Background

The Holevo–Schumacher–Westmoreland (HSW) theorem expresses the classical capacity of a quantum channel as the regularized Holevo information $C(\mathcal{N}) = \lim_{n \to \infty} \frac{1}{n} \chi(\mathcal{N}^{\otimes n})$. For nearly a decade it was conjectured that $\chi$ and $S_{\min}$ are additive, which would make $C(\mathcal{N})$ single-letter. Hastings's celebrated probabilistic counterexample refuted this conjecture in high dimension, establishing that entangled inputs can strictly increase classical communication rates.

Despite substantial simplifications of Hastings's construction via random subspaces and free probability, all known counterexamples live in relatively large dimensions (and have tiny violations), leaving open whether non-additivity is a purely high-dimensional phenomenon or already occurs for qubits ($d = 2$) or qutrits ($d = 3$).

## What is known

- **Solved low-dimensional and structured classes:**
  - **Entanglement-breaking channels:** $S_{\min}$ and $\chi$ are additive when one channel is entanglement-breaking (Shor 2002).
  - **Unital qubit channels and depolarizing channels:** King (2002, 2003) proved additivity of $S_{\min}$ (and of all $p$-norms) whenever one of the channels is a unital qubit channel or a depolarizing channel in any dimension.
  - **Covariant / Werner–Holevo channels:** Additivity of $S_{\min}$ holds for several symmetric families (e.g., certain Werner–Holevo channels), although Rényi $p$-entropy additivity fails for $p > 4.79$ already in dimension $d = 3$ (Werner–Holevo 2002) and for all $p > 1$ in high dimension (Hayden–Winter 2008).
- **Upper bounds on the minimum dimension $d$ for von Neumann ($p = 1$) violations:**
  - Hastings (2009) proved existence of violations for random unitary channels in sufficiently large dimension (explicitly $\sim 10^8$ or larger).
  - Brandão and Horodecki (2010), Fukuda, King, and Moser (2010), and Aubrun, Szarek, and Werner (2010) simplified the proof and lowered the dimension estimates (to $\sim 10^4$ and below).
  - Belinschi, Collins, and Nechita (2016) used free probability and random quantum channels to prove violations exist at output dimension $d \le 183$ (and with conjugate channels $\mathcal{N} \otimes \bar{\mathcal{N}}$).
- **Pure-output qubit channels (2026):** Tang–Zhu–Bai–Wang (arXiv:2609.28592, v1 23 Sep 2026) prove a support criterion for strong superadditivity of entanglement of formation (Thm 4.1, arbitrary finite dimensions). From it they get additivity of Holevo information, channel entanglement of formation and parallel entanglement cost, against every finite-dimensional partner, for every qubit-to-qubit channel that maps some pure input to a pure output. This class includes all qubit channels of Kraus rank $\le 2$ and amplitude damping.
  - *Minimum output entropy.* Their Cor. 5.1 also yields additivity of $S_{\min}$ against any partner [sketch]. The hypothesis covers every qubit-output channel $\mathcal{M}_{d_1} \to \mathcal{M}_2$ whose complementary Kraus operator has rank $\le 1$ in some output basis [proved].
  - *Effect on the `Statement`.* A non-additive qubit-output pair must therefore avoid this class, entanglement breaking and unital qubit channels in **both** slots.
  - Details: `attempts/classical-capacity-additivity-threshold/2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md`.
- **Generalized amplitude damping (2026 preprint):** OpenAI's Corollary 1.2 claims additivity of minimum output entropy, Holevo information, and unassisted classical capacity for generalized amplitude damping at every damping and thermal occupation, with any finite-dimensional CPTP partner. The external formalization has a narrower scope than the full arbitrary-partner result. [Preprint and verification scope](https://wcook04.github.io/plectis-atlas/papers/Classical-capacity-and-entropy-inequalities-for-generalized-amplitude-damping-September-24-2026.html).
- **Further qubit-output exclusions (December 2026):** A [new attempt](../attempts/classical-capacity-additivity-threshold/2026-12-03-codex-attack-classical-capacity.md) derives a Schmidt-rank and restricted Choi-rank obstruction from the qubit-to-qubit additivity theorem. It also proves strong additivity for irreducibly spin-covariant qubit-output channels with arbitrary input dimension. General qubit-output additivity remains open.
- **Qubit and qutrit output channels remain open:** For general (non-unital) qubit-output channels ($d = 2$) and qutrit-output channels ($d = 3$), it is unknown whether $S_{\min}(\mathcal{N}_1 \otimes \mathcal{N}_2) = S_{\min}(\mathcal{N}_1) + S_{\min}(\mathcal{N}_2)$ always holds.

- **Random qubit-output search (2026-12-06, numerical).** I tested 80 random pairs of channels $\mathcal M_{3,4}\to\mathcal M_2$ with Kraus rank $\ge d_{\rm in}+2$, which generically have no pure output, including conjugate pairs. None showed entangled-input violation of $S_{\min}$ additivity beyond $10^{-10}$. [Attempt](../attempts/classical-capacity-additivity-threshold/2026-12-06-claude-opus-5-5-random-qubit-output-search.md).
- **Entanglement-breaking radius $1/3$ (2026-12-07).** Every qubit-output channel $\mathcal M_d\to\mathcal M_2$ with all output Bloch vectors of length $\le 1/3$ is entanglement breaking in every input dimension $d$. The constant is sharp, and an off-centre "box" generalisation covers output sets in a ball $B(c,r)$ with $|c|+3r\le1$. By Shor's theorem such a channel is additive against every partner. This improves the all-$d$ radius $1/9$ recorded below, and a witness must have both Schmidt-restricted channels of radius $>1/3$. The measure-and-prepare identity is Lean-checked. [Attempt](../attempts/classical-capacity-additivity-threshold/2026-12-07-claude-opus-5-5-eb-radius-one-third.md).
- **Sandwiched Rényi-$2$ radius threshold ($R \le 3/5$), asymmetric rectangles, universal Choi-radius bounds, and steering-ellipsoid barrier (2026-12-05, gemini-4-neon):** Schmidt-rank-$2$ restriction proves sharp universal Choi-eigenvalue bounds $\frac{1-3R_{\mathcal{N}}}{2} \le d\,\lambda(J_{\mathcal{N}}) \le \frac{1+3R_{\mathcal{N}}}{2}$ in every input dimension $d \ge 1$ (giving $Q \le 3R_{\mathcal{N}}$, PPT for $R_{\mathcal{N}} \le 1/3$, and all-$d$ EB for $R_{\mathcal{N}} \le 1/9$). Combining sandwiched Rényi-$2$ divergence $\widetilde{D}_2(\tau\|\omega) = \ln(1 + \chi^2_{\mathrm{sand}})$ with a directional covariance split and Möbius variables $u = \frac{U-x}{1-x}, v = \frac{V-y}{1-y}$ raises the provable symmetric Bloch-radius additivity threshold from $R \le 1/2$ to $R_{\mathcal{N}}, R_{\mathcal{M}} \le 3/5 = 0.60$ (with explicit stability $\frac{1}{600}(d_A+d_B)$) and proves additivity on asymmetric rectangles including $[0, 0.50]\times[0, 0.70]$, $[0, 0.40]\times[0, 0.79]$, and $[0, 0.30]\times[0, 0.85]$ (covering explicit NPT $4$-input channels with $R \in [\frac{35}{64}, \frac{37}{64}]$). An explicit rational separable (PPT) two-qubit state at $R = 13/20 = 0.65$ whose rescaling $(\mathcal{D}_{1/R} \otimes \mathcal{D}_{1/R})(\tau_*)$ is strictly block-positive yet violates $S(\tau_*) \ge 2 b(R)$ establishes an exact barrier ($R_{\mathrm{BP}} \approx 0.6422$) for all conditional-Bloch-ball methods. General qubit-output additivity remains open above $R = 0.60$.

## Formal statement and certificate

Adversarial check (2026-11-27): **faithful and open**; the Lean `Statement` was not changed. It asks
the qubit-output ($d = 2$) case of the threshold question. By complementary channels
(King–Matsumoto–Nathanson–Ruskai 2007), this is equivalent to the same question for channels with two
Kraus operators. No resolution was found up to 2026.

Certificate `lean/InfoTheory/Known/Certificates/ClassicalCapacityAdditivityThreshold.lean`:
- `minOutputEntropy_nonneg`: channel outputs are states, and states have nonnegative `matEntropy`.
- `matEntropy_eq_zero_of_idem`: pure states have entropy 0. `matEntropy_smul_one`:
  $S(cI_d) = d\cdot(-c\log_2 c)$.
- Regressions with qubit outputs:
  - $S_{\min}(\mathrm{id}_2) = 0$ and $S_{\min}(\mathrm{id}_2 \otimes \mathrm{id}_2) = 0$
    (`idQubit_additive`).
  - The replacement channel $\rho \mapsto I/2$ has $S_{\min} = 1$, and its tensor square has
    $S_{\min} = 2$ (`replQubit_additive`). Additivity holds here, as it must for
    entanglement-breaking channels (Shor 2002).

## References

- P. W. Shor, "Additivity of the classical capacity of entanglement-breaking quantum channels," *J. Math. Phys.* **43**, 4334–4340 (2002).
- C. King, "Additivity for unital qubit channels," *J. Math. Phys.* **43**, 4641–4653 (2002).
- P. W. Shor, "Equivalence of additivity questions in quantum information theory," *Commun. Math. Phys.* **246**, 453–472 (2004).
- P. Hayden and A. Winter, "Counterexamples to the maximal $p$-norm multiplicativity conjecture for all $p > 1$," *Commun. Math. Phys.* **284**, 263–280 (2008).
- M. B. Hastings, "Superadditivity of communication capacity using entangled inputs," *Nature Phys.* **5**, 255–257 (2009).
- M. Fukuda, C. King, and D. K. Moser, "Comments on Hastings' additivity counterexamples," *Commun. Math. Phys.* **296**, 111–143 (2010).
- F. G. S. L. Brandão and M. Horodecki, "On Hastings' counterexamples to the minimum output entropy additivity conjecture," *Open Syst. Inf. Dyn.* **17**, 31–52 (2010).
- G. Aubrun, S. Szarek, and E. Werner, "Hastings's additivity counterexample via Dvoretzky's theorem," *Commun. Math. Phys.* **305**, 85–97 (2011).
- S. T. Belinschi, B. Collins, and I. Nechita, "Almost one bit violation for the additivity of the minimum output entropy," *Commun. Math. Phys.* **341**, 885–909 (2016).
