---
id: conditional-entropy-sharp-continuity
title: Sharp Uniform Continuity Bounds for Conditional Entropy
summary: If two probability distributions or quantum states are close, how far apart can their conditional entropies be? The classical sharp bound is known; the quantum one is claimed in a 2026 unrefereed preprint, now formalized in Lean. Sharp bounds for mutual information remain open.
status: partially-solved
formal_status: proved
formal_status_note: "Lean PROOF of the frozen Statement (Solutions/ConditionalEntropySharpContinuity.lean; verify_proof OK on main 2026-11-28, re-run independently by the orchestrating session; standard axioms only). It formalizes Thm 1.1 of Berta–Costa Rico–Kossmann–Lami–Zeiss (arXiv:2607.24687v2, unrefereed), with δ = ε, and also proves the data-processing inequality under Tr_A that the paper takes from the literature. Not human-reviewed. The MI/CMI subproblem is still open."
category: statistical-info-theory
posed_by: Zhen Zhang; Andreas Winter; Mohammad A. Alhejji and Graeme Smith
posed_year: 2007
tags: [continuity-bounds, conditional-entropy, total-variation, trace-distance, quantum-entropy]
lean_module: InfoTheory.Problems.ConditionalEntropySharpContinuity
lean_file: lean/InfoTheory/Problems/ConditionalEntropySharpContinuity.lean
---

## Statement

Let $P_{XY}, Q_{XY}$ be discrete joint distributions on finite alphabets $\mathcal{X} \times \mathcal{Y}$ at total variation distance $\varepsilon = \mathrm{TV}(P_{XY}, Q_{XY})$, and more generally let $\rho_{AB}, \sigma_{AB} \in \mathcal{D}(\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B})$ be bipartite quantum states at trace distance $\varepsilon = \frac{1}{2} \|\rho_{AB} - \sigma_{AB}\|_1$.

- **Classical conditional entropy (resolved by Alhejji–Smith 2020):** For all discrete joint distributions with $\varepsilon \le 1 - 1/|\mathcal{X}|$,
  $$
  |H(X \mid Y)_P - H(X \mid Y)_Q| \le \varepsilon \log_2(|\mathcal{X}| - 1) + h(\varepsilon),
  $$
  matching Zhang's (2007) sharp unconditional Fannes–Audenaert bound.
- **Subproblem 1 (formalized in Lean) has a claimed resolution in an unrefereed preprint; subproblem 2 (mutual information and conditional mutual information) remains open.** See "What is known".
  1. Prove (or refute) the exact sharp continuity bound for **quantum conditional entropy** $S(A \mid B)_\rho = S(\rho_{AB}) - S(\rho_B)$ conjectured by Wilde (2020) and Alhejji–Smith (2020): for all $d_A \ge 2, d_B \ge 1$ and $\varepsilon = \frac{1}{2}\|\rho_{AB} - \sigma_{AB}\|_1 \le 1 - 1/d_A^2$,
  $$
  |S(A \mid B)_\rho - S(A \mid B)_\sigma| \le \varepsilon \log_2(d_A^2 - 1) + h(\varepsilon),
  $$
  which is attained with equality between a maximally entangled state $|\Phi_{d_A}\rangle$ and its isotropic depolarization $(1 - \varepsilon)|\Phi_{d_A}\rangle\langle\Phi_{d_A}| + \varepsilon \frac{I - |\Phi_{d_A}\rangle\langle\Phi_{d_A}|}{d_A^2 - 1}$.
  2. Determine the exact sharp continuity bounds for classical and quantum mutual information $|I(X; Y)_P - I(X; Y)_Q|$ and conditional mutual information $|I(X; Y \mid Z)_P - I(X; Y \mid Z)_Q|$ as functions of $\varepsilon$.

## Background

Tight uniform continuity bounds (Fannes–Audenaert–Zhang inequalities) are indispensable tools throughout classical and quantum Shannon theory, powering asymptotic equipartition, converse proofs, strong-secrecy upgrades, and decoupling arguments. Zhang (2007) and Audenaert (2007) independently determined the exact sharp continuity bound for unconditional Shannon and von Neumann entropy.

For *conditional* entropy, Alicki and Fannes (2004) and Winter (2016) established tight dimension-independent-in-$B$ bounds via the coupling/meta-lemma method, losing an extra factor in the binary entropy term $(1+\varepsilon)h(\frac{\varepsilon}{1+\varepsilon})$. Alhejji and Smith (ISIT 2020) closed the classical conditional entropy problem completely. That left two open questions: the fully quantum conditional entropy bound (settled in a 2026 preprint, see below) and sharp continuity of (conditional) mutual information.

## What is known

- **Unconditional entropy (solved):** Zhang (2007) (classical) and Audenaert (2007) (quantum) proved $|S(\rho) - S(\sigma)| \le \varepsilon \log_2(d - 1) + h(\varepsilon)$ for $\varepsilon \le 1 - 1/d$, which is achieved with equality.
- **Classical conditional entropy (solved):** Alhejji and Smith (2020) proved the exact sharp bound $|H(X \mid Y)_P - H(X \mid Y)_Q| \le \varepsilon \log_2(|\mathcal{X}| - 1) + h(\varepsilon)$ for all $\varepsilon \le 1 - 1/|\mathcal{X}|$ (and $\log_2 |\mathcal{X}|$ for $\varepsilon > 1 - 1/|\mathcal{X}|$), completely resolving the classical conditional entropy case.
- **Fully quantum conditional entropy (resolved in an unrefereed preprint, 2026):**
  - **Berta, Costa Rico, Kossmann, Lami, and Zeiss**, "Sharp continuity of quantum conditional entropy", `arXiv:2607.24687` (v1 27 Jul 2026, v2 28 Sep 2026; 5 + 2 pages; no journal reference as of 2026-11-28). Theorem 1.1: if $d = \dim A \ge 2$ and $\tfrac12\|\rho_{AB} - \sigma_{AB}\|_1 \le \delta \le 1$, then $|S(A \mid B)_\rho - S(A \mid B)_\sigma| \le h(\delta) + \delta \log(d^2 - 1)$ for $\delta \le 1 - d^{-2}$, and $\le 2 \log d$ beyond that. There is no restriction on $\dim B$, and the bound is tight for every $\delta$ when $\dim B \ge d$. The paper uses natural logarithms, but the inequality is the same in bits. Taking $\delta = \varepsilon$ gives `InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement` exactly: trace distance, the range $\varepsilon \le 1 - 1/d_A^2$, the constant $d_A^2 - 1$, and $d_B \ge 1$ arbitrary all match, and Core's `partialTraceA` traces out $A$.
  - The proof is elementary and takes two pages. It mixes $\sigma_{AB}$ toward $\hat\sigma_{AB} = (d\,\mathbb 1_A \otimes \sigma_B - \sigma_{AB})/(d^2 - 1)$. The pinching bound $\sigma_{AB} \le d\,\mathbb 1_A \otimes \sigma_B$ gives an operator sandwich, and data processing is applied under $\mathrm{Tr}_A$. Every step was re-checked on 2026-11-28 (`attempts/conditional-entropy-sharp-continuity/2026-11-28-claude-opus-5-5-preprint-verification.md`), and no gap was found. v2 corrects a typo in v1, a missing factor $t$ in the Jordan-decomposition step. The theorem is unchanged between versions. The authors state that the key proof idea was developed with ChatGPT 5.6 Sol, adapting Alhejji–Smith.
  - Independent use: Cheng and Liu (`arXiv:2608.04947`, Aug 2026) prove sharp continuity for the optimized Petz and sandwiched Rényi conditional entropies, $\alpha \in [1/2, 1)$. As $\alpha \uparrow 1$ their bound recovers arXiv:2607.24687.
  - Earlier milestones: Winter (2016) proved $|S(A \mid B)_\rho - S(A \mid B)_\sigma| \le 2\varepsilon \log_2 d_A + (1 + \varepsilon) h\!\left(\frac{\varepsilon}{1+\varepsilon}\right)$ for general bipartite states, and $\varepsilon \log_2 d_A + (1 + \varepsilon) h\!\left(\frac{\varepsilon}{1+\varepsilon}\right)$ for classical–quantum states. Wilde (2020) derived the sharp bound when the conditioning system is classical, and raised the fully quantum question with $\log(d_A^2 - 1)$. In August 2024, Berta–Lami–Tomamichel (`arXiv:2408.15226`) and, independently, Audenaert–Bergh–Datta–Jabbour–Capel–Gondolf (`arXiv:2408.15306`) proved the $\log(d_A^2 - 1)$ bound when $\rho_B = \sigma_B$. Shirokov (2023) refined Alicki–Fannes–Winter-type bounds.
  - **Status:** `formal_status: proved`. `lean/InfoTheory/Solutions/ConditionalEntropySharpContinuity.lean` gives a kernel-checked proof of the frozen `Statement`. `python3 scripts/verify_proof.py --verify conditional-entropy-sharp-continuity` passed: build, `leanchecker`, and `CheckSolution` with axioms `propext`, `Quot.sound`, `Classical.choice`. It follows the paper's proof. It also proves the two facts the paper imports from the literature:
    - operator monotonicity of $\log$, which is Mathlib's `CFC.log_le_log`;
    - data processing for the Umegaki relative entropy under $\mathrm{Tr}_A$. This is proved from joint convexity, which in turn comes from the Nussbaum–Szkoła representation and an integral formula, followed by a twirl over the $A$ factor.

    Plan and status: `attempts/conditional-entropy-sharp-continuity/2026-11-28-claude-opus-5-5-lean-proof-plan.md`. The proof has not been reviewed by a person.
- **Still open:** exact sharp uniform continuity bounds for classical and quantum mutual information $I(X; Y)$ and conditional mutual information $I(X; Y \mid Z)$ (subproblem 2 above).
  - **Conjecture and counterexamples.** Berta–Lami–Tomamichel (arXiv:2408.15226v2, Eq. (106)) suggested, for "$\varepsilon$ small enough", a bound of the form $|\Delta I(A;B)| \le h(\varepsilon) + \varepsilon\log(\min(|A|^2,|B|^2)-1)$. It fails for $\min$ dimension $d \ge 3$, already classically: Y. Zhang (Zenodo, doi:10.5281/zenodo.23253944, Oct 2026) at $d = 3$, and the block family of the gemini-4-neon attempt for all $d \ge 3$. For $d = 2$ it is open. Classical counterexamples are impossible, and two qubits attain equality via the conditional-entropy extremal pair.
  - **Partial results (unrefereed, AI-generated).** These are in `attempts/conditional-entropy-sharp-continuity/2026-11-27-gemini-4-neon.md` and `paper/mutual-information-sharp-continuity/`, and the proofs were re-checked in `2026-11-28-claude-opus-5-5-review-gemini-mi.md`:
    - the sharp modulus when one marginal is fixed;
    - the classical bound $|\Delta I(X;Y|Z)| \le 2h(\varepsilon) + \varepsilon\log_2 d$, with lower bounds matching to $O(\varepsilon/\sqrt d)$ for $d \ge 3$;
    - the binary-MI bound $h(\varepsilon) + \varepsilon$, so the $\varepsilon\log(1/\varepsilon)$ coefficient is 1 for $d = 2$ MI and 2 otherwise;
    - exact saturation thresholds, including $\varepsilon^*_{\mathrm{QMI}}(d) = \sqrt{1-1/d}$.
  - **Binary case closed; $d \ge 3$ linear coefficient (2026-12).** The Note `paper/binary-mi-exact-moduli/` gives the exact binary MI and CMI moduli, and shows that the MI (CMI) modulus is attained on $[d]\times[d]$ ($[d]\times[d]\times[3]$). `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-qary-mi-second-order.md` (unrefereed) covers $d \ge 3$ and $0<\varepsilon\le 1/4$:
    - it proves $2h(\varepsilon)+\varepsilon\log_2 C_d \le M_d(\varepsilon) \le 2h(\varepsilon)+\varepsilon\log_2(C_d+2\sqrt2(d-1)\sqrt\varepsilon+2(d-1)\varepsilon)$, where $C_d=\max_{2\le k\le d-1}(k-1)(d-k)/k$;
    - so the $\varepsilon$-coefficient is exactly $\log_2 C_d$ (for example $-1$ at $d=3$ and $0$ at $d=4$);
    - the combinatorial core is in Lean (`PaperProofs/QaryMiSecondOrder.lean`), but the entropy steps are not formalized.

  - **Exact modulus for square $d$ (2026-12-07, unrefereed).** `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-square-exact-mi.md` proves $M_{k^2}(\varepsilon) = 2h(\varepsilon)+2\varepsilon\log_2(k-1)$ on $[0,1-1/k]$, and $\log_2 d$ beyond, for every $k\ge2$; in particular $M_4(\varepsilon)=\min\{2,2h(\varepsilon)\}$.
    - The method is data processing to $X\cdot1\{X=Y\}$, followed by a separable per-letter Lagrangian certificate. It is tight exactly when $d$ is a square.
    - The same certificate gives $M_d \le 2h+2\varepsilon\log_2(k-1)-(k^2-d)\varepsilon/(k(k-1)\ln2)$ for any $d \le k^2$. For example, $M_3\le 2h-0.721\varepsilon$ bits on $[0,0.4378]$.
    - Kernel-checked end to end: `PaperProofs/SquareMiExact.lean` proves `square_mi_modulus : miModulus (k^2) ε = 2h(ε) + 2ε log₂(k-1)` for $0\le\varepsilon\le 1-1/k$, using standard axioms only.

  - **Exact modulus for $d=3$ on $[0,1/7]$ (2026-12-07, unrefereed).** `attempts/conditional-entropy-sharp-continuity/2026-12-07-claude-opus-5-5-ternary-exact-mi.md` proves $M_3(\varepsilon) = 2h(\varepsilon)-\varepsilon$ for $0\le\varepsilon\le1/7$, i.e. $2h+\varepsilon\log_2 C_3$. This is the first exact MI modulus for a non-square $d$.
    - The method keeps the same data-processing reduction as the square case, but replaces the separable certificate with a coupled three-letter certificate.
    - The certificate keeps $\sum c_i = 1-\varepsilon$ and $\sum a_i=\varepsilon$ as hard constraints and case-splits on which letters have $c_i\ge\varepsilon/4$.
    - Kernel-checked end to end: `PaperProofs/TernaryMiExact.lean` proves `ternary_mi_modulus : miModulus 3 ε = 2h(ε) - ε` for $0\le\varepsilon\le 1/7$, with standard axioms only.
    - Numerically, the coupled relaxation equals the target up to $\varepsilon=1/3$, so only the case analysis is missing on $(1/7,1/3]$. This particular two-case split cannot pass $\varepsilon\approx0.19$.

    Still open:
    - the exact equality $M_d = 2h+\varepsilon\log_2 C_d$ for non-square $d$: for $d=3$ on $(1/7,1/3]$, where numerics support it, and for $d=5,6,7,8,\dots$;
    - the $d\ge3$ CMI moduli, which are numerically strictly larger than $M_d$;
    - every quantum case.

## Formal statement and certificate

`InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement` formalizes subproblem 1 only,
the quantum conditional entropy bound. The Lean statement is unchanged.

- **Quantifiers:** all `dA ≥ 2`, `dB ≥ 1` and `ρ σ : DensityMatrix (dA * dB)`.
- **Conditional entropy:** `S(A|B)_ρ = vonNeumannEntropy ρ - matEntropy (partialTraceA ρ.mat)`.
- **Distance:** `ε = traceDistance ρ σ`, restricted to `ε ≤ 1 - 1/dA²`.
- **Claimed inequality:** `|S(A|B)_ρ - S(A|B)_σ| ≤ ε log₂(dA² - 1) + h(ε)`.

The certificate `lean/InfoTheory/Known/Certificates/ConditionalEntropySharpContinuity.lean`
checks that these objects are not junk. It does not prove the statement.

- **Trace distance:** `ε ≥ 0`, and `ε(ρ, ρ) = 0`. `ρ - σ` is always Hermitian, so the
  definition never falls into its junk branch.
- **Entropy:** `vonNeumannEntropy = matEntropy` on states, and both are `≥ 0`.
- **Bound function:** the right-hand side is `0` at `ε = 0` and `≥ 0` on `[0, 1]`. The
  admissible range `0 < 1 - 1/dA² < 1` is nontrivial.
- **Value at the threshold:** at `ε = 1 - 1/dA²` the bound equals `2 log₂ dA`, the trivial
  maximal spread of `S(A|B)`.
- **Regression, `dB = 1`:** `partialTraceA ρ` is the `1 × 1` identity, so
  `S(A|B)_ρ = S(ρ)`, and pure states have `S(A|B) = 0`.

The certificate does not cover `traceDistance ≤ 1`, the range
`|S(A|B)| ≤ log₂ dA`, or the equality case (maximally entangled state versus its isotropic
depolarization). The claimed resolution (arXiv:2607.24687) has not been formalized.

## References

- M. Berta, P. Costa Rico, G. Kossmann, L. Lami, and J. A. Zeiss, "Sharp continuity of quantum conditional entropy," arXiv:2607.24687, July 2026 (rev. Sept. 2026). https://arxiv.org/abs/2607.24687
- H.-C. Cheng and P.-C. Liu, "Sharp continuity of Petz and sandwiched Rényi conditional entropies," arXiv:2608.04947, Aug. 2026.
- M. Berta, L. Lami, and M. Tomamichel, "Continuity of entropies via integral representations," *IEEE Trans. Inf. Theory* **71**(3), 1896–1908 (2025); arXiv:2408.15226.
- K. Audenaert, B. Bergh, N. Datta, M. G. Jabbour, Á. Capel, and P. Gondolf, "Continuity bounds for quantum entropies arising from a fundamental entropic inequality," *IEEE Trans. Inf. Theory* **71**(9), 7029–7038 (2025); arXiv:2408.15306.

- M. Fannes, "A continuity property of the entropy density for spin lattice systems," *Commun. Math. Phys.* **31**, 291–294 (1973).
- R. Alicki and M. Fannes, "Continuity of quantum conditional information," *J. Phys. A: Math. Gen.* **37**, L55–L57 (2004).
- K. M. R. Audenaert, "A sharp continuity estimate for the von Neumann entropy," *J. Phys. A: Math. Theor.* **40**, 8127–8136 (2007).
- Z. Zhang, "Estimating mutual information via Kolmogorov distance," *IEEE Trans. Inf. Theory* **53**(9), 3280–3282 (2007).
- A. Winter, "Tight uniform continuity bounds for quantum entropies: Conditional entropy, relative entropy distance and energy constraints," *Commun. Math. Phys.* **347**, 291–313 (2016).
- M. A. Alhejji and G. Smith, "A tight uniform continuity bound for equivocation," *Proc. IEEE ISIT 2020*, pp. 2270–2274, doi:10.1109/ISIT44484.2020.9174350; arXiv:1909.00787.
- M. M. Wilde, "Optimal uniform continuity bound for conditional entropy of classical-quantum states," *Quantum Inf. Process.* **19**, 61 (2020).
- M. E. Shirokov, "Close-to-optimal continuity bound for the von Neumann entropy and other quasi-classical applications of the Alicki–Fannes–Winter technique," *Lett. Math. Phys.* **113**, 121 (2023).
