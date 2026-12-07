---
id: quantum-entropy-cone-four-party
title: New Unconstrained Inequalities for Four-Party von Neumann Entropy
summary: The entropies of the parts of any quantum state obey strong subadditivity and weak monotonicity. For three parties these rules are complete. For four parties, is there any further linear inequality that holds for every state? Only conditional ones are known; the question has been open since 2003.
status: attempted
category: quantum-info
posed_by: Nicholas Pippenger; Noah Linden and Andreas Winter
posed_year: 2003
tags: [quantum-info, von-neumann-entropy, entropy-inequalities, entropy-region]
lean_module: InfoTheory.Problems.QuantumEntropyConeFourParty
lean_file: lean/InfoTheory/Problems/QuantumEntropyConeFourParty.lean
---

## Statement

Let $\rho$ be a state (a positive semidefinite, trace-one operator) on a tensor product $\mathcal{H}_1 \otimes \cdots \otimes \mathcal{H}_n$ of finite-dimensional Hilbert spaces. For $S \subseteq [n]$ let $\rho_S = \operatorname{Tr}_{[n] \setminus S}\, \rho$ be its marginal on the parties in $S$. Let $S(\rho_S) = -\operatorname{Tr} \rho_S \log_2 \rho_S$ be the von Neumann entropy, with $S(\rho_\emptyset) = 0$. The **quantum entropy vector** of $\rho$ is $(S(\rho_S))_{S \subseteq [n]} \in \mathbb{R}^{2^n}$. Let $\Sigma^*_n$ be the set of all such vectors, over all local dimensions, and $\overline{\Sigma^*_n}$ its closure.

Every quantum entropy vector $h$ satisfies, for all $S, T \subseteq [n]$:

- **strong subadditivity (SSA):** $h(S \cup T) + h(S \cap T) \le h(S) + h(T)$;
- **weak monotonicity (WM):** $h(S \setminus T) + h(T \setminus S) \le h(S) + h(T)$.

Both are due to Lieb and Ruskai (1973). WM with $S = T$ gives $h \ge 0$. Let $\Sigma_n$ be the polyhedral cone of vectors with $h(\emptyset) = 0$ satisfying SSA and WM, so that $\overline{\Sigma^*_n} \subseteq \Sigma_n$. Pippenger (2003) proved that $\overline{\Sigma^*_n}$ is a closed convex cone and that $\overline{\Sigma^*_n} = \Sigma_n$ for $n \le 3$.

**Question (Pippenger 2003; Linden–Winter 2005).** Is $\overline{\Sigma^*_4} = \Sigma_4$? Equivalently, is every linear inequality $\sum_S c_S\, S(\rho_S) \ge 0$ that holds for all four-party states a nonnegative combination of SSA and WM instances? Since $\overline{\Sigma^*_4}$ is a closed convex cone, a strict inclusion is the same as the existence of a new **unconstrained** linear entropy inequality.

The formal statement asserts the strict inclusion: there is an $h \in \Sigma_4 \setminus \overline{\Sigma^*_4}$. A disproof would show that SSA and WM are complete for four parties. By purification, the question is equivalent to the same question for five-party pure states.

## Background

Yeung's *Information Theory and Network Coding* (2008), Ch. 15, Historical Notes (pp. 385–386), records the state of the question. Pippenger proved that for a three-party system there is no inequality for the von Neumann entropy beyond strong subadditivity. Linden and Winter then found a constrained four-party inequality that is independent of strong subadditivity.

This is the quantum counterpart of the classical entropy-region problem (see `entropy-region`). There, the Shannon cone $\Gamma_n$ is complete for $n \le 3$, and Zhang and Yeung (1998) found the first unconstrained non-Shannon inequality at $n = 4$. The quantum outer bound $\Sigma_n$ differs from $\Gamma_n$. Quantum entropies need not be monotone: a Bell pair has $S(\rho_{AB}) = 0 < 1 = S(\rho_A)$. Monotonicity is therefore replaced by WM. The copy lemma, which produces the classical non-Shannon inequalities, has no known quantum analogue: quantum states cannot be cloned, and conditioning on a quantum system does not leave a family of states as conditioning on a random variable does.

An answer would settle which linear constraints on entanglement entropies are universal. Such constraints appear in converse proofs for quantum network problems, in entanglement theory, and in the comparison with the holographic entropy cone. Holographic states obey further inequalities, such as monogamy of mutual information (Hayden, Headrick and Maloney 2013), that fail for general states.

## What is known

- **$n \le 3$ (Pippenger 2003).** $\overline{\Sigma^*_n} = \Sigma_n$, and $\overline{\Sigma^*_n}$ is a closed convex cone for every $n$. Pippenger also settles the fully symmetric case for all $n$. His abstract states that the equality "is open for $n \ge 4$."
- **A constrained inequality (Linden–Winter 2005).** If $I(A{:}C|B) = I(B{:}C|A) = I(A{:}B|D) = 0$, then $I(C{:}D) \ge I(C{:}AB)$. This is not implied by SSA and WM under those constraints.
- **The extreme rays of $\Sigma_4$ (Linden–Winter 2005, §4).**
  - $\Sigma_4$ has 76 extreme rays in 8 symmetry classes, and states realize 6 of the classes. The enumeration is credited to unpublished work of Linden, Maneva, Massar, Popescu, Roberts, Schumacher, Smolin and Thapliyal.
  - Representatives of the 2 remaining classes, in the coordinate order $A,B,C,D,AB,AC,AD,BC,BD,CD,ABC,ABD,ACD,BCD,ABCD$, are:
    - ray I $= (3,3,2,2,4,3,3,3,3,4,4,4,3,3,2)$;
    - ray II $= (3,3,3,3,4,4,4,4,4,6,5,5,5,5,2)$.
  - Both rays meet the hypotheses of the constrained inequality and violate it. So no finite-dimensional state has an entropy vector on them (their Corollary 5).
  - Whether they lie in the closure is open. If both do, convexity gives $\overline{\Sigma^*_4} = \Sigma_4$. If either does not, there is a new unconstrained inequality.
  - We checked numerically that both vectors satisfy SSA and WM and are extreme rays: the tight constraints have rank 14 in $\mathbb{R}^{15}$.
  - After the relabelling $A \leftrightarrow C$, $B \leftrightarrow D$, both violate the Zhang–Yeung inequality $2I(C{:}D) \le I(A{:}B) + I(A{:}CD) + 3I(C{:}D|A) + I(C{:}D|B)$ by $2$ (checked in Lean, see below). So a proof that Zhang–Yeung holds for von Neumann entropy would answer the question affirmatively. We found no result either way on whether it does.
- **Infinitely many constrained inequalities (Cadney–Linden–Winter 2012).** They give a quantum analogue of the Makarychev et al. family. Under $I(A{:}C|B) = I(B{:}C|A) = 0$, it bounds $S(X_1 \cdots X_n) + (n-1) I(AB{:}C)$. They state that the existence of an unconstrained inequality remains "a major open problem."
- **Two constraints suffice (Majenz, PhD thesis 2017, arXiv:1810.10436, Thm 2.9).** If $I(A{:}C|B) = I(B{:}C|A) = 0$, then $I(C{:}AB) \le I(C{:}D) + I(A{:}B|D)$, equivalently the Ingleton inequality $I(A{:}B) \le I(A{:}B|C) + I(A{:}B|D) + I(C{:}D)$. This contains Linden–Winter's inequality and is the quantum form of Kaced–Romashchenko's conditional inequality (I4′). Classically, (I4′) holds on the closure, as a limit of Matúš's family (Kaced–Romashchenko, IEEE T-IT 2013). Linden–Winter's robustness conjecture (their Conjecture 6, with constants $\kappa_i$) is false even for classical distributions: Kaced–Romashchenko's Claim 4 family, relabelled, refutes it. Both rays take the value $-2$ on every member of the relabelled Matúš family. See `attempts/quantum-entropy-cone-four-party/2026-12-07-claude-opus-5-5-double-markov-ingleton.md`.
- **Stabilizer states (Linden–Matúš–Ruskai–Winter 2013; Gross–Walter 2013).** For four parties, the closed entropy cone of stabilizer states is exactly SSA + WM + Ingleton. Rays I and II both violate Ingleton by $2$, so they are not stabilizer-approximable. Stabilizer entropy vectors satisfy all balanced classical information inequalities (Gross–Walter).
- **Ingleton violations.** Linden–Matúš–Ruskai–Winter exhibit a four-party state that violates Ingleton, but its entropy vector is classical. A 2025 preprint reports that no five-qubit pure state violates Ingleton and that six qubits suffice (Khumalo, Mehta, Munizzi and Narang, arXiv:2511.16724; unrefereed).
- **Extreme-ray structure (Majenz 2014).** States whose entropy vectors lie on certain extreme rays must have flat marginal spectra.
- **Inner bounds (He–Hubeny–Rota 2024).** They build inner bounds for $\overline{\Sigma^*_N}$ from the subadditivity cone and coarse-grainings. They state that "the QEC for $N = 4$ is not known," that "no new unconstrained inequality has been found," and they pose approximate realizability of the Ingleton-violating rays as an open question.
- **Status, 2026.** A search of arXiv through November 2026 found no claimed new unconstrained inequality and no proof that $\overline{\Sigma^*_4} = \Sigma_4$.
- **Strict separation from $\Sigma_4^{\mathrm{stab}+\Gamma_4}$, 4-term four-qubit Ingleton violator, and Linden–Winter non-linearity (2026-11-30, `gemini-4-neon`, unrefereed, AI-reviewed only):**
  - Exact rational double description gives the complete H-representation of $\Sigma_4^{\mathrm{stab}+\Gamma_4} := \operatorname{conv}(\Sigma_4^{\mathrm{stab}} \cup S_5\text{-}\Gamma_4)$: 76 extreme rays and 250 facets (40 SSA/WM + 210 separating facets in 4 $S_5$-symmetry classes $F_1, F_2, F_3, F_4$).
  - Certified strict violations of **all four** separating facet classes $F_1, F_2, F_3, F_4$ prove $\Sigma_4^{\mathrm{stab}+\Gamma_4} \subsetneq \overline{\Sigma^*_4}$: an explicit 4-term rank-3 four-qubit state $|\Phi(p)\rangle$ in $(2,2,2,2,3)$ (Hilbert dim 48, exact $\operatorname{Ing} = -\log_2(9/8)$, $F_3 = \frac{1}{3}\log_2(16384/19683) < 0$), a 6-term distance-3 code state $|\Psi_{14}\rangle$ (exact $F_3 = F_4 = -2\log_2(8/7) < 0$), and 50-digit `mpmath.iv` + Weyl-certified rational 5-qutrit states violating $F_1$ (simultaneously violating two $S_5$-Ingleton inequalities), $F_2$, and $F_4$ with certified quantum Ingleton score $-0.161802$ (nearly double the classical 4-variable record $-0.09243$).
  - Proves all 60 $S_5$-Zhang–Yeung inequalities hold on every distance-$\ge 3$ quantum code state (with zero quantum violations found in L-BFGS searches up to $(4,4,4,4,4)$), and proves via an explicit 6-outcome 4-bit family that no linear approximate Linden–Winter inequality exists ($\Omega(\varepsilon^{2/3})$ modulus lower bound). See `attempts/quantum-entropy-cone-four-party/2026-11-30-gemini-4-neon-cone-facets-and-search.md`.
- **Quantum Copy Lemma for Matúš's infinite family, universal purification Ingleton, and rank-2 product cut-cone realizability (2026-12-05, `gemini-4-neon`, unverified):**
  - Proves assumption-free 5-party Quantum SSA identities yielding Matúš's entire infinite non-Shannon family $M_s(A,B;C,D) \ge 0$ ($s \ge 1$) and its nonlinear square-root Ingleton bound for all four-party states with zero one-way quantum discord from $AC \to BD$ (allowing arbitrary internal entanglement and negative conditional entropies in both $AC$ and $BD$).
  - Deduces all 12 permutations of unconditioned four-party Quantum Zhang–Yeung for every `CCCQ` state (3 classical + 1 arbitrary quantum party, sharply contrasting with Fanizza's `arXiv:2612.06097` five-party `CCCCQ` counterexample to conditioned ZY), half of `CCQQ`, and a 2-party dephasing coherence-deficit bound removing all coherence assumptions on $A, B, AB$.
  - Proves via exact 4-term identities that every purification $|\Psi\rangle_{ABCDE}$ of any monotone/separable four-party state satisfies all 24 $E$-containing Ingleton inequalities and all 48 $E$-containing four-party ZY inequalities (so Sun's `arXiv:2612.03820` coherent purification satisfies all 60 $S_5$-permutations of unconditioned four-party ZY).
  - Proves via an explicit positive Taylor-binomial series that every $n$-party rank-2 mixture of two pure product states lies in the simplicial bit-sharing cut cone $\operatorname{cone}\{e_S\} \subseteq \overline{\Gamma_n^*}$ (ruling out Fanizza-type violations at rank 2 for all $n$), and exhibits an explicit rank-3 four-qubit state attaining $\operatorname{Ing} = -\log_2(9/8)$. See `attempts/quantum-entropy-cone-four-party/2026-12-05-gemini-4-neon-quantum-copy-matus-and-purification.md`.

## Formal statement and certificate

**Statement.** `InfoTheory.Problems.QuantumEntropyConeFourParty.Statement` asserts that some `h : Finset (Fin 4) → ℝ` satisfies three conditions and is not a limit of quantum entropy vectors:

- the three conditions are `h ∅ = 0`, SSA for all `S T`, and WM for all `S T`;
- the last part is `¬ IsQuantumAlmostEntropic h`.

**Definitions.**

- **States.** A state `ρ : FourPartyState d` is a positive semidefinite, trace-one matrix indexed by `Fin 4 → Fin d`, so all four parties have local dimension `d`. A common local dimension loses nothing: zero-padding the local spaces does not change marginal spectra apart from zeros.
- **Marginals and entropy.** `reducedMat ρ S` is the partial trace over `Sᶜ`, indexed by `↥S → Fin d`. `quantumEntropyVec ρ S` is the Core `matEntropy` (in bits) of that matrix after reindexing it by `Fintype.equivFin`.
- **Closure.** `IsQuantumAlmostEntropic h` means that for every `ε > 0` some state, of some dimension `d`, has entropy vector within `ε` of `h` in every coordinate.

**Certificate.** `InfoTheory.Known.Certificates.QuantumEntropyConeFourParty` proves the following, using only the standard axioms:

- **The marginals are states, so `matEntropy` never returns its junk value.**
  - `reducedMat_posSemidef`, `reducedMat_trace`, `marginalMat_isHermitian`.
  - `quantumEntropyVec_eq_spectral` (the entropy is $-\sum \lambda \log_2 \lambda$ over the spectrum of $\rho_S$) and `quantumEntropyVec_eq_vonNeumannEntropy`.
  - Bounds `quantumEntropyVec_nonneg` and `quantumEntropyVec_le` ($\le |S| \log_2 d$).
- `quantumEntropyVec_empty`: $S(\rho_\emptyset) = 0$ for every state.
- **The constraint set meets the quantum cone.** `zero_satisfies_constraints` and `zero_isQuantumAlmostEntropic` show that the zero vector satisfies the constraints and is realized by the trivial state.
- **Classical embedding.**
  - `quantumEntropyVec_diagState`: the diagonal state $\mathrm{diag}(P)$ has exactly the Shannon entropy vector `subsetEntropyVec P`.
  - So `isQuantumAlmostEntropic_of_isEntropicVector` ($\Gamma^*_4 \subseteq \Sigma^*_4$) and `isQuantumAlmostEntropic_of_inAlmostEntropicCone` ($\overline{\Gamma^*_4} \subseteq \overline{\Sigma^*_4}$) hold.
- **Non-monotonicity.** Take $\psi = (|0000\rangle + |1100\rangle)/\sqrt{2}$.
  - It has $S(\rho_0) = S(\rho_1) = 1$ and $S(\rho_{01}) = 0$ (`bellState_entropy_zero`, `bellState_entropy_one`, `bellState_entropy_zero_one`).
  - Hence `bellState_not_isPolymatroid`: quantum entropy vectors leave $\Gamma_4$.
- **The open candidates satisfy the constraints.**
  - `rayI_satisfies_constraints` and `rayII_satisfies_constraints`: Linden–Winter rays I and II satisfy `h ∅ = 0`, SSA and WM. The check is exhaustive over all pairs `S, T`.
  - `rays_violate_lindenWinter_and_ingleton`: both meet the Linden–Winter hypotheses, violate its conclusion, and violate Ingleton by $2$.
  - So `¬ IsQuantumAlmostEntropic rayI` would prove the statement.
- **A new inequality proves the statement.** `statement_of_valid_inequality`: a linear form that is nonnegative on all quantum entropy vectors and negative at some point satisfying the constraints proves `Statement`.
- **Zhang–Yeung would suffice.**
  - `zhangYeung_diagState`: the classical Zhang–Yeung form is nonnegative on every diagonal state (from `InfoTheory.Bridge.zhang_yeung_subsetEntropyVec`).
  - `linComb_zhangYeung_rays`: the relabelled rays I and II violate it by $2$.
  - Hence `statement_of_zhangYeung`.

**Not certified.**

- Whether Zhang–Yeung holds for von Neumann entropy.
- SSA and WM for quantum states (Lieb–Ruskai), and Pippenger's cone and $n \le 3$ theorems.
- That rays I and II are extreme rays of $\Sigma_4$ (checked numerically only).
- The 76-ray enumeration of $\Sigma_4$, the realizability of its other 6 classes, and Linden–Winter's Corollary 5.

## References

- E. H. Lieb and M. B. Ruskai, "Proof of the strong subadditivity of quantum-mechanical entropy," *Journal of Mathematical Physics* 14:1938–1941, 1973.
- N. Pippenger, "The inequalities of quantum information theory," *IEEE Transactions on Information Theory* 49(4):773–789, 2003 (doi:10.1109/TIT.2003.809569).
- N. Linden and A. Winter, "A new inequality for the von Neumann entropy," *Communications in Mathematical Physics* 259:129–138, 2005 (doi:10.1007/s00220-005-1361-2; arXiv:quant-ph/0406162).
- R. W. Yeung, *Information Theory and Network Coding*, Springer, 2008, Ch. 15, Historical Notes (pp. 385–386).
- J. Cadney, N. Linden and A. Winter, "Infinitely many constrained inequalities for the von Neumann entropy," *IEEE Transactions on Information Theory* 58(6):3657–3663, 2012 (doi:10.1109/TIT.2012.2185036; arXiv:1107.0624).
- N. Linden, F. Matúš, M. B. Ruskai and A. Winter, "The quantum entropy cone of stabiliser states," *TQC 2013*, LIPIcs 22, pp. 270–284, 2013 (doi:10.4230/LIPIcs.TQC.2013.270; arXiv:1302.5453).
- D. Gross and M. Walter, "Stabilizer information inequalities from phase space distributions," *Journal of Mathematical Physics* 54:082201, 2013 (arXiv:1302.6990).
- C. Majenz, "Constraints on multipartite quantum entropies," MSc thesis, University of Freiburg, 2014 (arXiv:1810.12845).
- T. He, V. E. Hubeny and M. Rota, "Inner bounding the quantum entropy cone with subadditivity and subsystem coarse-grainings," *Physical Review A* 109:052407, 2024 (arXiv:2312.04074).
- P. Hayden, M. Headrick and A. Maloney, "Holographic mutual information is monogamous," *Physical Review D* 87:046003, 2013.
- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information inequalities," *IEEE Transactions on Information Theory* 44(4):1440–1452, 1998.
- S. Khumalo, A. Mehta, W. Munizzi and P. Narang, arXiv:2511.16724, 2025 (preprint).
