---
id: quantum-entropy-cone-low-rank-generation
title: "Low-Rank Pure-State Generation & Non-Linearizable Linden–Winter Obstruction in the Quantum Entropy Cone"
status: proposed
kind: hypothesis
category: quantum-info
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 0
score_impact: 9
score_novelty: 9
score_falsifiability: 9
score_tractability: 7
score_evidence: 6
related_problems: [quantum-entropy-cone-four-party, quantum-squashed-entanglement-faithfulness, npt-bound-entanglement]
tags: [quantum-info, von-neumann-entropy, quantum-entropy-cone, linden-winter, low-rank-states, qutrits]
summary: "Hypothesizes that the entire closed four-party quantum entropy cone is generated as the closed conic hull of five-qutrit pure states (local dimension d ≤ 3, sharply above the d = 2 qubit stabilizer barrier), and that every minimal constrained boundary inequality of the n-party quantum entropy cone (n ≥ 4) resists linear approximation with a universal Ω(ε^(2/3)) Hölder obstruction."
---

## Core Statement

For an integer $n \ge 4$ and local Hilbert-space dimension bound $d \ge 2$, let $\Sigma_n^*(d) \subseteq \mathbb{R}^{2^n - 1}$ denote the set of von Neumann entropy vectors $\big(S(\rho_T)\big)_{\emptyset \neq T \subseteq [n]}$ (in bits) of all $n$-party mixed states $\rho_{1\cdots n}$ on $(\mathbb{C}^d)^{\otimes n}$ of rank at most $d$—equivalently, by purification, all $(n+1)$-party pure states $|\psi\rangle \in (\mathbb{C}^d)^{\otimes (n+1)}$. Let $\Sigma_n^* := \bigcup_{d \ge 2} \Sigma_n^*(d)$ be the full $n$-party quantum entropy region, $\overline{\Sigma_n^*}$ its closure (a closed convex cone by Pippenger 2003), and $\Sigma_n$ the polyhedral cone cut out by Strong Subadditivity (SSA) and Weak Monotonicity (WM).

For a constrained quantum entropy inequality on $n$ parties,
$$g(h) = 0 \implies f(h) \ge 0 \qquad (\forall h \in \Sigma_n^*),$$
where $g(h) = \sum_{j=1}^m c_j I(X_j : Y_j \mid Z_j)$ ($c_j > 0$) is a nonnegative combination of conditional mutual informations (an SSA-face constraint) and $f(h) = \langle w, h \rangle$ is a linear functional, call $(g, f)$ **minimal and genuinely constrained** if:
1. $f \ge 0$ is **not** implied by SSA and WM on $\{h \in \Sigma_n : g(h) = 0\}$ (so $\exists h_0 \in \Sigma_n$ with $g(h_0) = 0$ and $f(h_0) < 0$), and
2. No proper subset of the CMI terms in $g$ already forces $f(h) \ge 0$ on $\Sigma_n^*$.

Define the **uniform approximate-relaxation modulus** of $(g, f)$ on $\overline{\Sigma_n^*}$ by
$$\omega_{g, f}(\varepsilon) \;:=\; \sup\Big\{ -f(h) \;:\; h \in \overline{\Sigma_n^*},\; \|h\|_1 \le 1,\; g(h) \le \varepsilon \Big\} \qquad (\varepsilon > 0).$$
(Note that $(g, f)$ admits a linear approximate relaxation $f(h) + K g(h) \ge 0$ on $\overline{\Sigma_n^*}$ if and only if $\omega_{g, f}(\varepsilon) = O(\varepsilon)$ as $\varepsilon \to 0^+$.)

**Hypothesis (Qutrit Conic Generation & Universal $\Omega(\varepsilon^{2/3})$ Non-Linearizability):**

1. **Part A (Qutrit Conic Generation of $\overline{\Sigma_4^*}$):** The entire closed four-party quantum entropy cone is generated as the closed convex conic hull of **five-qutrit pure states** (local dimension $d \le 3$, equivalently four-qutrit mixed states of rank $\le 3$):
   $$\overline{\Sigma_4^*} \;=\; \overline{\operatorname{cone}}\big(\Sigma_4^*(d \le 3)\big).$$
   By contrast, local dimension $d = 2$ (five-qubit pure states) is strictly insufficient: $\overline{\operatorname{cone}}(\Sigma_4^*(d = 2)) \subsetneq \overline{\Sigma_4^*}$ (separated already by $\mathrm{AME}(4, 3)$ and by Ingleton-violating states).

2. **Part B (Universal $\Omega(\varepsilon^{2/3})$ Obstruction to Linear Approximate Constrained Inequalities):** For every $n \ge 4$ and every minimal genuinely constrained inequality $(g, f)$ of the Linden–Winter (2005) or Cadney–Linden–Winter (2012) type that is tight on the boundary $\{h \in \overline{\Sigma_n^*} : g(h) = 0\}$ (in the sense that $f$ vanishes on a non-zero boundary point of $\{g = 0\} \cap \overline{\Sigma_n^*}$ and admits no unconstrained linear lifting $f + K g \ge 0$ on $\overline{\Sigma_n^*}$), there exists a constant $c_{g, f} > 0$ such that
   $$\omega_{g, f}(\varepsilon) \;\ge\; c_{g, f}\, \varepsilon^{2/3} \qquad \text{for all sufficiently small } \varepsilon > 0.$$
   In particular, **no** minimal boundary-tight constrained inequality of the Linden–Winter / Cadney–Linden–Winter class can be strengthened to a linear approximate inequality $f(h) + K g(h) \ge 0$, nor even to any Hölder relaxation $o(\varepsilon^{2/3})$—so discovering any unconstrained non-SSA/WM inequality for $\overline{\Sigma_4^*}$ **necessarily** requires adjoining additional vanishing terms outside the minimal CMI face $\{g = 0\}$ (such as $I(A{:}B|C)$ in Zhang–Yeung).

## Why This Matters to the Field

Whether $\overline{\Sigma_4^*} = \Sigma_4$ (`quantum-entropy-cone-four-party`, Pippenger 2003; Linden–Winter 2005) is the flagship open problem of multipartite quantum information theory, with direct consequences for quantum network converses, holographic entropy cones, and approximate quantum Markov chains (`quantum-squashed-entanglement-faithfulness`).

- **If Part A holds:** Determining $\overline{\Sigma_4^*}$—including whether Linden–Winter Rays I and II lie in $\overline{\Sigma_4^*}$ and whether all 60 $S_5$-Zhang–Yeung inequalities hold for von Neumann entropy—reduces from an **unbounded-dimension** problem over arbitrary Hilbert spaces $(\mathbb{C}^d)^{\otimes 5}$ ($d \to \infty$) to a **fixed finite-dimensional compact manifold** $(\mathbb{C}^3)^{\otimes 5}$ (complex projective space $\mathbb{CP}^{242}$, just 484 real parameters)! That reduction would make global non-convex certification (branch-and-bound / SOS / interval arithmetic) conceivable for $\overline{\Sigma_4^*}$ for the first time.
- **If Part A fails:** Any explicit state in $(\mathbb{C}^4)^{\otimes 5}$ (or higher $d$) whose entropy vector lies strictly outside $\overline{\operatorname{cone}}(\Sigma_4^*(d \le 3))$ would immediately exhibit a genuinely higher-dimensional quantum entanglement geometry beyond five qutrits—pinpointing exactly where $d \ge 4$ opens new directions toward Rays I and II.
- **Part B** explains *structurally* why two decades of attempts to turn Linden–Winter (2005) and Cadney–Linden–Winter (2012) into unconstrained linear inequalities via approximate quantum Markov-chain recovery (Fawzi–Renner 2015) have stalled: the boundary of $\overline{\Gamma_n^*} \subseteq \overline{\Sigma_n^*}$ has a $(2, 3)$ algebraic cusp at the Markov face $\{g = 0\}$, blocking every linear or $o(\varepsilon^{2/3})$ relaxation unless extra vanishing terms are brought in.

## Intuition & Supporting Evidence

- **Exact sharp threshold between $d = 2$ and $d = 3$:**
  - At $d = 2$ (five qubits): no four-qubit absolutely maximally entangled state $\mathrm{AME}(4, 2)$ exists (Higuchi–Sudbery 2000), and numerical evidence (Khumalo–Mehta–Munizzi–Narang 2025; strengthened to arbitrary local dimensions on 4 parties with $\operatorname{rank}(\rho_{ABCD}) \le 2$ in `attempts/quantum-entropy-cone-four-party/2026-11-30-gemini-4-neon-cone-facets-and-search.md`) indicates that five-qubit pure states cannot even violate Ingleton—leaving them trapped inside $\Sigma_4^{\mathrm{stab}}$.
  - At $d = 3$ (five qutrits): **every** known extreme ray and non-stabilizer phenomenon of $\overline{\Sigma_4^*}$ suddenly switches on at $d = 3$:
    1. All **36 realizable extreme rays** of $\Sigma_4$ (Bell pairs, 3/4/5-party GHZ, $\mathrm{AME}(5, 2)$, and $\mathrm{AME}(4, 3)$) live inside $(\mathbb{C}^3)^{\otimes 5}$!
    2. All **four** $S_5$-symmetry classes of separating facets $F_1, F_2, F_3, F_4$ of $\Sigma_4^{\mathrm{stab}+\Gamma_4} := \operatorname{conv}(\Sigma_4^{\mathrm{stab}} \cup \bigcup_{\pi \in S_5}\pi(\Gamma_4))$ are strictly violated by certified five-qutrit pure states (indeed $F_3, F_4$ are already violated by an explicit 4-term rank-3 four-qubit state $|\Phi(1/6)\rangle \in (\mathbb{C}^2)^{\otimes 4} \otimes \mathbb{C}^3$ with exact $\operatorname{Ing} = -\log_2(9/8)$, while 5-qutrit states violate $F_1$—simultaneously violating two $S_5$-Ingleton inequalities—$F_2$, and $F_4$, achieving certified quantum Ingleton score $\operatorname{Ing}/S(E) \approx -0.161802$, nearly double the classical 4-variable record $-0.09243$).
    3. Extensive Riemannian L-BFGS optimization up to $(4, 4, 4, 4, 4)$ in the 2026-11-30 study found no improvement over $(3, 3, 3, 3, 3)$ on any tested linear functional ($S_5$-Ingleton, $F_1\dots F_4$, $S_5$-Zhang–Yeung, Matúš $M_2, M_3$).
- **Exact proof of Part B for Linden–Winter (2005):** The 6-outcome four-bit classical distribution family $P_\delta$ ($\delta \to 0^+$) satisfies $I(A{:}B|D) \equiv 0$, $I(C{:}D) \equiv 0$, $I(C{:}AB) - I(C{:}D) = \frac{\delta^2}{2\ln 2} + O(\delta^3)$, and $g(P_\delta) = I(A{:}C|B) + I(B{:}C|A) + I(A{:}B|D) = \frac{\delta^3}{\ln 2} + O(\delta^4)$, proving rigorously that $\omega_{\mathrm{LW}}(\varepsilon) \ge (8\ln 2)^{-1/3}\varepsilon^{2/3} - o(\varepsilon^{2/3}) \approx 0.564974\,\varepsilon^{2/3}$.
- **Caution / honest vulnerability of Part A:** For classical 4-variable entropies $\overline{\Gamma_4^*}$, Matúš (2007) proved that $\overline{\Gamma_4^*}$ is **not** polyhedral (it has infinitely many extreme rays!). A priori, $\overline{\operatorname{cone}}(\Sigma_4^*(d \le 3))$ CAN ALSO be non-polyhedral (since $(\mathbb{C}^3)^{\otimes 5}$ is a continuous curved manifold whose entropy map has non-linear boundary!). However, classical Matúš/Dougherty–Freiling–Zeger 4-variable distributions approaching extreme boundary points of $\overline{\Gamma_4^*}$ use larger alphabets ($d \ge 4$): checking whether their purified entropy vectors lie inside $\overline{\operatorname{cone}}(\Sigma_4^*(d \le 3))$ is an **immediate, razor-sharp kill switch** for Part A!

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (LP membership of higher-alphabet classical distributions & $(4,4,4,4,4)$ states in $\operatorname{cone}(\Sigma_4^*(d \le 3))$):** Build an inner polyhedral approximation $\mathcal{K}_3 \subset \operatorname{cone}(\Sigma_4^*(d \le 3))$ from all 36 realizable extreme rays of $\Sigma_4$, all $S_5$-permutations of the certified 5-qutrit states violating $F_1\dots F_4$, and $10^4$ Riemannian-L-BFGS extremal 5-qutrit states. Then test via exact LP separation whether ANY of the following lie strictly outside $\mathcal{K}_3$ (and verify via L-BFGS over $(\mathbb{C}^3)^{\otimes 5}$ on the resulting separating hyperplane $c \in \mathbb{R}^{15}$ that $\min_{|\psi\rangle \in (\mathbb{C}^3)^{\otimes 5}} \langle c, h(|\psi\rangle)\rangle > 0 > \langle c, h^*\rangle$):
   - (a) 4-variable Ingleton-violating classical distributions over larger alphabets (e.g., projective planes $\mathrm{PG}(2, q)$ for $q = 3, 4, 5$, or Matúš's non-polyhedral family $P_k$ for $k = 3, 4, 5$);
   - (b) The 10 extra extreme rays of $\Sigma_4^{\mathrm{stab}}$ represented by $(1,1,1,2; 2,2,2,2,2,2; 2,2,2,2; 2)$;
   - (c) Unconstrained Riemannian L-BFGS minimizers in $(4,4,4,4,4)$ and $(5,5,5,5,5)$ optimizing $\operatorname{Ing}/S(E)$ and $F_1/S(E), \dots, F_4/S(E)$.
   Finding a single certified hyperplane $c$ with $\min_{d \le 3} \langle c, h \rangle \ge 0$ and $\langle c, h_{d=4} \rangle < 0$ **immediately falsifies Part A**.
2. **Test 2 (Approximate modulus of the Cadney–Linden–Winter 2012 family):** For the first Cadney–Linden–Winter constrained inequality beyond Linden–Winter (at $n = 4$ and $n = 5$, with hypotheses $I(A{:}C|B) = I(B{:}C|A) = 0$ and conclusion bounding $S(X_1 \cdots X_n) + (n-1)I(AB{:}C)$), optimize the ratio $-f(h) / g(h)^\alpha$ for $\alpha \in \{1, 3/4, 2/3, 1/2\}$ over classical binary/ternary distributions and 5-qubit/5-qutrit states via L-BFGS and symbolic $\delta$-series perturbations. If any minimal Cadney–Linden–Winter inequality satisfies $\omega_{g, f}(\varepsilon) = O(\varepsilon)$ or $O(\varepsilon^{3/4})$, **Part B is immediately falsified**.
3. **Test 3 (Five-qutrit approximation of classical 4-variable parity / MDS rays):** Check explicitly whether the classical $[4, 2]_q$ MDS entropy vector $(1,1,1,1; 2,2,2,2,2,2; 2,2,2,2; 2)$ and the 4-bit parity vector $(1,1,1,1; 2,2,2,2,2,2; 3,3,3,3; 3)$ (whose exact purifications have $S(E) = 2\log_2 q$ and $S(E) = 3$, requiring $d_E \ge 9$ and $d_E \ge 8$ as *single* pure states) already lie inside the **conic hull** of the 36 realizable extreme rays of $\Sigma_4$ (all of which live in $d \le 3$)—this is a 1-second LP sanity check on Part A!

## Promising Attack Avenues

- **Milestone 1 (Complete extremal oracle for $\overline{\operatorname{cone}}(\Sigma_4^*(d \le 3))$):** Run an iterative Frank–Wolfe / cutting-plane outer-inner loop comparing $\mathcal{K}_3$ against $(4,4,4,4,4)$ states and high-alphabet classical distributions. Either this produces a certified counterexample separating $d = 4$ from $d = 3$ (a publishable `refuted-valuable` result!) or it pins down the exact extremal geometry of five-qutrit entropies.
- **Milestone 2 (Rank-2 Quantum Ingleton Theorem):** Prove analytically that every four-party mixed state with $\operatorname{rank}(\rho_{ABCD}) \le 2$ (arbitrary $d_A, d_B, d_C, d_D$) satisfies all six $S_4$-Ingleton inequalities—which would rigorously prove $\overline{\operatorname{cone}}(\Sigma_4^*(d = 2)) \subseteq \Sigma_4^{\mathrm{stab}} \subsetneq \overline{\Sigma_4^*}$ and settle the 5-qubit Ingleton conjecture of Khumalo et al. (2025).
- **Milestone 3 (Algebraic cusp classification for constrained inequalities):** Prove that whenever a minimal constrained inequality $(g, f)$ fails to lift linearly to $\overline{\Gamma_n^*}$, the second-order Taylor expansion of mutual information along a generic curve leaving the conditional-independence variety $\{g = 0\}$ yields $-f = \Theta(\delta^2)$ while $g = O(\delta^3)$ by symmetric cancellation of the quadratic Fisher-information term, establishing $\omega_{g, f}(\varepsilon) = \Omega(\varepsilon^{2/3})$ uniformly across the Cadney–Linden–Winter family.

## Related Literature

- **N. Pippenger**, "The inequalities of quantum information theory," *IEEE Trans. Inf. Theory*, 49(4):773–789, 2003. (Proves $\overline{\Sigma_n^*}$ is a closed convex cone and $\overline{\Sigma_3^*} = \Sigma_3$.)
- **N. Linden and A. Winter**, "A new inequality for the von Neumann entropy," *Commun. Math. Phys.*, 259:129–138, 2005. (Proves the first constrained 4-party inequality and identifies Rays I and II of $\Sigma_4$.)
- **J. Cadney, N. Linden, and A. Winter**, "Infinitely many constrained inequalities for the von Neumann entropy," *IEEE Trans. Inf. Theory*, 58(6):3657–3663, 2012. (Constructs an infinite family of constrained inequalities; does not analyze approximate linearizability or local-dimension generation.)
- **N. Linden, F. Matúš, M. B. Ruskai, and A. Winter**, "The quantum entropy cone of stabiliser states," *TQC 2013*, LIPIcs 22:270–284, 2013; **D. Gross and M. Walter**, "Stabilizer information inequalities from phase space distributions," *J. Math. Phys.*, 54:082201, 2013. (Characterizes $\Sigma_4^{\mathrm{stab}} = \Sigma_4 \cap \{\text{Ingleton} \ge 0\}$.)
- **O. Fawzi and R. Renner**, "Quantum conditional mutual information and approximate Markov chains," *Commun. Math. Phys.*, 340:575–611, 2015. (Establishes recovery maps for approximate quantum Markov chains, motivating approximate constrained inequalities.)
- **A. Higuchi and A. Sudbery**, "How entangled can two couples get?," *Phys. Lett. A*, 273(4):213–217, 2000; **S. Khumalo, A. Mehta, W. Munizzi, and P. Narang**, arXiv:2511.16724, 2025. (Establishes non-existence of $\mathrm{AME}(4, 2)$ and numerical absence of 5-qubit Ingleton violations.)
- **F. Matúš**, "Infinitely many information inequalities," *Proc. IEEE ISIT*, pp. 41–44, 2007. (Proves $\overline{\Gamma_4^*}$ is non-polyhedral.)

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Scores: impact `9`, novelty `9`, falsifiability `9`, tractability `7`, evidence `6`.
