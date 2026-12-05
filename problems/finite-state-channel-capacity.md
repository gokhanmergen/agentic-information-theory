---
id: finite-state-channel-capacity
title: Finite-Memory Input Optimality for Indecomposable Finite-State Channels
summary: For a channel with hidden internal memory, can capacity (maximum reliable data rate) always be reached by inputs that remember only finitely many past symbols? Solved negatively for this universal question by a Lean-checked two-state counterexample that needs unbounded input memory; famous cases like the trapdoor and Ising channels remain open.
status: solved
formal_status: disproved
formal_status_note: "Lean verifies MacEachern’s two-state indecomposable counterexample to exact attainment by a finite-order Markov input without feedback. The result does not decide exact Ising or trapdoor capacity."
category: channel-capacity
posed_by: Robert G. Gallager; Haim H. Permuter, Tsachy Weissman, and Andrea J. Goldsmith
posed_year: 1968
tags: [channel-capacity, finite-state-channel, markov-sources, channel-memory]
lean_module: InfoTheory.Problems.FiniteStateChannelCapacity
lean_file: lean/InfoTheory/Problems/FiniteStateChannelCapacity.lean
---

## Statement

A **Finite-State Channel (FSC)** with finite input alphabet $\mathcal{X}$, output alphabet $\mathcal{Y}$, and state space $\mathcal{S}$ is specified by a conditional transition law $W(y_t, s_t \mid x_t, s_{t-1})$ such that
$$P(y^n, s^n \mid x^n, s_0) = \prod_{t=1}^{n} W(y_t, s_t \mid x_t, s_{t-1}).$$
Following Gallager (1968, Sec. 4.6), an FSC is **indecomposable** if the influence of the initial state $s_0$ vanishes asymptotically: there exists $N \ge 1$ such that for every input block $x^N \in \mathcal{X}^N$, there exists a state $s^* \in \mathcal{S}$ reachable with strictly positive probability from *every* initial state $s_0 \in \mathcal{S}$ (i.e., $P(s_N = s^* \mid x^N, s_0) > 0$ for all $s_0 \in \mathcal{S}$).

By Gallager's coding theorem, the non-feedback capacity of an indecomposable FSC is independent of the initial state $s_0$ and equals the multi-letter limit
$$C(W) = \lim_{n \to \infty} \frac{1}{n} \max_{P(x^n)} I(X^n; Y^n \mid s_0).$$

**Problem (Finite-Order Markov Optimality for Indecomposable FSCs).** Does every indecomposable finite-state channel $W$ admit a *finite-order* stationary Markov input process (of some finite memory $M = M(W) < \infty$) whose asymptotic mutual information rate equals the exact capacity $C(W)$ — or does there exist an indecomposable FSC for which infinite input memory is strictly required to attain $C(W)$?

## Background

In his 1968 textbook, Gallager proved the coding theorem for indecomposable finite-state channels, expressing capacity as the multi-letter limit $C(W) = \lim_{n\to\infty} \frac{1}{n} \max_{P(x^n)} I(X^n; Y^n \mid s_0)$ and providing computable block bounds that converge to $C(W)$. Yet even for the simplest two-state indecomposable FSCs without feedback — such as **Blackwell's Trapdoor Channel** (1961) and the **2-state Ising Channel** ($Y_t = X_t$ or $X_{t-1}$ with probability $1/2$ each) — no exact closed-form or single-letter capacity formula is known.

By contrast, when **noiseless feedback** is available, Permuter, Cuff, Van Roy, and Weissman (2008) and Permuter, Weissman, and Goldsmith (2009) showed that feedback capacity of unifilar indecomposable FSCs can be formulated via directed information and solved as an average-reward dynamic program — yielding exact closed-form capacities for the Trapdoor channel ($\log_2 \phi$, the golden ratio) and the Ising channel! Without feedback, however, the encoder cannot track the decoder's belief state, and even determining whether finite-order Markov inputs (the standard computational ansatz of Vontobel–Arnold 2001 and Kavčić 2001) can achieve the exact capacity $C(W)$ of every indecomposable FSC was open until the explicit counterexample recorded below. For specific channels, such as the Ising and trapdoor channels, it remains open.

## What is known

- **Kernel-checked negative answer (L. MacEachern, 2026; independently audited 2026-12-01, not yet
  human-reviewed):** `lean/InfoTheory/Solutions/FiniteStateChannelCapacity.lean` proves `¬ Statement`
  using only the standard axioms.
  - *The witness* is an explicit indecomposable 2-state channel with 4 inputs and 6 outputs. A control
    bit resets the state, and the payload is erased with probability 1/2 in state 0. The capacity,
    about 1.8498 bits per use, is pinned down by matching block bounds. Every Markov order, with any
    initialization, loses a positive amount.
  - *What this settles.* It settles the *universal* question posed here, and nothing more.
    Marcus–Petersen–Williams (1984) gave a non-attainment example only for an input-constrained
    *deterministic* channel. For channels with memory in general, Han–Marcus–Wu (Ergodic Theory
    Dynam. Systems, 2024, §3) write that it "is believed" that no finite Markov order achieves
    capacity, "however, we are not aware of any such result". The attempt's external note argues that
    the MPW example can also be turned into an unconstrained counterexample; that argument has not
    been audited.
  - *Still open:* whether finite-order inputs attain capacity for the Ising and trapdoor channels, or
    for other specific channels.
  - See `attempts/finite-state-channel-capacity/2026-11-27-leonard-maceachern.md` and the audit
    `2026-12-01-claude-opus-5-5-audit.md`.
- **Multi-letter capacity theorem (Gallager, 1968):** For every indecomposable FSC, $C(W) = \lim_{n \to \infty} \frac{1}{n} \max_{P(x^n)} I(X^n; Y^n \mid s_0)$ exists and does not depend on $s_0$. In Gallager's Thms 4.6.1 and 4.6.4, the lower capacity $\underline{C} = \lim_n \underline{C}_n = \sup_n [\underline{C}_n - \log_2|\mathcal{S}|/n]$ equals the upper capacity $\overline{C} = \lim_n \overline{C}_n$. Here $\underline{C}_n$ and $\overline{C}_n$ are the normalized max-min and max-max block mutual informations over $s_0$. How fast $\overline{C}_n - \underline{C}_n$ goes to zero depends on how fast the channel forgets its initial state.
- **Density of finite-order Markov sources:** Under mild assumptions, the best rate over stationary Markov inputs of order $M$ tends to $C(W)$ as $M \to \infty$ (Chen–Siegel 2008 for ISI channels; see Han–Marcus–Wu 2024, §3). Generalized Blahut–Arimoto algorithms (Vontobel–Arnold 2001; Kavčić 2001) compute tight lower bounds $C^{(M)}(W)$ for small $M$.
- **Exact solutions with feedback (Permuter–Cuff–Van Roy–Weissman, 2008; Elishco–Permuter, 2014):** Dynamic programming yields closed-form *feedback* capacities for the Trapdoor channel ($\log_2 \frac{1+\sqrt{5}}{2} \approx 0.6942$ bits), the Ising channel, and several unifilar FSCs, whereas their *non-feedback* capacities remain open.
- **Best known non-feedback bounds for the two flagship instances:**
  - *Ising channel* (Berger–Bonomi 1990): $0.5451 \le C \le 0.5482$ (lower: Sharov–Roth, IEEE
    Trans. IT 2017; upper: Huleihel–Sabag–Permuter–Kashyap–Shamai, IEEE Trans. IT 2021, Thm 8),
    versus feedback capacity $\approx 0.5755$ (Elishco–Permuter 2014) and zero-error capacity $1/2$.
    Whether a finite-state input achieves the non-feedback capacity is the Ising instance of the
    question formalized here.
  - *Trapdoor channel*: $0.572 \le C \le \log_2(3/2) \approx 0.585$ (Kobayashi–Morita–Hoshi 2003;
    Huleihel et al. 2021, Thm 7). $\log_2(3/2)$ is exactly the capacity with feedback delayed by two
    steps (Huleihel–Sabag–Permuter–Kostina, IEEE Trans. IT 2024). An unrefereed, AI-assisted
    computation (GitHub `certified-trapdoor-channel`) claims $C \in [0.57493, 0.57497]$.
- **Computability for general non-indecomposable FSCs (Boche–Schaefer–Poor, 2020):** Without indecomposability, channel capacity can be Turing-uncomputable; with indecomposability, $C(W)$ is approximable via Gallager's bounds, while exact attainment by finite-order Markov inputs remains open.

## Literature and scope audit

The catalog and frozen statement concern equality to the asymptotic block capacity for some finite order chosen separately for each indecomposable channel. The in-repo counterexample rules out all finite orders for one channel. Earlier Markov approximation results and feedback formulas for individual channels answer different questions. Keep the verified negative answer to the universal question and the open status of the named instance problems.

[Audit record](../attempts/finite-state-channel-capacity/2026-12-05-sol-lit-audit.md)

## References

- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968 (Section 4.6).
- D. Blackwell, "Information theory," in *Modern Mathematics for the Engineer*, 2nd series, McGraw-Hill, pp. 182–193, 1961.
- P. O. Vontobel and D. M. Arnold, "An upper bound on the capacity of channels with memory and constraint input," *Proc. IEEE Information Theory Workshop (ITW)*, pp. 147–149, 2001.
- H. H. Permuter, P. Cuff, B. Van Roy, and T. Weissman, "Capacity of the trapdoor channel with feedback," *IEEE Trans. Inf. Theory*, 54(7):3150–3165, 2008.
- H. H. Permuter, T. Weissman, and A. J. Goldsmith, "Finite state channels with time-invariant deterministic feedback," *IEEE Trans. Inf. Theory*, 55(2):644–662, 2009.
- O. Elishco and H. H. Permuter, "Capacity and coding for the Ising channel with feedback," *IEEE Trans. Inf. Theory*, 60(9):5138–5149, 2014.
- B. Marcus, K. Petersen, and S. Williams, "Transmission rate and factors of Markov chains," *Contemp. Math.*, vol. 26, pp. 279–294, 1984.
- J. Chen and P. H. Siegel, "Markov processes asymptotically achieve the capacity of finite-state intersymbol interference channels," *IEEE Trans. Inf. Theory*, 54(3):1295–1303, 2008.
- G. Han, B. Marcus, and C. Wu, "Markov capacity for factor codes with an unambiguous symbol," *Ergodic Theory Dynam. Systems*, 44:2199–2228, 2024.
