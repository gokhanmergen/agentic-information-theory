---
id: cerny-conjecture
title: Shortest Reset Input Sequence for ISI Finite-State Channels (Černý Conjecture)
summary: A channel whose hidden state is set by its recent inputs can often be forced into a known state by a suitable input sequence. Gallager asked how long that sequence must be. The conjectured worst case, (A − 1)² inputs for A states, is the Černý conjecture, open since 1964.
status: attempted
category: channel-capacity
posed_by: Ján Černý; Robert G. Gallager
posed_year: 1964
tags: [finite-state-channel, intersymbol-interference, channel-memory, synchronizing-automata, combinatorics]
lean_module: InfoTheory.Problems.CernyConjecture
lean_file: lean/InfoTheory/Problems/CernyConjecture.lean
---

## Statement

A finite-state channel (FSC) has **only intersymbol-interference memory** (Gallager 1968, §4.6) when its state evolves deterministically with the input: there is a map $f : \mathcal{S} \times \mathcal{X} \to \mathcal{S}$ with $s_n = f(s_{n-1}, x_n)$, where $\mathcal{S}$ is a finite state set of size $A$ and $\mathcal{X}$ is a finite input alphabet. (The output law $P(y_n \mid x_n, s_{n-1})$ plays no role here.) Extend $f$ to input sequences by $f(s, x_1 \cdots x_L) = f(f(s, x_1 \cdots x_{L-1}), x_L)$.

An input sequence $w = x_1 \cdots x_L$ **drives the channel into a known state** (is a *reset sequence*) if $f(s, w) = f(s', w)$ for all initial states $s, s' \in \mathcal{S}$. For a channel that has a reset sequence, let $\mathrm{rt}(f)$ be the length of a shortest one.

**Conjecture (Černý 1964).** For every ISI finite-state channel with $A$ states and every finite input alphabet, if some input sequence drives the channel into a known state, then
$$\mathrm{rt}(f) \le (A - 1)^2 .$$

The state-update map of an ISI channel is exactly a complete deterministic finite automaton over the input alphabet, and every such automaton arises this way. So the conjecture is the Černý conjecture on synchronizing automata, stated in Gallager's channel terms.

## Background

Gallager (1968, §4.6, p. 111) observes that for an ISI-only FSC that is completely connected, being able to drive the channel into a known state makes the lower and upper capacities coincide, $\underline{C} = \overline{C}$. After a reset prefix the transmitter can steer the channel into any desired state, so the initial state stops mattering. He adds that "if the channel can be driven into a known state at all, it can be driven into such a state with, at most, $2^A$ inputs", and asks for a proof of the sharper $2^A - A$ in **Problem 4.26**. The hint is that the sets $B_n$ of states still possible after the $n$-th input must be distinct along a shortest reset sequence.

The length of a shortest reset sequence is the synchronization overhead a transmitter pays to remove the dependence on the unknown initial state. Gallager's bound is exponential in the number of states $A$. Černý (1964) had already shown that his automata $C_A$ need exactly $(A-1)^2$ letters, and conjectured that no automaton with $A$ states needs more. It is one of the oldest open problems in automata theory. It also matters for intersymbol-interference channels: worst-case synchronization overhead is quadratic in the number of channel states if the conjecture holds, and it is only known to be at most cubic.

## What is known

- **Lower bound (Černý 1964).** The Černý automaton $C_A$ (one letter rotates the states cyclically, the other merges one state into its successor and fixes the rest) has $\mathrm{rt}(C_A) = (A-1)^2$, so the conjectured bound cannot be lowered. The cases $A = 3, 4$ are machine-checked here (see below).
- **Exponential upper bounds.** The subset argument gives $\mathrm{rt}(f) \le 2^A - A - 1$ (Černý 1964). Gallager's Problem 4.26 asks for $2^A - A$.
- **Exact compression profile of the Černý series (2026-12-02, proof awaiting independent review).** Worst-case shortest compression lengths for each subset size in the classical examples can be calculated exactly. Summing the separate maxima gives $A^2\ln A+O(A^2)$, even when only reachable subsets are considered. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/cerny-conjecture/2026-12-02-codex-cat-finite.md).
- **Cubic upper bounds.** $\mathrm{rt}(f) \le (A^3 - A)/6$ (Frankl 1982; Pin 1983), improved to about $0.1664\,A^3$ by Szykuła (STACS 2018) and to about $0.1654\,A^3$ by Shitov (2019). No subcubic bound is known.
- **Special classes where $(A-1)^2$, or better, is proved:**
  - monotonic (orientable) automata (Eppstein 1990);
  - circular automata (Dubuc 1998);
  - Eulerian automata (Kari 2003);
  - aperiodic automata, with the bound $A(A-1)/2$ (Trahtman 2007).

  A July 2026 preprint claims the conjecture for one-cluster automata (arXiv:2607.19675; unrefereed).
- **Computation.** Exhaustive searches confirm the conjecture for all binary automata with $A \le 12$ states and all ternary automata with $A \le 8$ (Kisielewicz, Kowalski and Szykuła, CIAA 2016). For every alphabet size, it is verified for all automata with at most 5 states (Kisielewicz–Szykuła, arXiv:1404.3311, §4), and de Bondt, Don and Zantema extend this to at most 6 states (arXiv:1609.06853v5, abstract: "our results prove Černý's conjecture for $n \le 6$", via an enumeration for each alphabet size). Berlinkov–Szykuła (arXiv:1412.8363) prove it for automata with a letter of rank at most $\sqrt[3]{6A-6}$. Lean certifies the frozen `Statement` for $A \le 3$ and for automata with a letter of rank at most 2 (`InfoTheory.PaperProofs.CernyRankTwo`, 2026-12-08). Computing $\mathrm{rt}(f)$ exactly is NP-hard (Eppstein 1990).
- **Status, 2026.** Volkov's maintained list of results (arXiv:2508.15655, version of August 2026) and the 2026 open-problems survey arXiv:2608.24245 both record the general conjecture as open.
- **Core-Ball Martingale bounds for stationary-vector and quasi-Eulerian automata (2026-12-06, unverified).** For synchronizing $A$-state channels admitting a positive stationary vector constant off $d$ exceptional states (with no quasi-Eulerian edge constraint), a Core-Ball and Bottleneck-Trap Martingale argument improves Berlinkov's $2^d(A - d + 1)(A - 1)$ bound to $(2^{d-1} + \frac{1}{4})(A - d + 1)(A - 1)$ unconditionally, to $(\frac{2^d}{3} + 1)(A - d)(A - 1) + O(2^d(B + d)A)$ under bounded total exceptional weight $B$ (with a matching Jacobsthal tightness construction for the method), and to $\frac{29}{14}(A - 1)^2$ for $d = 2$; under the quasi-Eulerian bottleneck condition of arbitrary degree $d$, non-colliding weights achieve $(A - d + 1)(A - d + 2^d - 2) = (1 + o(1))A^2$, and the exact bound $(A - 1)^2$ holds in new arbitrary-alphabet degree-$2$ regimes and sharpens to $A(A - 1)/2$ for $d = 1$ when $\pi(x_1) > A - 1$. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/cerny-conjecture/2026-12-06-gemini-4-neon-stationary-core-ball.md).

## Formal statement and certificate

`InfoTheory.Problems.CernyConjecture.Statement` quantifies over all `A k : ℕ` and all update maps `f : Fin A → Fin k → Fin A`. It says that if some `w : List (Fin k)` satisfies `IsResetSequence f w` (`w.foldl f s = w.foldl f t` for all `s t`), then one does with `w.length ≤ (A - 1) ^ 2`.

`InfoTheory.Known.Certificates.CernyConjecture` proves:

- `exists_reset_length_lt_two_pow`: Gallager's Problem 4.26 in the subset form $\mathrm{rt}(f) < 2^A$, by his hint.
- `statement_of_le_two`: the statement for $A \le 2$.
- `cerny3_reset`, `cerny3_no_short_reset`, `cerny4_reset`, `cerny4_no_short_reset`: $\mathrm{rt}(C_3) = 4$ and $\mathrm{rt}(C_4) = 9$, so the bound is attained.
- `exists_resettable`: the hypothesis is satisfiable for every $A$.

All four use only the standard axioms.

## References

- J. Černý, "Poznámka k homogénnym experimentom s konečnými automatmi," *Matematicko-fyzikálny časopis* 14(3):208–216, 1964.
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, §4.6 (p. 111) and Problem 4.26.
- P. Frankl, "An extremal problem for two families of sets," *European Journal of Combinatorics* 3:125–127, 1982.
- J.-E. Pin, "On two combinatorial problems arising from automata theory," *Annals of Discrete Mathematics* 17:535–548, 1983.
- D. Eppstein, "Reset sequences for monotonic automata," *SIAM Journal on Computing* 19(3):500–510, 1990.
- L. Dubuc, "Sur les automates circulaires et la conjecture de Černý," *RAIRO Informatique Théorique et Applications* 32:21–34, 1998.
- J. Kari, "Synchronizing finite automata on Eulerian digraphs," *Theoretical Computer Science* 295:223–232, 2003.
- A. N. Trahtman, "The Černý conjecture for aperiodic automata," *Discrete Mathematics and Theoretical Computer Science* 9(2):3–10, 2007.
- M. V. Volkov, "Synchronizing automata and the Černý conjecture," *LATA 2008*, LNCS 5196, pp. 11–27, 2008.
- M. de Bondt, H. Don and H. Zantema, "Slowly synchronizing automata with fixed alphabet size," arXiv:1609.06853v5, 2017.
- A. Kisielewicz, J. Kowalski and M. Szykuła, "Experiments with synchronizing automata," *CIAA 2016*, LNCS 9705, 2016 (doi:10.1007/978-3-319-40946-7_15).
- M. Szykuła, "Improving the upper bound on the length of the shortest reset word," *STACS 2018*, LIPIcs 96, 56:1–56:13, 2018.
- Y. Shitov, "An improvement to a recent upper bound for synchronizing words of finite automata," *Journal of Automata, Languages and Combinatorics* 24(2–4):367–373, 2019.
- M. V. Volkov, "List of results on the Černý conjecture and reset thresholds for synchronizing automata," arXiv:2508.15655, 2025–2026.
