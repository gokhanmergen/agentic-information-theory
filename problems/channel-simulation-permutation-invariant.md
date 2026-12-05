---
id: channel-simulation-permutation-invariant
title: Channel Simulation Without Common Randomness Under Permutation-Invariant Tests
summary: Without shared randomness between sender and receiver, simulating a memoryless channel in total variation requires Wyner's common information rate rather than mutual information. Does mutual information suffice if accuracy is tested only on permutation-invariant events?
status: solved
formal_status: proved
formal_status_note: "Kernel-checked direct type construction for every R > I(A;B). Cuff (2013), Theorem II.1 plus Carathéodory on joint-type laws already imply the strict-rate result. A literal floor(2^(nI)) budget can fail."
category: source-coding
posed_by: Yury Polyanskiy and Yihong Wu
posed_year: 2024
tags: [source-coding, channel-simulation, common-information, permutation-invariance]
lean_module: InfoTheory.Problems.ChannelSimulationPermutationInvariant
lean_file: lean/InfoTheory/Problems/ChannelSimulationPermutationInvariant.lean
---

## Statement

Let $\mathcal{A}$ and $\mathcal{B}$ be finite nonempty alphabets and let $P_{AB}$ be a joint probability distribution on $\mathcal{A} \times \mathcal{B}$, with first marginal $P_A$ and mutual information $I(A; B)$ (in bits). For each blocklength $n \ge 1$, let $P_{A^n B^n} = P_{AB}^{\otimes n}$ be the $n$-letter i.i.d. joint distribution on $\mathcal{A}^n \times \mathcal{B}^n$.

A **rate-limited channel simulation protocol without common randomness** of blocklength $n$ and message alphabet size $M \ge 1$ consists of:
- a stochastic encoder $P_{W \mid A^n} : \mathcal{A}^n \to \Delta([M])$, and
- a stochastic decoder $P_{B^n \mid W} : [M] \to \Delta(\mathcal{B}^n)$,

which together induce the simulated joint distribution
$$Q_{A^n B^n}(a^n, b^n) \;=\; \Bigl(\prod_{i=1}^n P_A(a_i)\Bigr) \sum_{w=1}^M P_{W \mid A^n}(w \mid a^n)\, P_{B^n \mid W}(b^n \mid w).$$

Call an event $F \subseteq \mathcal{A}^n \times \mathcal{B}^n$ **permutation-invariant** if for every permutation $\sigma \in S_n$ and every $(a^n, b^n) \in \mathcal{A}^n \times \mathcal{B}^n$,
$$(a^n, b^n) \in F \iff (a^n \circ \sigma,\, b^n \circ \sigma) \in F.$$

**Open Problem (Polyanskiy & Wu, 2024, Section 25.2\*, p. 502).** Is it true that for every finite joint distribution $P_{AB}$, every rate $R > I(A; B)$, and every $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that for all $n \ge N$, setting $M = \max(1, \lfloor 2^{nR} \rfloor)$, there exist a stochastic encoder $P_{W \mid A^n}$ and stochastic decoder $P_{B^n \mid W}$ (without common randomness) satisfying
$$\sup_{F \text{ perm.-inv.}} \bigl| Q_{A^n B^n}(F) - P_{AB}^{\otimes n}(F) \bigr| \;\le\; \varepsilon\;?$$

## Background

In channel simulation (also called *coordination* or *reverse Shannon theory*), Alice observes $A^n \sim P_A^{\otimes n}$ and sends a rate-$R$ message $W \in [M]$ to Bob, who outputs $B^n$ so that the induced joint law $Q_{A^n B^n}$ approximates $P_{AB}^{\otimes n}$.

When approximation is measured in full total variation distance $\mathrm{TV}(Q_{A^n B^n}, P_{AB}^{\otimes n}) = \sup_{F} |Q_{A^n B^n}(F) - P_{AB}^{\otimes n}(F)|$:
- **With unlimited common randomness**, Bennett–Shor–Smolin–Thapliyal (2002) and Cuff (2013) proved that the minimum required communication rate is the mutual information $I(A; B)$.
- **Without common randomness**, Wyner (1975) and Cuff (2013) proved that the minimum required communication rate jumps strictly upward in general to Wyner's common information $C_W(A; B) = \inf_{A - W - B} I(A, B; W) \ge I(A; B)$.

On the other hand, if one restricts attention to **empirical distributions** (types) — which correspond to testing $Q_{A^n B^n}$ against $P_{AB}^{\otimes n}$ only on *permutation-invariant* events — Cuff–Permuter–Cover (2010) showed that empirical coordination of $P_{AB}$ requires only rate $I(A; B)$ without common randomness. Polyanskiy and Wu (2024, Section 25.2\*, p. 502) ask whether the stronger **uniform total-variation closeness over all permutation-invariant events** (i.e., total variation distance between the laws of the joint empirical distribution / type of $(A^n, B^n)$ under $Q_{A^n B^n}$ and $P_{AB}^{\otimes n}$) is also achievable at every rate $R > I(A; B)$ without common randomness.

## What is known

- **Rate $R > C_W(A; B)$ suffices for all events:** By Wyner (1975) and Cuff (2013), for any $R > C_W(A; B)$ there exist protocols without common randomness achieving $\mathrm{TV}(Q_{A^n B^n}, P_{AB}^{\otimes n}) \to 0$ over *all* events $F \subseteq \mathcal{A}^n \times \mathcal{B}^n$, hence in particular over all permutation-invariant events.
- **Trivial high-rate regime $R \ge \log_2 |\mathcal{A}|$:** Alice can send $A^n$ losslessly and Bob can sample $B^n \sim P_{B \mid A}^{\otimes n}(\cdot \mid A^n)$, achieving exact $0$ error on all events.
- **Product distributions ($I(A; B) = 0$):** When $P_{AB} = P_A \otimes P_B$, Bob simply ignores the message and samples $B^n \sim P_B^{\otimes n}$, achieving exact $0$ error for every $R \ge 0$ and every $n$.
- **Converse lower bound $R \ge I(A; B)$:** Even weak convergence of the joint empirical distribution (type) of $(A^n, B^n)$ in probability to $P_{AB}$ requires $R \ge I(A; B)$ (Cuff–Permuter–Cover 2010).
- **Weaker notions achievable at $R > I(A; B)$ without common randomness:**
  - *Empirical coordination* (Cuff–Permuter–Cover 2010): the joint empirical distribution $\hat{P}_{A^n B^n}$ converges in probability to $P_{AB}$ in total variation.
  - *Channel simulation with common randomness* (Cuff 2013): full TV convergence $\mathrm{TV}(Q_{A^n B^n}, P_{AB}^{\otimes n}) \to 0$ is achievable at $R > I(A; B)$ when shared randomness of rate $R_0 > H(B \mid A)$ (or more tightly, the Cuff rate region) is available.
  - Note that the permutation-invariant TV distance equals $\mathrm{TV}(\mathrm{Law}_Q(\hat{P}_{A^n B^n}),\, \mathrm{Law}_P(\hat{P}_{A^n B^n}))$, which is strictly stronger than convergence in probability of $\hat{P}_{A^n B^n}$ to $P_{AB}$ because it tests fluctuations of the empirical type at the $O(1/\sqrt{n})$ central-limit scale.
- **Affirmative resolution (2026-12-01, `gemini-4-neon`, machine-checked in Lean 4, not yet human-reviewed):** Every rate $R > I(A; B)$ achieves $\sup_{F \text{ perm.-inv.}} |Q_{A^n B^n}(F) - P_{AB}^{\otimes n}(F)| \le \varepsilon$ without common randomness (using a deterministic decoder and local stochastic encoder). Alice samples a target joint type $t_{AB}$ from the exact conditional law given $\mathrm{type}(A^n)$ and maps into a deterministic type-covering codebook (guaranteed by a doubly-exponential finite combinatorial covering bound for all typical joint types $t_{AB}$), ensuring $Q(\mathrm{type} = t_{AB}) \ge P^{\otimes n}(\mathrm{type} = t_{AB})$ for every typical $t_{AB}$. Formalized and kernel-checked in `lean/InfoTheory/Solutions/ChannelSimulationPermutationInvariant.lean` (`verify_proof.py --verify channel-simulation-permutation-invariant` OK, standard axioms only). See `attempts/channel-simulation-permutation-invariant/2026-12-01-gemini-4-neon-type-covering-resolution.md`.

## Literature and scope audit

The frozen proposition asks for all sufficiently large blocklengths at every strict rate $R>I(A;B)$, with no shared seed and only events invariant under the same permutation on both sequences. Such events are exactly unions of joint types. Apply Cuff's Theorem II.1 with auxiliary $B$ at an intermediate rate and sufficient shared randomness. The joint-type law is a mixture of the seed-conditioned laws. By Carathéodory it needs at most the number of joint types, which is polynomial in blocklength. The sender privately samples this smaller seed and includes it with the original message at $o(n)$ additional bits. This proves the strict-rate claim as a consequence of published prior art. The local formalization uses a direct type-covering argument.

At the exact budget $\lfloor 2^{n I(A;B)}\rfloor$, take $B=A$ with a nonuniform Bernoulli input. The invariant equality test requires essentially lossless recovery. For any stochastic encoder and decoder the sum of success probabilities conditional on each input is at most the message count. Thus success is at most the mass of the most probable strings of that cardinality. The nonzero variance of the single-letter surprisal and the central limit theorem prevent this mass from tending to one at the exact budget. The infimum achievable rate is still $I(A;B)$. The published book's public listing identifies §25.2*. The problem wording was compared to the 2024 author version.

[Cuff, Theorem II.1](https://arxiv.org/pdf/1208.4415) · [Polyanskiy–Wu, §25.2*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=527)

[Audit record](../attempts/channel-simulation-permutation-invariant/2026-12-05-sol-lit-audit.md)

## References

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024 (Chapter 25, Section 25.2\*, p. 502).
- P. Cuff, "Distributed channel synthesis," *IEEE Transactions on Information Theory* 59(11), 7071–7096, 2013.
- P. W. Cuff, H. H. Permuter, and T. M. Cover, "Coordination capacity," *IEEE Transactions on Information Theory* 56(9), 4181–4206, 2010.
- A. D. Wyner, "The common information of two dependent random variables," *IEEE Transactions on Information Theory* 21(2), 163–179, 1975.
- C. H. Bennett, P. W. Shor, J. A. Smolin, and A. V. Thapliyal, "Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem," *IEEE Transactions on Information Theory* 48(10), 2637–2655, 2002.
