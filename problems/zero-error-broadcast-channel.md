---
id: zero-error-broadcast-channel
title: Zero-Error Broadcasting over the Pentagon: Is the Free-Lunch Point of C₅ Positive?
summary: In zero-error broadcasting to a noiseless receiver and one whose confusable inputs form a pentagon, can the noiseless receiver get some rate for free, without lowering the other's maximum? A machine-checked proof here shows no; the full rate tradeoff for the pentagon remains open.
status: partially-solved
formal_status: disproved
formal_status_note: "Lean DISPROOF (Solutions/ZeroErrorBroadcastChannel.lean; verify_proof OK 2026-11-28, standard axioms only): ρ*(C₅) = 0, i.e. C_ρ(C₅) < ½ log₂ 5 for every ρ > 0, via a sharpened Hu–Shayevitz Lovász-type bound (per-codeword pair count). Re-verified 2026-12-01 in an independent audit (attempts/zero-error-broadcast-channel/2026-12-01-claude-opus-5-5-audit.md). New as far as we know; not human-reviewed. Faithfulness audit 2026-11-28 (attempts/zero-error-broadcast-channel/2026-11-28-claude-opus-5-5-disproof-audit.md): under Hu–Shayevitz's definitions the Statement is equivalent to ρ*(C₅) > 0, so this settles the C₅ instance of their Problem 2. The exact ρ-capacity of C₅ (Problem 1(ii)) and the general Problem 2 remain open."
category: zero-error
posed_by: Sihuang Hu, Ofer Shayevitz
posed_year: 2017
tags: [zero-error, broadcast-channel, graph-capacity, rho-capacity, pentagon, shannon-capacity]
lean_module: InfoTheory.Problems.ZeroErrorBroadcastChannel
lean_file: lean/InfoTheory/Problems/ZeroErrorBroadcastChannel.lean
---

> **Statement-fix (2026-11-27).** This entry used to ask whether the zero-error *feedback sum
> capacity* of a general two-receiver broadcast channel is computable by a register machine
> to precision $1/m$. No source poses that question. The cited references (Körner–Orlitsky
> 1998; Shayevitz–Wigger 2013) do not discuss it, and two independent provenance checks and
> a web search found no other source. It was a catalog invention. The entry now asks a
> zero-error broadcast question that the literature states as open: an instance of
> Hu–Shayevitz (2017), Problems 1(ii) and 2.

## Statement

A two-receiver zero-error broadcast channel with private messages is described by a pair of
confusability graphs $(G_1, G_2)$ on the input alphabet. Its zero-error capacity region
$\mathcal{C}(G_1, G_2)$ is the closure of the set of rate pairs
$(\tfrac1n\log M_1, \tfrac1n\log M_2)$ of codes in which receiver $i$ recovers its message
$w_i$ with certainty. Let receiver 1 be noiseless ($G_1 = \overline{K}_m$, the empty graph)
and let receiver 2 have confusability graph $G$. Hu and Shayevitz define the
**ρ-capacity**
$$C_\rho(G) = \sup\{R : (\rho, R) \in \mathcal{C}(\overline{K}_m, G)\}
= \lim_{n\to\infty} \tfrac1n \log \alpha_{2^{\rho n}}(G^{\boxtimes n}),$$
where $\alpha_k$ is the largest number of pairwise non-adjacent disjoint vertex subsets, each
of size at least $k$. $C_\rho(G)$ is concave and non-increasing in $\rho$, and
$C_0(G) = \log \Theta(G)$. The **free-lunch point** $\rho^*(G)$ is the largest $\rho$ with
$C_\rho(G) = C_0(G)$. Up to that point the noiseless receiver gets rate $\rho$ at no cost to
the noisy receiver.

**Question.** For the pentagon $G = C_5$, is $\rho^*(C_5) > 0$? Equivalently, is there a
$\rho > 0$ such that $(\rho, \tfrac12 \log_2 5) \in \mathcal{C}(\overline{K}_5, C_5)$? Here
$\tfrac12 \log_2 5 = \log_2 \Theta(C_5)$ by Lovász (1979).

Hu–Shayevitz (2017) state the relevant open problems verbatim:

- "Find the ρ-capacity of the Pentagon $C_5$" (Problem 1(ii));
- "Characterize the free-lunch point $\rho^*(G)$. Specifically, give a necessary and
  sufficient condition for $\rho^*(G) > 0$" (Problem 2).

## Background

Shannon's pentagon code $\{(i, 2i \bmod 5)\}$ achieves $\Theta(C_5) = \sqrt5$, and Lovász's
$\vartheta$ shows this is optimal. In the broadcast setting the question is whether the
optimal $C_5$-codes have enough slack to carry an extra private stream of positive rate to a
second, noiseless receiver. This requires grouping codewords into clusters: codewords with
different $w_2$ must be distinguishable in $C_5^{\boxtimes n}$, while codewords with the
same $w_2$ only need to be distinct. The number of clusters must stay at $5^{n/2 - o(n)}$
while each cluster has size $2^{\rho n}$.

## What is known

- **Shape of $C_\rho$** (Hu–Shayevitz 2017, Prop. 4–5): concave and non-increasing, with
  $\frac{C(G)}{\log m}(\log m - \rho) \le C_\rho(G) \le \min\{C(G), \log m - \rho\}$.
- **Disjoint unions of cliques**: $C_\rho$ is determined exactly (Theorems 2–3), including
  the free-lunch and packing points. For every graph, the packing point is $\log m$ minus
  the entropy of the component sizes (Theorem 10), and $\rho^* = \rho_*$ iff $G = sK_n$
  (Theorem 11). A free lunch can also be absent: $K_m$ minus a $K_d$ has $\rho^* = 0$
  (Example 3, from Weinstein 2011).
- **A free lunch can exist**: the pentagon with one extra edge has $\rho^* \ge 1/2$
  (Example 4). For $C_5$ itself, Example 6 gives only bounds. The Lovász-type bound for
  regular graphs (Theorem 4) applies only for $\rho$ in roughly $(0.58, 1.54)$ bits and does
  not decide whether $\rho^*(C_5) > 0$. Of the three $C_5^2$ families listed in Example 6,
  family (i) is not an independent family (its parts $\{3\}\times[5]$ and $\{4\}\times[5]$ are
  adjacent). Fig. 1 there does not appear to use it. Families (ii) and (iii) are valid, and
  (iii) is an $n = 2$ code with $(M_1, M_2) = (2, 4)$ (audit, Claim 6).
- Single-letter: $\alpha_2(C_5) = 1$ (Example 1). Two letters, exact by integer programming:
  $\alpha_k(C_5^2) = 5, 4, 2, 2, 2, 2, 1$ for $k = 1, \dots, 7$ (audit, Claim 6).
- **Exact tradeoff for product clusters (2026-12-03, unrefereed):** The support function at weight $\lambda\ge 0$ on the noiseless rate is $\log_2\max\{\sqrt5,1+2^\lambda,5^\lambda\}$. The region is the same when each cluster is a union of subexponentially many rectangles. Hu–Shayevitz's Example 1 and Shannon's code also give an unrestricted lower bound on the right derivative at zero of $-\log_2(\sqrt5-1)$. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/zero-error-broadcast-channel/2026-12-03-codex-attack-zero-error-bc.md).
- **Beyond $C_5$ (2026-12-06, unrefereed; Lean-verified core).** The pentagon argument extends to
  any graph with a *separating* optimal orthonormal representation. Such a representation has
  unit vectors, orthogonal on non-edges, with $|\langle u_a,u_b\rangle|\le\beta<1$ for
  $a\ne b$ and handle overlaps $\ge\sigma$. For these graphs
  $C_\rho(G)\le\log\sigma^{-2}-\mu(\rho)$ with $\mu>0$ for every $\rho>0$, so
  $\rho^*(G)=0$ when $\sigma^{-2}=\Theta(G)$
  (`lean/InfoTheory/PaperProofs/ZeroErrorBroadcastFreeLunch.lean`). Consequences:
  - For $k$-regular $G$ with $\Theta(G)$ equal to the Hoffman ratio bound, $\rho^*(G)>0$ iff
    $G$ is a disjoint union of equal cliques. This covers Paley graphs, Kneser graphs,
    Petersen, Hamming graphs, hypercubes, regular bipartite graphs and $K_{t\times r}$.
  - When $\alpha=\bar\chi$, a "swap" (two maximum independent sets differing in exactly one
    vertex) gives $\rho^*\ge1/\alpha$. Minimum clique partitions that separate every edge
    give $\rho^*=0$ (Lean).
  - These certificates classify all 1202 graphs on $\le7$ vertices with $\alpha=\bar\chi$:
    762 positive, 440 zero. One of the zero cases needs an exact $I+A/2-J/3\succeq0$
    certificate.
  - Conjecture: for $\alpha=\bar\chi$, $\rho^*(G)>0$ iff a swap exists.
  - If $\Theta=\vartheta$ and $\rho^*>0$, some edge is "rigid": $u_a=u_b$ in every optimal
    representation.

  [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/zero-error-broadcast-channel/2026-12-06-claude-opus-5-5-general-no-free-lunch.md).
  A referee found a non-perfect 9-vertex graph $G_0$ ($\alpha=\bar\chi=4$, no swap, rigid pair)
  for which $\rho^*$ is still undecided.
- **Perfect graphs (2026-12-06, unrefereed).** For perfect $G$, the conjecture "ρ* > 0 iff a
  swap exists" holds in the following cases:
  - bipartite $G$: $\rho^*>0$ iff some edge lies in every maximum matching;
  - complements of bipartite graphs: $\rho^*=0$ iff $G=K_m-M$ for a nonempty matching $M$
    (Lean: `PaperProofs/ZeroErrorBroadcastCoBipartite.lean`);
  - chordal $G$;
  - every perfect graph on $\le8$ vertices, and every perfect graph on 9 vertices with
    $\alpha\le3$ (exhaustive).

  The attempt reduced the remaining perfect case to a polyhedral statement ("Conjecture P"): if
  the span of the differences $\chi_S-\chi_T$ of maximum stable sets contains some $e_a-e_b$,
  must some difference have only two nonzero entries?
  [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/zero-error-broadcast-channel/2026-12-06-claude-opus-5-5-perfect-dichotomy.md).
- **Conjecture P is false; a split-letter converse (2026-12-06, unrefereed).** Counterexample:
  the perfect 10-vertex graph $\overline{L(K_{3,3}-u_1w_1+u_1p+qw_1)}$.
  - It has no swap, but its edge $\{u_1p,qw_1\}$ is split by no minimum clique partition.
  - Every optimal orthonormal representation identifies the two letters.
  - The finite facts are Lean-checked in `PaperProofs/ZeroErrorBroadcastSplitLetter.lean`.

  The complements of line graphs of bipartite graphs with a two-edge boundary give an infinite
  family, which includes an 18-vertex regular graph. A new converse still gives $\rho^*=0$ for
  the 10-vertex graph. It pulls back the Hoffman representation of $K_3\times K_3$ and adds a
  Kraft-type bound for codes whose clusters vary only on the split letter. This is consistent
  with the perfect-graph dichotomy conjecture, which remains open.
  [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/zero-error-broadcast-channel/2026-12-06-claude-opus-5-5-split-letter.md).
- No published work settles $\rho^*(C_5)$ (searched 2026-11-27 and 2026-11-28). Semantic
  Scholar lists three papers citing Hu–Shayevitz. OpenCitations adds a fourth:
  Charpenay–Le Treust–Roumy, IEEE T-IT 2026, arXiv:2407.02281. All four cite it only in
  passing.
- **Resolved here (2026-11-28): $\rho^*(C_5) = 0$, so the `Statement` is false.** See
  `attempts/zero-error-broadcast-channel/2026-11-28-claude-opus-5-5-no-free-lunch.md`, with
  a verified Lean disproof in `lean/InfoTheory/Solutions/ZeroErrorBroadcastChannel.lean`.
  The proof is Hu–Shayevitz's Lovász-type argument with one counting step sharpened. The
  pairs inside clusters are counted per codeword ($N r^i\binom ni$) instead of over the whole
  graph ($m^n r^i\binom ni$). Every zero-error code satisfies
  $M_1M_2 \le 5^{n/2}(1+(M_1-1)g)$ with $g = (\sqrt5-1)/2$, and for all $P \ge 1$, $t > 0$,
  also $M_1M_2 \le 5^{n/2}(M_1t + (1+5g^P)^n/t^{P-1})$. Together these give
  $C_\rho(C_5) < \tfrac12\log_2 5$ for every $\rho > 0$. Quantitatively (`[sketch]`), the upper
  bound is $C_\rho(C_5) \le \tfrac12\log_2 5 - q\log_2\varphi$, where $h(q) + q = \rho$ and
  $\varphi = (1+\sqrt5)/2$. This holds up to $\rho = 1.5447$, beyond which the bound is
  $\log_2 5 - \rho$. The gap below $\tfrac12\log_2 5$ is $\Theta(\rho/\log(1/\rho))$, and the
  bound beats Theorem 4 on all of Theorem 4's range. The best lower bound near $0$ that we
  know of comes from time sharing between Shannon's code and Example 6(iii):
  $C_\rho(C_5) \ge \tfrac12\log_2 5 - (\log_2 5 - 2)\rho$ on $[0, \tfrac12]$. So the right
  derivative at $0$ lies in $[-0.322, 0]$. An independent audit
  (`2026-11-28-claude-opus-5-5-disproof-audit.md`) checked the following. The frozen
  `Statement` is equivalent to $\rho^*(C_5) > 0$ under Hu–Shayevitz's definitions: private
  messages, closure, $\lim = \sup$, rounding of $2^{\rho n}$. The sharpened count is valid.
  The bound is consistent with every known construction. The exact $C_\rho(C_5)$
  (Problem 1(ii)) and a characterization of $\rho^*(G) > 0$ (Problem 2) remain open. A second
  independent audit (`2026-12-01-claude-opus-5-5-audit.md`) re-ran the Lean check, re-derived the
  argument and reproduced the numerics; the attempt is now marked `verified`. The result is new as
  far as we know. It has not been human-reviewed, and all reviews so far are by the same model
  family.

## Formal statement (Lean)

`InfoTheory.Problems.ZeroErrorBroadcastChannel.Statement` imports only `InfoTheory.Core`:

- `Distinguishable n x y := x ≠ y ∧ ¬ (strongPower (cycleGraph 5) n).Adj x y`. Two words of
  `ZMod 5` letters can never produce a common output at the $C_5$ receiver.
- `IsPentagonBroadcastCode n M₁ M₂ enc`, for `enc : Fin M₁ → Fin M₂ → (Fin n → ZMod 5)`:
  equal codewords force equal `w₁` (noiseless receiver), and codewords with different `w₂`
  are `Distinguishable`.
- `InPentagonRegion R₁ R₂`: for every `δ > 0` there is a code with `0 < n`, `0 < M₁`,
  `0 < M₂`, `(R₁ - δ) n ≤ log₂ M₁` and `(R₂ - δ) n ≤ log₂ M₂`. This is the closed region
  $\mathcal{C}(\overline K_5, C_5)$, written without `sSup` or limits. The nonempty message
  sets rule out vacuous codes.
- `Statement := ∃ ρ : ℝ, 0 < ρ ∧ InPentagonRegion ρ (log2 5 / 2)`.

**Certificate** (`lean/InfoTheory/Known/Certificates/ZeroErrorBroadcastChannel.lean`):

- At `ρ = 0` the condition holds, by Shannon's `(2, 1, 5)` code (`decide`). The question is
  therefore exactly whether $\rho^* > 0$.
- The corner `(log₂ 5, 0)` is achievable.
- Every code has `M₂ ≤ α(C₅^{⊠n}) ≤ √5ⁿ`, so every point of the region has
  `R₂ ≤ ½ log₂ 5`. The $C_5$ receiver alone sees exactly the single-user problem.
- Every code has `M₁ M₂ ≤ 5ⁿ`, so any witness has `ρ ≤ ½ log₂ 5`.

**Solution** (`lean/InfoTheory/Solutions/ZeroErrorBroadcastChannel.lean`):
`theorem disproof : ¬ Statement`. `python3 scripts/verify_proof.py --verify
zero-error-broadcast-channel` passes all three gates (build, `leanchecker`, `CheckSolution`),
with axioms `propext`, `Classical.choice`, `Quot.sound` only. The file imports only the frozen
problem module and Mathlib. It realizes the umbrella by explicit vectors in $\mathbb R^3$, so
the proof needs no trigonometry.

## References

- S. Hu and O. Shayevitz, "The ρ-capacity of a graph," *IEEE Trans. Inf. Theory* 63(4),
  2017; arXiv:1607.07263.
- C. E. Shannon, "The zero error capacity of a noisy channel," *IRE Trans. Inf. Theory*, 1956.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25(1), 1979.
- J. Körner and A. Orlitsky, "Zero-error information theory," *IEEE Trans. Inf. Theory*
  44(6), 1998.
- L. Gargano, J. Körner and U. Vaccaro, "Capacities: from information theory to extremal set
  theory," *J. Combin. Theory Ser. A* 68, 1994.
- Q. Cao, Z. Wu, G. Niu and Y. Geng, "Zero-error capacity of broadcast channels with two
  binary outputs," *Proc. IEEE ITW*, 2024.
