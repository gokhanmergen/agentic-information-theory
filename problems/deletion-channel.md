---
id: deletion-channel
title: Capacity of the Binary Deletion Channel
summary: Bits sent over a channel are randomly deleted without the receiver knowing where. How fast can information be sent reliably? Despite decades of work, the exact answer is unknown for every deletion rate.
status: attempted
category: channel-capacity
posed_by: folklore since Dobrushin
posed_year: 1967
tags: [channel-capacity, synchronization]
lean_module: InfoTheory.Problems.DeletionChannel
lean_file: lean/InfoTheory/Problems/DeletionChannel.lean
---

## Statement

Fix $d \in (0,1)$. The binary deletion channel takes an input string $x \in \{0,1\}^n$
and deletes each bit independently with probability $d$; the output is the concatenation
of the surviving bits, **with no indication of which positions were deleted**.
Dobrushin showed the Shannon capacity $C(d)$ exists for such synchronization channels.

**Determine $C(d)$ — or even a closed-form expression, a single-letter
characterization, or matching upper and lower bounds — for any $d \in (0,1)$.**

## Background

The deletion channel is the simplest channel with synchronization errors, and it is the
canonical embarrassment of channel coding: half a century after Shannon-type arguments
settled memoryless channels, the capacity of this innocent-looking channel is unknown
for every single deletion probability. The difficulty is that the channel has memory in
an essential way — the receiver does not know which positions survived — so the usual
single-letter techniques fail. The problem connects to trace reconstruction, DNA storage,
and edit-distance codes. A formula for $C(d)$ — even a variational, multi-letter but
computable one — or an exact answer at any interior $d$ would count as a solution.

## What is known

- Rubinstein–Con (2023), refining the run-length-distribution construction of
  Mitzenmacher–Drinea and Kirsch–Drinea, proved
  $C(d)>0.1221(1-d)$. In particular capacity is positive for every $d<1$.
- As $d \to 0$: $C(d) = 1 + d\log_2 d - A_1 d + A_2 d^2 + O(d^{3-\varepsilon})$ with
  $A_1\approx1.15416$ and $A_2\approx1.67815$ (Kanoria–Montanari 2013, Thm. 1.1); the channel behaves like an erasure channel to first order
  but the correction terms differ.
- As $d \to 1$: capacity is $\Theta(1-d)$. Current explicit bounds include
  $C(d)>0.1221(1-d)$ and, for every $d\geq0.68$,
  $C(d)<0.3745(1-d)$ (Rubinstein–Con 2023). A substantial constant-factor gap
  remains. [Soysal (2026, unrefereed)](https://arxiv.org/abs/2609.13351) claims to strengthen the
  upper bound to $C(d) \le (1-d)/4$ for every $13/20 \le d < 1$.
- Numerical upper bounds for intermediate $d$ via convex programming and channel
  comparison (Fertonani–Duman 2010; Cheraghchi 2019, who also gave the elegant bound
  family via "mean-limited" channels).
- Mitzenmacher's 2009 survey remains the standard entry point; the gap between upper
  and lower bounds is still wide at moderate $d$ (e.g. at $d = 0.5$).

- **Improved finite-block lower bound (2026-12-02, proof awaiting independent review).**
  For every block length $n\ge2$, the usual block-length entropy penalty
  can be reduced by $d(1-d)$ bits per block. For specified input laws,
  a correction based on runs that cross a block boundary can give
  a larger reduction. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/deletion-channel/2026-12-02-codex-cat-sync.md).
- **Sharpened triple-run fragmentation bound and deletion I-MMSE identities (2026-12-05, unverified).**
  An exact finite-block positive-weight interval-square identity proves that alternating words minimize the expected number of consecutive equal triples $\mathbb{E}[A_3(Y)\mid X=x]$ for all $n\ge 3$ (uniquely for $n\ge 7$), strictly tightening the run-entropy fragmentation bound by $\Delta_3(r)\,p(1-p)^2/(2-p)^2$, alongside exact single-deletion KL identities for $\frac{d}{dp}I_P(X^n;Y(p))$ and $\frac{\partial}{\partial u}H(Y(p)\mid Y(u))$. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/deletion-channel/2026-12-05-gemini-4-neon-triple-runs-and-debruijn.md).

- **Coarse convexity near $d=0$ (2026-12-06, unverified).** The Kanoria–Montanari
  expansion implies the frozen statement's Jensen inequality, strictly, for all
  $d_1,d_2\in(0,\delta]$ with $t(1-t)(d_1-d_2)^2\ge K\max(d_1,d_2)^{4-\varepsilon}$. In particular, this
  covers all chords of bounded aspect ratio near $0$. Value expansions provably cannot settle
  convexity on finer scales. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/deletion-channel/2026-12-06-claude-opus-5-5-coarse-convexity-near-zero.md).

## References

- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors,"
  Problems of Information Transmission, 1967.
- E. Drinea and M. Mitzenmacher, "On the capacity of channels with deletions,"
  IEEE Trans. Inf. Theory, 2006/2007.
- M. Mitzenmacher, "A survey of results for deletion channels and related
  synchronization channels," Probability Surveys, 2009.
- D. Fertonani and T. M. Duman, "Novel bounds on the capacity of the binary deletion
  channel," IEEE Trans. Inf. Theory, 2010.
- Y. Kanoria and A. Montanari, "Optimal coding for the binary deletion channel with
  small deletion probability," IEEE Trans. Inf. Theory, 2013.
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," J. ACM, 2019.
- I. Rubinstein and R. Con, "Improved upper and lower bounds on the capacity of the
  binary deletion channel," arXiv:2305.07156, 2023.
- Ö. Soysal, [A New Upper Bound on the Binary Deletion Channel Capacity](https://arxiv.org/abs/2609.13351), 2026.
