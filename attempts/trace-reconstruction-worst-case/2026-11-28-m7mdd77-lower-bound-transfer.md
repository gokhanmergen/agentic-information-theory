---
problem: trace-reconstruction-worst-case
date: 2026-11-28
attempter: m7mdd77
model: gpt-6
type: survey
status: unverified
---

## Summary

The September 2026 preprint *Quantitative lower bounds for trace reconstruction* rules out the catalog's polynomial-sample assertion. The argument uses the paper's one-trace indistinguishability theorem directly, since the catalog defines a separate test for each pair of input words.

## Claims

1. **[proved]** At deletion probability $1/2$, the finite law used by the catalog equals the complete ordinary deletion-trace law in Theorem 1.2 of the cited preprint. For a trace $w$, each mask yielding $w$ has probability $2^{-n}$. The catalog counts these masks by subsequence embeddings and indexes all possible traces once by length and content.
2. **[proved]** For any $C>0$ and nonnegative integer $c$, some length $n\geq1$ has two distinct input strings that cannot be distinguished at average success $2/3$ with any $T\leq Cn^c$ traces. Consequently the frozen polynomial-sample statement is false by the cited literature and the transfer below.
3. **[proved]** At each length $n$ the defining set of positive feasible sample counts is nonempty. A test that checks for a full copy of the first word $x$ has success probability $1-(1-2^{-n})^T$ on $x$ and success probability $1$ on every different word $y$.

For each output length $k$, a choice of $k$ retained positions gives exactly one output word. Summing the embedding counts across all length-$k$ words therefore gives $\binom{n}{k}$. Multiplying by the common mask weight yields the binomial length law, and the binomial theorem gives total mass one. The Lean proof uses Pascal's recurrence for the embedding-count identity, including the empty trace.

## Pairwise transfer

Write $P_x$ for the complete trace law from input $x$. For a decision set $A$, the sum of the two success probabilities is
$$P_x^{\otimes T}(A)+P_y^{\otimes T}(A^c)=1+P_x^{\otimes T}(A)-P_y^{\otimes T}(A).$$
The catalog's requirement of a sum at least $4/3$ implies $\operatorname{TV}(P_x^{\otimes T},P_y^{\otimes T})\geq1/3$.

Tensoring with a probability law preserves the $L^1$ norm. Replacing the $T$ factors one at a time and using the triangle inequality therefore gives
$$\operatorname{TV}(P_x^{\otimes T},P_y^{\otimes T})\leq T\operatorname{TV}(P_x,P_y).$$
Theorem 1.2 states that, at every fixed deletion probability in $(0,1)$, $n^a\min_{x\ne y}\operatorname{TV}(P_x,P_y)\to0$ for every $a>0$. The minimum is attained since there are finitely many pairs and at least one pair at every $n\geq1$. Set $a=\max(1,c)$. For each fixed $C>0$, choose a sufficiently large $n$ with $Cn^c\min_{x\ne y}\operatorname{TV}(P_x,P_y)<1/3$ and take a minimizing pair. Every positive integer $T\leq Cn^c$ fails the catalog's test on that pair. By Claim 3, the natural-number infimum is attained, so it exceeds $Cn^c$ at this length.

## Verification

The argument above transfers a published mathematical lower bound. The upstream Lean comparator states the quantitative theorems with proof holes at the pinned revision. The exact worst-case asymptotic order remains open.

The Lean adapter in `code/TraceReconstructionLowerBound.lean` uses the catalog's frozen statement and positive natural sample counts. Lean 4.36.0 with the catalog's pinned Mathlib checked trace-law normalization, feasibility at every length, the product distance bound, and the transfer to the frozen statement. The sole premise of disproof_of_superpolynomial_one_trace is the paper's superpolynomial one-trace limit expressed on the catalog's alphabet. The axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.

From `lean/`, build `InfoTheory.Problems.TraceReconstructionWorstCase` and `InfoTheory.Known.Channels` with Lake. Then run `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ../attempts/trace-reconstruction-worst-case/code/TraceReconstructionLowerBound.lean`.

## References

- OpenAI, [Quantitative lower bounds for trace reconstruction](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/paper.pdf), September 2026, Theorems 1.1 and 1.2.
- [Upstream Lean comparator](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/ComparatorChallenges/TraceReconstruction.lean).
- [AIM problem 321 literature review](https://github.com/MColbrook/AIM/blob/main/problems/321-polynomial-trace-reconstruction.md), October 2026.
