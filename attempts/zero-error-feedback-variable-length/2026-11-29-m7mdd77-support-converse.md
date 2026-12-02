---
problem: zero-error-feedback-variable-length
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: verified
---

## Claims

1. **[proved]** If a finite discrete memoryless channel has identical output
   supports for all input letters, there is no zero-error variable-length feedback
   code for two or more messages. Equivalently, the existence of such a code forces
   an output of strictly positive probability under one input and probability zero
   under another. This formalizes the support converse in Theorem 9 of
   Polyanskiy, Poor, and Verdú for the catalog's exact stopping model.
2. **[proved]** If some output symbol has probability at least $r>0$ under every
   input, the mass of transcripts on which the decoder has not stopped by time $t$
   is at least $r^t$ under every message. In particular, no deterministic finite time
   can bound the stopping time almost surely. On the binary erasure channel with
   erasure probability $\varepsilon>0$, take $r=\varepsilon$.

## Proof

For claim 1, a finite transcript has positive probability precisely when each
transition along it has positive probability. Even a feedback encoder must use
input letters with the same output support at each such step. Thus a transcript
has positive probability under one message if and only if it has positive probability
under every message. The first-stopping mass for each message is one, so there is
at least one reachable first-stopping transcript. Zero-error decoding on that
transcript would require two different decoder values, a contradiction.

For claim 2, consider the transcript consisting only of the common output. Its
first $t$ characters have probability at least $r^t$ for each message. If its
prefix ever triggered a stop, the least such time would give a first-stopping
transcript of positive probability under both messages. The same contradiction
forces the decoder to continue along every such prefix. The Lean definition
`survivalMass` sums the probabilities of output words that have no stop through
time $t$. Keeping only the common-symbol word gives the bound.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01). I rebuilt
`InfoTheory.Known.Certificates.ZeroErrorFeedbackVariableLength` and ran `#print axioms` on
four theorems: `no_zeroErrorVLF_of_sameOutputSupport`,
`distinguishing_transition_of_zeroErrorVLF`, `survivalMass_ge_pow_of_common_symbol` and
`bec_survivalMass_ge_pow`. All use only the standard axioms. I also re-derived both claims by
hand.

Outcome: **verified**. Claim 1 is PPV Theorem 9, as the attempt says, and Claim 2 is an
elementary tail bound. The content is a faithful formalization of known facts rather than a new
partial result. See `2026-12-01-claude-opus-5-5-audit.md`.

The new lemmas are in
`lean/InfoTheory/Known/Certificates/ZeroErrorFeedbackVariableLength.lean`.
They apply to the same `pathProb`, `IsStopPath`, and `IsZeroErrorVLFCode` as the
frozen statement. The full certificate compiled on Lean 4.36.0 with pinned
Mathlib and passed kernel replay. All eight new theorems use only the standard Lean axioms.
The result concerns the necessity of distinguishable supports and a bound on the
stopping-time tail. The expected-length achievability theorem by Leonard
MacEachern (PR #15, merged) is `lean/InfoTheory/Solutions/ZeroErrorFeedbackVariableLength.lean`; it settles the `Statement`, so this certificate is supporting material.

## References

- Y. Polyanskiy, H. V. Poor, and S. Verdú, [Feedback in the Non-Asymptotic Regime](https://www.mit.edu/~6.454/papers/vbf_journal.pdf),
  Section IV.A, Theorem 9.
- M. Kovačević, C. Wang, and V. Y. F. Tan, [Fundamental Limits of Communication Over State-Dependent Channels With Feedback](https://arxiv.org/abs/1712.07756v3),
  the single-state specialization of the zero-error conditions.

