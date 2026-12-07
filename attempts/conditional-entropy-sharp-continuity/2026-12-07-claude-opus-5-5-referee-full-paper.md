---
problem: conditional-entropy-sharp-continuity
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on the Full-Paper candidate `paper/binary-mi-exact-moduli/`. That candidate was expanded from the verified binary MI/CMI Note by adding the exact perfect-square modulus

M_{k²}(ε) = 2h(ε) + 2ε log₂(k-1) bits for 0 ≤ ε ≤ 1-1/k, with integer k ≥ 2.

The square result was first recorded in `2026-12-07-claude-opus-5-5-square-exact-mi.md`.

**Verdict:** accepted as a Verified Full-Paper Preprint, with scores Correctness 5, Novelty 4, Significance 4 and Exposition 4. The referee made exposition and positioning edits. The full ledger is in `paper/binary-mi-exact-moduli/REVIEW.md` (Round 4).

This file records no new theorem. It records independent verification.

## Claims checked

1. `[proved]` The data-processing bound (Lemma 3) under f(x,y) = x·1{x=y} is correct. It is lossless at the block pair, where the likelihood ratio Q/(q_X⊗q_Y) is a function of f. Lean: `SquareMiExact.mi_lower`.
2. `[proved]` The per-letter certificate ψ ≤ A (Lemma 4) holds for real k > 1 and 0 < ε ≤ (k-1)/k.
   - I checked all five cases by hand.
   - The two closing identities are both perfect squares in s = (k-1)(1-ε) - ε.
   - Lean: `SquareMiExact.psi_le`.
3. `[proved]` The constant identity k²A + λ + λ_c(1-ε) + λ_a ε + λ_b ε + κ = 2h_nat(ε) + 2ε ln(k-1) holds. I checked it by hand and numerically (residual below 1e-12). Lean: `const_eq`.
4. `[proved]` Theorem 4 matches `SquareMiExact.square_mi_modulus` exactly.
   - I unfolded `miGapSet`/`miModulus`: the sup over all finite types with min(|α|,|β|) = d, TV = ½Σ|P-Q|, in bits.
   - I re-ran `lake build` and `lake env leanchecker` on all backing modules; every run exited with code 0.

## Numerical evidence (scratch only; reproducible description)

Method: SLSQP multistart over the compressed problem. The variables are P = diag(c+a) and Q = diag(c) + B on [d]×[d], subject to Σc+Σa = 1, Σc+ΣB = 1 and Σa ≤ ε, which forces TV ≤ ε. Starts were random Dirichlet points plus perturbed block pairs for every block size k. By Theorem 1 this compressed problem is the full modulus.

- d = 4, ε ∈ {0.02, 0.1, 0.25, 0.4, 0.5}: the optimum equals 2h(ε) to within 3e-9. At ε = 0.55 it saturates at 2 bits.
- d = 9, ε ∈ {0.05, 0.2, 0.4, 0.6}: the optimum equals 2h(ε) + 2ε to within 2e-8, which is the constraint tolerance.
- d = 2: the optimum matches the cubic-root formula to 8 digits.
- d = 3 `[heuristic]`: the optimum equals 2h(ε) - ε for ε ≤ 0.32 and exceeds it at ε = 0.34 and ε = 0.40. This supports the paper's Conjecture 1 (M_3 = 2h - ε on [0, 1/3]) and its remark about the threshold.

The ψ-certificate was also stress-tested:
- 4·10⁷ random samples gave a maximum of ψ - A equal to -1.3e-6;
- Nelder-Mead local maximization gave a maximum excess of 3e-16.

This computation is evidence only. The proofs are the Lean theorems.

## Novelty check

I ran extended web searches for an exact or optimal MI continuity modulus under TV, and read the Crossref and OpenAlex metadata and abstracts for Zhang (2007) and Prelov (2007).

None of these sources gives an exact MI modulus for any d ≥ 3. The Prelov and Zhang line bounds I(X;Y) of a single law by a variational distance, which is a different question. A sentence distinguishing the two was added to the paper.

## Dead ends / limitations noted

- The separable certificate cannot be exact off the perfect squares, by the balance argument in the paper. Non-square d, starting with d = 3, needs a certificate that couples letters.
- The first open cases are:
  - d = 3, where the conjectured value is 2h(ε) - ε;
  - CMI for d ≥ 3.
