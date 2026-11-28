---
problem: distributed-hypothesis-testing-exponent
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

An unrefereed preprint claims to settle exactly the binary slice that the frozen `Statement`
asks about. Wen, Gohari and Wigger (arXiv:2608.23465, v1 24 Aug 2026, v3 19 Oct 2026),
Theorem 4.1, gives the exact Stein exponent for every strictly positive pair
`P_{XY}, Q_{XY}` on `{0,1}²` and every `R > 0`. The paper says the exponent is achievable by SHA
coding, in one case through time-sharing of at most two SHA constructions. The frozen Lean
`shaInnerBound` is the time-shared (concavified) SHA exponent. If the theorem is correct,
`dhtOptimalExponent P Q R = shaInnerBound P Q R` for all such pairs, and the `Statement` is true.
The 2026-11-27 audit's remark that "the binary case is still open" is out of date.

## Claims

1. **[proved]** (in the cited preprint; not refereed, and its converse was not re-derived here)
   WGW Theorem 4.1. For every strictly positive pair `P_{XY}, Q_{XY}` on `{0,1}²` and every
   `R > 0`, the exact exponent `E(R)` takes one of three forms, depending on the signs of the log
   odds ratios `log OR(P)` and `log OR(Q)`:
   - **Case (i).** `log OR(Q)` lies between `0` and `log OR(P)`. Then
     `E(R) = sup_{I_P(V;X|Y) ≤ R} min{E₀(P_{V|X}), R − I_P(V;X|Y) + Δ}`.
     Here `Δ = min{D(A‖Q) : A_X = P_X, A_Y = P_Y}`.
   - **Case (ii).** `log OR(P)` lies between `0` and `log OR(Q)`. Then
     `E(R) = sup_{I_P(V;X|Y) ≤ R} E₀(P_{V|X})`.
   - **Case (iii).** `log OR(P) · log OR(Q) < 0`. Then `E(R) = sup_{I_P(V;X) ≤ R} E₀(P_{V|X})`.

   `E₀` is Han's exponent functional. The paper states: "These exponents are achievable by SHA
   coding." For case (ii) it says the exponent can be achieved by subblock time-sharing of at
   most two SHA constructions.
2. **[sketch]** Claim 1 implies the frozen `Statement`:
   - *Upper bound.* WGW's converse gives `E* ≤ E(R)`.
   - *Lower bound.* `E(R) ≤ shaInnerBound`. The Lean SHA bound allows finite convex combinations
     `Σ wᵢ E_SHA⁰(Rᵢ)` with `Σ wᵢ Rᵢ ≤ R`. In case (i), the Lean binning term `term2` is at
     least `Δ + R − I(U;X|Y)`, by data processing on `(U,X,Y) ↦ (X,Y)`.
   - *Achievability.* `shaInnerBound ≤ dhtOptimalExponent`, by SHA achievability plus subblock
     time-sharing.
   - *Exponent definition.* WGW use `E(R) = lim_{ε→0} lim_{n→∞} −(1/n) log p(ε, n, R)` with
     message set `{1, …, 2^{⌊nR⌋}}`. This matches the Lean `sSup` definition, which equals
     `inf_ε liminf_n`, and the Lean `M = max 1 ⌊2^{nR}⌋`.

## Verification

- We fetched the arXiv abstract page (three versions; v3 is 47 KB against 181 KB for v1, a major
  revision) and the v3 HTML.
- We read the introduction's statement of the binary result and the Theorem 4.1 hypotheses
  ("for every strictly positive pair … and every R > 0 … exhaustive classification") as they
  appear in the HTML.
- We did not check the converse proof, the information-projection identity, or the
  "two-telescope" bound.

## Recommendation

Set `formal_status: claimed-resolved`. A Lean proof is far beyond bounded effort: the
`Statement` needs full SHA achievability plus a new converse.

## References

- Z. Wen, A. Gohari, M. Wigger, "Exact rate exponent tradeoff for new classes of distributed
  hypothesis testing problems," arXiv:2608.23465 (v3, 19 Oct 2026), unrefereed.
