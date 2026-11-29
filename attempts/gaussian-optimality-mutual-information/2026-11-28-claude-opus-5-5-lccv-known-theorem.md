---
problem: gaussian-optimality-mutual-information
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The frozen `Statement` is a direct corollary of a published Gaussian-optimality theorem:
Liu, Courtade, Cuff and Verdú, arXiv:1702.06260v3, Theorem 11 and Corollary 16. This is the
"already a known theorem" defect type. The catalog's claim that the doubling argument fails for
non-commuting noise covariances is wrong. That theorem has no such hypothesis, and its proof is
the doubling argument.

## Approach

We looked for Gaussian-optimality results with covariance constraints that allow several
Gaussian channels with positive weights. We then compared the hypotheses with the frozen Lean
`Statement` term by term.

## Claims

1. **[proved]** (in the cited reference) LCCV, arXiv:1702.06260v3 (draft dated 5 Dec 2017),
   §VI-A, uses the following setup:
   - Fix `M ⪰ 0`, `c₀ ≥ 0`, `c₁, …, c_m > 0`, and Gaussian random transformations `Q_{Y_j|X}`
     (`x ↦ B_j x + w_j`, `w_j` Gaussian).
   - Define `F₀(P_X) = h(X) − Σ_j c_j h(Y_j) − c₀ Tr[M Σ_X]`.
   - Under non-degeneracy (each `Q_{Y_j|X=0}` has invertible covariance), Corollary 16 states
     that for every `Σ ⪰ 0`, `sup_{P_X : Σ_X ⪯ Σ} F₀(P_X)` equals the sup over Gaussian `P_X`.
     The value is finite and, up to translation, uniquely attained by a Gaussian `P_X`.
   - Theorem 11 is the conditional version: the sup over `P_{XU}` with `Σ_{X|U} ⪯ Σ` is attained
     by a Gaussian `X` and a constant `U`.
2. **[proved]** The frozen `Statement` follows from Claim 1.
3. **[sketch]** A Lean proof for `d ≥ 2` is not bounded-effort with the current library. It needs
   the doubling argument, existence of maximizers in `ℝ^d`, and a Gaussian characterization.
   Only the `d = 1` slice is certified, via the EPI.

## Details

**Claim 2.** Fix `d, g₁, g₂, K ≻ 0` and `β ∈ (1, 2)`, as in the Lean statement. Then
`β h(f) − h(f*g₁) − h(f*g₂) = β F₀(P_X)` for the following choices:
- `m = 2`, `Y_j = X + Z_j` with `Z_j ~ g_j`;
- `c_j = 1/β ∈ (1/2, 1)`;
- `c₀ = 0`.

The channels are non-degenerate, because `IsCenteredGaussian` requires a positive-definite
precision matrix, so the covariances are invertible.

Corollary 16 (with `Σ = K`) gives a Gaussian maximizer `X*` with `Σ_{X*} ⪯ K`. Entropy is
translation invariant, so we may centre it. Then `E[X*X*ᵀ] = Σ_{X*} ⪯ K`, which is the Lean
constraint `HasSecondMomentLe`.

Every `f` admissible in Lean has `E[XXᵀ] ⪯ K`, hence `Cov ⪯ K`, so it is feasible for
Corollary 16. LCCV's Convention 1 (all terms finite) matches the Lean hypotheses: finite
entropies of `f`, `f*g₁`, `f*g₂`, and a finite second moment.

So `fStar := N(0, Σ_{X*})` witnesses the existential, and `Statement` holds. The restriction
`β ∈ (1, 2)` plays no role, since any `β > 0` works.

## Verification

- arXiv:1702.06260v3 PDF fetched 2026-11-28 and text-extracted. We read Theorem 11, the
  definition of `F₀` (eq. 167), Theorem 14 and Corollary 16.
- The paper defines a Gaussian random transformation (footnote 8) as `x ↦ Ax + w` with `w`
  Gaussian and independent of `x`.
- Not checked: the journal version. It is believed to be LCCV, "A forward-reverse
  Brascamp–Lieb inequality: entropic duality and Gaussian optimality," *Entropy* 2018, which we
  saw only as a PMC title behind a captcha. The IEEE TIT 64(4):2429–2447 reference in the
  problem file was not verified and may be wrong.

## Dead ends

None. The catalog's "Background" says doubling fails when `g₁, g₂` have non-commuting
covariances. We found no source for this. Here is why doubling works:
- Take two independent copies and set `X_± = (X¹ ± X²)/√2`. Then
  `h(X¹) + h(X²) = h(X₊) + h(X₋ | X₊)`.
- Each negative term satisfies
  `h(X¹+Z¹) + h(X²+Z²) ≥ h(X₊ + Z₊) + h(X₋ + Z₋ | X₊)`.
- This subadditivity is exactly what LCCV's proof uses. It does not depend on the noise
  covariances commuting.

## References

- J. Liu, T. A. Courtade, P. Cuff, S. Verdú, "Information-theoretic perspectives on
  Brascamp–Lieb inequality and its reverse," arXiv:1702.06260v3 (Dec 2017), Theorem 11,
  Theorem 14, Corollary 16.
- Y. Geng, C. Nair, IEEE TIT 60(4), 2014 (the doubling method), as cited in the problem file.
