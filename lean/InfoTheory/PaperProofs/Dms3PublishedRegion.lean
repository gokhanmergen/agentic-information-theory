import InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers
import InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport.NEUpperBound
import InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport.Achievability

/-!
# The DMS3 witness also lies outside the *published* Nair–El Gamal Proposition 5 region

The frozen region `nairElGamalInnerBound` encodes the inner bound in the form of
arXiv 0712.3327v2, eq. (14) (identical to the ISIT 2008 version, Prop. 5). The journal version
(C. Nair and A. El Gamal, IEEE Trans. Inf. Theory 55(10), 2009, Prop. 5, eq. (18)) states a
different inequality list: it drops `R₁ ≤ I(X;Y₁|V₂) + I(X;Y₁|V₃)` and `R₁ ≤ I(X;Y₁|U)` and adds

  `2R₀ + 2R₁ ≤ I(V₂;Y₂) + I(V₃;Y₃) + I(X;Y₁|U) + I(X;Y₁|V₂,V₃) − I(V₂;V₃|U)`.

This file defines that published region (`nairElGamalPublishedRegion`) and proves, on the same
Erasure–Blackwell channel `W_eb` used in `Solutions/DegradedMessageSetsBcThreeReceivers.lean`:

| result | Lean |
|---|---|
| `(4/3) R₀ + R₁ ≤ 1.55325` on the published region | `published_linear_ub` |
| the achievable witness `(0.2545, 1.2144)` is outside it | `witness_not_mem_published` |
| capacity ≠ published region | `capacity_ne_published` |
| frozen (preprint) region ⊆ published region, for every channel | `frozen_subset_published` |

The converse `unclosed_nairElGamal_linear_ub` (from `NEUpperBound.lean`) uses only the
`2R₀ + R₁` inequality and the first `2R₀ + 2R₁` inequality, both of which appear verbatim in the
published list, so it applies unchanged.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.DegradedMessageSetsBcThreeReceivers
open InfoTheory.Solutions.DegradedMessageSetsBcThreeReceiversSupport

namespace InfoTheory.PaperProofs.Dms3PublishedRegion

/-- Nair–El Gamal inner bound in the form *published* in IEEE Trans. Inf. Theory 55(10), 2009,
    Prop. 5, eq. (18), closed.

    Encoding mirrors `nairElGamalInnerBound` exactly (same `J`, same auxiliary alphabet
    `Fin k₁ × Fin k₂ × Fin k₃ × X` for `(U₁, U₂, U₃, X)`, same mutual-information projections,
    same `0 ≤ R₀, 0 ≤ R₁`, same `closure`). The satellites are `V₂ = (U₁, U₂)`, `V₃ = (U₁, U₃)`
    and the cloud center is `U = U₁`, so the Markov chains `U → V₂ → (V₃, X)` and
    `U → V₃ → (V₂, X)` of Prop. 5 hold automatically, and every law satisfying them arises this
    way. The Markov condition is therefore not dropped: it is built into the parametrisation,
    exactly as in the frozen region. The six published constraints are
    `R₀ ≤ min{I(V₂;Y₂), I(V₃;Y₃)}`,
    `2R₀ ≤ I(V₂;Y₂) + I(V₃;Y₃) − I(V₂;V₃|U)`,
    `R₀ + R₁ ≤ min{I(X;Y₁), I(V₂;Y₂) + I(X;Y₁|V₂), I(V₃;Y₃) + I(X;Y₁|V₃)}`,
    `2R₀ + R₁ ≤ I(V₂;Y₂) + I(V₃;Y₃) + I(X;Y₁|V₂,V₃) − I(V₂;V₃|U)`,
    `2R₀ + 2R₁ ≤ I(V₂;Y₂) + I(X;Y₁|V₂) + I(V₃;Y₃) + I(X;Y₁|V₃) − I(V₂;V₃|U)`,
    `2R₀ + 2R₁ ≤ I(V₂;Y₂) + I(V₃;Y₃) + I(X;Y₁|U) + I(X;Y₁|V₂,V₃) − I(V₂;V₃|U)`. -/
def nairElGamalPublishedRegion {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) : Set (ℝ × ℝ) :=
  closure { r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ (k₁ k₂ k₃ : ℕ) (P : ProbDist (Fin k₁ × Fin k₂ × Fin k₃ × X)),
      let J : ProbDist ((Fin k₁ × Fin k₂ × Fin k₃ × X) × (Y₁ × Y₂ × Y₃)) :=
        { pmf := fun z => P.pmf z.1 * W.trans z.1.2.2.2 z.2
          nonneg := fun z => mul_nonneg (P.nonneg z.1) (W.nonneg z.1.2.2.2 z.2)
          sum_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one] }
      let IV2Y2 := mutualInfo (J.map (fun z => ((z.1.1, z.1.2.1), z.2.2.1)))
      let IV3Y3 := mutualInfo (J.map (fun z => ((z.1.1, z.1.2.2.1), z.2.2.2)))
      let IV2V3gU1 := condMutualInfo (P.map (fun t => ((t.1, t.2.1), (t.1, t.2.2.1), t.1)))
      let IXY1gV2 := condMutualInfo (J.map (fun z => (z.1.2.2.2, z.2.1, (z.1.1, z.1.2.1))))
      let IXY1gV3 := condMutualInfo (J.map (fun z => (z.1.2.2.2, z.2.1, (z.1.1, z.1.2.2.1))))
      let IXY1gU1 := condMutualInfo (J.map (fun z => (z.1.2.2.2, z.2.1, z.1.1)))
      let IXY1gV23 := condMutualInfo
        (J.map (fun z => (z.1.2.2.2, z.2.1, (z.1.1, z.1.2.1, z.1.2.2.1))))
      let IXY1 := mutualInfo (J.map (fun z => (z.1.2.2.2, z.2.1)))
      r.1 ≤ IV2Y2 ∧ r.1 ≤ IV3Y3 ∧
      2 * r.1 ≤ IV2Y2 + IV3Y3 - IV2V3gU1 ∧
      r.1 + r.2 ≤ IXY1 ∧
      r.1 + r.2 ≤ IV2Y2 + IXY1gV2 ∧
      r.1 + r.2 ≤ IV3Y3 + IXY1gV3 ∧
      2 * r.1 + r.2 ≤ IV2Y2 + IV3Y3 + IXY1gV23 - IV2V3gU1 ∧
      2 * r.1 + 2 * r.2 ≤ IV2Y2 + IXY1gV2 + IV3Y3 + IXY1gV3 - IV2V3gU1 ∧
      2 * r.1 + 2 * r.2 ≤ IV2Y2 + IV3Y3 + IXY1gU1 + IXY1gV23 - IV2V3gU1 }

/-- The preprint (frozen) region is contained in the published region, for every channel:
    every published constraint is a frozen constraint, except the new `2R₀ + 2R₁` bound, which
    is the sum of the frozen `2R₀ + R₁` bound and the frozen `R₁ ≤ I(X;Y₁|U)`. -/
theorem frozen_subset_published {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) :
    nairElGamalInnerBound W ⊆ nairElGamalPublishedRegion W := by
  refine closure_mono ?_
  rintro r ⟨h0, h1, k₁, k₂, k₃, P, ha, hb, hc, _hd, he, hf, hg, hh, hi, hj⟩
  exact ⟨h0, h1, k₁, k₂, k₃, P, ha, hb, hc, hf, hg, hh, hi, hj, by linarith⟩

/-- Every rate pair in the published Nair–El Gamal region of `W_eb` satisfies
    `(4/3) R₀ + R₁ ≤ 155325 / 100000`. -/
theorem published_linear_ub :
    ∀ r ∈ nairElGamalPublishedRegion W_eb, (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000 := by
  have hclosed : IsClosed { r : ℝ × ℝ | (4 / 3 : ℝ) * r.1 + r.2 ≤ 155325 / 100000 } :=
    isClosed_le ((continuous_const.mul continuous_fst).add continuous_snd) continuous_const
  refine closure_minimal ?_ hclosed
  rintro r ⟨h0, h1, k₁, k₂, k₃, P, _, _, _, _, _, _, hineq9, hineq10, _⟩
  exact unclosed_nairElGamal_linear_ub h0 h1 P hineq9 hineq10

/-- The achievable witness `(R0_wit, R1_wit) = (0.2545, 1.2144)` lies outside the published
    region: `(4/3) R0_wit + R1_wit = 46612/30000 ≈ 1.553733 > 1.55325`. -/
theorem witness_not_mem_published : (R0_wit, R1_wit) ∉ nairElGamalPublishedRegion W_eb := by
  intro hmem
  have hub := published_linear_ub (R0_wit, R1_wit) hmem
  have hval := witness_objective_val
  dsimp only at hub
  linarith

/-- On the Erasure–Blackwell channel `W_eb`, the capacity region differs from the published
    Nair–El Gamal Proposition 5 region (it strictly contains a point outside it). -/
theorem capacity_ne_published : dms3CapacityRegion W_eb ≠ nairElGamalPublishedRegion W_eb := by
  intro heq
  have hmem : (R0_wit, R1_wit) ∈ dms3CapacityRegion W_eb := subset_closure witness_achievable
  rw [heq] at hmem
  exact witness_not_mem_published hmem

end InfoTheory.PaperProofs.Dms3PublishedRegion

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.Dms3PublishedRegion.frozen_subset_published,
      ``InfoTheory.PaperProofs.Dms3PublishedRegion.published_linear_ub,
      ``InfoTheory.PaperProofs.Dms3PublishedRegion.witness_not_mem_published,
      ``InfoTheory.PaperProofs.Dms3PublishedRegion.capacity_ne_published] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
