import InfoTheory.PaperProofs.HolderKlRadiusThreshold
import InfoTheory.PaperProofs.HolderKlRadiusThresholdSupport.Envelope

/-! # Lower envelopes at and below the critical radius (dimension one, β ≤ 2)

Let `w(x) = min(x, 1-x)` be the distance to the boundary of `[0,1]` and
`L₀(β)` the critical radius (`criticalRadius`).

* `0 < β ≤ 1`, `L ≤ L₀ = β+1`: every density of `holderClass 1 β L` satisfies
  `f ≥ (1 - 2^(-β)) w`; if moreover `0 ≤ L < L₀` it has the floor `1 - L/L₀`.
* `1 < β ≤ 2`, `L ≤ L₀ = β(β+1)`: there is `c > 0` with `f ≥ c w²` for every
  density of the class (critical quadratic envelope).
* `1 < β ≤ 2`, `0 ≤ L < L₀`: there is `c > 0` with `f ≥ c w` for every density
  of the class (linear envelope).

The constants are uniform over the class. These are the envelope hypotheses of
the envelope-adapted cover (`f ≥ c w^γ` with `γ ∈ {1, 2}`).
-/

open Set

namespace InfoTheory.PaperProofs.HolderKlRadiusThreshold

open InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-- Distance of a point of the one-dimensional cube to its boundary. -/
noncomputable def boundaryDist (x : UnitCube 1) : ℝ := min (x.1 0) (1 - x.1 0)

theorem profile_orderOneData {α L : ℝ} (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ : IsHolderProfile 1 α L φ) :
    OrderOneData φ (iteratedDerivWithin 1 φ (Icc 0 1)) (L / (α+1)) (α+1) :=
  ⟨hφ.contDiff.continuousOn, hφ.nonneg, fun _ ht => hasDerivAt_profile_one hφ ht,
    fun _ hx _ hy => taylor_order_one hα hφ hx hy⟩

theorem boundaryMass_le_one {q x : ℝ} (hq : 1 ≤ q) (hx : x ∈ Icc (0 : ℝ) 1) :
    boundaryMass q x ≤ 1 := by
  have h := le_one_sub_boundaryMass hq hx
  have h1 : (1/2 : ℝ)^(q-1) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  have h2 : 0 ≤ min x (1 - x) := le_min hx.1 (by linarith [hx.2])
  nlinarith

private theorem holderFraction_of_le_one {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    holderFraction β = β := by
  have := holderOrder_add_fraction' β
  rw [holderOrder_of_le_one hβ hβ1] at this
  simpa using this

private theorem holderFraction_of_le_two {β : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2) :
    holderFraction β + 1 = β := by
  have := holderOrder_add_fraction' β
  rw [holderOrder_of_le_two hβ1 hβ2] at this
  push_cast at this
  linarith

/-- **Linear envelope for `β ≤ 1`.** At and below the critical radius `β+1`,
every density satisfies `f ≥ (1 - 2^(-β)) min(x, 1-x)`. -/
theorem envelope_of_le_one {β L : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hL : L ≤ criticalRadius β) {f : UnitCube 1 → ℝ} (hf : f ∈ holderClass 1 β L)
    (x : UnitCube 1) : (1 - (1/2)^β) * boundaryDist x ≤ f x := by
  obtain ⟨φ, hval, hφ⟩ := exists_profile_of_mem hf
  rw [holderOrder_of_le_one hβ hβ1, holderFraction_of_le_one hβ hβ1] at hφ
  rw [criticalRadius_of_le_one hβ hβ1] at hL
  have hx := unitCube_coord_mem x
  have hm := mass_order_zero hβ hφ hx
  have hmn := boundaryMass_nonneg (q := β+1) hx
  have h2 := le_one_sub_boundaryMass (q := β+1) (by linarith) hx
  rw [show β + 1 - 1 = β by ring] at h2
  have hle : L * (boundaryMass (β+1) (x.1 0) / (β+1)) ≤ boundaryMass (β+1) (x.1 0) := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  rw [hval, boundaryDist]
  linarith

/-- **Floor for `β ≤ 1` below the critical radius.** -/
theorem floor_of_lt_le_one {β L : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hL0 : 0 ≤ L)
    {f : UnitCube 1 → ℝ} (hf : f ∈ holderClass 1 β L) (x : UnitCube 1) :
    1 - L / criticalRadius β ≤ f x := by
  obtain ⟨φ, hval, hφ⟩ := exists_profile_of_mem hf
  rw [holderOrder_of_le_one hβ hβ1, holderFraction_of_le_one hβ hβ1] at hφ
  rw [criticalRadius_of_le_one hβ hβ1]
  have hx := unitCube_coord_mem x
  have hm := mass_order_zero hβ hφ hx
  have hm1 := boundaryMass_le_one (q := β+1) (by linarith) hx
  have hle : L * (boundaryMass (β+1) (x.1 0) / (β+1)) ≤ L / (β+1) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hL0 hm1) (by linarith)
  rw [hval]
  linarith

/-- **Quadratic envelope at the critical radius, `1 < β ≤ 2`.** For every
`L ≤ L₀(β) = β(β+1)` there is `c > 0` such that every density of
`holderClass 1 β L` satisfies `f ≥ c min(x, 1-x)²`. -/
theorem envelope_critical_le_two {β L : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2)
    (hL : L ≤ criticalRadius β) :
    ∃ c > 0, ∀ f ∈ holderClass 1 β L, ∀ x : UnitCube 1, c * boundaryDist x ^ 2 ≤ f x := by
  have hαβ := holderFraction_of_le_two hβ1 hβ2
  set α := holderFraction β
  have hα : 0 < α := by linarith
  obtain ⟨c, hc, henv⟩ := quadratic_envelope_of_data (K := L / (α+1)) (q := α+1) (by linarith)
  refine ⟨c, hc, fun f hf x => ?_⟩
  obtain ⟨φ, hval, hφ⟩ := exists_profile_of_mem hf
  rw [holderOrder_of_le_two hβ1 hβ2] at hφ
  have hL0 : criticalRadius β = (α+1) * (α+2) := by
    rw [criticalRadius_of_le_two hβ1 hβ2, ← hαβ]
    ring
  rw [hL0] at hL
  rw [hval]
  refine henv φ _ (profile_orderOneData hα hφ) (fun y hy => ?_) _ (unitCube_coord_mem x)
  have hm := mass_order_one hα hφ hy
  have h2 := two_mul_le_one_sub_boundaryMass (q := α+2) (by linarith) hy
  have hmn := boundaryMass_nonneg (q := α+2) hy
  have hle : L / (α+1) * (boundaryMass (α+2) y / (α+2)) ≤ boundaryMass (α+2) y := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Linear envelope below the critical radius, `1 < β ≤ 2`.** For every
`0 ≤ L < L₀(β) = β(β+1)` there is `c > 0` such that every density of
`holderClass 1 β L` satisfies `f ≥ c min(x, 1-x)`. -/
theorem envelope_subcritical_le_two {β L : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2) (hL0 : 0 ≤ L)
    (hL : L < criticalRadius β) :
    ∃ c > 0, ∀ f ∈ holderClass 1 β L, ∀ x : UnitCube 1, c * boundaryDist x ≤ f x := by
  have hαβ := holderFraction_of_le_two hβ1 hβ2
  set α := holderFraction β
  have hα : 0 < α := by linarith
  have hpos := criticalRadius_pos (by linarith : 0 < β)
  have hL0' : criticalRadius β = (α+1) * (α+2) := by
    rw [criticalRadius_of_le_two hβ1 hβ2, ← hαβ]
    ring
  set η := 1 - L / criticalRadius β
  have hη : 0 < η := by
    simp only [η]
    rw [sub_pos, div_lt_one hpos]
    exact hL
  obtain ⟨c, hc, henv⟩ := linear_envelope_of_data (K := L / (α+1)) (q := α+1) (η := η)
    (by linarith) hη
  refine ⟨c, hc, fun f hf x => ?_⟩
  obtain ⟨φ, hval, hφ⟩ := exists_profile_of_mem hf
  rw [holderOrder_of_le_two hβ1 hβ2] at hφ
  rw [hval]
  refine henv φ _ (profile_orderOneData hα hφ) (fun y hy => ?_) _ (unitCube_coord_mem x)
  have hm := mass_order_one hα hφ hy
  have hm1 := boundaryMass_le_one (q := α+2) (by linarith) hy
  have hle : L / (α+1) * (boundaryMass (α+2) y / (α+2)) ≤ L / criticalRadius β := by
    rw [div_mul_div_comm, hL0']
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hL0 hm1) (by positivity)
  simp only [η]
  linarith

run_cmd do
  for result in #[``boundaryMass_le_one, ``envelope_of_le_one, ``floor_of_lt_le_one,
      ``envelope_critical_le_two, ``envelope_subcritical_le_two] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlRadiusThreshold
