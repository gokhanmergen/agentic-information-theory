import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianMainGridTheorem

namespace InfoTheory.Solutions.CascadeRateDistortionSideInfo

open InfoTheory.Problems.CascadeRateDistortionSideInfo
open InfoTheory.PaperProofs.CascadeRateDistortion

private theorem achievable_raise_second {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] {P : ProbDist (X × Y)} {d : Distortion X Z}
    {r₁ r₂ r₂' D : ℝ} (hr : r₂ ≤ r₂') (h : IsCascadeAchievable P d r₁ r₂ D) :
    IsCascadeAchievable P d r₁ r₂' D := by
  refine ⟨h.1, h.2.1.trans hr, fun ε hε => ?_⟩
  obtain ⟨N, hN, hcodes⟩ := h.2.2 ε hε
  refine ⟨N, hN, fun n hn => ?_⟩
  let m := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (r₂ + ε))))
  let m' := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (r₂' + ε))))
  have hsize : m ≤ m' := max_le_max_left _ (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) (Nat.cast_nonneg n))))
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by dsimp [m]; positivity)
  let embed : Fin m → Fin m' := Fin.castLE hsize
  have hembed (j : Fin m) : Function.invFun embed (embed j) = j :=
    Function.leftInverse_invFun (Fin.castLE_injective hsize) j
  obtain ⟨f, g, dec, hdist⟩ := hcodes n hn
  refine ⟨f, fun u y => embed (g u y), dec ∘ Function.invFun embed, ?_⟩
  simpa only [Function.comp_apply, hembed] using hdist

/-- The finite quantized-grid separation contradicts tightness of the outer bound. -/
theorem disproof : ¬ Statement := by
  intro h
  obtain ⟨Δ, δ, K, _, _, _, hout, hbad⟩ :=
    cascade_manuscript_theorem_three_unbounded_exists 1 (by norm_num)
  let M := cascadeGaussianMainGridSize Δ
  have hM : 0 < 2 * M + 1 := Nat.succ_pos _
  have hach := h _ _ _ hM hM hM _ _ _ _ _ hout
  exact hbad (achievable_raise_second (le_add_of_nonneg_right zero_le_one) hach)

end InfoTheory.Solutions.CascadeRateDistortionSideInfo

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.CascadeRateDistortionSideInfo.disproof
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
