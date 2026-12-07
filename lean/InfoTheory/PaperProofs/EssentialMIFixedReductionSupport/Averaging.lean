import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Scalar
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Laplace

/-!
# Entropy loss of an iid merge

This combines Laplace averaging and the scalar lower estimate. The loss is
measured in nats and the reference mass may be any positive mean.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private theorem klKernel_normalize {x a : ℝ} (ha : 0 < a) :
    klKernel x a = a * phi (x / a) := by
  unfold klKernel phi
  field_simp [ha.ne']

theorem klKernel_scale (x a : ℝ) {b : ℝ} (hb : 0 < b) :
    klKernel (b * x) (b * a) = b * klKernel x a := by
  unfold klKernel
  rw [mul_div_mul_left _ _ hb.ne']
  ring

private theorem coefficient_identity {r : ℕ} (hr : 1 ≤ r) :
    let k : ℝ := (r + 1 : ℕ)
    k * (1 - k * phi (1 - 1 / k)) = cConst r := by
  dsimp
  push_cast
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h : (1 : ℝ) - 1 / ((r : ℝ) + 1) = r / ((r : ℝ) + 1) := by
    field_simp
    ring
  have hinv : (r : ℝ) / ((r : ℝ) + 1) = (1 + 1 / (r : ℝ))⁻¹ := by
    field_simp
  rw [h, phi]
  have hl : Real.log ((r : ℝ) / ((r : ℝ) + 1)) = - Real.log (1 + 1 / (r : ℝ)) := by
    rw [hinv, Real.log_inv]
  rw [hl]
  unfold cConst
  push_cast
  field_simp
  ring

/-- Averaging `r+1` independent draws has expected KL Jensen loss at most
`cConst r` times the expected scalar KL contribution of one draw. -/
theorem iid_klJensen_gap_le {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hX : ∀ i, 0 ≤ X i)
    {a : ℝ} (ha : 0 < a) (hμ : ∑ i, w i * X i = a) {r : ℕ} (hr : 1 ≤ r) :
    (∑ s : Fin (r + 1) → ι, iidWeight w s *
      ((∑ j, klKernel (X (s j)) a) - klKernel (∑ j, X (s j)) ((r + 1 : ℕ) * a))) ≤
      cConst r * ∑ i, w i * klKernel (X i) a := by
  classical
  let k := r + 1
  let A := ∑ i, w i * klKernel (X i) a
  let Z := fun i => X i / a
  have hk : 0 < (k : ℝ) := by positivity
  have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hZ : ∀ i, 0 ≤ Z i := fun i => div_nonneg (hX i) ha.le
  have hmean : (∑ i, w i * Z i) = 1 := by
    simp only [Z, ← mul_div_assoc, ← Finset.sum_div, hμ, div_self ha.ne']
  have h1 := laplace_averaging w Z hw hw₁ hZ hmean (k := k) (by omega)
  let μ := (k : ℝ) * a
  have hmul : ∑ s : Fin k → ι, iidWeight w s * klKernel (∑ j, X (s j)) μ =
      a * ∑ s : Fin k → ι, iidWeight w s * klKernel (∑ j, Z (s j)) k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hex : a * ∑ j : Fin k, Z (s j) = ∑ j, X (s j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [Z]
      field_simp
    rw [← hex, show μ = a * (k : ℝ) by dsimp [μ]; ring, klKernel_scale _ _ ha]
    ring
  have hmix : ∀ i, (k : ℝ) * (phi (1 - 1 / (k : ℝ)) * phi (Z i)) ≤
      klKernel (Z i + ((k : ℝ) - 1)) k := by
    intro i
    rw [klKernel_normalize hk]
    apply mul_le_mul_of_nonneg_left _ hk.le
    have he : (Z i + ((k : ℝ) - 1)) / (k : ℝ) = 1 + (1 / (k : ℝ)) * (Z i - 1) := by
      field_simp
      ring
    rw [he]
    exact phi_mixing_lower (by positivity) ((div_le_one hk).mpr hk₁) (hZ i)
  have hscaleA : A = a * ∑ i, w i * phi (Z i) := by
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [klKernel_normalize ha]
    unfold Z
    ring
  have h2 : (k : ℝ) * phi (1 - 1 / (k : ℝ)) * (A / a) ≤
      ∑ i, w i * klKernel (Z i + ((k : ℝ) - 1)) k := by
    rw [hscaleA, mul_div_cancel_left₀ _ ha.ne', Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (hmix i) (hw i) using 1
    ring
  have h3 : (k : ℝ) ^ 2 * phi (1 - 1 / (k : ℝ)) * A ≤
      ∑ s : Fin k → ι, iidWeight w s * klKernel (∑ j, X (s j)) μ := by
    rw [hmul]
    have h := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h2 hk.le).trans h1) ha.le
    convert h using 1
    field_simp
  have hbase : ∑ s : Fin k → ι, iidWeight w s * ∑ j, klKernel (X (s j)) a = (k : ℝ) * A := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [sum_iidWeight_mul_coordinate w (fun i => klKernel (X i) a) hw₁]
    simp [A]
  change (∑ s : Fin k → ι, iidWeight w s *
    ((∑ j, klKernel (X (s j)) a) - klKernel (∑ j, X (s j)) μ)) ≤ cConst r * A
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hbase, ← coefficient_identity hr]
  change _ ≤ (k : ℝ) * (1 - (k : ℝ) * phi (1 - 1 / (k : ℝ))) * A
  nlinarith only [h3]

end InfoTheory.PaperProofs.EssentialMIFixedReduction
