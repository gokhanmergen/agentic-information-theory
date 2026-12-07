import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
open scoped Topology

namespace InfoTheory.PaperProofs.TrifferentFourierLP

/-- Ternary entropy, in ternary symbols. -/
noncomputable def ternaryEntropy (b : ℝ) : ℝ :=
  (-(b * Real.log (b / 2)) - (1 - b) * Real.log (1 - b)) / Real.log 3

private lemma entropy_eq_qary (b : ℝ) : ternaryEntropy b = Real.qaryEntropy 3 b / Real.log 3 := by
  by_cases h : b = 0
  · simp [h, ternaryEntropy]
  simp only [ternaryEntropy, Real.qaryEntropy, Real.binEntropy, Real.log_inv, Real.log_div h (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

lemma continuous_ternaryEntropy : Continuous ternaryEntropy := by
  simp_rw [funext entropy_eq_qary]
  exact (Real.qaryEntropy_continuous).div_const _

lemma ternaryEntropy_strictMonoOn : StrictMonoOn ternaryEntropy (Icc 0 (2 / 3)) := by
  intro x hx y hy hxy
  rw [entropy_eq_qary, entropy_eq_qary]
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  apply Real.qaryEntropy_strictMonoOn (q := 3) (by decide) _ _ hxy
  · convert hx using 1 <;> norm_num
  · convert hy using 1 <;> norm_num

/-- The asymptotic spectral value per coordinate at relative radius `b`. -/
noncomputable def ballProfile (b : ℝ) : ℝ :=
  b + 2 * Real.sqrt (2 * (1 - b) * b)

lemma ballProfile_strictMonoOn : StrictMonoOn ballProfile (Icc 0 (2 / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold ballProfile; fun_prop)
  intro b hb
  rw [interior_Icc, mem_Ioo] at hb
  have hp : 0 < 2 * (1 - b) * b := by
    have := hb.1
    have h : 0 < 1 - b := by linarith [hb.2]
    positivity
  have hder : HasDerivAt (fun x : ℝ => 2 * (1 - x) * x) (2 * (1 - 2 * b)) b := by
    convert (((hasDerivAt_const b (2 : ℝ)).mul
        ((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b))).mul (hasDerivAt_id b)) using 1
    · ext x
      simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    · simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      ring
  have hd := (hasDerivAt_id b).add ((hder.sqrt hp.ne').const_mul 2)
  rw [show deriv ballProfile b = _ from hd.deriv]
  have hs := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  change 0 < 1 + 2 * (2 * (1 - 2 * b) / (2 * Real.sqrt (2 * (1 - b) * b)))
  by_cases hlo : b ≤ 1 / 2
  · have h₁ : 0 ≤ 2 * (1 - 2 * b) := by linarith
    positivity
  · have hr : 0 < 2 * (3 * b - 1) * (2 - 3 * b) := by
      have h₁ : 0 < 3 * b - 1 := by linarith
      have h₂ : 0 < 2 - 3 * b := by linarith [hb.2]
      positivity
    have H : 2 * (2 * b - 1) < Real.sqrt (2 * (1 - b) * b) := by
      apply (sq_lt_sq₀ (by linarith) hs.le).mp
      rw [hsq]
      nlinarith
    rw [← mul_div_assoc, one_add_div (by positivity)]
    apply div_pos _ (by positivity)
    nlinarith

/-- The inverse Hamming-ball radius associated with a first-LP distance cutoff. -/
noncomputable def firstLPRadius (δ : ℝ) : ℝ :=
  (2 - δ - 2 * Real.sqrt (2 * δ * (1 - δ))) / 3

/-- The ternary first-LP rate function. -/
noncomputable def M3 (δ : ℝ) : ℝ := ternaryEntropy (firstLPRadius δ)

lemma radius_profile {δ : ℝ} (hδ : δ ∈ Icc 0 (2 / 3)) :
    firstLPRadius δ ∈ Icc 0 (2 / 3) ∧ ballProfile (firstLPRadius δ) = 2 - 3 * δ := by
  let s := Real.sqrt (2 * δ * (1 - δ))
  let b := firstLPRadius δ
  have hp : 0 ≤ 2 * δ * (1 - δ) := by
    have h₁ := hδ.1
    have h₂ : 0 ≤ 1 - δ := by linarith [hδ.2]
    positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 2 * δ * (1 - δ) := Real.sq_sqrt hp
  have hδ₀ : 0 ≤ δ := hδ.1
  have hδ₁ : δ ≤ 2 / 3 := hδ.2
  have hb : b = (2 - δ - 2 * s) / 3 := rfl
  have hsb : 2 * s ≤ 2 - δ := by
    apply (sq_le_sq₀ (by positivity) (by linarith)).mp
    nlinarith [sq_nonneg (2 - 3 * δ)]
  have hb₀ : 0 ≤ b := by linarith
  have hb₁ : b ≤ 2 / 3 := by linarith
  have hright : 0 ≤ (2 - 3 * δ - b) / 2 := by
    by_cases h : δ ≤ 1 / 2
    · linarith
    · have hx : 0 ≤ 2 * (3 * δ - 1) * (2 - 3 * δ) := by
        have h₁ : 0 ≤ 3 * δ - 1 := by linarith
        have h₂ : 0 ≤ 2 - 3 * δ := by linarith
        positivity
      have hy : 4 * δ - 2 ≤ s := by
        apply (sq_le_sq₀ (by linarith) hs).mp
        nlinarith
      linarith
  refine ⟨⟨hb₀, hb₁⟩, ?_⟩
  have hroot : Real.sqrt (2 * (1 - b) * b) = (2 - 3 * δ - b) / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by
      have : 0 ≤ 1 - b := by linarith
      positivity) hright]
    rw [hb]
    nlinarith
  unfold ballProfile
  change b + 2 * Real.sqrt (2 * (1 - b) * b) = _
  linarith

lemma continuous_M3 : Continuous M3 := by
  unfold M3
  exact continuous_ternaryEntropy.comp (by unfold firstLPRadius; fun_prop)

lemma M3_strictAntiOn : StrictAntiOn M3 (Icc 0 (2 / 3)) := by
  intro x hx y hy hxy
  obtain ⟨hxr, hxp⟩ := radius_profile hx
  obtain ⟨hyr, hyp⟩ := radius_profile hy
  apply ternaryEntropy_strictMonoOn hyr hxr
  by_contra! hn
  have h := ballProfile_strictMonoOn.monotoneOn hxr hyr hn
  rw [hxp, hyp] at h
  linarith

@[simp] lemma M3_zero : M3 0 = 1 := by
  have h : firstLPRadius 0 = 2 / 3 := by norm_num [firstLPRadius]
  rw [M3, h, ternaryEntropy]
  have h₃ := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  rw [show (2 / 3 : ℝ) / 2 = 3⁻¹ by norm_num, show 1 - (2 / 3 : ℝ) = 3⁻¹ by norm_num,
    Real.log_inv, div_eq_iff h₃]
  ring

@[simp] lemma M3_two_thirds : M3 (2 / 3) = 0 := by
  have h : Real.sqrt (2 * (2 / 3 : ℝ) * (1 - 2 / 3)) = 2 / 3 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hr : firstLPRadius (2 / 3) = 0 := by unfold firstLPRadius; rw [h]; norm_num
  simp [M3, hr, ternaryEntropy]

/-- Existence and uniqueness of the dense first-LP fixed point in `(0,1/3)`. -/
theorem exists_unique_dense_fixedPoint :
    ∃! R : ℝ, R ∈ Ioo 0 (1 / 3) ∧ R = M3 (2 * R) := by
  let f (x : ℝ) := x - M3 (2 * x)
  have hcont : Continuous f := continuous_id.sub
    (continuous_M3.comp (continuous_const.mul (continuous_id : Continuous (id : ℝ → ℝ))))
  have h₀ : f 0 < 0 := by norm_num [f]
  have h₁ : 0 < f (1 / 3) := by
    change 0 < 1 / 3 - M3 (2 * (1 / 3))
    rw [show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num, M3_two_thirds]
    norm_num
  obtain ⟨R, hR, hzero⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    hcont.continuousOn (show 0 ∈ Icc (f 0) (f (1 / 3)) from ⟨h₀.le, h₁.le⟩)
  have hfix : R = M3 (2 * R) := sub_eq_zero.mp hzero
  have hR' : R ∈ Ioo 0 (1 / 3) := by
    refine ⟨lt_of_le_of_ne hR.1 ?_, lt_of_le_of_ne hR.2 ?_⟩
    · intro h
      exact h₀.ne (by simpa [← h] using hzero)
    · intro h
      exact h₁.ne' (by simpa [h] using hzero)
  refine ⟨R, ⟨hR', hfix⟩, ?_⟩
  intro S ⟨hS, hSfix⟩
  have hx : 2 * R ∈ Icc 0 (2 / 3) := ⟨by linarith [hR.1], by linarith [hR.2]⟩
  have hy : 2 * S ∈ Icc 0 (2 / 3) := ⟨by linarith [hS.1], by linarith [hS.2]⟩
  rcases lt_trichotomy S R with h | h | h
  · have H := M3_strictAntiOn hy hx (show 2 * S < 2 * R by linarith)
    linarith
  · exact h
  · have H := M3_strictAntiOn hx hy (show 2 * R < 2 * S by linarith)
    linarith

/-- The dense ternary rate at the crossing of the rate and the first-LP curve. -/
noncomputable def denseFixedPoint : ℝ := Classical.choose exists_unique_dense_fixedPoint

theorem denseFixedPoint_spec : denseFixedPoint ∈ Ioo 0 (1 / 3) ∧
    denseFixedPoint = M3 (2 * denseFixedPoint) :=
  (Classical.choose_spec exists_unique_dense_fixedPoint).1

end InfoTheory.PaperProofs.TrifferentFourierLP
