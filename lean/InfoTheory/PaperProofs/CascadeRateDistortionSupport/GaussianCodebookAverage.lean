import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianMeanCodebook
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianEncoderPartition
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Averaging decoder codebook entropy across first-hop messages

The same decoder codebook is used on each positive encoder cell, so its
cardinality is charged once after averaging. The normalized squared
posterior-mean error is positive and the logarithmic bound is averaged
by concavity.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private abbrev Block (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option maxHeartbeats 1500000 in
/-- Average the finite codebook bound over the actual finite first-hop
message, preserving its second-hop cardinality and conditional means. -/
theorem cascade_gaussian_codebook_average {n : ℕ} (hn : 0 < n)
    {M C : Type*} [Fintype M] [Nonempty M] [Fintype C] [Nonempty C]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace C] [MeasurableSingletonClass C]
    (f : Block n → M) (hf : Measurable f) (sel : M × Block n → C) (hsel : Measurable sel)
    (g : C → Block n) {v : ℝ} (hv : 0 < v) :
    let A := fun m => f ⁻¹' {m}
    let w := fun m => (gaussianBlock n 1 (A m)).toReal
    let μ := fun m => (gaussianCellJointLaw n (A m) v).snd
    let ν := fun m => gaussianCellObservationLaw n (A m) v
    let T := fun m => gaussianObservationMean (A m) v
    let py := fun m y => gaussianCellObservationDensity (A m) v y / w m
    let hY := ∑ m, w m * -(∫ y, Real.log (py m y) ∂(ν m))
    let L := ∑ m, ∫ y, Real.log (gaussianCellCovariance (A m) ((1+v⁻¹)/2) (v⁻¹ • y)).det ∂(μ m)
    let δ := (∑ m, ∫ y, ‖T m y-g (sel (m,y))‖^2 ∂(μ m)) / (n : ℝ)
    0 < δ ∧ hY + L - (n : ℝ) * Real.log v ≤
      Real.log (Fintype.card C) + (n : ℝ)/2 * Real.log (2 * Real.pi * Real.exp 1 * δ) := by
  classical
  intro A w μ ν T py hY L δ
  let r := fun m y => ‖T m y-g (sel (m,y))‖^2
  let d := fun m y => Real.log (gaussianCellCovariance (A m) ((1+v⁻¹)/2) (v⁻¹ • y)).det
  let h := fun m => -(∫ y, Real.log (py m y) ∂(ν m))
  let s := fun m => if volume (A m) = 0 then 1 else (∫ y, r m y ∂(ν m)) / (n : ℝ)
  let K := 2 * Real.pi * Real.exp 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA (m : M) : MeasurableSet (A m) := hf (measurableSet_singleton m)
  have hS (m : M) : Measurable (fun y : Block n => sel (m,y)) := by
    let p : Block n → M × Block n := fun y => (m,y)
    have hp : Measurable p := measurable_prodMk_left
    exact hsel.comp hp
  have hw : ∑ m, w m = 1 := cascade_gaussian_encoder_mass_sum f hf
  have hw₀ (m : M) : 0 ≤ w m := ENNReal.toReal_nonneg
  have hNull (m : M) (hm : volume (A m) = 0) : μ m = 0 ∧ w m = 0 := by
    have hzero := cascade_gaussian_null_cell (hA m) hm hv
    have hAC : gaussianBlock n 1 ≪ (volume : Measure (Block n)) := by
      rw [gaussianBlock_eq_density n (by norm_num : (0 : ℝ) < 1)]
      exact withDensity_absolutelyContinuous _ _
    simp [μ,w,hzero,Measure.snd,hAC hm]
  have hs (m : M) : 0 < s m := by
    by_cases hm : volume (A m) = 0
    · simp [s,hm]
    · have hcell := cascade_gaussian_cell_codebook hn (hA m) hm hv
        (fun y => sel (m,y)) (hS m) g
      simpa only [s, if_neg hm] using hcell.1
  have hsδ (m : M) : w m * s m = (∫ y, r m y ∂(μ m))/(n : ℝ) := by
    by_cases hm : volume (A m) = 0
    · simp [(hNull m hm).1,(hNull m hm).2]
    · have hmass : μ m = (gaussianBlock n 1 (A m)) • ν m :=
        cascade_gaussian_observation_mass (hA m) hm v
      rw [hmass, integral_smul_measure, smul_eq_mul]
      simp only [s,if_neg hm,w,mul_div_assoc]
  have hδ : (∑ m, w m * s m) = δ := by
    simp_rw [hsδ]
    exact (Finset.sum_div ..).symm
  have hδ₀ : 0 < δ := by
    have hm : ∃ m, 0 < w m := by
      by_contra! he
      have hzero : ∀ m, w m = 0 := fun m => le_antisymm (he m) (hw₀ m)
      simp [hzero] at hw
    obtain ⟨m, hm⟩ := hm
    rw [← hδ]
    exact (mul_pos hm (hs m)).trans_le (Finset.single_le_sum
      (f := fun m => w m * s m) (fun i _ => mul_nonneg (hw₀ i) (hs i).le) (Finset.mem_univ m))
  refine ⟨hδ₀, ?_⟩
  have hBound (m : M) :
      w m*h m + (∫ y, d m y ∂(μ m)) - w m*((n : ℝ)*Real.log v) ≤
        w m * (Real.log (Fintype.card C) + (n : ℝ)/2 * Real.log (K * s m)) := by
    by_cases hm : volume (A m) = 0
    · simp [(hNull m hm).1,(hNull m hm).2]
    · have hmass : μ m = (gaussianBlock n 1 (A m)) • ν m :=
        cascade_gaussian_observation_mass (hA m) hm v
      have hi := (cascade_gaussian_cell_codebook hn (hA m) hm hv
        (fun y => sel (m,y)) (hS m) g).2
      have hi' := mul_le_mul_of_nonneg_left hi (hw₀ m)
      rw [hmass, integral_smul_measure, smul_eq_mul]
      change w m*h m + w m*(∫ y, d m y ∂(ν m)) - w m*((n : ℝ)*Real.log v) ≤ _
      simp only [s, if_neg hm]
      dsimp only [h,d,ν,py,w,K,r] at *
      linarith only [hi']
  have hConst (c : ℝ) : (∑ m, w m*c) = c := by rw [← Finset.sum_mul,hw,one_mul]
  have hVarSum : (∑ m, w m * ((n : ℝ)/2 * Real.log (K * s m))) =
      (n : ℝ)/2 * ∑ m, w m * Real.log (K * s m) := by
    simp_rw [mul_left_comm (w _) ((n : ℝ)/2), ← Finset.mul_sum]
  have hsum := Finset.sum_le_sum (fun m (_ : m ∈ Finset.univ) => hBound m)
  simp only [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hConst, hVarSum] at hsum
  have hlog := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := fun m => K*s m)
    (fun m _ => hw₀ m) hw (fun m _ => mul_pos hK (hs m))
  simp only [smul_eq_mul] at hlog
  have hh : (∑ m, w m * (K*s m)) = K*δ := by
    simp_rw [mul_left_comm (w _) K, ← Finset.mul_sum, hδ]
  rw [hh] at hlog
  have hR := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ)/2 by positivity)
  change (∑ m, w m*h m) + (∑ m, ∫ y, d m y ∂(μ m)) - _ ≤ _
  linarith only [hsum,hR]

end InfoTheory.PaperProofs.CascadeRateDistortion
