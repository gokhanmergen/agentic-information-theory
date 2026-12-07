import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Scalar
import InfoTheory.Known.Certificates.EssentialAverageMutualInformation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Limiting conversion for fixed-reduction quantizers

Quantizer retention is measured by the frozen infimum over positive
mutual information, with the uniform-observation variant defined explicitly.
-/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

open InfoTheory.Problems.EssentialAverageMutualInformation

/-- Abu-Mostafa's retention infimum restricted to uniform observation masses. -/
noncomputable def uniformEssentialAvgMI (N M : ℕ) : ℝ :=
  sInf {a : ℝ | ∃ P : ProbDist (Fin N × Fin M), 0 < mutualInfo P ∧
    (∀ i, P.fst.pmf i = (N : ℝ)⁻¹) ∧ a = bestQuantizerRatio P}

/-- A matching finite loss bound at the claimed rates suffices for the normalized limit. -/
theorem tendsto_scaled_loss_of_bounds (a : ℕ → ℝ) (c C_lower C_upper : ℝ)
    (hl : ∀ᶠ N : ℕ in atTop, c - C_lower / (N : ℝ) ≤ (N : ℝ) * (1 - a N))
    (hu : ∀ᶠ N : ℕ in atTop, (N : ℝ) * (1 - a N) ≤ c + C_upper * (N : ℝ) ^ (-(1 / 3 : ℝ))) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - a N)) atTop (𝓝 c) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun N : ℕ => C_lower * (N : ℝ)⁻¹) atTop (𝓝 (C_lower * 0)) :=
    (tendsto_inv_atTop_zero.comp hN).const_mul C_lower
  have h₃ : Tendsto (fun N : ℕ => C_upper * (N : ℝ) ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 (C_upper * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN).const_mul C_upper
  have hlow : Tendsto (fun N : ℕ => c - C_lower / (N : ℝ)) atTop (𝓝 c) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := c)).sub h₂
  have hupp : Tendsto (fun N : ℕ => c + C_upper * (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 c) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := c)).add h₃
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp hl hu

/-- If the fixed-reduction loss has the sharp limit, the retention is strictly
below the linear catalog expression for all sufficiently large alphabets. -/
theorem essentialAvgMI_lt_linear_of_limit {r : ℕ} (hr : 1 ≤ r)
    (hlimit : Tendsto (fun N : ℕ => (N : ℝ) * (1 - essentialAvgMI N (N - r)))
      atTop (𝓝 (cConst r))) :
    ∀ᶠ N : ℕ in atTop, essentialAvgMI N (N - r) <
      (((N - r : ℕ) : ℝ) - 1) / ((N : ℝ) - 1) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hN' : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
    by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hN
  have hrecip : Tendsto (fun N : ℕ => ((N : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN'
  have hnorm : Tendsto (fun N : ℕ => (r : ℝ) * (1 + ((N : ℝ) - 1)⁻¹)) atTop (𝓝 (r : ℝ)) := by
    simpa only [add_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add hrecip).const_mul (r : ℝ)
  filter_upwards [hnorm.eventually_lt hlimit (lt_cConst hr), eventually_ge_atTop (r + 2)] with
    N hlt hlarge
  have hnr : r ≤ N := by omega
  have hN₂ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hd : (0 : ℝ) < N - 1 := sub_pos.mpr hN₂
  have hreal : (0 : ℝ) < N := zero_lt_one.trans hN₂
  have heq : (r : ℝ) * (1 + ((N : ℝ) - 1)⁻¹) = (N : ℝ) * ((r : ℝ) / ((N : ℝ) - 1)) := by
    field_simp [hd.ne']
    ring
  rw [heq] at hlt
  have hs : (r : ℝ) / ((N : ℝ) - 1) < 1 - essentialAvgMI N (N - r) :=
    (mul_lt_mul_iff_right₀ hreal).mp hlt
  rw [Nat.cast_sub hnr]
  have hrhs : ((N : ℝ) - r - 1) / ((N : ℝ) - 1) = 1 - (r : ℝ) / ((N : ℝ) - 1) := by
    field_simp [hd.ne']
    ring
  rw [hrhs]
  linarith

/-- Matching pointwise loss estimates imply the corresponding limits for
both infima, including the restriction to uniform observation masses. -/
theorem fixed_reduction_limits_of_quantizer_bounds {r : ℕ} (C_lower C_upper : ℝ)
    (hl : ∀ᶠ N : ℕ in atTop, ∃ P : ProbDist (Fin N × Fin (N - r)),
      0 < mutualInfo P ∧ (∀ i, P.fst.pmf i = (N : ℝ)⁻¹) ∧
      cConst r - C_lower / (N : ℝ) ≤ (N : ℝ) * (1 - bestQuantizerRatio P))
    (hu : ∀ᶠ N : ℕ in atTop, ∀ P : ProbDist (Fin N × Fin (N - r)),
      0 < mutualInfo P →
      (N : ℝ) * (1 - bestQuantizerRatio P) ≤ cConst r + C_upper * (N : ℝ) ^ (-(1 / 3 : ℝ))) :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - essentialAvgMI N (N - r))) atTop (𝓝 (cConst r)) ∧
    Tendsto (fun N : ℕ => (N : ℝ) * (1 - uniformEssentialAvgMI N (N - r))) atTop (𝓝 (cConst r)) := by
  have hpoint : ∀ᶠ N : ℕ in atTop,
      cConst r - C_lower / (N : ℝ) ≤ (N : ℝ) * (1 - essentialAvgMI N (N - r)) ∧
      cConst r - C_lower / (N : ℝ) ≤ (N : ℝ) * (1 - uniformEssentialAvgMI N (N - r)) ∧
      (N : ℝ) * (1 - essentialAvgMI N (N - r)) ≤ cConst r + C_upper * (N : ℝ) ^ (-(1 / 3 : ℝ)) ∧
      (N : ℝ) * (1 - uniformEssentialAvgMI N (N - r)) ≤
        cConst r + C_upper * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    filter_upwards [hl, hu, eventually_ge_atTop (r + 2)] with N hNₗ hNᵤ hbig
    obtain ⟨P, hI, hU, hPL⟩ := hNₗ
    have hM : 0 < N - r := by omega
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    let t := cConst r + C_upper * (N : ℝ) ^ (-(1 / 3 : ℝ))
    let S := {a : ℝ | ∃ J : ProbDist (Fin N × Fin (N - r)),
      0 < mutualInfo J ∧ a = bestQuantizerRatio J}
    let U := {a : ℝ | ∃ J : ProbDist (Fin N × Fin (N - r)),
      0 < mutualInfo J ∧ (∀ i, J.fst.pmf i = (N : ℝ)⁻¹) ∧ a = bestQuantizerRatio J}
    have hUS : U ⊆ S := by
      rintro _ ⟨J, hJ, _, rfl⟩
      exact ⟨J, hJ, rfl⟩
    have hMem : bestQuantizerRatio P ∈ U := ⟨P, hI, hU, rfl⟩
    have hB : BddBelow S := InfoTheory.Known.Certificates.EssentialAverageMutualInformation.ratioSet_bddBelow hM
    have hₗ : sInf S ≤ bestQuantizerRatio P := csInf_le hB (hUS hMem)
    have hₗ' : sInf U ≤ bestQuantizerRatio P := csInf_le (hB.mono hUS) hMem
    have hb : ∀ a ∈ S, 1 - t / (N : ℝ) ≤ a := by
      rintro _ ⟨J, hJ, rfl⟩
      have h : 1 - bestQuantizerRatio J ≤ t / (N : ℝ) :=
        (le_div_iff₀ hn).mpr (by simpa only [mul_comm, t] using hNᵤ J hJ)
      linarith
    have hᵤ : 1 - t / (N : ℝ) ≤ sInf S := le_csInf ⟨_, hUS hMem⟩ hb
    have hᵤ' : 1 - t / (N : ℝ) ≤ sInf U :=
      le_csInf ⟨_, hMem⟩ (fun _ h => hb _ (hUS h))
    change _ ≤ (N : ℝ) * (1 - sInf S) ∧ _ ≤ (N : ℝ) * (1 - sInf U) ∧
      (N : ℝ) * (1 - sInf S) ≤ t ∧ (N : ℝ) * (1 - sInf U) ≤ t
    refine ⟨hPL.trans ?_, hPL.trans ?_, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hₗ 1) hn.le
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hₗ' 1) hn.le
    · have h := mul_le_mul_of_nonneg_left (show 1 - sInf S ≤ t / (N : ℝ) by linarith) hn.le
      exact h.trans_eq (by field_simp)
    · have h := mul_le_mul_of_nonneg_left (show 1 - sInf U ≤ t / (N : ℝ) by linarith) hn.le
      exact h.trans_eq (by field_simp)
  exact ⟨tendsto_scaled_loss_of_bounds _ _ _ _ (hpoint.mono fun _ h => h.1)
    (hpoint.mono fun _ h => h.2.2.1),
    tendsto_scaled_loss_of_bounds _ _ _ _ (hpoint.mono fun _ h => h.2.1)
      (hpoint.mono fun _ h => h.2.2.2)⟩

end InfoTheory.PaperProofs.EssentialMIFixedReduction
