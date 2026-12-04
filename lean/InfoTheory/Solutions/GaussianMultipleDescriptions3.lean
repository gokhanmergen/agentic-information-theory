import InfoTheory.Problems.GaussianMultipleDescriptions3
import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.BlockBound
import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.TmdEndpoint

/-! The optimized Tian–Mohajer–Diggavi bound is one bit per description at
`(17/32, 1/16, 1/20)`. Gaussian exponential moments and the three reconstruction
constraints force every operationally achievable rate there to be at least
`1 + 1/512` bits per description. -/

open MeasureTheory
open scoped BigOperators ENNReal
open InfoTheory.Problems.GaussianMultipleDescriptions3

open InfoTheory.GaussianMD3Converse

namespace InfoTheory.Solutions.GaussianMultipleDescriptions3

private lemma decodedEnergy_le_of_frozen_mse {n : ℕ} {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {f : (Fin n → ℝ) → A}
    (hf : Measurable f) (d : A → Fin n → ℝ) (hn : 0 < n) {D : ℝ} (hD : 0 ≤ D)
    (hd : (∫⁻ x : Fin n → ℝ, ENNReal.ofReal ((∏ i : Fin n, gaussianPdf1D 1 (x i)) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (x i - d (f x) i) ^ 2))) ≤ ENNReal.ofReal D) :
    decodedEnergy f d ≤ (n : ℝ) * D := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : Integrable (fun x => blockEnergy (fun j => x j - d (f x) j)) (blockLaw n) :=
    integrable_cellSelected (blockLaw n) hf (g := fun a x => blockEnergy (fun j => x j - d a j))
      (fun a => integrable_blockEnergy_sub (d a))
  have hm : Measurable (fun x : Fin n → ℝ => (1 / (n : ℝ)) *
      ∑ i : Fin n, (x i - d (f x) i) ^ 2) := by
    apply Measurable.const_mul
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((measurable_pi_apply i).sub ((measurable_of_countable (fun a => d a i)).comp hf)).pow_const 2
  have hnneg : 0 ≤ᵐ[blockLaw n] fun x : Fin n → ℝ => (1 / (n : ℝ)) *
      blockEnergy (fun j => x j - d (f x) j) :=
    ae_of_all _ fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Bridge.relay_power_lintegral_eq_awgnNoise hm] at hd
  change (∫⁻ x, ENNReal.ofReal ((1 / (n : ℝ)) *
    blockEnergy (fun j => x j - d (f x) j)) ∂blockLaw n) ≤ ENNReal.ofReal D at hd
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) hnneg, integral_const_mul] at hd
  have hv := (ENNReal.ofReal_le_ofReal_iff hD).mp hd
  unfold decodedEnergy
  rw [one_div, ← div_eq_inv_mul] at hv
  simpa only [mul_comm D] using (div_le_iff₀ hnR).mp hv

private lemma fixed_bound_excludes_rate {n M : ℕ} {R : ℝ}
    (hn : 0 < n) (hR : 0 ≤ R)
    (hM : M = Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + 1/1000000)))))
    (hblock : (n : ℝ) *
      (((9/5 : ℝ) * (3 * (1 - (17/32 + 1/1000000))) - 49/25)/96 - 1/510)
      ≤ 2 * Real.log M - (n : ℝ) * Real.log 4 + 8 * (n : ℝ) * (1/1000000)) :
    (1 + 1/512 : ℝ) ≤ R := by
  by_contra! hSmall
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hMpos : 0 < M := by rw [hM]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMbound : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + 1/1000000)) := by
    rw [hM, Nat.cast_max, Nat.cast_one]
    exact max_le (Real.one_le_rpow (by norm_num) (by positivity))
      (Nat.floor_le (Real.rpow_nonneg (by norm_num) _))
  have hlog := Real.log_le_log (by exact_mod_cast hMpos) hMbound
  rw [Real.log_rpow (by norm_num)] at hlog
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlogpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at ht
    exact ht
  have hsmall' : R + 1/1000000 - 1 ≤ (1/512 + 1/1000000 : ℝ) := by linarith
  have hRlog : (R + 1/1000000 - 1) * Real.log 2 ≤ (1/512 + 1/1000000 : ℝ) :=
    (mul_le_mul_of_nonneg_right hsmall' hlogpos.le).trans
      (by simpa using mul_le_mul_of_nonneg_left hlog2 (by norm_num : (0 : ℝ) ≤ 1/512 + 1/1000000))
  have hUpper : 2 * Real.log M - (n : ℝ) * Real.log 4 + 8 * (n : ℝ) * (1/1000000) ≤
      (n : ℝ) * (2 * (1/512 + 1/1000000) + 8 * (1/1000000)) := calc
    _ ≤ 2 * ((n : ℝ) * (R + 1/1000000) * Real.log 2) -
          (n : ℝ) * Real.log 4 + 8 * (n : ℝ) * (1/1000000) := by linarith only [hlog]
    _ = (n : ℝ) * (2 * ((R + 1/1000000 - 1) * Real.log 2) + 8 * (1/1000000)) := by
      rw [hlog4]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hRlog]) hnR.le
  have hbad := (mul_le_mul_iff_of_pos_left hnR).mp (hblock.trans hUpper)
  norm_num at hbad

/-- An explicit operational rate floor at the separating distortion triple. -/
theorem separating_rate_lower_bound {R : ℝ}
    (hR : IsGaussMD3SymAchievable (17 / 32) (1 / 16) (1 / 20) R) :
    (1 + 1 / 512 : ℝ) ≤ R := by
  let ε : ℝ := 1/1000000
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨n, hn, hc⟩ := hR.2 ε hε
  let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε))))
  obtain ⟨f, g, h, d₁, d₂, d₃, d₁₂, d₁₃, d₂₃, _, hf, hg, hh, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, _⟩ :=
    hc n le_rfl
  refine fixed_bound_excludes_rate (n := n) (M := M) hn hR.1 rfl ?_
  exact fixed_block_bound (ε := ε) hf hg hh d₁ d₂ d₃ d₁₂ d₁₃ d₂₃
    (decodedEnergy_le_of_frozen_mse hf d₁ hn (by positivity) h₁)
    (decodedEnergy_le_of_frozen_mse hg d₂ hn (by positivity) h₂)
    (decodedEnergy_le_of_frozen_mse hh d₃ hn (by positivity) h₃)
    (decodedEnergy_le_of_frozen_mse (hf.prodMk hg) d₁₂ hn (by positivity) h₁₂)
    (decodedEnergy_le_of_frozen_mse (hf.prodMk hh) d₁₃ hn (by positivity) h₁₃)
    (decodedEnergy_le_of_frozen_mse (hg.prodMk hh) d₂₃ hn (by positivity) h₂₃)

/-- The optimized Tian–Mohajer–Diggavi lower bound is strict at
    `(17/32, 1/16, 1/20)`. -/
theorem disproof : ¬ InfoTheory.Problems.GaussianMultipleDescriptions3.Statement :=
  disproof_of_operational_bound (fun _ hR => separating_rate_lower_bound hR)

end InfoTheory.Solutions.GaussianMultipleDescriptions3
