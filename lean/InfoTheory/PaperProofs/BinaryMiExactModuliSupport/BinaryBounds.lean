import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Cubic
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Asymptotics
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.RootExpansion

/-! Attaining families and saturation for the proposed binary moduli. -/

open Filter InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

private lemma log2_two_eq_one : log2 2 = 1 :=
  div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- The strictly feasible cubic root for an interior radius. -/
noncomputable def binaryMiRoot (ε : ℝ) (hε : 0 < ε ∧ ε < Real.sqrt 2 - 1) : ℝ :=
  Classical.choose (binary_mi_cubic_root hε.1 hε.2).2

theorem binaryMiRoot_spec (ε : ℝ) (hε : 0 < ε ∧ ε < Real.sqrt 2 - 1) :
    binaryMiRoot ε hε ∈ Set.Ioo (ε / 2) (1 / 2 - ε / 2) ∧
      binaryMiCubic (ε / 2) (binaryMiRoot ε hε) = 0 :=
  Classical.choose_spec (binary_mi_cubic_root hε.1 hε.2).2

/-- The binary MI candidate, in bits. The cubic parameter is used at positive,
strictly sub-saturation radii. -/
noncomputable def binaryMiModulus (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < Real.sqrt 2 - 1 then
    let b := binaryMiRoot ε h
    let p := b + ε / 2
    2 * (binaryEntropy p - binaryEntropy b) + p * binaryEntropy (ε / p) + ε
  else if ε ≤ 0 then 0 else 1

/-- The binary CMI candidate in bits, with its saturation branch. -/
noncomputable def binaryCmiModulus (ε : ℝ) : ℝ :=
  if ε ≤ 1 / 3 then (1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε else 1

theorem binary_mi_zero : miModulus 2 0 = 0 := by
  apply le_antisymm
  · refine csSup_le (miGapSet_nonempty (d := 2) le_rfl le_rfl) ?_
    rintro t ⟨X, Y, _, _, P, Q, _, ht, rfl⟩
    obtain rfl := (tvDistance_eq_zero_iff P Q).mp (ht.antisymm (tvDistance_nonneg P Q))
    simp
  · exact le_miModulus le_rfl (miGapSet_nonempty (d := 2) le_rfl le_rfl |>.elim fun _ h =>
      let ⟨X, Y, iX, iY, P, _, hc, _, _⟩ := h
      ⟨X, Y, iX, iY, P, P, hc, by simp [tvDistance_self], by simp⟩)

theorem binary_cmi_zero : cmiModulus 2 0 = 0 := by
  apply le_antisymm
  · refine csSup_le (cmiGapSet_nonempty (d := 2) le_rfl le_rfl) ?_
    rintro t ⟨X, Y, Z, _, _, _, P, Q, _, ht, rfl⟩
    obtain rfl := (tvDistance_eq_zero_iff P Q).mp (ht.antisymm (tvDistance_nonneg P Q))
    simp
  · apply le_cmiModulus le_rfl
    exact ⟨Fin 2, Fin 2, Bool, inferInstance, inferInstance, inferInstance, satP le_rfl, satP le_rfl,
      by simp, by simp [tvDistance_self], by simp⟩

theorem binary_mi_saturation {ε : ℝ} (hε : Real.sqrt 2 - 1 ≤ ε) : miModulus 2 ε = 1 := by
  have hs₁ : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hs₂ : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hfloor : ⌊Real.sqrt 2⌋₊ = 1 := by
    refine (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨?_, ?_⟩
    · exact_mod_cast hs₁
    · norm_num only [Nat.cast_one, one_add_one_eq_two]
      exact hs₂
  have heps : epsMI 2 = Real.sqrt 2 - 1 := by
    unfold epsMI
    norm_num only [Nat.cast_ofNat]
    rw [hfloor]
    norm_num
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [show Real.sqrt 2 ≠ 0 by linarith]
    nlinarith [congrArg (fun z : ℝ => z * Real.sqrt 2) hs]
  rw [← log2_two_eq_one]
  exact miModulus_eq_of_ge le_rfl (heps.symm ▸ hε)

theorem binary_cmi_saturation {ε : ℝ} (hε : 1 / 3 ≤ ε) : cmiModulus 2 ε = 1 := by
  refine le_antisymm (by simpa [log2_two_eq_one] using
    (cmiModulus_le (d := 2) le_rfl (show 0 ≤ ε by linarith))) (le_cmiModulus le_rfl ?_)
  have h0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h1 : (1 / 3 : ℝ) ≤ 1 := by norm_num
  obtain ⟨ht, hI⟩ := binary_cmi_example h0 h1
  exact ⟨Fin 2, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance,
    bcmiP _ h0 h1, bcmiQ _ h0 h1, by simp, ht.trans_le hε,
    by rw [hI, binary_cmi_example_third, abs_one]⟩

theorem binary_mi_cubic_family {ε : ℝ} (hε : 0 < ε ∧ ε < Real.sqrt 2 - 1) :
    ∃ P Q : ProbDist (Fin 2 × Fin 2), tvDistance P Q = ε ∧
      mutualInfo P - mutualInfo Q = binaryMiModulus ε := by
  obtain ⟨⟨hb0, hb1⟩, _⟩ := binaryMiRoot_spec ε hε
  obtain ⟨ht, hI⟩ := binary_family (p := binaryMiRoot ε hε + ε / 2) hε.1
    (by linarith) (by linarith)
  refine ⟨_, _, ht, ?_⟩
  rw [hI, binaryMiModulus, dite_eq_left hε]
  ring_nf

/-- The cubic family gives a lower bound for the unrestricted binary MI modulus. -/
theorem binary_mi_modulus_lower {ε : ℝ} (hε : 0 ≤ ε) :
    binaryMiModulus ε ≤ miModulus 2 ε := by
  by_cases hsat : Real.sqrt 2 - 1 ≤ ε
  · rw [binary_mi_saturation hsat, binaryMiModulus, dite_eq_right (fun h => h.2.not_ge hsat)]
    split <;> norm_num
  rcases eq_or_lt_of_le hε with rfl | hε'
  · simp [binaryMiModulus, binary_mi_zero]
  have h : 0 < ε ∧ ε < Real.sqrt 2 - 1 := ⟨hε', lt_of_not_ge hsat⟩
  obtain ⟨P, Q, ht, hI⟩ := binary_mi_cubic_family h
  rw [← hI]
  exact (le_abs_self _).trans (le_miModulus le_rfl
    ⟨Fin 2, Fin 2, inferInstance, inferInstance, P, Q, by simp, ht.le, rfl⟩)

/-- The two-flag family gives the lower bound for the unrestricted binary CMI modulus. -/
theorem binary_cmi_modulus_lower {ε : ℝ} (hε : 0 ≤ ε) :
    binaryCmiModulus ε ≤ cmiModulus 2 ε := by
  by_cases hs : ε ≤ 1 / 3
  · rw [binaryCmiModulus, ite_eq_left hs]
    have h1 : ε ≤ 1 := by linarith
    obtain ⟨ht, hI⟩ := binary_cmi_example hε h1
    rw [← hI]
    exact (le_abs_self _).trans (le_cmiModulus le_rfl
      ⟨Fin 2, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, bcmiP _ hε h1,
        bcmiQ _ hε h1, by simp, ht.le, rfl⟩)
  · rw [binaryCmiModulus, ite_eq_right hs, binary_cmi_saturation (le_of_not_ge hs)]

/-- The small-radius expansion of the two-flag lower bound. -/
theorem binary_cmi_candidate_expansion :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ => binaryCmiModulus ε -
        (2 * ε * log2 (1 / ε) + (2 / Real.log 2 - 3) * ε)) (fun ε => ε ^ 2) := by
  refine binaryCmi_expansion.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [(eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 3)).filter_mono
    nhdsWithin_le_nhds] with ε hε
  rw [binaryCmiModulus, ite_eq_left hε.le]

/-- The small-radius expansion of the value of the binary cubic family. -/
theorem binary_mi_candidate_expansion :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ => binaryMiModulus ε -
        (binaryEntropy ε + ε - ε * Real.sqrt ε / Real.log 2)) (fun ε => ε ^ 2) := by
  let b (ε : ℝ) := if h : 0 < ε ∧ ε < Real.sqrt 2 - 1 then binaryMiRoot ε h else 0
  have hsat : 0 < Real.sqrt 2 - 1 := by
    have hs : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hh : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε < Real.sqrt 2 - 1 :=
    Ioo_mem_nhdsGT hsat
  have hroot : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), b ε ∈ Set.Icc 0 (1 / 2) ∧
      b ε ^ 3 + (ε / 2 - 1) * b ε ^ 2 - ε / 2 * b ε + ε / 4 = 0 := by
    filter_upwards [hh] with ε h
    rw [show b ε = binaryMiRoot ε h from dite_eq_left h]
    obtain ⟨⟨hl, hu⟩, he⟩ := binaryMiRoot_spec ε h
    refine ⟨⟨by linarith [h.1], by linarith [h.1]⟩, ?_⟩
    unfold binaryMiCubic at he
    linarith only [he]
  refine (binary_mi_cubic_expansion b hroot).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hh] with ε h
  rw [binaryMiModulus, dite_eq_left h, show b ε = binaryMiRoot ε h from dite_eq_left h]
  simp only
  ring_nf

/-- In bits, the two-flag value differs from twice the binary entropy
minus three times the radius by a quadratic remainder. -/
theorem binary_cmi_candidate_entropy_expansion :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ => binaryCmiModulus ε - (2 * binaryEntropy ε - 3 * ε)) (fun ε => ε ^ 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound (6 / Real.log 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with ε ⟨hε, hε'⟩
  rw [binaryCmiModulus, ite_eq_left hε'.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  have hIdentity : ((1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε) -
      (2 * binaryEntropy ε - 3 * ε) =
      ((1 + ε) * Real.log (1 + ε) + (1 - ε) * Real.log (1 - ε)) / Real.log 2 := by
    have hb := binaryCmi_error hε (by linarith [hε'])
    have he : binaryEntropy ε =
        (-(ε * Real.log ε) - (1 - ε) * Real.log (1 - ε)) / Real.log 2 := by
      unfold binaryEntropy
      rw [nplp_eq_log hε.le, nplp_eq_log (show 0 ≤ 1 - ε by linarith [hε'])]
      ring
    unfold log2 at hb
    rw [one_div, Real.log_inv] at hb
    rw [he]
    linear_combination hb
  rw [hIdentity, abs_div, abs_of_pos hlog, div_le_iff₀ hlog]
  have hA := log_rem1 (u := -ε) (by rw [abs_neg, abs_of_pos hε]; linarith [hε'])
  have hB := log_rem1 (u := ε) (by rw [abs_of_pos hε]; linarith [hε'])
  rw [sub_neg_eq_add, neg_sq, neg_add_eq_sub] at hA
  rw [add_comm ε] at hB
  have he :
      (1 + ε) * Real.log (1 + ε) + (1 - ε) * Real.log (1 - ε) =
      (1 + ε) * (Real.log (1 + ε) - ε) + (1 - ε) * (Real.log (1 - ε) + ε) + 2 * ε^2 := by ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 1 + ε)
  have h₂ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1 - ε by linarith [hε'])
  have hsum := abs_add_le ((1 + ε) * (Real.log (1 + ε) - ε))
    ((1 - ε) * (Real.log (1 - ε) + ε))
  have hadd := abs_add_le ((1 + ε) * (Real.log (1 + ε) - ε) +
    (1 - ε) * (Real.log (1 - ε) + ε)) (2 * ε^2)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + ε), abs_mul,
    abs_of_nonneg (show 0 ≤ 1 - ε by linarith [hε'])] at hsum
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ε^2)] at hadd
  have hcancel : 6 / Real.log 2 * ε^2 * Real.log 2 = 6 * ε^2 := by field_simp
  rw [hcancel]
  linarith only [h₁, h₂, hsum, hadd]

end InfoTheory.PaperProofs.BinaryMiExactModuli
