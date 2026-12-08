import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.EntropyBounds

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

/-- Logarithmic edge count profile used for the random graph construction. -/
noncomputable def densityProfile (t a b : ℝ) : ℝ :=
  min (a + t - 1) (min (b + t - 1) (max a (max b (a + b + t - 2))))

/-- Support function of the density profile, with equal penalties on the two sides. -/
noncomputable def densityPenalty (t c : ℝ) : ℝ :=
  max 0 (max ((t - 1) * (1 - c)) (t - 2 * c))

private theorem densityProfile_comm (t a b : ℝ) :
    densityProfile t a b = densityProfile t b a := by
  unfold densityProfile
  rw [min_left_comm, max_left_comm, add_comm a b]

private theorem densityProfile_le_of_le {t c a b : ℝ}
    (hc : c ∈ Set.Icc (1 / 2 : ℝ) 1)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) (hab : a ≤ b) :
    densityProfile t a b - c * (a + b) ≤ densityPenalty t c := by
  have he : densityProfile t a b = min (a + t - 1) (max b (a + b + t - 2)) := by
    unfold densityProfile
    rw [max_eq_right (le_trans hab (le_max_left _ _)), ← min_assoc,
      min_eq_left (by linarith : a + t - 1 ≤ b + t - 1)]
  rw [he]
  by_cases ht : a ≤ 2 - t
  · have hmax : max b (a + b + t - 2) = b := max_eq_left (by linarith)
    rw [hmax]
    have hc₀ : 0 ≤ c := by linarith [hc.1]
    have hcompare : (1 - 2 * c) * a ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hc.1]) ha
    have hmain : min (a + t - 1) b - c * (a + b) ≤ (t - 1) * (1 - c) := by
      rcases le_total b (a + t - 1) with h | h
      · rw [min_eq_right h]
        linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc.2)]
      · rw [min_eq_left h]
        linarith [mul_le_mul_of_nonneg_left h hc₀]
    exact hmain.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hmax : max b (a + b + t - 2) = a + b + t - 2 := max_eq_right (by linarith)
    rw [hmax, min_eq_right (by linarith)]
    have hmain : (a + b + t - 2) - c * (a + b) ≤ t - 2 * c := by
      linarith [mul_le_mul_of_nonneg_left (show a + b ≤ 2 by linarith)
        (sub_nonneg.mpr hc.2)]
    exact hmain.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem densityProfile_le {t c a b : ℝ} (hc : c ∈ Set.Icc (1 / 2 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    densityProfile t a b - c * (a + b) ≤ densityPenalty t c := by
  rcases le_total a b with h | h
  · exact densityProfile_le_of_le hc ha.1 ha.2 hb.2 h
  · rw [densityProfile_comm, add_comm a b]
    exact densityProfile_le_of_le hc hb.1 hb.2 ha.2 h

/-- The supremum in Claim 4 is a maximum for this particular profile. -/
theorem densityPenalty_isGreatest {t c : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2)
    (hc : c ∈ Set.Icc (1 / 2 : ℝ) 1) :
    IsGreatest {v : ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      v = densityProfile t a b - c * (a + b)} (densityPenalty t c) := by
  have ht₀ : 0 ≤ t - 1 := by linarith [ht.1]
  have ht₁ : t - 1 ≤ 1 := by linarith [ht.2]
  have h00 : densityProfile t 0 0 - c * (0 + 0) = 0 := by
    simp [densityProfile, ht₀, show t - 2 ≤ 0 by linarith [ht.2]]
  have h0t : densityProfile t 0 (t - 1) - c * (0 + (t - 1)) = (t - 1) * (1 - c) := by
    simp only [densityProfile, zero_add]
    rw [max_eq_left (by linarith : t - 1 + t - 2 ≤ t - 1), max_eq_right ht₀,
      min_eq_right (by linarith : t - 1 ≤ t - 1 + t - 1), min_self]
    ring
  have h11 : densityProfile t 1 1 - c * (1 + 1) = t - 2 * c := by
    unfold densityProfile
    rw [show (1 : ℝ) + t - 1 = t by ring, show (1 : ℝ) + 1 + t - 2 = t by ring,
      max_eq_right ht.1, max_eq_right ht.1, min_self, min_self]
    ring
  constructor
  · unfold densityPenalty
    rcases max_cases (0 : ℝ) (max ((t - 1) * (1 - c)) (t - 2 * c)) with h | h
    · rw [h.1]
      exact ⟨0, by constructor <;> norm_num, 0, by constructor <;> norm_num, h00.symm⟩
    · rw [h.1]
      rcases max_cases ((t - 1) * (1 - c)) (t - 2 * c) with h' | h'
      · rw [h'.1]
        exact ⟨0, by constructor <;> norm_num, t - 1, ⟨ht₀, ht₁⟩, h0t.symm⟩
      · rw [h'.1]
        exact ⟨1, by constructor <;> norm_num, 1, by constructor <;> norm_num, h11.symm⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact densityProfile_le hc ha hb

/-- The leading coefficients in Claim 4 give exactly the equal-marginal curve. -/
theorem tunedDensityPenalty {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    (3 - t) * (t - densityPenalty t (1 / (3 - t))) = 2 ∧
      ((3 - t) + densityPenalty t ((3 - t) / 2)) / 2 = separationCurve t := by
  have hd : 0 < 3 - t := by linarith [ht.2]
  have hp : 0 ≤ (t - 1) * (2 - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  have hfirst : (t - 1) * (1 - 1 / (3 - t)) = (t - 1) * (2 - t) / (3 - t) := by
    field_simp
    ring
  have hsecond : t - 2 * (1 / (3 - t)) = (t - 1) * (2 - t) / (3 - t) := by
    field_simp
    ring
  constructor
  · rw [densityPenalty, hfirst, hsecond, max_self, max_eq_right (div_nonneg hp hd.le)]
    field_simp
    ring
  · have hnon : 0 ≤ (t - 1) * (1 - (3 - t) / 2) := by nlinarith [sq_nonneg (t - 1)]
    rw [densityPenalty, max_eq_right (hnon.trans (le_max_left _ _)), separationCurve]
    rcases le_total ((t - 1) * (1 - (3 - t) / 2)) (t - 2 * ((3 - t) / 2)) with h | h
    · rw [max_eq_right h, max_eq_left (by nlinarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by nlinarith)]
      ring

/-- Monotonicity by itself does not guarantee the maximum in Claim 3. -/
theorem monotoneProfile_penalty_has_no_maximum :
    ∃ g : ℝ → ℝ → ℝ,
      (∀ b, Monotone (fun a => g a b)) ∧ (∀ a, Monotone (g a)) ∧
      g 0 0 = 0 ∧ (∀ a b, 0 ≤ g a b) ∧
      ¬ ∃ v, IsGreatest {r : ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
        r = g a b - (a + b) / 2} v := by
  let g (a _b : ℝ) : ℝ := if 0 < a then 1 else 0
  refine ⟨g, ?_, fun _ _ _ _ => le_rfl, by simp [g], ?_, ?_⟩
  · intro b a a' h
    by_cases ha : 0 < a
    · simp [g, ha, ha.trans_le h]
    · simp [g, ha]
      split_ifs <;> norm_num
  · intro a b
    simp only [g]
    split_ifs <;> norm_num
  · rintro ⟨v, ⟨a, ha, b, hb, rfl⟩, hmax⟩
    have ha₀ := ha.1
    have ha₁ := ha.2
    have hb₀ := hb.1
    rcases eq_or_lt_of_le ha₀ with he | he
    · have h : (3 / 4 : ℝ) ∈ {r : ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1,
          ∃ b ∈ Set.Icc (0 : ℝ) 1, r = g a b - (a + b) / 2} :=
        ⟨1 / 2, by constructor <;> norm_num, 0, by constructor <;> norm_num, by norm_num [g]⟩
      have hh := hmax h
      simp [g, ← he] at hh
      linarith
    · have h : (1 - a / 4 : ℝ) ∈ {r : ℝ | ∃ a ∈ Set.Icc (0 : ℝ) 1,
          ∃ b ∈ Set.Icc (0 : ℝ) 1, r = g a b - (a + b) / 2} :=
        ⟨a / 2, ⟨by linarith, by linarith⟩, 0, by constructor <;> norm_num,
          by simp [g, half_pos he]; ring⟩
      have hh := hmax h
      simp [g, he] at hh
      linarith

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
