import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CtwLowerScaling
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.TwoPoint
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.SparseGap

/-! The sharp lower bound for the two-point family and the subsequence bound
for the explicit fixed sparse gap law. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory
open scoped ENNReal

/-- Every sufficiently long horizon has a stationary two-point renewal witness. -/
theorem ctw_worst_case_lower {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ gap : PMF ℕ, ∃ hμ : meanGap gap ≠ ⊤,
      PowerTail β C gap ∧ c * (n : ℝ) ^ (1 / (1 + β)) * log2 n ≤
        klDivergence (finiteLaw (renewalBlock gap hμ n)) (finiteLaw (ctwBlock n)) := by
  let a := min C (1 / 2)
  have ha : 0 < a := lt_min hC (by norm_num)
  obtain ⟨M, hM, hbound⟩ := meanGap_uniform_bound hβ hC
  obtain ⟨c, hc, L₀, hscale⟩ := ctw_lower_rate_of_gap hβ hM ha
  let K := max L₀ 8
  refine ⟨c, hc, ⌈(K : ℝ) ^ (1 + β)⌉₊, ?_⟩
  intro n hn
  have hK : (K : ℝ) ^ (1 + β) ≤ n := Nat.ceil_le.mp hn
  have hβ' : 1 + β ≠ 0 := by linarith
  let x := (n : ℝ) ^ (1 / (1 + β))
  let L := ⌊x⌋₊
  have hKx : (K : ℝ) ≤ x := by
    have he := Real.rpow_le_rpow (by positivity) hK (show 0 ≤ 1 / (1 + β) by positivity)
    rwa [one_div, Real.rpow_rpow_inv (by positivity) hβ', ← one_div] at he
  have hKL : K ≤ L := Nat.le_floor hKx
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans hKL
  have hL8 : 8 ≤ L := (le_max_right _ _).trans hKL
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hKx
  have hx : x ^ (1 + β) = (n : ℝ) := by
    dsimp [x]
    rw [one_div, Real.rpow_inv_rpow (Nat.cast_nonneg _) hβ']
  have hlo : (L : ℝ) ^ (1 + β) ≤ n := by
    rw [← hx]
    exact Real.rpow_le_rpow (by positivity) (Nat.floor_le hx0) (by positivity)
  have hhi : (n : ℝ) ≤ (2 * L) ^ (1 + β) := by
    rw [← hx]
    apply Real.rpow_le_rpow hx0 _ (by positivity)
    have ht := Nat.lt_floor_add_one x
    have hL8' : (8 : ℝ) ≤ L := by exact_mod_cast hL8
    linarith
  obtain ⟨hp, htail⟩ := twoPointGap_powerTail hβ hC (show 1 ≤ L by omega)
  let gap := twoPointGap L (ENNReal.ofReal (a * (L : ℝ) ^ (-β))) hp
  have hμ := meanGap_ne_top hβ hC htail
  have hatom : (gap (L - 1)).toReal = a * (L : ℝ) ^ (-β) := by
    dsimp [gap]
    rw [twoPointGap_apply, if_neg (by omega), zero_add, if_pos rfl,
      ENNReal.toReal_ofReal (by positivity)]
  have hbad : gap.toMeasure {t | ¬ (t < 1 ∨ t + 1 = L)} = 0 := by
    apply (PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet).2
    rw [Set.disjoint_left]
    intro t hsupport ht
    rw [PMF.mem_support_iff] at hsupport
    change ¬ (t < 1 ∨ t + 1 = L) at ht
    have h0 : t ≠ 0 := fun he => ht (.inl (by omega))
    have h1 : t ≠ L - 1 := fun he => ht (.inr (by omega))
    simp [gap, twoPointGap_apply, h0, h1] at hsupport
  exact ⟨gap, hμ, htail, hscale L n 1 gap hμ hL₀ hlo hhi (by omega)
    (hbound gap htail) hatom.ge (by rw [hbad, mul_zero]; positivity)⟩

/-- Horizons used for the fixed sparse witness. -/
noncomputable def sparseHorizon (β : ℝ) (j : ℕ) : ℕ :=
  ⌈(sparseLength j : ℝ) ^ (1 + β)⌉₊

theorem sparseHorizon_ge_index {β : ℝ} (hβ : 1 < β) (j : ℕ) :
    j ≤ sparseHorizon β j := by
  have hsize (i : ℕ) : i + 2 ≤ sparseLength i := by
    induction i with
    | zero => exact sparseLength_ge_two 0
    | succ i hi =>
      have ht : sparseLength i < sparseLength (i + 1) := sparseLength_strictMono (Nat.lt_succ_self i)
      omega
  have hL : (1 : ℝ) ≤ sparseLength j := by exact_mod_cast (show 1 ≤ sparseLength j by have := hsize j; omega)
  have hp : (sparseLength j : ℝ) ≤ (sparseLength j : ℝ) ^ (1 + β) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show (1 : ℝ) ≤ 1 + β by linarith)
  have he : sparseLength j ≤ sparseHorizon β j := by
    have h := hp.trans (Nat.le_ceil ((sparseLength j : ℝ) ^ (1 + β)))
    exact_mod_cast h
  exact (by have := hsize j; omega : j ≤ sparseLength j).trans he

/-- A single gap law gives the full logarithmic KT-CTW lower rate on its
explicit subsequence. The stationary block law is the same at every horizon. -/
theorem ctw_sparse_subsequence_lower {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ j₀ : ℕ, ∀ j ≥ j₀,
      c * (sparseHorizon β j : ℝ) ^ (1 / (1 + β)) * log2 (sparseHorizon β j) ≤
        klDivergence
          (finiteLaw (renewalBlock (sparseGap β C hβ hC)
            (meanGap_ne_top hβ hC (sparseGap_powerTail hβ hC)) (sparseHorizon β j)))
          (finiteLaw (ctwBlock (sparseHorizon β j))) := by
  let a := min (C / 2) (1 / 4)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  let gap := sparseGap β C hβ hC
  have hg := sparseGap_powerTail hβ hC
  have hμ := meanGap_ne_top hβ hC hg
  obtain ⟨M, hM, hbound⟩ := meanGap_uniform_bound hβ hC
  obtain ⟨c, hc, L₀, hscale⟩ := ctw_lower_rate_of_gap hβ hM ha
  let B := 16 * a * (2 : ℝ) ^ (1 + β)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (B ^ (1 / (β - 1)))
  have hsize (i : ℕ) : i + 2 ≤ sparseLength i := by
    induction i with
    | zero => exact sparseLength_ge_two 0
    | succ i hi =>
      have ht : sparseLength i < sparseLength (i + 1) := sparseLength_strictMono (Nat.lt_succ_self i)
      omega
  refine ⟨c, hc, max (max J L₀) 8 + 1, ?_⟩
  intro j hj
  let L := sparseLength j
  let s := sparseLength (j - 1)
  let n := sparseHorizon β j
  have hLj : j + 2 ≤ L := hsize j
  have hsj : (j - 1) + 2 ≤ s := hsize (j - 1)
  have hs8 : 8 ≤ s := by omega
  have hL0 : L₀ ≤ L := by omega
  have hLp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsL : L = s ^ 2 := by
    have he : j - 1 + 1 = j := by omega
    simpa only [he] using sparseLength_succ (j - 1)
  have h8s : 8 * s ≤ L := by rw [hsL, pow_two]; exact Nat.mul_le_mul_right _ hs8
  have hlo : (L : ℝ) ^ (1 + β) ≤ n := Nat.le_ceil _
  have hLpow : 1 ≤ (L : ℝ) ^ (1 + β) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ L by omega)) (by positivity)
  have hhi : (n : ℝ) ≤ (2 * L) ^ (1 + β) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (L : ℝ) ^ (1 + β) by positivity)
    change (n : ℝ) < (L : ℝ) ^ (1 + β) + 1 at h
    rw [Real.mul_rpow (by norm_num) hLp.le]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + β) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 : ℝ) ≤ 1 + β by linarith)
    exact (by linarith : (n : ℝ) ≤ 2 * (L : ℝ) ^ (1 + β)).trans (by gcongr)
  have hatom : (gap (L - 1)).toReal = a * (L : ℝ) ^ (-β) := by
    change (sparseGap β C hβ hC (sparseLength j - 1)).toReal = _
    rw [sparseGap_atom, sparseAtom, ENNReal.toReal_ofReal (by positivity)]
  have hbad : gap.toMeasure {t | ¬ (t < s ∨ t + 1 = L)} ≤ gapTail gap L := by
    rw [← gapTail_toMeasure]
    apply PMF.toMeasure_mono gap (Set.to_countable _).measurableSet
    intro t ⟨hb, ht⟩
    change ¬ (t < s ∨ t + 1 = L) at hb
    rcases sparseGap_support hβ hC (show sparseGap β C hβ hC t ≠ 0 from ht) with rfl | ⟨i, hi⟩
    · exact (hb (.inl (by omega))).elim
    · by_cases hij : i ≤ j - 1
      · have hle : sparseLength i ≤ s := sparseLength_strictMono.monotone hij
        exact (hb (.inl (by omega))).elim
      · have hj' : j ≤ i := by omega
        rcases eq_or_lt_of_le hj' with rfl | hlt
        · exact (hb (.inr hi)).elim
        · have hlt' : L < sparseLength i := sparseLength_strictMono hlt
          change L ≤ t
          omega
  have hpow : B ≤ (L : ℝ) ^ (β - 1) := by
    have hJL : (J : ℝ) ≤ L := by exact_mod_cast (show J ≤ L by omega)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hB.le _) (hJ.le.trans hJL)
      (show 0 ≤ β - 1 by linarith)
    rwa [one_div, Real.rpow_inv_rpow hB.le (by linarith : β - 1 ≠ 0)] at h
  have htail : (n : ℝ≥0∞) * gap.toMeasure {t | ¬ (t < s ∨ t + 1 = L)} ≤ ENNReal.ofReal (1 / 8) := by
    calc
      _ ≤ (n : ℝ≥0∞) * (2 * sparseAtom β C (j + 1)) :=
        by gcongr; exact hbad.trans (sparseGap_tail_at_length hβ hC j)
      _ ≤ _ := by
        have hreal : (n : ℝ) * (2 * (a * (sparseLength (j + 1) : ℝ) ^ (-β))) ≤ 1 / 8 := by
          have he : (sparseLength (j + 1) : ℝ) ^ (-β) = (L : ℝ) ^ (-2 * β) := by
            rw [sparseLength_succ, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num [L]
          rw [he]
          calc
            _ ≤ (2 * (L : ℝ)) ^ (1 + β) * (2 * (a * (L : ℝ) ^ (-2 * β))) :=
              mul_le_mul_of_nonneg_right hhi (by positivity)
            _ = (B / 8) / (L : ℝ) ^ (β - 1) := by
              rw [Real.mul_rpow (by norm_num) hLp.le, div_eq_mul_inv, ← Real.rpow_neg hLp.le]
              have he' : (L : ℝ) ^ (1 + β) * (L : ℝ) ^ (-2 * β) = (L : ℝ) ^ (-(β - 1)) := by
                rw [← Real.rpow_add hLp, show 1 + β + -2 * β = -(β - 1) by ring]
              dsimp [B]
              rw [show ∀ x y : ℝ, x * y * (2 * (a * (L : ℝ) ^ (-2 * β))) =
                (16 * a * x / 8) * (y * (L : ℝ) ^ (-2 * β)) from fun x y => by ring, he']
            _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by linarith)
        rw [sparseAtom, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        exact ENNReal.ofReal_le_ofReal hreal
  exact hscale L n s gap hμ hL0 hlo hhi h8s (hbound gap hg) hatom.ge htail

/-- The same fixed source witnesses the rate at arbitrarily large horizons. -/
theorem ctw_sparse_frequently_lower {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N,
      c * (n : ℝ) ^ (1 / (1 + β)) * log2 n ≤
        klDivergence
          (finiteLaw (renewalBlock (sparseGap β C hβ hC)
            (meanGap_ne_top hβ hC (sparseGap_powerTail hβ hC)) n))
          (finiteLaw (ctwBlock n)) := by
  obtain ⟨c, hc, j₀, h⟩ := ctw_sparse_subsequence_lower hβ hC
  exact ⟨c, hc, fun N => ⟨sparseHorizon β (max j₀ N),
    (le_max_right _ _).trans (sparseHorizon_ge_index hβ _), h _ (le_max_left _ _)⟩⟩

end InfoTheory.PaperProofs.RenewalCtwRedundancy
