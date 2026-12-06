import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.BlockLaw
import Mathlib.Analysis.SpecificLimits.Basic

/-! The explicit sparse gap distribution and its power-tail guarantee. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped ENNReal

/-- The doubly exponential lengths, with the first index zero. -/
def sparseLength (j : ℕ) : ℕ := 2 ^ (2 ^ (j + 1))

theorem sparseLength_succ (j : ℕ) : sparseLength (j + 1) = sparseLength j ^ 2 := by
  simp only [sparseLength]
  rw [pow_succ 2 (j + 1), pow_mul]

theorem sparseLength_ge_two (j : ℕ) : 2 ≤ sparseLength j := by
  unfold sparseLength
  simpa using Nat.pow_le_pow_right (n := 2) (by omega) (Nat.one_le_pow _ 2 (by decide))

private theorem sparseLength_double (j : ℕ) : 2 * sparseLength j ≤ sparseLength (j + 1) := by
  rw [sparseLength_succ, pow_two]
  exact Nat.mul_le_mul_right _ (sparseLength_ge_two j)

theorem sparseLength_strictMono : StrictMono sparseLength := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := sparseLength_double j
  have h' := sparseLength_ge_two j
  omega

/-- Power-tail atom mass at the indicated sparse length. -/
noncomputable def sparseAtom (β C : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (min (C / 2) (1 / 4) * (sparseLength j : ℝ) ^ (-β))

private theorem sparseAtom_step {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) (j : ℕ) :
    sparseAtom β C (j + 1) ≤ sparseAtom β C j * (2⁻¹ : ℝ≥0∞) := by
  have ha : 0 ≤ min (C / 2) (1 / 4 : ℝ) := le_min (by positivity) (by norm_num)
  have hL : 0 < (sparseLength j : ℝ) := by exact_mod_cast (sparseLength_ge_two j).trans_lt' (by decide : 0 < 2)
  have hL' : (sparseLength j : ℝ) * 2 ≤ sparseLength (j + 1) := by
    rw [mul_comm]
    exact_mod_cast sparseLength_double j
  have hhalf : (2 : ℝ) ^ (-β) ≤ 2⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have he : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [sparseAtom, sparseAtom, ← he, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ min (C / 2) (1 / 4) * ((sparseLength j : ℝ) * 2) ^ (-β) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hL' (by linarith)) ha
    _ = min (C / 2) (1 / 4) * (sparseLength j : ℝ) ^ (-β) * (2 : ℝ) ^ (-β) := by
      rw [Real.mul_rpow hL.le (by norm_num), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (mul_nonneg ha (by positivity))

theorem sparseAtom_tail_le {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) (j : ℕ) :
    (∑' i : ℕ, sparseAtom β C (i + j)) ≤ 2 * sparseAtom β C j := by
  have h (i : ℕ) : sparseAtom β C (i + j) ≤ sparseAtom β C j * (2⁻¹ : ℝ≥0∞) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i + 1 + j = i + j + 1 by omega, pow_succ, ← mul_assoc]
      apply (sparseAtom_step hβ hC _).trans
      gcongr
  calc
    _ ≤ ∑' i : ℕ, sparseAtom β C j * (2⁻¹ : ℝ≥0∞) ^ i := tsum_le_tsum h
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]

private theorem sparseAtom_total_le {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    (∑' i : ℕ, sparseAtom β C i) ≤ (2⁻¹ : ℝ≥0∞) := by
  have h := sparseAtom_tail_le hβ hC 0
  simp only [Nat.add_zero] at h
  refine h.trans ?_
  unfold sparseAtom
  have hpow : (sparseLength 0 : ℝ) ^ (-β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num [sparseLength]) (by linarith)
  have ha : 0 ≤ min (C / 2) (1 / 4 : ℝ) := le_min (by positivity) (by norm_num)
  have hm : ENNReal.ofReal (min (C / 2) (1 / 4) * (sparseLength 0 : ℝ) ^ (-β)) ≤
      ENNReal.ofReal (1 / 4 : ℝ) :=
    ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_right ha hpow).trans (min_le_right _ _))
  calc
    _ ≤ 2 * ENNReal.ofReal (1 / 4 : ℝ) := by gcongr
    _ = _ := by
      have h_two : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
      rw [← h_two, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (2 : ℝ) * (1 / 4) = (2 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]

/-- The fixed witness law adds all remaining mass at gap one. -/
noncomputable def sparseGap (β C : ℝ) (hβ : 1 < β) (hC : 0 < C) : PMF ℕ := by
  let total := ∑' i : ℕ, sparseAtom β C i
  refine ⟨fun k => (if k = 0 then 1 - total else 0) +
    ∑' i : ℕ, if k = sparseLength i - 1 then sparseAtom β C i else 0,
    CompleteLattice.summable.hasSum_iff.2 ?_⟩
  have htotal : total ≤ 1 := (sparseAtom_total_le hβ hC).trans (by norm_num)
  rw [tsum_add, tsum_comm (f := fun k i : ℕ =>
      if k = sparseLength i - 1 then sparseAtom β C i else 0)]
  simp [total, tsub_add_cancel_of_le (show (∑' i, sparseAtom β C i) ≤ 1 from htotal)]

private theorem sparseGap_tail_eq {β C : ℝ} (hβ : 1 < β) (hC : 0 < C)
    (k : ℕ) (hk : 1 ≤ k) :
    gapTail (sparseGap β C hβ hC) k = ∑' j : ℕ, if k < sparseLength j then sparseAtom β C j else 0 := by
  have h (i : ℕ) : sparseGap β C hβ hC (i + k) =
      ∑' j : ℕ, if i + k = sparseLength j - 1 then sparseAtom β C j else 0 := by
    change ((if i + k = 0 then 1 - (∑' j, sparseAtom β C j) else 0) + _) = _
    rw [ite_eq_right (show i + k ≠ 0 by omega), zero_add]
  simp_rw [gapTail, h]
  rw [tsum_comm]
  congr 1
  funext j
  have hL := sparseLength_ge_two j
  by_cases hkl : k < sparseLength j
  · rw [ite_eq_left hkl, tsum_eq_single (sparseLength j - 1 - k)]
    · simp [show sparseLength j - 1 - k + k = sparseLength j - 1 by omega]
    · intro i hi
      exact ite_eq_right (by omega)
  · simp only [ite_eq_right hkl, show ∀ i : ℕ, i + k ≠ sparseLength j - 1 from fun i => by omega,
      ite_false, tsum_zero]

theorem sparseGap_powerTail {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    PowerTail β C (sparseGap β C hβ hC) := by
  intro k hk
  rw [sparseGap_tail_eq hβ hC k hk]
  have hx : ∃ j, k < sparseLength j := by
    have hh (j : ℕ) : j < sparseLength j := by
      induction j with
      | zero => exact (by decide : 0 < 2).trans_le (sparseLength_ge_two _)
      | succ j ih =>
        have hstrict : sparseLength j < sparseLength (j + 1) :=
          sparseLength_strictMono (Nat.lt_succ_self j)
        exact hstrict.trans_le' (Nat.succ_le_iff.mpr ih)
    exact ⟨k, hh k⟩
  let j := Nat.find hx
  have hj : k < sparseLength j := Nat.find_spec hx
  have hshift :
      (∑' i : ℕ, if k < sparseLength i then sparseAtom β C i else 0) =
        ∑' i : ℕ, sparseAtom β C (i + j) := by
    have hdrop (d : ℕ) (hd : d ≤ j) :
        (∑' i : ℕ, if k < sparseLength i then sparseAtom β C i else 0) =
          ∑' i : ℕ, if k < sparseLength (i + d) then sparseAtom β C (i + d) else 0 := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [ih (by omega), tsum_eq_zero_add' CompleteLattice.summable]
        have hnd : ¬ k < sparseLength d := Nat.find_min hx (by omega)
        simp only [Nat.zero_add, ite_eq_right hnd, zero_add]
        congr 1
        funext i
        rw [show i + 1 + d = i + (d + 1) by omega]
    rw [hdrop j le_rfl]
    congr 1
    funext i
    exact ite_eq_left (hj.trans_le (sparseLength_strictMono.monotone (Nat.le_add_left _ _)))
  rw [hshift]
  refine (sparseAtom_tail_le hβ hC j).trans ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha : (0 : ℝ) ≤ min (C / 2) (1 / 4) := le_min (by positivity) (by norm_num)
  have h_two : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [sparseAtom, ← h_two, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul (by linarith only [min_le_left (C / 2) (1 / 4 : ℝ)])
    (Real.rpow_le_rpow_of_nonpos hk' (by exact_mod_cast hj.le) (by linarith))
    (by positivity) hC.le

theorem sparseGap_zero_pos {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) :
    0 < sparseGap β C hβ hC 0 := by
  change 0 < (1 - ∑' j, sparseAtom β C j) +
    ∑' j, if 0 = sparseLength j - 1 then sparseAtom β C j else 0
  have hs := sparseAtom_total_le hβ hC
  have h : (∑' j, sparseAtom β C j) < 1 := hs.trans_lt (by norm_num)
  exact (tsub_pos_of_lt h).trans_le le_self_add

theorem sparseGap_atom {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) (j : ℕ) :
    sparseGap β C hβ hC (sparseLength j - 1) = sparseAtom β C j := by
  have hj := sparseLength_ge_two j
  change ((if sparseLength j - 1 = 0 then 1 - ∑' i, sparseAtom β C i else 0) +
    ∑' i, if sparseLength j - 1 = sparseLength i - 1 then sparseAtom β C i else 0) = _
  rw [if_neg (by omega), zero_add, tsum_eq_single j, if_pos rfl]
  intro i hi
  have hh := sparseLength_ge_two i
  refine if_neg (fun he => hi (sparseLength_strictMono.injective ?_))
  omega

theorem sparseGap_support {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) {t : ℕ}
    (ht : sparseGap β C hβ hC t ≠ 0) : t = 0 ∨ ∃ i, t + 1 = sparseLength i := by
  by_contra! h
  change ((if t = 0 then 1 - ∑' i, sparseAtom β C i else 0) +
    ∑' i, if t = sparseLength i - 1 then sparseAtom β C i else 0) ≠ 0 at ht
  have he (i : ℕ) : t ≠ sparseLength i - 1 := by
    have hh := sparseLength_ge_two i
    intro ht'
    exact h.2 i (by omega)
  simp [h.1, he] at ht

theorem sparseGap_tail_at_length {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) (j : ℕ) :
    gapTail (sparseGap β C hβ hC) (sparseLength j) ≤ 2 * sparseAtom β C (j + 1) := by
  rw [sparseGap_tail_eq hβ hC _ (by have := sparseLength_ge_two j; omega)]
  have hdrop (d : ℕ) (hd : d ≤ j + 1) :
      (∑' i : ℕ, if sparseLength j < sparseLength i then sparseAtom β C i else 0) =
        ∑' i : ℕ, if sparseLength j < sparseLength (i + d) then sparseAtom β C (i + d) else 0 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [ih (by omega), tsum_eq_zero_add' CompleteLattice.summable]
      have hle : sparseLength d ≤ sparseLength j := sparseLength_strictMono.monotone (by omega)
      simp only [Nat.zero_add, if_neg (not_lt_of_ge hle), zero_add]
      congr 1
      funext i
      rw [show i + 1 + d = i + (d + 1) by omega]
  rw [hdrop (j + 1) le_rfl]
  simpa only [show ∀ i : ℕ, sparseLength j < sparseLength (i + (j + 1)) from
      fun i => sparseLength_strictMono (by omega), ite_true] using sparseAtom_tail_le hβ hC (j + 1)

end InfoTheory.PaperProofs.RenewalCtwRedundancy
