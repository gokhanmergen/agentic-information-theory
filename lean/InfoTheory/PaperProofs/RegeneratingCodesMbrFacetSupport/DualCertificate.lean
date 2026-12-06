import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Contraction
import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.FiniteSums

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

/-- The triangular-repair, outgoing-overlap, and ordered-repair multipliers. -/
structure DualCertificate (k : ℕ) (t : ℝ) where
  w : ℕ → ℝ
  u : ℕ → ℝ
  v : ℕ → ℝ
  w_nonneg : ∀ i ∈ Ico 1 k, 0 ≤ w i
  u_nonneg : ∀ i ∈ Ico 1 k, 0 ≤ u i
  v_nonneg : ∀ j ∈ Ico 0 k, 0 ≤ v j
  w_one : w 1 = 1
  v_eq : v 0 = v 1
  outgoing_cancel : ∀ i ∈ Ico 2 k,
    u i = (t + 1) * w (k - i) + ∑ m ∈ Ico 1 (k - i), w m
  prefix_cancel : ∀ i ∈ Ico 2 k,
    (u (i - 1) - u i) + (v (i - 1) - v i) = w i
  overlap_cancel : ∀ i ∈ Ico 1 k, (∑ j ∈ Ico 0 i, v j) = (i : ℝ) * u i

private theorem dualCertificate_three (t : ℝ) (ht : 0 ≤ t) :
    Nonempty (DualCertificate 3 t) := by
  refine ⟨⟨fun i => if i = 1 then 1 else 0, fun _ => t + 1, fun _ => t + 1,
    ?_, ?_, ?_, by simp, rfl, ?_, ?_, ?_⟩⟩
  · intro i _
    split <;> norm_num
  · intro i _
    positivity
  · intro j _
    positivity
  · intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    interval_cases i
    simp
  · intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    interval_cases i
    simp
  · intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    interval_cases i <;> simp <;> ring

private theorem dualCertificate_large (K : ℕ) (hK : 2 ≤ K) (t : ℝ) (ht : 0 ≤ t) :
    Nonempty (DualCertificate (K + 2) t) := by
  obtain ⟨w, hw, hw1, hwlast, hFP, hCL⟩ := exists_dual_weights K hK t ht
  let U (r : ℕ) : ℝ := (t + 1) * w (K + 2 - r) + ∑ m ∈ Ico 1 (K + 2 - r), w m
  let u (r : ℕ) : ℝ := U (max 2 r)
  let delta := momentAverage w
  let D (j : ℕ) : ℝ := ((j : ℝ) + 1) * u (j + 1) - (j : ℝ) * u j
  let v (j : ℕ) : ℝ := D (min K j)
  have hu0 : u 0 = u 2 := rfl
  have hu1 : u 1 = u 2 := rfl
  have hD0 : D 0 = u 1 := by simp [D]
  have hD1 : D 1 = u 1 := by simp [D, hu1]; ring
  have hv (j : ℕ) (hj : j ≤ K) : v j = D j := by simp [v, min_eq_right hj]
  have hveq : v 0 = v 1 := by rw [hv _ (by omega), hv _ (by omega), hD0, hD1]
  have hdelta (r : ℕ) (hr : 0 < r) (hrK : r ≤ K) : u r - u (r + 1) = delta r := by
    by_cases hr' : 2 ≤ r
    · have hshift : K + 2 - r = (K + 2 - (r + 1)) + 1 := by omega
      have hf := hFP r (mem_Icc.mpr ⟨hr', hrK⟩)
      have hrprev : K + 1 - r = K + 2 - (r + 1) := by omega
      rw [hrprev] at hf
      unfold u U
      rw [max_eq_right hr', max_eq_right (by omega : 2 ≤ r + 1)]
      conv_lhs =>
        arg 1
        arg 2
        rw [hshift, sum_Ico_succ_top (by omega : 1 ≤ K + 2 - (r + 1))]
      change _ = momentAverage w r
      linarith
    · obtain rfl : r = 1 := by omega
      rw [hu1, sub_self]
      exact (momentAverage_one w).symm
  have hlast : u (K + 1) = t + 1 := by
    simp [u, U, max_eq_right (by omega : 2 ≤ K + 1), show K + 2 - (K + 1) = 1 by omega, hw1]
  have hdrop : u K - u (K + 1) = w (K + 1) := (hdelta K (by omega) le_rfl).trans hwlast.symm
  have htel : u 2 - u (K + 1) = ∑ i ∈ Icc 2 K, delta i := by
    rw [sum_congr rfl (g := fun i => u i - u (i + 1)) (fun i hi => by
      have hh := mem_Icc.mp hi
      exact (hdelta i (by omega) hh.2).symm)]
    have he := sum_diff_interval u (a := 2) (b := K) (by omega)
    simpa only [← sum_neg_distrib, neg_sub] using congrArg Neg.neg he.symm
  have hG : 1 ≤ D K + u K - u 2 := by
    rw [momentAverage_sum w (by omega), ← hwlast] at htel
    have hd : D K = u (K + 1) - (K : ℝ) * w (K + 1) := by
      unfold D
      linear_combination -(K : ℝ) * hdrop
    rw [hd]
    have hp := mul_nonneg ht (hw K)
    linarith
  have hstep (j : ℕ) (hj : j < K) :
      D (j + 1) + u (j + 1) ≤ D j + u j := by
    by_cases hzero : j = 0
    · subst j
      rw [hD0, hD1, hu0, hu1]
    have hj' : 2 ≤ j + 1 := by omega
    have h1 := hdelta j (by omega) (by omega)
    have h2 := hdelta (j + 1) (by omega) (by omega)
    have hrec := momentAverage_recurrence w hj'
    rw [Nat.add_sub_cancel] at hrec
    change ((j + 1 : ℕ) + (1 : ℝ)) * delta (j + 1) -
      ((j + 1 : ℕ) - (2 : ℝ)) * delta j = w (j + 1) at hrec
    push_cast at hrec
    have he : D j + u j - (D (j + 1) + u (j + 1)) = w (j + 1) := by
      unfold D
      push_cast
      linear_combination (1 - (j : ℝ)) * h1 + ((j : ℝ) + 2) * h2 + hrec
    linarith only [he, hw (j + 1)]
  have hAnti : Antitone (fun j : ℕ => D (min K j) + u (min K j)) := by
    refine antitone_nat_of_succ_le fun j => ?_
    by_cases hj : j < K
    · simpa [min_eq_right hj.le, min_eq_right (Nat.succ_le_of_lt hj)] using hstep j hj
    · rw [min_eq_left (by omega : K ≤ j), min_eq_left (by omega : K ≤ j + 1)]
  have huAnti : Antitone (fun j : ℕ => u (min K j)) := by
    refine antitone_nat_of_succ_le fun j => ?_
    by_cases hj : j < K
    · simp only [min_eq_right hj.le, min_eq_right (Nat.succ_le_of_lt hj)]
      by_cases h : j = 0
      · subst j
        rw [hu0, hu1]
      · have hh := hdelta j (by omega) hj.le
        have hn := momentAverage_nonneg hw j
        change 0 ≤ delta j at hn
        linarith
    · rw [min_eq_left (by omega : K ≤ j), min_eq_left (by omega : K ≤ j + 1)]
  have hvpos (j : ℕ) : 0 ≤ v j := by
    have h1 := hAnti (show min K j ≤ K from min_le_left ..)
    have h2 := huAnti (Nat.zero_le j)
    simp only [min_self, min_eq_right (min_le_left K j)] at h1
    simp only [Nat.min_zero, hu0] at h2
    change D K + u K ≤ v j + u (min K j) at h1
    linarith
  refine ⟨⟨w, u, v, fun i _ => hw i, ?_, fun j _ => hvpos j, hw1, hveq, ?_, ?_, ?_⟩⟩
  · intro i _
    unfold u U
    exact add_nonneg (mul_nonneg (by positivity) (hw _)) (sum_nonneg fun j _ => hw j)
  · intro i hi
    have hi2 := (mem_Ico.mp hi).1
    exact congrArg U (max_eq_right hi2)
  · intro i hi
    obtain ⟨hi2, hik⟩ := mem_Ico.mp hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    by_cases hj : j = K
    · subst j
      change u K - u (K + 1) + (D (min K K) - D (min K (K + 1))) = _
      simpa [min_eq_left (Nat.le_succ K)] using hdrop
    · have hjK : j < K := by omega
      rw [hv j hjK.le, hv (j + 1) (by omega)]
      have h1 := hdelta j (by omega) (by omega)
      have h2 := hdelta (j + 1) (by omega) (by omega)
      have hrec := momentAverage_recurrence w hi2
      rw [Nat.add_sub_cancel] at hrec
      change (((j + 1 : ℕ) : ℝ) + 1) * delta (j + 1) -
        (((j + 1 : ℕ) : ℝ) - 2) * delta j = w (j + 1) at hrec
      unfold D
      push_cast at hrec ⊢
      linear_combination (1 - (j : ℝ)) * h1 + ((j : ℝ) + 2) * h2 + hrec
  · intro i hi
    have hik := (mem_Ico.mp hi).2
    have he (j : ℕ) (hj : j ∈ Ico 0 i) :
        v j = ((j + 1 : ℕ) : ℝ) * u (j + 1) - (j : ℝ) * u j := by
      rw [hv j (by have := (mem_Ico.mp hj).2; omega)]
      simp [D]
    rw [sum_congr rfl he, sum_Ico_diff (fun r => (r : ℝ) * u r) (Nat.zero_le i)]
    simp

theorem exists_dualCertificate {k : ℕ} (hk : 3 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
    Nonempty (DualCertificate k t) := by
  by_cases h : k = 3
  · subst k
    exact dualCertificate_three t ht
  · obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
    exact dualCertificate_large K (by omega) t ht

end InfoTheory.PaperProofs.RegeneratingCodesMbrFacet
