import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Channel

/-! Plotkin's average-distance count and extraction of short competitors. -/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open scoped BigOperators Classical
open InfoTheory

theorem sum_distance_le {I : Type*} {n : ℕ} (s : Finset I) (x : I → Word n) :
    (∑ i ∈ s, ∑ j ∈ s, (hammingDistVec (x i) (x j) : ℝ)) ≤ n * (s.card : ℝ) ^ 2 / 2 := by
  have hdist (i j : I) : (hammingDistVec (x i) (x j) : ℝ) =
      ∑ k : Fin n, if x i k = x j k then 0 else 1 := by
    unfold hammingDistVec
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : x i k = x j k <;> simp [h]
  have hbit (k : Fin n) :
      (∑ i ∈ s, ∑ j ∈ s, if x i k = x j k then (0 : ℝ) else 1) ≤ (s.card : ℝ)^2 / 2 := by
    let a (i : I) := bit (x i k)
    have hform (i j : I) : (if x i k = x j k then (0 : ℝ) else 1) =
        a i * (1 - a j) + (1 - a i) * a j := by
      cases hi : x i k <;> cases hj : x j k <;> norm_num [a, bit, hi, hj]
    simp_rw [hform, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    nlinarith [sq_nonneg ((s.card : ℝ) - 2 * ∑ i ∈ s, a i)]
  simp_rw [hdist]
  calc
    (∑ i ∈ s, ∑ j ∈ s, ∑ k : Fin n, if x i k = x j k then (0 : ℝ) else 1) =
        ∑ k : Fin n, ∑ i ∈ s, ∑ j ∈ s, if x i k = x j k then (0 : ℝ) else 1 := by
      simp_rw [Finset.sum_comm (s := s) (t := (Finset.univ : Finset (Fin n)))]
    _ ≤ ∑ _ : Fin n, (s.card : ℝ) ^ 2 / 2 := Finset.sum_le_sum fun k _ => hbit k
    _ = _ := by simp; ring

private theorem sum_filter_ge {I : Type*} (s : Finset I) {f : I → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ f i) {b : ℝ} {P : I → Prop} [DecidablePred P]
    (h : ∀ i ∈ s, P i → b ≤ f i) :
    b * ((s.filter P).card : ℝ) ≤ ∑ i ∈ s, f i := by
  calc
    _ = ∑ _ ∈ s.filter P, b := by simp [mul_comm]
    _ ≤ ∑ i ∈ s.filter P, f i := Finset.sum_le_sum fun i hi =>
      h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hn i hi

noncomputable def shortCompetitors {I : Type*} {n : ℕ} (s : Finset I)
    (x : I → Word n) (k : ℝ) (i : I) : Finset I :=
  (s.erase i).filter (fun j => (hammingDistVec (x i) (x j) : ℝ) ≤ n * (1 / 2 + 3 * k))

theorem mem_shortCompetitors {I : Type*} {n : ℕ} {s : Finset I}
    {x : I → Word n} {k : ℝ} {i j : I} (h : j ∈ shortCompetitors s x k i) :
    j ∈ s ∧ j ≠ i ∧ (hammingDistVec (x i) (x j) : ℝ) ≤ n * (1 / 2 + 3 * k) := by
  unfold shortCompetitors at h
  obtain ⟨hj, hd⟩ := Finset.mem_filter.mp h
  exact ⟨Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj, hd⟩

set_option maxHeartbeats 500000 in
/-- If no pair in a subcode is very close, at least half its rows have a
quarter of the subcode within the upper cutoff. -/
theorem many_short_competitors {I : Type*} {n : ℕ} (hn : 0 < n)
    (s : Finset I) (x : I → Word n) {k : ℝ} (hk : 0 < k) (hk₁ : k ≤ 1 / 4)
    (hsize : 4 + 1 / k ≤ (s.card : ℝ))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (n : ℝ) * (1 / 2 - k) ≤ hammingDistVec (x i) (x j)) :
    ∃ good : Finset I, good ⊆ s ∧ (s.card : ℝ) / 2 ≤ good.card ∧
      ∀ i ∈ good, (s.card : ℝ) / 4 ≤ (shortCompetitors s x k i).card := by
  let N : ℝ := s.card
  let l : ℝ := n * (1 / 2 - k)
  let d (i j : I) : ℝ := hammingDistVec (x i) (x j)
  let t (i : I) := ∑ j ∈ s.erase i, (d i j - l)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hl : 0 ≤ l := mul_nonneg hnR.le (by linarith)
  have ht_nonneg (i : I) (hi : i ∈ s) : 0 ≤ t i :=
    Finset.sum_nonneg fun j hj =>
      sub_nonneg.mpr (hsep i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
  have hcard (i : I) (hi : i ∈ s) : ((s.erase i).card : ℝ) = N - 1 := by
    have he := Finset.card_erase_add_one hi
    apply (eq_sub_iff_add_eq).mpr
    dsimp [N]
    exact_mod_cast he
  have hsum_i (i : I) (hi : i ∈ s) : t i = ∑ j ∈ s, d i j - l * (N - 1) := by
    unfold t
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard i hi, mul_comm (N - 1) l,
      ← Finset.sum_erase_add s (d i) hi]
    have he : d i i = 0 := by simp [d, hammingDistVec]
    rw [he, add_zero]
  have hs : (∑ i ∈ s, t i) ≤ N * (n / 2 + k * n * N) := by
    calc
      _ = (∑ i ∈ s, ∑ j ∈ s, d i j) - N * (l * (N - 1)) := by
        rw [Finset.sum_congr rfl hsum_i, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * N ^ 2 / 2 - N * (l * (N - 1)) := by
        exact sub_le_sub_right (sum_distance_le s x) _
      _ ≤ _ := by
        have h := mul_nonneg (mul_nonneg hk.le hnR.le) hN
        dsimp [l]
        linear_combination h
  let b : ℝ := n + 2 * k * n * N
  have hb : 0 < b := by dsimp [b]; positivity
  let good := s.filter (fun i => t i ≤ b)
  refine ⟨good, Finset.filter_subset _ _, ?_, ?_⟩
  · have he := sum_filter_ge s ht_nonneg (b := b) (P := fun i => ¬ t i ≤ b)
        (fun _ _ hi => le_of_lt (lt_of_not_ge hi))
    have hbad : (((s.filter fun i => ¬ t i ≤ b).card : ℝ)) ≤ N / 2 := by
      apply le_of_mul_le_mul_left _ hb
      have hbe : N * (n / 2 + k * n * N) = b * (N / 2) := by dsimp [b]; ring
      exact he.trans (hs.trans_eq hbe)
    have hsplit := Finset.card_filter_add_card_filter_not (s := s) (p := fun i => t i ≤ b)
    have heq : (good.card : ℝ) + (s.filter fun i => ¬ t i ≤ b).card = N := by
      dsimp [good, N]
      exact_mod_cast hsplit
    linarith
  · intro i hi
    let A := s.erase i
    let P (j : I) := d i j ≤ n * (1 / 2 + 3 * k)
    have hiS := (Finset.mem_filter.mp hi).1
    have hiB := (Finset.mem_filter.mp hi).2
    have hgap : 0 < 4 * k * (n : ℝ) := by positivity
    have hfar : 4 * k * n * ((A.filter fun j => ¬ P j).card : ℝ) ≤ t i := by
      refine sum_filter_ge A (f := fun j => d i j - l) (b := 4 * k * n) (P := fun j => ¬ P j) ?_ ?_
      · intro j hj
        exact sub_nonneg.mpr (hsep i hiS j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
      · intro j _ hj
        have h := lt_of_not_ge hj
        dsimp [P, l] at h ⊢
        linarith
    have hbound : ((A.filter fun j => ¬ P j).card : ℝ) ≤ N / 2 + 1 / (4 * k) := by
      apply le_of_mul_le_mul_left _ hgap
      have hbe : b = 4 * k * n * (N / 2 + 1 / (4 * k)) := by
        dsimp [b]
        field_simp [hk.ne']
        ring
      exact hfar.trans (hiB.trans_eq hbe)
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := P)
    have heq : ((A.filter P).card : ℝ) + (A.filter fun j => ¬ P j).card = N - 1 := by
      calc
        _ = (A.card : ℝ) := by exact_mod_cast hsplit
        _ = _ := hcard i hiS
    have hk' : 1 / (4 * k) ≤ N / 4 - 1 := by
      have hh : 1 / k ≤ N - 4 := by
        change 4 + 1 / k ≤ N at hsize
        linarith
      rw [show 1 / (4 * k) = (1 / k) / 4 by ring]
      linarith
    have hC : shortCompetitors s x k i = A.filter P := by
      ext j
      simp [shortCompetitors, A, P, d]
    rw [hC]
    change N / 4 ≤ ((A.filter P).card : ℝ)
    linarith

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
