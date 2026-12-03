import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Thm1B4

/-!
# Lemma 5 (distance–non-uniformity trade-off)

For a coordinate distribution `p ∈ Δ₄`, `topTwo p = max_{a ≠ b} (p_a + p_b)` is the sum
`p_(1) + p_(2)` of its two largest entries, the coordinate excess is `e(p) = topTwo p - 1/2`,
and `Δ(C) = (1/n) ∑_i e(p_i)`.  Lemma 5: every 4-hash code with `M ≥ 3` and every pair of
distinct codewords satisfy `d_H(x, y)/n ≥ 2 (((M-2)/M) log₂(M-2)/n - Δ(C))`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity
open InfoTheory.Solutions.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-- The ordered pairs of distinct symbols. -/
def distinctPairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun ab => ab.1 ≠ ab.2)

lemma distinctPairs_nonempty : distinctPairs.Nonempty :=
  ⟨(0, 1), Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩⟩

/-- `topTwo p = max_{a ≠ b} (p_a + p_b) = p_(1) + p_(2)`. -/
noncomputable def topTwo (p : Fin 4 → ℝ) : ℝ :=
  distinctPairs.sup' distinctPairs_nonempty (fun ab => p ab.1 + p ab.2)

/-- Coordinate non-uniformity excess `e(p) = p_(1) + p_(2) - 1/2`. -/
noncomputable def excess (p : Fin 4 → ℝ) : ℝ := topTwo p - 1 / 2

/-- Average excess `Δ(C) = (1/n) ∑_i e(p_i)`. -/
noncomputable def avgExcess {n : ℕ} (C : Finset (Fin n → Fin 4)) : ℝ :=
  (∑ i : Fin n, excess (colFreq C i)) / n

/-- Hamming distance. -/
def hammingDist4 {n : ℕ} (x y : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

lemma le_topTwo (p : Fin 4 → ℝ) {a b : Fin 4} (hab : a ≠ b) : p a + p b ≤ topTwo p :=
  Finset.le_sup' (f := fun ab : Fin 4 × Fin 4 => p ab.1 + p ab.2)
    (Finset.mem_filter.2 ⟨Finset.mem_univ (a, b), hab⟩)

lemma topTwo_attained (p : Fin 4 → ℝ) : ∃ a b : Fin 4, a ≠ b ∧ topTwo p = p a + p b := by
  obtain ⟨ab, hab, h⟩ := Finset.exists_mem_eq_sup' distinctPairs_nonempty
    (fun ab : Fin 4 × Fin 4 => p ab.1 + p ab.2)
  exact ⟨ab.1, ab.2, (Finset.mem_filter.1 hab).2, h⟩

lemma univ_eq_four (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
  revert a b c d; decide

lemma sum_four_distinct (f : Fin 4 → ℝ) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ x : Fin 4, f x = f a + f b + f c + f d := by
  rw [univ_eq_four a b c d hab hac had hbc hbd hcd, Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton]
  ring

/-- For distinct `a, b ∈ Fin 4` the complementary pair `{c, d}`. -/
lemma exists_compl_pair (a b : Fin 4) (hab : a ≠ b) :
    ∃ c d : Fin 4, c ≠ d ∧ ∀ f : Fin 4 → ℝ, ∑ x : Fin 4, f x = f a + f b + f c + f d := by
  have h : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    decide
  obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ := h a b hab
  exact ⟨c, d, hcd, fun f => sum_four_distinct f a b c d hab hac had hbc hbd hcd⟩

/-- `p_a + p_b ≥ p_(3) + p_(4) = 1 - topTwo p` for distinct `a, b`. -/
lemma one_sub_topTwo_le (p : Fin 4 → ℝ) (hsum : ∑ a : Fin 4, p a = 1) {a b : Fin 4}
    (hab : a ≠ b) : 1 - topTwo p ≤ p a + p b := by
  obtain ⟨c, d, hcd, hdec⟩ := exists_compl_pair a b hab
  have h1 := le_topTwo p hcd
  have h2 := hdec p
  linarith

/-- `0 ≤ e(p) ≤ 1/2` on `Δ₄`. -/
lemma excess_mem (p : Fin 4 → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a : Fin 4, p a = 1) :
    0 ≤ excess p ∧ excess p ≤ 1 / 2 := by
  unfold excess
  constructor
  · have h1 := le_topTwo p (show (0 : Fin 4) ≠ 1 by decide)
    have h2 := le_topTwo p (show (2 : Fin 4) ≠ 3 by decide)
    rw [Fin.sum_univ_four] at hsum
    linarith
  · obtain ⟨a, b, hab, h⟩ := topTwo_attained p
    obtain ⟨c, d, _, hdec⟩ := exists_compl_pair a b hab
    have := hdec p
    linarith [hp0 c, hp0 d]

/-- `|{z ∈ C : z_i ∉ {a, b}}| / M = 1 - p_{i,a} - p_{i,b}` for `a ≠ b`. -/
lemma filter_ne_ne_div {n : ℕ} {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty) (i : Fin n)
    {a b : Fin 4} (hab : a ≠ b) :
    ((C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card : ℝ) / C.card =
      1 - colFreq C i a - colFreq C i b := by
  classical
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hdisj : Disjoint (C.filter (fun z => z i = a)) (C.filter (fun z => z i = b)) := by
    refine Finset.disjoint_left.2 fun z hza hzb => hab ?_
    exact (Finset.mem_filter.1 hza).2.symm.trans (Finset.mem_filter.1 hzb).2
  have hcard_eq :
      (C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card +
        (C.filter (fun z => z i = a)).card + (C.filter (fun z => z i = b)).card = C.card := by
    have hunion :
        (C.filter (fun z => z i ≠ a ∧ z i ≠ b)) ∪
          ((C.filter (fun z => z i = a)) ∪ (C.filter (fun z => z i = b))) = C := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        by_cases h1 : z i = a
        · right; left; exact ⟨hz, h1⟩
        · by_cases h2 : z i = b
          · right; right; exact ⟨hz, h2⟩
          · left; exact ⟨hz, h1, h2⟩
    have hdisj2 : Disjoint (C.filter (fun z => z i ≠ a ∧ z i ≠ b))
        ((C.filter (fun z => z i = a)) ∪ (C.filter (fun z => z i = b))) := by
      refine Finset.disjoint_left.2 fun z h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_union] at h1 h2
      rcases h2 with ⟨_, hza⟩ | ⟨_, hzb⟩
      · exact h1.2.1 hza
      · exact h1.2.2 hzb
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj] at this
    omega
  have hR : ((C.filter (fun z => z i ≠ a ∧ z i ≠ b)).card : ℝ) +
      ((C.filter (fun z => z i = a)).card : ℝ) +
      ((C.filter (fun z => z i = b)).card : ℝ) = (C.card : ℝ) := by exact_mod_cast hcard_eq
  dsimp only [colFreq]
  field_simp [hCpos.ne']
  linarith

/-- **Lemma 5 (Distance–Non-Uniformity Trade-off).** For a 4-hash code `C ⊆ [4]^n` (`n ≥ 1`)
of size `M ≥ 3` and distinct `x, y ∈ C`:
`d_H(x, y)/n ≥ 2 (((M-2)/M) log₂(M-2)/n - Δ(C))`; hence `δ(C) ≥ 2(… - Δ(C))`. -/
theorem lemma5 {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → Fin 4)} (hC : IsFourHashCode n C)
    (hcard : 3 ≤ C.card) {x y : Fin n → Fin 4} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    2 * (((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) / n - avgExcess C) ≤
      (hammingDist4 x y : ℝ) / n := by
  classical
  have hne : C.Nonempty := Finset.card_pos.1 (by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hH := hansel_fourHash hC hcard hx hy hxy
  have hterm : ∀ i : Fin n,
      (if x i ≠ y i then ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card else 0)
        ≤ (if x i ≠ y i then (1 : ℝ) / 2 else 0) + excess (colFreq C i) := by
    intro i
    have he := (excess_mem (colFreq C i) (colFreq_nonneg C i) (sum_colFreq hne i)).1
    split_ifs with h
    · rw [filter_ne_ne_div hne i h]
      have := one_sub_topTwo_le (colFreq C i) (sum_colFreq hne i) h
      unfold excess; linarith
    · linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_add_distrib] at hsum
  have hd : (∑ i : Fin n, if x i ≠ y i then (1 : ℝ) / 2 else 0) = (hammingDist4 x y : ℝ) / 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [hammingDist4]; ring
  have hΔ : ∑ i : Fin n, excess (colFreq C i) = n * avgExcess C := by
    unfold avgExcess; field_simp
  rw [hd, hΔ] at hsum
  have key : ((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) ≤
      (hammingDist4 x y : ℝ) / 2 + n * avgExcess C := hH.trans hsum
  rw [le_div_iff₀ hnR]
  have : 2 * (((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ) / n - avgExcess C) * n =
      2 * (((C.card - 2 : ℝ) / C.card) * log2 (C.card - 2 : ℝ)) - 2 * (n * avgExcess C) := by
    field_simp
  rw [this]
  linarith

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
