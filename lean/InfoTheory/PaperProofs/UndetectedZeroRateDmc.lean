import Mathlib

/-! # Finite combinatorics for the zero-rate undetected-error exponent of DMCs

This module proves the deterministic counting steps used in the converse of the
2026-12-07 attempt on `undetected-error-exponent-dmc`:

* `quadratic_plotkin`: for any finite input alphabet and any pairwise cost `D`, the sum over
  ordered codeword pairs of the additive cost `∑ₖ D(xᵢₖ, xⱼₖ)` is at most `n N² F`, where `F`
  bounds the quadratic form `∑ P(x) P(x') D(x,x')` over probability vectors `P`.  With
  `D(x,x') = D(W_x ‖ W_{x'})` this is the Plotkin step at Telatar's zero-rate value.
* `many_near_rows` / `dmc_near_competitors`: if all off-diagonal costs of a subcode exceed a
  lower cutoff, at least half of its rows have many competitors below an upper cutoff.
* `gram_offdiag_sum_ge`, `rows_with_large_mean`, `row_many_above`: the per-row averaging used
  in the sharp-constant BSC converse, where off-diagonal correlations are bounded above and the
  Gram matrix of ±1 codewords is positive semidefinite.

The analytic minoration (Sudakov–Fernique plus Lindeberg replacement) is cited in the attempt
and is not formalized here.
-/

namespace InfoTheory.PaperProofs.UndetectedZeroRateDmc

open scoped BigOperators
open Finset

/-! ### Quadratic-form Plotkin bound -/

/-- Fibre counts turn a double sum over code rows into the quadratic form of the column type. -/
theorem double_sum_eq_type {X I : Type*} [Fintype X] [DecidableEq X]
    (D : X → X → ℝ) (s : Finset I) (v : I → X) :
    ∑ i ∈ s, ∑ j ∈ s, D (v i) (v j) =
      ∑ x, ∑ x', ((s.filter fun i => v i = x).card : ℝ) *
        ((s.filter fun j => v j = x').card : ℝ) * D x x' := by
  have hinner (i : I) : ∑ j ∈ s, D (v i) (v j) =
      ∑ x', ((s.filter fun j => v j = x').card : ℝ) * D (v i) x' := by
    rw [← Finset.sum_fiberwise s v (fun j => D (v i) (v j))]
    apply Finset.sum_congr rfl
    intro x' _
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
    simp
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise s v
    (fun i => ∑ x', ((s.filter fun j => v j = x').card : ℝ) * D (v i) x')]
  apply Finset.sum_congr rfl
  intro x _
  have hrow : ∀ i ∈ s.filter (fun i => v i = x),
      ∑ x', ((s.filter fun j => v j = x').card : ℝ) * D (v i) x' =
        ∑ x', ((s.filter fun j => v j = x').card : ℝ) * D x x' := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x' _
  ring

/-- **Quadratic-form Plotkin bound.** If `F` bounds `∑ P(x)P(x')D(x,x')` over all probability
vectors, then the ordered-pair sum of the additive cost over a nonempty subcode is at most
`n N² F`. -/
theorem quadratic_plotkin {X I : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (D : X → X → ℝ) (F : ℝ)
    (hF : ∀ P : X → ℝ, (∀ x, 0 ≤ P x) → ∑ x, P x = 1 →
      ∑ x, ∑ x', P x * P x' * D x x' ≤ F)
    (s : Finset I) (hs : s.Nonempty) (w : I → Fin n → X) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k, D (w i k) (w j k) ≤ (n : ℝ) * (s.card : ℝ) ^ 2 * F := by
  have hNpos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have key : ∀ k : Fin n, ∑ i ∈ s, ∑ j ∈ s, D (w i k) (w j k) ≤ (s.card : ℝ) ^ 2 * F := by
    intro k
    let c : X → ℝ := fun x => ((s.filter fun i => w i k = x).card : ℝ)
    let P : X → ℝ := fun x => c x / s.card
    have hP0 : ∀ x, 0 ≤ P x := fun x => by positivity
    have hc1 : ∑ x, c x = s.card := by
      have h := Finset.sum_fiberwise s (fun i => w i k) (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact h
    have hP1 : ∑ x, P x = 1 := by
      simp only [P]
      rw [← Finset.sum_div, hc1, div_self hNpos.ne']
    have hq := hF P hP0 hP1
    have hrw : ∑ i ∈ s, ∑ j ∈ s, D (w i k) (w j k) =
        (s.card : ℝ) ^ 2 * ∑ x, ∑ x', P x * P x' * D x x' := by
      rw [double_sum_eq_type D s (fun i => w i k), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x' _
      simp only [P, c]
      field_simp
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  calc
    ∑ i ∈ s, ∑ j ∈ s, ∑ k, D (w i k) (w j k) =
        ∑ k, ∑ i ∈ s, ∑ j ∈ s, D (w i k) (w j k) := by
      simp_rw [Finset.sum_comm (s := s) (t := (Finset.univ : Finset (Fin n)))]
    _ ≤ ∑ _k : Fin n, (s.card : ℝ) ^ 2 * F := Finset.sum_le_sum fun k _ => key k
    _ = _ := by simp; ring

/-! ### Extraction of rows with many near competitors -/

private theorem card_mul_le_sum {I : Type*} (s : Finset I) {f : I → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ f i) {b : ℝ} {P : I → Prop} [DecidablePred P]
    (h : ∀ i ∈ s, P i → b ≤ f i) :
    b * ((s.filter P).card : ℝ) ≤ ∑ i ∈ s, f i := by
  calc
    _ = ∑ _i ∈ s.filter P, b := by simp [mul_comm]
    _ ≤ ∑ i ∈ s.filter P, f i := Finset.sum_le_sum fun i hi =>
      h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i hi _ => hn i hi

/-- **Row extraction.** Let `μ` be a real matrix on a finite index set `s` (of size `N`) whose
off-diagonal entries are at least `l`, and whose total off-diagonal excess over `l` is at most
`N (a + g N)`.  Then at least `N/2` rows have at least `N/2 - 1 - a/(2g)` off-diagonal entries
below `l + 4g`. -/
theorem many_near_rows {I : Type*} [DecidableEq I] (s : Finset I) (μ : I → I → ℝ)
    {l a g : ℝ} (ha : 0 ≤ a) (hg : 0 < g)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l ≤ μ i j)
    (htot : ∑ i ∈ s, ∑ j ∈ s.erase i, (μ i j - l) ≤ (s.card : ℝ) * (a + g * s.card)) :
    ∃ good ⊆ s, (s.card : ℝ) / 2 ≤ good.card ∧
      ∀ i ∈ good, (s.card : ℝ) / 2 - 1 - a / (2 * g) ≤
        (((s.erase i).filter fun j => μ i j < l + 4 * g).card : ℝ) := by
  classical
  set N : ℝ := (s.card : ℝ) with hNdef
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let t (i : I) := ∑ j ∈ s.erase i, (μ i j - l)
  have ht_nonneg (i : I) (hi : i ∈ s) : 0 ≤ t i :=
    Finset.sum_nonneg fun j hj =>
      sub_nonneg.mpr (hsep i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
  have hcard (i : I) (hi : i ∈ s) : ((s.erase i).card : ℝ) = N - 1 := by
    have he := Finset.card_erase_add_one hi
    apply (eq_sub_iff_add_eq).mpr
    rw [hNdef]
    exact_mod_cast he
  let b : ℝ := 2 * (a + g * N)
  have hb : 0 < b ∨ N = 0 := by
    rcases eq_or_lt_of_le hN with h | h
    · exact Or.inr h.symm
    · exact Or.inl (by positivity)
  let good := s.filter (fun i => t i ≤ b)
  refine ⟨good, Finset.filter_subset _ _, ?_, ?_⟩
  · rcases hb with hb | hN0
    · have he := card_mul_le_sum s ht_nonneg (b := b) (P := fun i => ¬ t i ≤ b)
        (fun _ _ hi => le_of_lt (lt_of_not_ge hi))
      have hbad : (((s.filter fun i => ¬ t i ≤ b).card : ℝ)) ≤ N / 2 := by
        apply le_of_mul_le_mul_left _ hb
        have hbe : N * (a + g * N) = b * (N / 2) := by simp only [b]; ring
        exact he.trans (htot.trans_eq hbe)
      have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun i => t i ≤ b)
      have heq : (good.card : ℝ) + (s.filter fun i => ¬ t i ≤ b).card = N := by
        simp only [good, hNdef]
        exact_mod_cast hsplit
      linarith
    · rw [hN0]; simp
  · intro i hi
    have hiS := (Finset.mem_filter.mp hi).1
    have hiB : t i ≤ b := (Finset.mem_filter.mp hi).2
    let A := s.erase i
    let P (j : I) := μ i j < l + 4 * g
    have hfar : 4 * g * ((A.filter fun j => ¬ P j).card : ℝ) ≤ t i := by
      refine card_mul_le_sum A (f := fun j => μ i j - l) (b := 4 * g)
        (P := fun j => ¬ P j) ?_ ?_
      · intro j hj
        exact sub_nonneg.mpr
          (hsep i hiS j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
      · intro j _ hj
        have h := le_of_not_gt hj
        linarith
    have hgap : 0 < 4 * g := by positivity
    have hbound : ((A.filter fun j => ¬ P j).card : ℝ) ≤ a / (2 * g) + N / 2 := by
      apply le_of_mul_le_mul_left _ hgap
      have hbe : b = 4 * g * (a / (2 * g) + N / 2) := by
        simp only [b]
        field_simp
        ring
      exact hfar.trans (hiB.trans_eq hbe)
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) P
    have heq : ((A.filter P).card : ℝ) + (A.filter fun j => ¬ P j).card = N - 1 := by
      calc
        _ = (A.card : ℝ) := by exact_mod_cast hsplit
        _ = _ := hcard i hiS
    change N / 2 - 1 - a / (2 * g) ≤ ((A.filter P).card : ℝ)
    linarith

/-- **Near competitors for a general DMC code.** Let `D` be a pairwise cost with zero diagonal
whose quadratic form is bounded by `F`, and let `μ i j = ∑ₖ D(wᵢₖ, wⱼₖ)` be the additive cost of
codewords `w`.  If every off-diagonal cost in the subcode `s` is at least `n(F-κ)`, then at least
half of the rows of `s` have at least `N/2 - 1 - F/(2κ)` competitors of cost below
`n(F+3κ)`. -/
theorem dmc_near_competitors {X I : Type*} [Fintype X] [DecidableEq X] [DecidableEq I] {n : ℕ}
    (hn : 0 < n) (D : X → X → ℝ) (hD0 : ∀ x, D x x = 0) {F κ : ℝ} (hF0 : 0 ≤ F) (hκ : 0 < κ)
    (hF : ∀ P : X → ℝ, (∀ x, 0 ≤ P x) → ∑ x, P x = 1 →
      ∑ x, ∑ x', P x * P x' * D x x' ≤ F)
    (s : Finset I) (w : I → Fin n → X)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (n : ℝ) * (F - κ) ≤ ∑ k, D (w i k) (w j k)) :
    ∃ good ⊆ s, (s.card : ℝ) / 2 ≤ good.card ∧
      ∀ i ∈ good, (s.card : ℝ) / 2 - 1 - F / (2 * κ) ≤
        (((s.erase i).filter fun j =>
          ∑ k, D (w i k) (w j k) < (n : ℝ) * (F + 3 * κ)).card : ℝ) := by
  classical
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨∅, by simp [hs], by simp [hs], by simp⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let μ : I → I → ℝ := fun i j => ∑ k, D (w i k) (w j k)
  set N : ℝ := (s.card : ℝ) with hNdef
  have hdiag (i : I) : μ i i = 0 := by simp [μ, hD0]
  have hcard (i : I) (hi : i ∈ s) : ((s.erase i).card : ℝ) = N - 1 := by
    have he := Finset.card_erase_add_one hi
    apply (eq_sub_iff_add_eq).mpr
    rw [hNdef]
    exact_mod_cast he
  have hrow (i : I) (hi : i ∈ s) :
      ∑ j ∈ s.erase i, (μ i j - (n : ℝ) * (F - κ)) =
        ∑ j ∈ s, μ i j - (N - 1) * ((n : ℝ) * (F - κ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard i hi,
      ← Finset.sum_erase_add s (μ i) hi, hdiag, add_zero]
  have hpl := quadratic_plotkin D F hF s hs w
  have htot : ∑ i ∈ s, ∑ j ∈ s.erase i, (μ i j - (n : ℝ) * (F - κ)) ≤
      N * ((n : ℝ) * F + (n : ℝ) * κ * N) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hN1 : 0 ≤ N := Nat.cast_nonneg _
    have : ∑ i ∈ s, ∑ j ∈ s, μ i j ≤ (n : ℝ) * N ^ 2 * F := hpl
    nlinarith [mul_nonneg (mul_nonneg hnR.le hκ.le) hN1]
  obtain ⟨good, hsub, hcardg, hgood⟩ :=
    many_near_rows s μ (l := (n : ℝ) * (F - κ)) (a := (n : ℝ) * F) (g := (n : ℝ) * κ)
      (by positivity) (by positivity) hsep htot
  refine ⟨good, hsub, hcardg, fun i hi => ?_⟩
  have h := hgood i hi
  have he1 : (n : ℝ) * F / (2 * ((n : ℝ) * κ)) = F / (2 * κ) := by
    field_simp
  have he2 : (n : ℝ) * (F - κ) + 4 * ((n : ℝ) * κ) = (n : ℝ) * (F + 3 * κ) := by ring
  rw [he1, he2] at h
  exact h

/-! ### Per-row averaging for the sharp BSC converse -/

/-- The Gram matrix of real vectors is positive semidefinite: with `⟨cᵢ,cᵢ⟩ = n` for every
row, the off-diagonal sum is at least `-N n`. -/
theorem gram_offdiag_sum_ge {I : Type*} [DecidableEq I] {n : ℕ} (s : Finset I)
    (c : I → Fin n → ℝ) (hnorm : ∀ i ∈ s, ∑ k, c i k * c i k = n) :
    -((s.card : ℝ) * n) ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, ∑ k, c i k * c j k := by
  have hpsd : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k, c i k * c j k := by
    have h : ∑ i ∈ s, ∑ j ∈ s, ∑ k, c i k * c j k = ∑ k, (∑ i ∈ s, c i k) ^ 2 := by
      simp_rw [sq, Finset.sum_mul_sum]
      simp_rw [Finset.sum_comm (s := s) (t := (Finset.univ : Finset (Fin n)))]
    rw [h]
    positivity
  have hsplit (i : I) (hi : i ∈ s) : ∑ j ∈ s, ∑ k, c i k * c j k =
      ∑ j ∈ s.erase i, ∑ k, c i k * c j k + n := by
    rw [← Finset.sum_erase_add s _ hi, hnorm i hi]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hpsd
  linarith

/-- **Rows with large mean.** Let `a` be a real matrix on `s` (size `N ≥ 2`) whose off-diagonal
entries are at most `κ` and whose off-diagonal sum is at least `-N β`.  For `θ > 0`, the rows
with off-diagonal row sum at least `-θ(N-1)` number at least
`N(θ(N-1) - β) / ((θ+κ)(N-1))`. -/
theorem rows_with_large_mean {I : Type*} [DecidableEq I] (s : Finset I) (a : I → I → ℝ)
    {κ β θ : ℝ} (hN : 2 ≤ s.card)
    (hup : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i j ≤ κ)
    (hsum : -((s.card : ℝ) * β) ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, a i j) :
    (s.card : ℝ) * (θ * ((s.card : ℝ) - 1) - β) ≤
      (θ + κ) * ((s.card : ℝ) - 1) *
        ((s.filter fun i => -(θ * ((s.card : ℝ) - 1)) ≤ ∑ j ∈ s.erase i, a i j).card : ℝ) := by
  classical
  set N : ℝ := (s.card : ℝ) with hNdef
  have hN1 : 1 ≤ N - 1 := by
    have : (2 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
    linarith
  let S (i : I) := ∑ j ∈ s.erase i, a i j
  let P (i : I) := -(θ * (N - 1)) ≤ S i
  have hcard (i : I) (hi : i ∈ s) : ((s.erase i).card : ℝ) = N - 1 := by
    have he := Finset.card_erase_add_one hi
    apply (eq_sub_iff_add_eq).mpr
    rw [hNdef]
    exact_mod_cast he
  have hSup (i : I) (hi : i ∈ s) : S i ≤ κ * (N - 1) := by
    calc
      S i ≤ ∑ _j ∈ s.erase i, κ := Finset.sum_le_sum fun j hj =>
        hup i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      _ = κ * (N - 1) := by rw [Finset.sum_const, nsmul_eq_mul, hcard i hi]; ring
  let G := s.filter P
  let B := s.filter fun i => ¬ P i
  have hsplitc := Finset.card_filter_add_card_filter_not (s := s) P
  have hcards : (G.card : ℝ) + B.card = N := by
    simp only [G, B, hNdef]
    exact_mod_cast hsplitc
  have hsumsplit := Finset.sum_filter_add_sum_filter_not s P S
  have hG : ∑ i ∈ G, S i ≤ G.card * (κ * (N - 1)) := by
    calc
      ∑ i ∈ G, S i ≤ ∑ _i ∈ G, κ * (N - 1) :=
        Finset.sum_le_sum fun i hi => hSup i (Finset.mem_filter.mp hi).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ i ∈ B, S i ≤ B.card * (-(θ * (N - 1))) := by
    calc
      ∑ i ∈ B, S i ≤ ∑ _i ∈ B, -(θ * (N - 1)) :=
        Finset.sum_le_sum fun i hi => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have htot : -(N * β) ≤ ∑ i ∈ G, S i + ∑ i ∈ B, S i := by
    rw [hsumsplit]; exact hsum
  change N * (θ * (N - 1) - β) ≤ (θ + κ) * (N - 1) * (G.card : ℝ)
  have hBc : (B.card : ℝ) = N - G.card := by linarith
  rw [hBc] at hB
  nlinarith

/-- **Many entries above a cutoff in a good row.** If a row of length `N - 1` has all entries
at most `κ` and sum at least `-θ(N-1)`, then for `τ ≥ θ` at least `(τ-θ)(N-1)/(κ+τ)` of its
entries are at least `-τ`. -/
theorem row_many_above {J : Type*} (r : Finset J) (a : J → ℝ) {κ θ τ : ℝ}
    (hup : ∀ j ∈ r, a j ≤ κ) (hsum : -(θ * r.card) ≤ ∑ j ∈ r, a j) :
    (τ - θ) * r.card ≤ (κ + τ) * ((r.filter fun j => -τ ≤ a j).card : ℝ) := by
  classical
  let P (j : J) := -τ ≤ a j
  let G := r.filter P
  let B := r.filter fun j => ¬ P j
  have hsplitc := Finset.card_filter_add_card_filter_not (s := r) P
  have hcards : (G.card : ℝ) + B.card = r.card := by
    simp only [G, B]
    exact_mod_cast hsplitc
  have hsumsplit := Finset.sum_filter_add_sum_filter_not r P a
  have hG : ∑ j ∈ G, a j ≤ G.card * κ := by
    calc
      ∑ j ∈ G, a j ≤ ∑ _j ∈ G, κ :=
        Finset.sum_le_sum fun j hj => hup j (Finset.mem_filter.mp hj).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ j ∈ B, a j ≤ B.card * (-τ) := by
    calc
      ∑ j ∈ B, a j ≤ ∑ _j ∈ B, -τ :=
        Finset.sum_le_sum fun j hj => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  change (τ - θ) * r.card ≤ (κ + τ) * (G.card : ℝ)
  have hBc : (B.card : ℝ) = r.card - G.card := by linarith
  rw [hBc] at hB
  rw [← hsumsplit] at hsum
  nlinarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.UndetectedZeroRateDmc
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.UndetectedZeroRateDmc
