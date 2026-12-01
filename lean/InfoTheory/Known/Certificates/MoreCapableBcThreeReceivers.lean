import InfoTheory.Problems.MoreCapableBcThreeReceivers
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.MoreCapableBcThreeReceivers`

The frozen statement asks whether the weighted sum-capacity
`bc3WeightedSumCapacity W α₁ α₂ α₃ = sup_{(R₁, R₂, R₃) ∈ C(W)} (α₁ R₁ + α₂ R₂ + α₃ R₃)`
is algorithmically computable over rational 3-receiver discrete memoryless broadcast channels
satisfying the more-capable chain `I(X; Y₁) ≥ I(X; Y₂) ≥ I(X; Y₃)` and positive integer weights
`(α₁, α₂, α₃)`.

## Certified (about exactly these objects)
* `isBC3Achievable_zero`, `zero_mem_bc3CapacityRegion` — `(0, 0, 0)` is operationally achievable
  whenever `X` is nonempty, so `bc3CapacityRegion W` is nonempty.
* `bc3Success_le` — elementary counting converse: any `(n, M₁, M₂, M₃)` code has average success
  probability at most `(|Y₁| · |Y₂| · |Y₃|)ⁿ / (M₁ · M₂ · M₃)`.
* `sum_le_of_isBC3Achievable`, `sum_le_of_mem_bc3CapacityRegion` — every rate triple in
  `bc3CapacityRegion W` satisfies `R₁ + R₂ + R₃ ≤ log₂ (|Y₁| · |Y₂| · |Y₃|)`.
* `bc3WeightedSumCapacity_nonneg`, `bc3WeightedSumCapacity_le` — for all nonnegative weights,
  `0 ≤ bc3WeightedSumCapacity W α₁ α₂ α₃ ≤ (α₁ + α₂ + α₃) · log₂ (|Y₁| · |Y₂| · |Y₃|)` (so the
  supremum is genuine, not a junk value).
* `instance_bounds` — `0 ≤ cap ≤ (α₁ + α₂ + α₃) · log₂ (b · c · d)` for every rational 3-DMBC
  instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.MoreCapableBcThreeReceivers

open InfoTheory InfoTheory.Problems.MoreCapableBcThreeReceivers

private lemma trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) (y : β) :
    W.trans x y ≤ 1 := by
  rw [← W.sum_one x]
  exact Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

private lemma power_trans_le_one {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (n : ℕ) (x : Fin n → α) (y : Fin n → β) :
    (W.power n).trans x y ≤ 1 := by
  calc (W.power n).trans x y
      = ∏ i : Fin n, W.trans (x i) (y i) := rfl
    _ ≤ ∏ _i : Fin n, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => W.nonneg _ _) (fun _ _ => trans_le_one W _ _)
    _ = 1 := by simp

private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

variable {X Y₁ Y₂ Y₃ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]

/-- `(0, 0, 0)` is operationally achievable whenever `X` is nonempty. -/
theorem isBC3Achievable_zero [Nonempty X] (W : BroadcastChannel3 X Y₁ Y₂ Y₃) :
    IsBC3Achievable W 0 0 0 := by
  refine ⟨le_rfl, le_rfl, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  dsimp only
  rw [hM]
  refine ⟨fun _ _ _ _ => Classical.arbitrary X,
    fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ⟨0, Nat.zero_lt_one⟩,
    fun _ => ⟨0, Nat.zero_lt_one⟩, ?_⟩
  have herr :
      ((1 : ℝ) / ((1 * 1 * 1 : ℕ) : ℝ)) *
        ∑ m₁ : Fin 1, ∑ m₂ : Fin 1, ∑ m₃ : Fin 1,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃,
            (if (⟨0, Nat.zero_lt_one⟩ : Fin 1) ≠ m₁ ∨
                (⟨0, Nat.zero_lt_one⟩ : Fin 1) ≠ m₂ ∨
                (⟨0, Nat.zero_lt_one⟩ : Fin 1) ≠ m₃
             then (W.power n).trans (fun _ => Classical.arbitrary X) y else 0) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m₁ _ =>
      Finset.sum_eq_zero fun m₂ _ => Finset.sum_eq_zero fun m₃ _ =>
      Finset.sum_eq_zero fun _ _ => ?_)
    have h1 : m₁ = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    have h2 : m₂ = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    have h3 : m₃ = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    simp [h1, h2, h3]
  rw [herr]
  exact hε.le

/-- `(0, 0, 0)` belongs to `bc3CapacityRegion W` whenever `X` is nonempty. -/
theorem zero_mem_bc3CapacityRegion [Nonempty X] (W : BroadcastChannel3 X Y₁ Y₂ Y₃) :
    ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ bc3CapacityRegion W :=
  subset_closure (isBC3Achievable_zero W)

/-- **Elementary counting converse.** For any `(n, M₁, M₂, M₃)` 3-receiver broadcast code
    with positive message set sizes, the average success probability `1 - P_e` is at most
    `(|Y₁| · |Y₂| · |Y₃|)ⁿ / (M₁ · M₂ · M₃)`. -/
theorem bc3Success_le (W : BroadcastChannel3 X Y₁ Y₂ Y₃) {n M₁ M₂ M₃ : ℕ}
    (hM1 : 0 < M₁) (hM2 : 0 < M₂) (hM3 : 0 < M₃)
    (enc : Fin M₁ → Fin M₂ → Fin M₃ → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂)
    (dec₃ : (Fin n → Y₃) → Fin M₃) :
    1 - ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃,
            (if dec₁ (fun i => (y i).1) ≠ m₁ ∨
                dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
                dec₃ (fun i => (y i).2.2) ≠ m₃
             then (W.power n).trans (enc m₁ m₂ m₃) y else 0) ≤
      ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) ^ n /
        ((M₁ * M₂ * M₃ : ℕ) : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < ((M₁ * M₂ * M₃ : ℕ) : ℝ) := by positivity
  have hinner : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂) (m₃ : Fin M₃),
      (∑ y : Fin n → Y₁ × Y₂ × Y₃,
        if dec₁ (fun i => (y i).1) ≠ m₁ ∨
           dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
           dec₃ (fun i => (y i).2.2) ≠ m₃
        then (W.power n).trans (enc m₁ m₂ m₃) y else 0) =
      1 - ∑ y : Fin n → Y₁ × Y₂ × Y₃,
        if dec₁ (fun i => (y i).1) = m₁ ∧
           dec₂ (fun i => (y i).2.1) = m₂ ∧
           dec₃ (fun i => (y i).2.2) = m₃
        then (W.power n).trans (enc m₁ m₂ m₃) y else 0 := by
    intro m₁ m₂ m₃
    rw [← (W.power n).sum_one (enc m₁ m₂ m₃), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : dec₁ (fun i => (y i).1) = m₁ <;>
      by_cases h2 : dec₂ (fun i => (y i).2.1) = m₂ <;>
      by_cases h3 : dec₃ (fun i => (y i).2.2) = m₃ <;>
      simp [h1, h2, h3]
  have herr :
      ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃,
            (if dec₁ (fun i => (y i).1) ≠ m₁ ∨
                dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
                dec₃ (fun i => (y i).2.2) ≠ m₃
             then (W.power n).trans (enc m₁ m₂ m₃) y else 0) =
      1 - ((1 : ℝ) / ((M₁ * M₂ * M₃ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃,
            if dec₁ (fun i => (y i).1) = m₁ ∧
               dec₂ (fun i => (y i).2.1) = m₂ ∧
               dec₃ (fun i => (y i).2.2) = m₃
            then (W.power n).trans (enc m₁ m₂ m₃) y else 0 := by
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub]
    have hcast :
        ((M₁ : ℝ) * ((M₂ : ℝ) * (M₃ : ℝ))) = ((M₁ * M₂ * M₃ : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast, one_div_mul_cancel hMpos.ne']
  have hsum_le :
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
        ∑ y : Fin n → Y₁ × Y₂ × Y₃,
          if dec₁ (fun i => (y i).1) = m₁ ∧
             dec₂ (fun i => (y i).2.1) = m₂ ∧
             dec₃ (fun i => (y i).2.2) = m₃
          then (W.power n).trans (enc m₁ m₂ m₃) y else 0) ≤
      ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) ^ n := by
    calc (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
            ∑ y : Fin n → Y₁ × Y₂ × Y₃,
              if dec₁ (fun i => (y i).1) = m₁ ∧
                 dec₂ (fun i => (y i).2.1) = m₂ ∧
                 dec₃ (fun i => (y i).2.2) = m₃
              then (W.power n).trans (enc m₁ m₂ m₃) y else 0)
        = ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂ × Y₃, ∑ m₃ : Fin M₃,
            if dec₁ (fun i => (y i).1) = m₁ ∧
               dec₂ (fun i => (y i).2.1) = m₂ ∧
               dec₃ (fun i => (y i).2.2) = m₃
            then (W.power n).trans (enc m₁ m₂ m₃) y else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m₁ : Fin M₁, ∑ y : Fin n → Y₁ × Y₂ × Y₃, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
            if dec₁ (fun i => (y i).1) = m₁ ∧
               dec₂ (fun i => (y i).2.1) = m₂ ∧
               dec₃ (fun i => (y i).2.2) = m₃
            then (W.power n).trans (enc m₁ m₂ m₃) y else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y : Fin n → Y₁ × Y₂ × Y₃, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃,
            if dec₁ (fun i => (y i).1) = m₁ ∧
               dec₂ (fun i => (y i).2.1) = m₂ ∧
               dec₃ (fun i => (y i).2.2) = m₃
            then (W.power n).trans (enc m₁ m₂ m₃) y else 0 := Finset.sum_comm
      _ = ∑ y : Fin n → Y₁ × Y₂ × Y₃,
            (W.power n).trans
              (enc (dec₁ (fun i => (y i).1)) (dec₂ (fun i => (y i).2.1))
                (dec₃ (fun i => (y i).2.2))) y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h3 : ∀ m₁ m₂,
              (∑ m₃ : Fin M₃,
                if dec₁ (fun i => (y i).1) = m₁ ∧
                   dec₂ (fun i => (y i).2.1) = m₂ ∧
                   dec₃ (fun i => (y i).2.2) = m₃
                then (W.power n).trans (enc m₁ m₂ m₃) y else 0) =
              if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂
              then (W.power n).trans (enc m₁ m₂ (dec₃ (fun i => (y i).2.2))) y else 0 := by
            intro m₁ m₂
            by_cases h : dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂
            · simp [h.1, h.2]
            · have h' : ∀ m₃, ¬ (dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂ ∧
                  dec₃ (fun i => (y i).2.2) = m₃) := fun _ hc => h ⟨hc.1, hc.2.1⟩
              simp [h, h']
          have h2 : ∀ m₁,
              (∑ m₂ : Fin M₂,
                if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂
                then (W.power n).trans (enc m₁ m₂ (dec₃ (fun i => (y i).2.2))) y else 0) =
              if dec₁ (fun i => (y i).1) = m₁
              then (W.power n).trans
                (enc m₁ (dec₂ (fun i => (y i).2.1)) (dec₃ (fun i => (y i).2.2))) y
              else 0 := by
            intro m₁
            by_cases h : dec₁ (fun i => (y i).1) = m₁
            · simp [h]
            · simp [h]
          simp_rw [h3, h2]
          simp
      _ ≤ ∑ _y : Fin n → Y₁ × Y₂ × Y₃, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => power_trans_le_one W n _ y
      _ = ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) ^ n := by
          simp [Fintype.card_prod, mul_assoc]
  rw [herr, sub_sub_cancel, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_le hMpos.le

/-- Every achievable 3-receiver rate triple satisfies `R₁ + R₂ + R₃ ≤ log₂ (|Y₁| · |Y₂| · |Y₃|)`. -/
theorem sum_le_of_isBC3Achievable [Nonempty Y₁] [Nonempty Y₂] [Nonempty Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) {R₁ R₂ R₃ : ℝ}
    (h : IsBC3Achievable W R₁ R₂ R₃) :
    R₁ + R₂ + R₃ ≤ log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) := by
  rcases h with ⟨hR1, hR2, hR3, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
  set C := ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ)
  have hCpos : 0 < C := by
    have h1 : 0 < Fintype.card Y₁ := Fintype.card_pos
    have h2 : 0 < Fintype.card Y₂ := Fintype.card_pos
    have h3 : 0 < Fintype.card Y₃ := Fintype.card_pos
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos h1 h2) h3)
  have hforn : ∀ n : ℕ, max N 1 ≤ n →
      (n : ℝ) * (R₁ + R₂ + R₃) - 4 ≤ (n : ℝ) * log2 C := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    set M₃ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₃)))
    rcases hN n hnN with ⟨enc, dec₁, dec₂, dec₃, herr⟩
    have hM1pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM2pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM3pos : 0 < M₃ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hsucc := bc3Success_le W hM1pos hM2pos hM3pos enc dec₁ dec₂ dec₃
    have hhalf : (1 / 2 : ℝ) ≤ C ^ n / ((M₁ * M₂ * M₃ : ℕ) : ℝ) := by linarith
    have hMprod_pos : (0 : ℝ) < ((M₁ * M₂ * M₃ : ℕ) : ℝ) := by positivity
    have hMprod_le : ((M₁ * M₂ * M₃ : ℕ) : ℝ) ≤ 2 * C ^ n := by
      have := (le_div_iff₀ hMprod_pos).mp hhalf
      linarith
    have hMge : ∀ R : ℝ, 0 ≤ R →
        (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤
          (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
      intro R hR
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤
          (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
        exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 <;> linarith
    have hlb : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃)) / 8 ≤ ((M₁ * M₂ * M₃ : ℕ) : ℝ) := by
      have h1 := hMge R₁ hR1
      have h2 := hMge R₂ hR2
      have h3 := hMge R₃ hR3
      have hm12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hmul := mul_le_mul hm12 h3 (by positivity) (by positivity)
      have hpow : (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * R₂) *
          (2 : ℝ) ^ ((n : ℝ) * R₃) = (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hcast : ((M₁ : ℝ) * (M₂ : ℝ)) * (M₃ : ℝ) = ((M₁ * M₂ * M₃ : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast] at hmul
      calc (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃)) / 8
          = (((2 : ℝ) ^ ((n : ℝ) * R₁) / 2) * ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2)) *
            ((2 : ℝ) ^ ((n : ℝ) * R₃) / 2) := by rw [← hpow]; ring
        _ ≤ ((M₁ * M₂ * M₃ : ℕ) : ℝ) := hmul
    have hineq : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃)) ≤ 16 * C ^ n := by linarith
    have hlog := log2_mono (by positivity) hineq
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hlhs : log2 ((2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃))) = (n : ℝ) * (R₁ + R₂ + R₃) := by
      unfold log2
      rw [Real.log_rpow (by norm_num)]
      field_simp
    have hlog16 : log2 16 = 4 := by
      unfold log2
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16, Real.log_pow]
      push_cast
      field_simp
    have hrhs : log2 (16 * C ^ n) = 4 + (n : ℝ) * log2 C := by
      unfold log2 at hlog16 ⊢
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, mul_div_assoc]
      linarith
    rw [hlhs, hrhs] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  set δ := (R₁ + R₂ + R₃) - log2 C with hδ
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ)
  set n := max (max N 1) m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 1) m
  have h4lt : 4 < (n : ℝ) * δ := by
    have : 4 / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

/-- Every point of `bc3CapacityRegion W` is componentwise nonnegative. -/
theorem nonneg_of_mem_bc3CapacityRegion (W : BroadcastChannel3 X Y₁ Y₂ Y₃)
    {r : ℝ × ℝ × ℝ} (hr : r ∈ bc3CapacityRegion W) :
    0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2 := by
  have hclosed : IsClosed { q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 } :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))
  have hsub : { q : ℝ × ℝ × ℝ | IsBC3Achievable W q.1 q.2.1 q.2.2 } ⊆
      { q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 } :=
    fun _ hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩
  exact closure_minimal hsub hclosed hr

/-- Every point of `bc3CapacityRegion W` satisfies
    `R₁ + R₂ + R₃ ≤ log₂ (|Y₁| · |Y₂| · |Y₃|)`. -/
theorem sum_le_of_mem_bc3CapacityRegion [Nonempty Y₁] [Nonempty Y₂] [Nonempty Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) {r : ℝ × ℝ × ℝ} (hr : r ∈ bc3CapacityRegion W) :
    r.1 + r.2.1 + r.2.2 ≤
      log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) := by
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ => q.1 + q.2.1 + q.2.2) :=
    (continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)
  have hclosed : IsClosed { q : ℝ × ℝ × ℝ |
      q.1 + q.2.1 + q.2.2 ≤
        log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) } :=
    isClosed_le hcont continuous_const
  have hsub : { q : ℝ × ℝ × ℝ | IsBC3Achievable W q.1 q.2.1 q.2.2 } ⊆
      { q : ℝ × ℝ × ℝ | q.1 + q.2.1 + q.2.2 ≤
        log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) } :=
    fun _ hq => sum_le_of_isBC3Achievable W hq
  exact closure_minimal hsub hclosed hr

private lemma weighted_sum_le_of_mem [Nonempty Y₁] [Nonempty Y₂] [Nonempty Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) {α₁ α₂ α₃ : ℝ}
    (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂) (h3 : 0 ≤ α₃)
    {r : ℝ × ℝ × ℝ} (hr : r ∈ bc3CapacityRegion W) :
    α₁ * r.1 + α₂ * r.2.1 + α₃ * r.2.2 ≤
      (α₁ + α₂ + α₃) * log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) := by
  obtain ⟨hr1, hr2, hr3⟩ := nonneg_of_mem_bc3CapacityRegion W hr
  have hsum := sum_le_of_mem_bc3CapacityRegion W hr
  have hle : α₁ * r.1 + α₂ * r.2.1 + α₃ * r.2.2 ≤ (α₁ + α₂ + α₃) * (r.1 + r.2.1 + r.2.2) := by
    nlinarith
  exact le_trans hle (mul_le_mul_of_nonneg_left hsum (by linarith))

theorem bc3WeightedSumCapacity_nonneg [Nonempty X] [Nonempty Y₁] [Nonempty Y₂] [Nonempty Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) {α₁ α₂ α₃ : ℝ}
    (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂) (h3 : 0 ≤ α₃) :
    0 ≤ bc3WeightedSumCapacity W α₁ α₂ α₃ := by
  have h000 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ bc3CapacityRegion W := zero_mem_bc3CapacityRegion W
  have hbdd : BddAbove
      { s : ℝ | ∃ r ∈ bc3CapacityRegion W, s = α₁ * r.1 + α₂ * r.2.1 + α₃ * r.2.2 } :=
    ⟨(α₁ + α₂ + α₃) * log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ),
      fun _ ⟨_, hr, hEq⟩ => hEq ▸ weighted_sum_le_of_mem W h1 h2 h3 hr⟩
  exact le_csSup hbdd ⟨(0, 0, 0), h000, by ring⟩

theorem bc3WeightedSumCapacity_le [Nonempty X] [Nonempty Y₁] [Nonempty Y₂] [Nonempty Y₃]
    (W : BroadcastChannel3 X Y₁ Y₂ Y₃) {α₁ α₂ α₃ : ℝ}
    (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂) (h3 : 0 ≤ α₃) :
    bc3WeightedSumCapacity W α₁ α₂ α₃ ≤
      (α₁ + α₂ + α₃) * log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ : ℕ) : ℝ) := by
  have hne :
      ({ s : ℝ | ∃ r ∈ bc3CapacityRegion W, s = α₁ * r.1 + α₂ * r.2.1 + α₃ * r.2.2 }).Nonempty :=
    ⟨0, (0, 0, 0), zero_mem_bc3CapacityRegion W, by ring⟩
  exact csSup_le hne fun _ ⟨_, hr, hEq⟩ => hEq ▸ weighted_sum_le_of_mem W h1 h2 h3 hr

/-- Bounds for every rational 3-DMBC instance quantified in `Statement`. -/
theorem instance_bounds {a b c d : ℕ} (v : Fin a → Fin b → Fin c → Fin d → ℕ)
    (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, ∑ y₃, v x y₁ y₂ y₃) (ha : 0 < a) (α₁ α₂ α₃ : ℕ) :
    0 ≤ bc3WeightedSumCapacity (dmbc3OfWeights v hv) (α₁ : ℝ) (α₂ : ℝ) (α₃ : ℝ) ∧
      bc3WeightedSumCapacity (dmbc3OfWeights v hv) (α₁ : ℝ) (α₂ : ℝ) (α₃ : ℝ) ≤
        ((α₁ : ℝ) + (α₂ : ℝ) + (α₃ : ℝ)) * log2 ((b * c * d : ℕ) : ℝ) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hb : 0 < b := by
    have := hv ⟨0, ha⟩
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at this
    · exact h
  have hc : 0 < c := by
    have := hv ⟨0, ha⟩
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at this
    · exact h
  have hd : 0 < d := by
    have := hv ⟨0, ha⟩
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at this
    · exact h
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨bc3WeightedSumCapacity_nonneg _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), ?_⟩
  simpa using bc3WeightedSumCapacity_le (dmbc3OfWeights v hv)
    (Nat.cast_nonneg α₁) (Nat.cast_nonneg α₂) (Nat.cast_nonneg α₃)

end InfoTheory.Known.Certificates.MoreCapableBcThreeReceivers
