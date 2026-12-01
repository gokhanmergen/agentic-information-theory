import InfoTheory.Problems.LessNoisyBcFourReceivers
import InfoTheory.Known
import InfoTheory.Bridge

/-!
# Certificate for `InfoTheory.Problems.LessNoisyBcFourReceivers`

The frozen statement asks whether, for every finite-alphabet 4-receiver discrete memoryless
broadcast channel satisfying the less-noisy chain `Y₁ ≽ Y₂ ≽ Y₃ ≽ Y₄`, the operational
private-message capacity region `bc4CapacityRegion W` equals the 4-level superposition coding
region `supCoding4Region W`.

## Certified (about exactly these objects)
* `isBC4Achievable_zero`, `zero_mem_bc4CapacityRegion` — `(0, 0, 0, 0)` is operationally
  achievable whenever `X` is nonempty, so `bc4CapacityRegion W` is nonempty.
* `zero_mem_supCoding4Region` — `(0, 0, 0, 0)` lies in `supCoding4Region W` whenever `X` is
  nonempty (taking all auxiliaries constant on `Fin 1`), so neither side of `Statement` is
  vacuously empty.
* `bc4Success_le` — elementary counting converse: any `(n, M₁, M₂, M₃, M₄)` code has average
  success probability at most `(|Y₁| · |Y₂| · |Y₃| · |Y₄|)ⁿ / (M₁ · M₂ · M₃ · M₄)`.
* `sum_le_of_isBC4Achievable`, `sum_le_of_mem_bc4CapacityRegion` — every rate tuple in
  `bc4CapacityRegion W` satisfies `R₁ + R₂ + R₃ + R₄ ≤ log₂ (|Y₁| · |Y₂| · |Y₃| · |Y₄|)`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.LessNoisyBcFourReceivers

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.LessNoisyBcFourReceivers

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

variable {X Y₁ Y₂ Y₃ Y₄ : Type*}
  [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]

/-- `(0, 0, 0, 0)` is operationally achievable whenever `X` is nonempty. -/
theorem isBC4Achievable_zero [Nonempty X] (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) :
    IsBC4Achievable W 0 0 0 0 := by
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  dsimp only
  rw [hM]
  refine ⟨fun _ _ _ _ _ => Classical.arbitrary X,
    fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ⟨0, Nat.zero_lt_one⟩,
    fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ⟨0, Nat.zero_lt_one⟩, ?_⟩
  have herr :
      ((1 : ℝ) / ((1 * 1 * 1 * 1 : ℕ) : ℝ)) *
        ∑ m₁ : Fin 1, ∑ m₂ : Fin 1, ∑ m₃ : Fin 1, ∑ m₄ : Fin 1,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            (if (⟨0, Nat.zero_lt_one⟩ : Fin 1) ≠ m₁ ∨
                (⟨0, Nat.zero_lt_one⟩ : Fin 1) ≠ m₂ ∨
                (⟨0, Nat.zero_lt_one⟩ : Fin 1) ≠ m₃ ∨
                (⟨0, Nat.zero_lt_one⟩ : Fin 1) ≠ m₄
             then (W.power n).trans (fun _ => Classical.arbitrary X) y else 0) = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m₁ _ =>
      Finset.sum_eq_zero fun m₂ _ => Finset.sum_eq_zero fun m₃ _ =>
      Finset.sum_eq_zero fun m₄ _ => Finset.sum_eq_zero fun _ _ => ?_)
    have h1 : m₁ = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    have h2 : m₂ = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    have h3 : m₃ = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    have h4 : m₄ = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    simp [h1, h2, h3, h4]
  rw [herr]
  exact hε.le

/-- `(0, 0, 0, 0)` belongs to `bc4CapacityRegion W` whenever `X` is nonempty. -/
theorem zero_mem_bc4CapacityRegion [Nonempty X] (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) :
    ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ bc4CapacityRegion W :=
  subset_closure (isBC4Achievable_zero W)

/-- `(0, 0, 0, 0)` belongs to `supCoding4Region W` whenever `X` is nonempty. -/
theorem zero_mem_supCoding4Region [Nonempty X] (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) :
    ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ supCoding4Region W := by
  apply subset_closure
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, 1, 1, 1, 1, ProbDist.uniform, ?_⟩
  exact ⟨condMutualInfo_nonneg _, condMutualInfo_nonneg _,
    condMutualInfo_nonneg _, condMutualInfo_nonneg _⟩

/-- **Elementary counting converse.** For any `(n, M₁, M₂, M₃, M₄)` 4-receiver broadcast code
    with positive message set sizes, the average success probability `1 - P_e` is at most
    `(|Y₁| · |Y₂| · |Y₃| · |Y₄|)ⁿ / (M₁ · M₂ · M₃ · M₄)`. -/
theorem bc4Success_le (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) {n M₁ M₂ M₃ M₄ : ℕ}
    (hM1 : 0 < M₁) (hM2 : 0 < M₂) (hM3 : 0 < M₃) (hM4 : 0 < M₄)
    (enc : Fin M₁ → Fin M₂ → Fin M₃ → Fin M₄ → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂)
    (dec₃ : (Fin n → Y₃) → Fin M₃) (dec₄ : (Fin n → Y₄) → Fin M₄) :
    1 - ((1 : ℝ) / ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            (if dec₁ (fun i => (y i).1) ≠ m₁ ∨
                dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
                dec₃ (fun i => (y i).2.2.1) ≠ m₃ ∨
                dec₄ (fun i => (y i).2.2.2) ≠ m₄
             then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0) ≤
      ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ * Fintype.card Y₄ : ℕ) : ℝ) ^ n /
        ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := by positivity
  have hinner : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂) (m₃ : Fin M₃) (m₄ : Fin M₄),
      (∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
        if dec₁ (fun i => (y i).1) ≠ m₁ ∨
           dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
           dec₃ (fun i => (y i).2.2.1) ≠ m₃ ∨
           dec₄ (fun i => (y i).2.2.2) ≠ m₄
        then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0) =
      1 - ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
        if dec₁ (fun i => (y i).1) = m₁ ∧
           dec₂ (fun i => (y i).2.1) = m₂ ∧
           dec₃ (fun i => (y i).2.2.1) = m₃ ∧
           dec₄ (fun i => (y i).2.2.2) = m₄
        then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0 := by
    intro m₁ m₂ m₃ m₄
    rw [← (W.power n).sum_one (enc m₁ m₂ m₃ m₄), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : dec₁ (fun i => (y i).1) = m₁ <;>
      by_cases h2 : dec₂ (fun i => (y i).2.1) = m₂ <;>
      by_cases h3 : dec₃ (fun i => (y i).2.2.1) = m₃ <;>
      by_cases h4 : dec₄ (fun i => (y i).2.2.2) = m₄ <;>
      simp [h1, h2, h3, h4]
  have herr :
      ((1 : ℝ) / ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            (if dec₁ (fun i => (y i).1) ≠ m₁ ∨
                dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
                dec₃ (fun i => (y i).2.2.1) ≠ m₃ ∨
                dec₄ (fun i => (y i).2.2.2) ≠ m₄
             then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0) =
      1 - ((1 : ℝ) / ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
          ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            if dec₁ (fun i => (y i).1) = m₁ ∧
               dec₂ (fun i => (y i).2.1) = m₂ ∧
               dec₃ (fun i => (y i).2.2.1) = m₃ ∧
               dec₄ (fun i => (y i).2.2.2) = m₄
            then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0 := by
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub]
    have hcast :
        ((M₁ : ℝ) * ((M₂ : ℝ) * ((M₃ : ℝ) * (M₄ : ℝ)))) = ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast, one_div_mul_cancel hMpos.ne']
  have hsum_le :
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
        ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
          if dec₁ (fun i => (y i).1) = m₁ ∧
             dec₂ (fun i => (y i).2.1) = m₂ ∧
             dec₃ (fun i => (y i).2.2.1) = m₃ ∧
             dec₄ (fun i => (y i).2.2.2) = m₄
          then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0) ≤
      ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ * Fintype.card Y₄ : ℕ) : ℝ) ^ n := by
    calc (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
            ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
              if dec₁ (fun i => (y i).1) = m₁ ∧
                 dec₂ (fun i => (y i).2.1) = m₂ ∧
                 dec₃ (fun i => (y i).2.2.1) = m₃ ∧
                 dec₄ (fun i => (y i).2.2.2) = m₄
              then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0)
        = ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            ∑ m₄ : Fin M₄,
              if dec₁ (fun i => (y i).1) = m₁ ∧
                 dec₂ (fun i => (y i).2.1) = m₂ ∧
                 dec₃ (fun i => (y i).2.2.1) = m₃ ∧
                 dec₄ (fun i => (y i).2.2.2) = m₄
              then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
              if dec₁ (fun i => (y i).1) = m₁ ∧
                 dec₂ (fun i => (y i).2.1) = m₂ ∧
                 dec₃ (fun i => (y i).2.2.1) = m₃ ∧
                 dec₄ (fun i => (y i).2.2.2) = m₄
              then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m₁ : Fin M₁, ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
              if dec₁ (fun i => (y i).1) = m₁ ∧
                 dec₂ (fun i => (y i).2.1) = m₂ ∧
                 dec₃ (fun i => (y i).2.2.1) = m₃ ∧
                 dec₄ (fun i => (y i).2.2.2) = m₄
              then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
              if dec₁ (fun i => (y i).1) = m₁ ∧
                 dec₂ (fun i => (y i).2.1) = m₂ ∧
                 dec₃ (fun i => (y i).2.2.1) = m₃ ∧
                 dec₄ (fun i => (y i).2.2.2) = m₄
              then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0 := Finset.sum_comm
      _ = ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
            (W.power n).trans
              (enc (dec₁ (fun i => (y i).1)) (dec₂ (fun i => (y i).2.1))
                (dec₃ (fun i => (y i).2.2.1)) (dec₄ (fun i => (y i).2.2.2))) y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h4 : ∀ m₁ m₂ m₃,
              (∑ m₄ : Fin M₄,
                if dec₁ (fun i => (y i).1) = m₁ ∧
                   dec₂ (fun i => (y i).2.1) = m₂ ∧
                   dec₃ (fun i => (y i).2.2.1) = m₃ ∧
                   dec₄ (fun i => (y i).2.2.2) = m₄
                then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0) =
              if dec₁ (fun i => (y i).1) = m₁ ∧
                 dec₂ (fun i => (y i).2.1) = m₂ ∧
                 dec₃ (fun i => (y i).2.2.1) = m₃
              then (W.power n).trans (enc m₁ m₂ m₃ (dec₄ (fun i => (y i).2.2.2))) y else 0 := by
            intro m₁ m₂ m₃
            by_cases h : dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂ ∧
                dec₃ (fun i => (y i).2.2.1) = m₃
            · simp [h.1, h.2.1, h.2.2]
            · have h' : ∀ m₄, ¬ (dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂ ∧
                  dec₃ (fun i => (y i).2.2.1) = m₃ ∧ dec₄ (fun i => (y i).2.2.2) = m₄) :=
                fun _ hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩
              simp [h, h']
          have h3 : ∀ m₁ m₂,
              (∑ m₃ : Fin M₃,
                if dec₁ (fun i => (y i).1) = m₁ ∧
                   dec₂ (fun i => (y i).2.1) = m₂ ∧
                   dec₃ (fun i => (y i).2.2.1) = m₃
                then (W.power n).trans (enc m₁ m₂ m₃ (dec₄ (fun i => (y i).2.2.2))) y else 0) =
              if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂
              then (W.power n).trans
                (enc m₁ m₂ (dec₃ (fun i => (y i).2.2.1)) (dec₄ (fun i => (y i).2.2.2))) y
              else 0 := by
            intro m₁ m₂
            by_cases h : dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂
            · simp [h.1, h.2]
            · have h' : ∀ m₃, ¬ (dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂ ∧
                  dec₃ (fun i => (y i).2.2.1) = m₃) := fun _ hc => h ⟨hc.1, hc.2.1⟩
              simp [h, h']
          have h2 : ∀ m₁,
              (∑ m₂ : Fin M₂,
                if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2.1) = m₂
                then (W.power n).trans
                  (enc m₁ m₂ (dec₃ (fun i => (y i).2.2.1)) (dec₄ (fun i => (y i).2.2.2))) y
                else 0) =
              if dec₁ (fun i => (y i).1) = m₁
              then (W.power n).trans
                (enc m₁ (dec₂ (fun i => (y i).2.1))
                  (dec₃ (fun i => (y i).2.2.1)) (dec₄ (fun i => (y i).2.2.2))) y
              else 0 := by
            intro m₁
            by_cases h : dec₁ (fun i => (y i).1) = m₁
            · simp [h]
            · simp [h]
          simp_rw [h4, h3, h2]
          simp
      _ ≤ ∑ _y : Fin n → Y₁ × Y₂ × Y₃ × Y₄, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => power_trans_le_one W n _ y
      _ = ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ * Fintype.card Y₄ : ℕ) : ℝ) ^ n := by
          simp [Fintype.card_prod, mul_assoc]
  rw [herr, sub_sub_cancel, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_le hMpos.le

/-- Every achievable 4-receiver rate tuple satisfies
    `R₁ + R₂ + R₃ + R₄ ≤ log₂ (|Y₁| · |Y₂| · |Y₃| · |Y₄|)`. -/
theorem sum_le_of_isBC4Achievable [Nonempty Y₁] [Nonempty Y₂] [Nonempty Y₃] [Nonempty Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) {R₁ R₂ R₃ R₄ : ℝ}
    (h : IsBC4Achievable W R₁ R₂ R₃ R₄) :
    R₁ + R₂ + R₃ + R₄ ≤
      log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ * Fintype.card Y₄ : ℕ) : ℝ) := by
  rcases h with ⟨hR1, hR2, hR3, hR4, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
  set C := ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ * Fintype.card Y₄ : ℕ) : ℝ)
  have hCpos : 0 < C := by
    have h1 : 0 < Fintype.card Y₁ := Fintype.card_pos
    have h2 : 0 < Fintype.card Y₂ := Fintype.card_pos
    have h3 : 0 < Fintype.card Y₃ := Fintype.card_pos
    have h4 : 0 < Fintype.card Y₄ := Fintype.card_pos
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4)
  have hforn : ∀ n : ℕ, max N 1 ≤ n →
      (n : ℝ) * (R₁ + R₂ + R₃ + R₄) - 5 ≤ (n : ℝ) * log2 C := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    set M₃ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₃)))
    set M₄ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₄)))
    rcases hN n hnN with ⟨enc, dec₁, dec₂, dec₃, dec₄, herr⟩
    have hM1pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM2pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM3pos : 0 < M₃ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM4pos : 0 < M₄ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hsucc := bc4Success_le W hM1pos hM2pos hM3pos hM4pos enc dec₁ dec₂ dec₃ dec₄
    have hhalf : (1 / 2 : ℝ) ≤ C ^ n / ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := by linarith
    have hMprod_pos : (0 : ℝ) < ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := by positivity
    have hMprod_le : ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) ≤ 2 * C ^ n := by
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
    have hlb : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃ + R₄)) / 16 ≤
        ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := by
      have h1 := hMge R₁ hR1
      have h2 := hMge R₂ hR2
      have h3 := hMge R₃ hR3
      have h4 := hMge R₄ hR4
      have hm12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hm34 := mul_le_mul h3 h4 (by positivity) (by positivity)
      have hmul := mul_le_mul hm12 hm34 (by positivity) (by positivity)
      have hpow : (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * R₂) *
          ((2 : ℝ) ^ ((n : ℝ) * R₃) * (2 : ℝ) ^ ((n : ℝ) * R₄)) =
          (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃ + R₄)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hcast : ((M₁ : ℝ) * (M₂ : ℝ)) * ((M₃ : ℝ) * (M₄ : ℝ)) =
          ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hmul
      calc (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃ + R₄)) / 16
          = (((2 : ℝ) ^ ((n : ℝ) * R₁) / 2) * ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2)) *
            (((2 : ℝ) ^ ((n : ℝ) * R₃) / 2) * ((2 : ℝ) ^ ((n : ℝ) * R₄) / 2)) := by
              rw [← hpow]; ring
        _ ≤ ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := hmul
    have hineq : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃ + R₄)) ≤ 32 * C ^ n := by linarith
    have hlog := log2_mono (by positivity) hineq
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hlhs : log2 ((2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + R₃ + R₄))) =
        (n : ℝ) * (R₁ + R₂ + R₃ + R₄) := by
      unfold log2
      rw [Real.log_rpow (by norm_num)]
      field_simp
    have hlog32 : log2 32 = 5 := by
      unfold log2
      have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [h32, Real.log_pow]
      push_cast
      field_simp
    have hrhs : log2 (32 * C ^ n) = 5 + (n : ℝ) * log2 C := by
      unfold log2 at hlog32 ⊢
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, mul_div_assoc]
      linarith
    rw [hlhs, hrhs] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  set δ := (R₁ + R₂ + R₃ + R₄) - log2 C with hδ
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (5 / δ)
  set n := max (max N 1) m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 1) m
  have h5lt : 5 < (n : ℝ) * δ := by
    have : 5 / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

/-- Every point of `bc4CapacityRegion W` satisfies
    `R₁ + R₂ + R₃ + R₄ ≤ log₂ (|Y₁| · |Y₂| · |Y₃| · |Y₄|)`. -/
theorem sum_le_of_mem_bc4CapacityRegion [Nonempty Y₁] [Nonempty Y₂] [Nonempty Y₃] [Nonempty Y₄]
    (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) {r : ℝ × ℝ × ℝ × ℝ}
    (hr : r ∈ bc4CapacityRegion W) :
    r.1 + r.2.1 + r.2.2.1 + r.2.2.2 ≤
      log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ * Fintype.card Y₄ : ℕ) : ℝ) := by
  have hcont : Continuous (fun q : ℝ × ℝ × ℝ × ℝ => q.1 + q.2.1 + q.2.2.1 + q.2.2.2) :=
    ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).add
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hclosed : IsClosed { q : ℝ × ℝ × ℝ × ℝ |
      q.1 + q.2.1 + q.2.2.1 + q.2.2.2 ≤
        log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ * Fintype.card Y₄ : ℕ) : ℝ) } :=
    isClosed_le hcont continuous_const
  have hsub : { q : ℝ × ℝ × ℝ × ℝ | IsBC4Achievable W q.1 q.2.1 q.2.2.1 q.2.2.2 } ⊆
      { q : ℝ × ℝ × ℝ × ℝ | q.1 + q.2.1 + q.2.2.1 + q.2.2.2 ≤
        log2 ((Fintype.card Y₁ * Fintype.card Y₂ * Fintype.card Y₃ * Fintype.card Y₄ : ℕ) : ℝ) } :=
    fun _ hq => sum_le_of_isBC4Achievable W hq
  exact closure_minimal hsub hclosed hr

end InfoTheory.Known.Certificates.LessNoisyBcFourReceivers
