import InfoTheory.Problems.DmbcWithFeedback
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.DmbcWithFeedback`

The frozen statement asks whether the feedback sum-capacity
`C_FB,sum(W) = bcFeedbackSumCapacity W` of a two-receiver DMBC `W` with noiseless causal output
feedback is algorithmically computable from rational transition weights `v`.

## Certified (about exactly these objects)
* `bcFbOutputProb_nonneg`, `bcFbOutputProb_le_one`, `bcFbOutputProb_sum_one` — the causal feedback
  output distribution is a genuine probability distribution on `Fin n → Y₁ × Y₂` for every
  causal feedback encoder `enc` and message pair `(m₁, m₂)`.
* `isBCFbAchievable_zero_zero` — `(0, 0)` is always achievable (when `X` is nonempty), so
  `bcFeedbackCapacityRegion W` is nonempty and contains `(0, 0)`.
* `bcCapacityRegion_subset_bcFeedbackCapacityRegion` — ignoring feedback shows that the
  no-feedback capacity region `bcCapacityRegion W` is contained in `bcFeedbackCapacityRegion W`.
* `bcFbSuccess_le` — elementary counting converse: any `(n, M₁, M₂)` feedback broadcast code has
  success probability at most `(|Y₁| · |Y₂|)ⁿ / (M₁ · M₂)`.
* `sum_le_of_mem_bcFeedbackCapacityRegion`, `bcFeedbackSumCapacity_le` — hence every achievable
  rate pair satisfies `R₁ + R₂ ≤ log₂ (|Y₁| · |Y₂|)`, and `0 ≤ C_FB,sum(W) ≤ log₂ (|Y₁| · |Y₂|)`
  (so `bcFeedbackSumCapacity` is a genuine supremum, not a junk value).
* `instance_bounds` — `0 ≤ C_FB,sum(dmbcOfWeights v hv) ≤ log₂ (b · c)` for every rational instance
  quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.DmbcWithFeedback

open InfoTheory InfoTheory.Problems.DmbcWithFeedback

private lemma trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) (y : β) :
    W.trans x y ≤ 1 := by
  rw [← W.sum_one x]
  exact Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

theorem bcFbOutputProb_nonneg (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : BCFbEncoder n M₁ M₂ X Y₁ Y₂) (m₁ : Fin M₁) (m₂ : Fin M₂)
    (y : Fin n → Y₁ × Y₂) :
    0 ≤ bcFbOutputProb W enc m₁ m₂ y :=
  Finset.prod_nonneg fun _ _ => W.nonneg _ _

theorem bcFbOutputProb_le_one (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : BCFbEncoder n M₁ M₂ X Y₁ Y₂) (m₁ : Fin M₁) (m₂ : Fin M₂)
    (y : Fin n → Y₁ × Y₂) :
    bcFbOutputProb W enc m₁ m₂ y ≤ 1 := by
  calc bcFbOutputProb W enc m₁ m₂ y
      ≤ ∏ _i : Fin n, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => W.nonneg _ _) (fun _ _ => trans_le_one W _ _)
    _ = 1 := by simp

/-- The causal feedback output probabilities sum to `1` over all output sequences `y`. -/
theorem bcFbOutputProb_sum_one (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc : BCFbEncoder n M₁ M₂ X Y₁ Y₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    ∑ y : Fin n → Y₁ × Y₂, bcFbOutputProb W enc m₁ m₂ y = 1 := by
  induction n with
  | zero =>
    simp [bcFbOutputProb]
  | succ k ih =>
    let e : (Fin (k + 1) → Y₁ × Y₂) ≃ (Fin k → Y₁ × Y₂) × (Y₁ × Y₂) :=
      { toFun := fun y => (fun i => y i.castSucc, y (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun y => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun p => Prod.ext (by funext i; simp) (by simp) }
    rw [Fintype.sum_equiv e _ (fun p => bcFbOutputProb W enc m₁ m₂ (Fin.snoc p.1 p.2))
      (fun y => congrArg (bcFbOutputProb W enc m₁ m₂) (e.left_inv y).symm)]
    rw [Fintype.sum_prod_type]
    let enc' : BCFbEncoder k M₁ M₂ X Y₁ Y₂ :=
      fun a b i hist => enc a b i.castSucc hist
    have hstep : ∀ (y₀ : Fin k → Y₁ × Y₂) (yl : Y₁ × Y₂),
        bcFbOutputProb W enc m₁ m₂ (Fin.snoc y₀ yl) =
          bcFbOutputProb W enc' m₁ m₂ y₀ *
            W.trans (enc m₁ m₂ (Fin.last k) (fun j => y₀ ⟨j.1, j.2⟩)) yl := by
      intro y₀ yl
      unfold bcFbOutputProb
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hhist : (fun j : Fin i.castSucc.1 =>
            (Fin.snoc y₀ yl : Fin (k + 1) → Y₁ × Y₂) ⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩) =
            (fun j : Fin i.1 => y₀ ⟨j.1, Nat.lt_trans j.2 i.2⟩) := by
          funext j
          have hlt : j.1 < k := Nat.lt_trans j.2 i.2
          have hcast : (⟨j.1, Nat.lt_trans j.2 i.castSucc.2⟩ : Fin (k + 1)) =
              (⟨j.1, hlt⟩ : Fin k).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        simp only [Fin.snoc_castSucc, enc']
        exact congrArg (fun h => W.trans (enc m₁ m₂ i.castSucc h) (y₀ i)) hhist
      · have hhist : (fun j : Fin (Fin.last k).1 =>
            (Fin.snoc y₀ yl : Fin (k + 1) → Y₁ × Y₂) ⟨j.1, Nat.lt_trans j.2 (Fin.last k).2⟩) =
            (fun j : Fin k => y₀ ⟨j.1, j.2⟩) := by
          funext j
          have hcast : (⟨j.1, Nat.lt_trans j.2 (Fin.last k).2⟩ : Fin (k + 1)) =
              (⟨j.1, j.2⟩ : Fin k).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        simp only [Fin.snoc_last]
        exact congrArg (fun h => W.trans (enc m₁ m₂ (Fin.last k) h) yl) hhist
    simp_rw [hstep, ← Finset.mul_sum, W.sum_one, mul_one]
    exact ih enc'

/-- `(0, 0)` is achievable with feedback whenever `X` is nonempty. -/
theorem isBCFbAchievable_zero_zero [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    IsBCFbAchievable W 0 0 := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  rw [hM]
  let enc0 : BCFbEncoder n 1 1 X Y₁ Y₂ := fun _ _ _ _ => Classical.arbitrary X
  let dec10 : (Fin n → Y₁) → Fin 1 := fun _ => ⟨0, Nat.zero_lt_one⟩
  let dec20 : (Fin n → Y₂) → Fin 1 := fun _ => ⟨0, Nat.zero_lt_one⟩
  refine ⟨enc0, dec10, dec20, ?_⟩
  have herr : bcFbAvgError W enc0 dec10 dec20 = 0 := by
    unfold bcFbAvgError
    simp only [one_ne_zero, or_self, ↓reduceIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ =>
      Finset.sum_eq_zero fun y _ => ?_)
    have hm1 : dec10 (fun i => (y i).1) = m₁ := Subsingleton.elim _ _
    have hm2 : dec20 (fun i => (y i).2) = m₂ := Subsingleton.elim _ _
    simp [hm1, hm2]
  rw [herr]
  exact hε.le

/-- Ignoring feedback embeds every no-feedback broadcast code into a feedback broadcast code. -/
theorem isBCFbAchievable_of_isBCAchievable (W : BroadcastChannel X Y₁ Y₂) {R₁ R₂ : ℝ}
    (h : IsBCAchievable W R₁ R₂) : IsBCFbAchievable W R₁ R₂ := by
  rcases h with ⟨hR1, hR2, hach⟩
  refine ⟨hR1, hR2, fun ε hε => ?_⟩
  rcases hach ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨enc, dec₁, dec₂, herr⟩
  refine ⟨fun m₁ m₂ i _ => enc m₁ m₂ i, dec₁, dec₂, ?_⟩
  have hM1 : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) ≠ 0 :=
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)).ne'
  have hM2 : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) ≠ 0 :=
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)).ne'
  have hEq : bcFbAvgError W (fun m₁ m₂ i _ => enc m₁ m₂ i) dec₁ dec₂ =
      ((1 : ℝ) / ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) *
          Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) : ℕ) : ℝ)) *
        ∑ m₁, ∑ m₂, ∑ y : Fin n → Y₁ × Y₂,
          if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
          then (W.power n).trans (enc m₁ m₂) y else 0 := by
    unfold bcFbAvgError bcFbOutputProb
    simp [hM1, hM2, DMC.power]
  rw [hEq]
  exact herr

/-- The no-feedback capacity region is contained in the feedback capacity region. -/
theorem bcCapacityRegion_subset_bcFeedbackCapacityRegion (W : BroadcastChannel X Y₁ Y₂) :
    bcCapacityRegion W ⊆ bcFeedbackCapacityRegion W :=
  closure_mono fun _ h => isBCFbAchievable_of_isBCAchievable W h

/-- **Elementary counting converse.** For any `(n, M₁, M₂)` feedback broadcast code with
    `M₁ > 0, M₂ > 0`, the average success probability `1 - P_e` is at most
    `(|Y₁| · |Y₂|)ⁿ / (M₁ · M₂)`. -/
theorem bcFbSuccess_le (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ}
    (hM1 : 0 < M₁) (hM2 : 0 < M₂)
    (enc : BCFbEncoder n M₁ M₂ X Y₁ Y₂)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂) :
    1 - bcFbAvgError W enc dec₁ dec₂ ≤
      ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n / ((M₁ * M₂ : ℕ) : ℝ) := by
  classical
  have hM1ne : M₁ ≠ 0 := hM1.ne'
  have hM2ne : M₂ ≠ 0 := hM2.ne'
  have hMpos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by positivity
  have herr : bcFbAvgError W enc dec₁ dec₂ =
      1 - ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2) = m₂
          then bcFbOutputProb W enc m₁ m₂ y else 0 := by
    unfold bcFbAvgError
    simp only [hM1ne, hM2ne, or_self, ↓reduceIte]
    have hinner : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
        (∑ y : Fin n → Y₁ × Y₂,
          if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
          then bcFbOutputProb W enc m₁ m₂ y else 0) =
        1 - ∑ y : Fin n → Y₁ × Y₂,
          if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2) = m₂
          then bcFbOutputProb W enc m₁ m₂ y else 0 := by
      intro m₁ m₂
      rw [← bcFbOutputProb_sum_one W enc m₁ m₂, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : dec₁ (fun i => (y i).1) = m₁ <;>
        by_cases h2 : dec₂ (fun i => (y i).2) = m₂ <;> simp [h1, h2]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub]
    have hcast : ((M₁ : ℝ) * (M₂ : ℝ)) = ((M₁ * M₂ : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, one_div_mul_cancel hMpos.ne']
  have hsum_le :
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
        if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2) = m₂
        then bcFbOutputProb W enc m₁ m₂ y else 0) ≤
      ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n := by
    calc (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
            if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2) = m₂
            then bcFbOutputProb W enc m₁ m₂ y else 0)
        = ∑ m₁ : Fin M₁, ∑ y : Fin n → Y₁ × Y₂, ∑ m₂ : Fin M₂,
            if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2) = m₂
            then bcFbOutputProb W enc m₁ m₂ y else 0 := by
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
      _ = ∑ y : Fin n → Y₁ × Y₂, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2) = m₂
            then bcFbOutputProb W enc m₁ m₂ y else 0 := Finset.sum_comm
      _ = ∑ y : Fin n → Y₁ × Y₂,
            bcFbOutputProb W enc (dec₁ (fun i => (y i).1)) (dec₂ (fun i => (y i).2)) y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h1 : ∀ m₁ : Fin M₁,
              (∑ m₂ : Fin M₂,
                if dec₁ (fun i => (y i).1) = m₁ ∧ dec₂ (fun i => (y i).2) = m₂
                then bcFbOutputProb W enc m₁ m₂ y else 0) =
              if dec₁ (fun i => (y i).1) = m₁
              then bcFbOutputProb W enc m₁ (dec₂ (fun i => (y i).2)) y else 0 := by
            intro m₁
            by_cases hm1 : dec₁ (fun i => (y i).1) = m₁
            · simp [hm1]
            · simp [hm1]
          simp_rw [h1]
          simp
      _ ≤ ∑ _y : Fin n → Y₁ × Y₂, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => bcFbOutputProb_le_one W enc _ _ y
      _ = ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n := by
          simp [Fintype.card_prod]
  rw [herr, sub_sub_cancel]
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_le hMpos.le

/-- Every feedback-achievable rate pair satisfies `R₁ + R₂ ≤ log₂ (|Y₁| · |Y₂|)`. -/
theorem sum_le_of_isBCFbAchievable [Nonempty Y₁] [Nonempty Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {R₁ R₂ : ℝ} (h : IsBCFbAchievable W R₁ R₂) :
    R₁ + R₂ ≤ log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) := by
  rcases h with ⟨hR1, hR2, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
  -- For every n ≥ max N 1, M₁ * M₂ ≤ 2 * (|Y₁| |Y₂|)^n, and M_i ≥ 2^(n R_i) / 2.
  have hforn : ∀ n : ℕ, max N 1 ≤ n →
      (n : ℝ) * (R₁ + R₂) - 3 ≤ (n : ℝ) * log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    rcases hN n hnN with ⟨enc, dec₁, dec₂, herr⟩
    have hM1pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM2pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hsucc := bcFbSuccess_le W hM1pos hM2pos enc dec₁ dec₂
    have hhalf : (1 / 2 : ℝ) ≤
        ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n / ((M₁ * M₂ : ℕ) : ℝ) := by linarith
    have hMprod_pos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by positivity
    have hMprod_le : ((M₁ * M₂ : ℕ) : ℝ) ≤
        2 * ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n := by
      have := (le_div_iff₀ hMprod_pos).mp hhalf
      linarith
    have hMge : ∀ R : ℝ, 0 ≤ R →
        (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
      intro R hR
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤
          (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
        exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2
      · linarith
      · linarith
    have hlb : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) / 4 ≤ ((M₁ * M₂ : ℕ) : ℝ) := by
      have h1 := hMge R₁ hR1
      have h2 := hMge R₂ hR2
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hpow : (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * R₂) =
          (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) := by
        rw [← Real.rpow_add (by norm_num), mul_add]
      have hcast : (M₁ : ℝ) * (M₂ : ℝ) = ((M₁ * M₂ : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hmul
      calc (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) / 4
          = ((2 : ℝ) ^ ((n : ℝ) * R₁) / 2) * ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2) := by
            rw [← hpow]; ring
        _ ≤ ((M₁ * M₂ : ℕ) : ℝ) := hmul
    have hineq : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) ≤
        8 * ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n := by linarith
    have hcardpos : (0 : ℝ) < ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have hlog := log2_mono (by positivity) hineq
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hlhs : log2 ((2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂))) = (n : ℝ) * (R₁ + R₂) := by
      unfold log2
      rw [Real.log_rpow (by norm_num)]
      field_simp
    have hlog8 : log2 8 = 3 := by
      unfold log2
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]
      push_cast
      field_simp
    have hrhs : log2 (8 * ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) ^ n) =
        3 + (n : ℝ) * log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) := by
      unfold log2 at hlog8 ⊢
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, mul_div_assoc]
      linarith
    rw [hlhs, hrhs] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  set δ := (R₁ + R₂) - log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) with hδ
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
  set n := max (max N 1) m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 1) m
  have h3lt : 3 < (n : ℝ) * δ := by
    have : 3 / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

theorem sum_le_of_mem_bcFeedbackCapacityRegion [Nonempty Y₁] [Nonempty Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {p : ℝ × ℝ} (hp : p ∈ bcFeedbackCapacityRegion W) :
    p.1 + p.2 ≤ log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) := by
  have hclosed : IsClosed { q : ℝ × ℝ |
      q.1 + q.2 ≤ log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) } :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have hsub : { q : ℝ × ℝ | IsBCFbAchievable W q.1 q.2 } ⊆
      { q : ℝ × ℝ | q.1 + q.2 ≤ log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) } :=
    fun _ hq => sum_le_of_isBCFbAchievable W hq
  exact closure_minimal hsub hclosed hp

theorem bcFeedbackSumCapacity_nonneg [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (W : BroadcastChannel X Y₁ Y₂) :
    0 ≤ bcFeedbackSumCapacity W := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bcFeedbackCapacityRegion W :=
    subset_closure (isBCFbAchievable_zero_zero W)
  have hbdd : BddAbove { s : ℝ | ∃ p ∈ bcFeedbackCapacityRegion W, s = p.1 + p.2 } :=
    ⟨log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ),
      fun _ ⟨_, hp, hEq⟩ => hEq ▸ sum_le_of_mem_bcFeedbackCapacityRegion W hp⟩
  exact le_csSup hbdd ⟨(0, 0), h00, by norm_num⟩

theorem bcFeedbackSumCapacity_le [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (W : BroadcastChannel X Y₁ Y₂) :
    bcFeedbackSumCapacity W ≤ log2 ((Fintype.card Y₁ * Fintype.card Y₂ : ℕ) : ℝ) := by
  have hne : ({ s : ℝ | ∃ p ∈ bcFeedbackCapacityRegion W, s = p.1 + p.2 }).Nonempty :=
    ⟨0, (0, 0), subset_closure (isBCFbAchievable_zero_zero W), by norm_num⟩
  exact csSup_le hne fun _ ⟨_, hp, hEq⟩ => hEq ▸ sum_le_of_mem_bcFeedbackCapacityRegion W hp

/-- Bounds for every rational DMBC instance quantified in `Statement`. -/
theorem instance_bounds {a b c : ℕ} (v : Fin a → Fin b → Fin c → ℕ)
    (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, v x y₁ y₂) (ha : 0 < a) :
    0 ≤ bcFeedbackSumCapacity (dmbcOfWeights v hv) ∧
      bcFeedbackSumCapacity (dmbcOfWeights v hv) ≤ log2 ((b * c : ℕ) : ℝ) := by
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
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  refine ⟨bcFeedbackSumCapacity_nonneg _, ?_⟩
  simpa using bcFeedbackSumCapacity_le (dmbcOfWeights v hv)

end InfoTheory.Known.Certificates.DmbcWithFeedback
