import InfoTheory.Problems.PartiallyAsynchronousMac
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.PartiallyAsynchronousMac`

The frozen statement asks whether the ray capacity
`C_ray(W, α, w₁, w₂) = partAsyncMacRayCapacity W α w₁ w₂` of a partially asynchronous
two-sender DM-MAC `W` with delay fraction `α ∈ (0, 1)` along positive ray `(w₁, w₂)` is
algorithmically computable from rational transition weights `v`, rational `α = a / b`, and
positive integer ray weights `(w₁, w₂)`.

## Certified (about exactly these objects)
* `min_floor_eq_floor` — for `0 ≤ α < 1` and `n ≥ 1`, `min ⌊α n⌋ (n - 1) = ⌊α n⌋ < n`,
  confirming that the delay bound in `IsPartAsyncMacAchievable` equals `⌊α n⌋` exactly.
* `isPartAsyncMacAchievable_zero_zero` — `(0, 0)` is always achievable (when `X₁, X₂` are
  nonempty), so `partAsyncMacCapacityRegion W α` contains `(0, 0)`.
* `asyncMacSuccess_le` — elementary counting converse: for any `(n, d, M₁, M₂)` repeated block
  code and any delays `d₁, d₂ ≤ d < n`, the success probability satisfies
  `1 - P_e ≤ |Y|ⁿ⁺ᵈ / (M₁ · M₂)`.
* `sum_le_of_isPartAsyncMacAchievable`, `sum_le_of_mem_partAsyncMacCapacityRegion` — hence every
  rate pair `(R₁, R₂) ∈ C_α(W)` satisfies `R₁ + R₂ ≤ (1 + α) · log₂ |Y|`.
* `partAsyncMacRayCapacity_nonneg`, `partAsyncMacRayCapacity_le` — hence
  `0 ≤ C_ray(W, α, w₁, w₂) ≤ ((1 + α) · log₂ |Y|) / (w₁ + w₂)`, certifying that
  `partAsyncMacRayCapacity` is a genuine supremum on a nonempty, bounded-above set.
* `instance_bounds` — `0 ≤ cap ≤ ((1 + a / b) · log₂ kY) / (w₁ + w₂)` for every rational
  instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.PartiallyAsynchronousMac

open InfoTheory InfoTheory.Problems.PartiallyAsynchronousMac

private lemma trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) (y : β) :
    W.trans x y ≤ 1 := by
  rw [← W.sum_one x]
  exact Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

private lemma power_trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (n : ℕ)
    (x : Fin n → α) (y : Fin n → β) :
    (W.power n).trans x y ≤ 1 := by
  calc (W.power n).trans x y
      = ∏ i : Fin n, W.trans (x i) (y i) := rfl
    _ ≤ ∏ _i : Fin n, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => W.nonneg _ _) (fun _ _ => trans_le_one W _ _)
    _ = 1 := by simp

private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

/-- For `0 ≤ α < 1` and `n ≥ 1`, `min ⌊α n⌋ (n - 1) = ⌊α n⌋`. -/
theorem min_floor_eq_floor {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    min (Nat.floor (α * (n : ℝ))) (n - 1) = Nat.floor (α * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlt : Nat.floor (α * (n : ℝ)) < n :=
    (Nat.floor_lt (mul_nonneg hα0 hn_pos.le)).mpr (by nlinarith)
  exact min_eq_left (by omega)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- `(0, 0)` is achievable for every partially asynchronous DM-MAC whenever `X₁, X₂` are
    nonempty. -/
theorem isPartAsyncMacAchievable_zero_zero [Nonempty X₁] [Nonempty X₂]
    (W : MACChannel X₁ X₂ Y) (α : ℝ) :
    IsPartAsyncMacAchievable W α 0 0 := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨1, le_rfl, fun n hn => ?_⟩⟩
  dsimp only
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))
  have hM : M = 1 := by
    dsimp [M]; rw [mul_zero, Real.rpow_zero, Nat.floor_one]; rfl
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have : Subsingleton (Fin M) := ⟨fun a b => Fin.ext (by omega)⟩
  let d := min (Nat.floor (α * (n : ℝ))) (n - 1)
  let enc₁0 : Fin M → Fin n → X₁ := fun _ _ => Classical.arbitrary X₁
  let enc₂0 : Fin M → Fin n → X₂ := fun _ _ => Classical.arbitrary X₂
  let dec0 : (Fin (n + d) → Y) → Fin M × Fin M :=
    fun _ => (⟨0, hMpos⟩, ⟨0, hMpos⟩)
  refine ⟨enc₁0, enc₂0, dec0, fun d₁ d₂ hd₁ hd₂ => ?_⟩
  have herr : asyncMacBlockError W
      (Nat.lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n))
      enc₁0 enc₂0 dec0 d₁ d₂ hd₁ hd₂ = 0 := by
    unfold asyncMacBlockError
    simp only [hMpos.ne', or_self, ↓reduceIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun m₁c _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun m₂c _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun y _ => ?_)
    have hpair : dec0 y = (m₁c, m₂c) :=
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    simp [hpair]
  rw [herr]
  exact hε.le

/-- **Elementary counting converse.** For any `(n, d, M₁, M₂)` repeated block code and any delays
    `d₁, d₂ ≤ d < n` with `M₁ > 0, M₂ > 0`, the average success probability satisfies
    `1 - P_e ≤ |Y|ⁿ⁺ᵈ / (M₁ · M₂)`. -/
theorem asyncMacSuccess_le (W : MACChannel X₁ X₂ Y) {n d M₁ M₂ : ℕ}
    (hM1 : 0 < M₁) (hM2 : 0 < M₂) (hd : d < n)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : (Fin (n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) :
    1 - asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ ≤
      (Fintype.card Y : ℝ) ^ (n + d) / ((M₁ * M₂ : ℕ) : ℝ) := by
  classical
  have hM1ne : M₁ ≠ 0 := hM1.ne'
  have hM2ne : M₂ ≠ 0 := hM2.ne'
  have hMprod_pos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by positivity
  have hM3_pos : (0 : ℝ) < (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) := by positivity
  let p : Fin M₁ → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → Fin M₂ → (Fin (n + d) → Y) → ℝ :=
    fun m₁p m₁c m₁n m₂p m₂c m₂n y =>
      (W.power (n + d)).trans
        (fun i => (shiftedSym hd enc₁ m₁p m₁c m₁n d₁ hd₁ i,
                   shiftedSym hd enc₂ m₂p m₂c m₂n d₂ hd₂ i)) y
  have hp_sum_one : ∀ m₁p m₁c m₁n m₂p m₂c m₂n,
      ∑ y : Fin (n + d) → Y, p m₁p m₁c m₁n m₂p m₂c m₂n y = 1 :=
    fun _ _ _ _ _ _ => (W.power (n + d)).sum_one _
  have hp_le_one : ∀ m₁p m₁c m₁n m₂p m₂c m₂n y,
      p m₁p m₁c m₁n m₂p m₂c m₂n y ≤ 1 :=
    fun _ _ _ _ _ _ _ => power_trans_le_one W (n + d) _ _
  have herr : asyncMacBlockError W hd enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ =
      1 - ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
          ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
            ∑ y : Fin (n + d) → Y,
              if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0 := by
    unfold asyncMacBlockError
    simp only [hM1ne, hM2ne, or_self, ↓reduceIte]
    have hinner : ∀ m₁p m₁c m₁n m₂p m₂c m₂n,
        (∑ y : Fin (n + d) → Y,
          if dec y ≠ (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0) =
        1 - ∑ y : Fin (n + d) → Y,
          if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0 := by
      intro m₁p m₁c m₁n m₂p m₂c m₂n
      rw [← hp_sum_one m₁p m₁c m₁n m₂p m₂c m₂n, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : dec y = (m₁c, m₂c) <;> simp [h]
    change ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)) *
        ∑ m₁p, ∑ m₁c, ∑ m₁n, ∑ m₂p, ∑ m₂c, ∑ m₂n,
          ∑ y, (if dec y ≠ (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0) = _
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub]
    have hcast : (M₁ : ℝ) * ((M₁ : ℝ) * ((M₁ : ℝ) * ((M₂ : ℝ) * ((M₂ : ℝ) * (M₂ : ℝ))))) =
        (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, one_div_mul_cancel hM3_pos.ne']
  have hinner_le : ∀ m₁p m₁n m₂p m₂n,
      (∑ m₁c : Fin M₁, ∑ m₂c : Fin M₂, ∑ y : Fin (n + d) → Y,
        if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0) ≤
      (Fintype.card Y : ℝ) ^ (n + d) := by
    intro m₁p m₁n m₂p m₂n
    calc (∑ m₁c : Fin M₁, ∑ m₂c : Fin M₂, ∑ y : Fin (n + d) → Y,
            if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0)
        = ∑ m₁c : Fin M₁, ∑ y : Fin (n + d) → Y, ∑ m₂c : Fin M₂,
            if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y : Fin (n + d) → Y, ∑ m₁c : Fin M₁, ∑ m₂c : Fin M₂,
            if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0 :=
          Finset.sum_comm
      _ = ∑ y : Fin (n + d) → Y,
            p m₁p (dec y).1 m₁n m₂p (dec y).2 m₂n y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h1 : ∀ m₁c : Fin M₁,
              (∑ m₂c : Fin M₂,
                if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0) =
              if (dec y).1 = m₁c then p m₁p m₁c m₁n m₂p (dec y).2 m₂n y else 0 := by
            intro m₁c
            by_cases hm1 : (dec y).1 = m₁c
            · have : ∀ m₂c : Fin M₂,
                  (dec y = (m₁c, m₂c)) ↔ (dec y).2 = m₂c := fun m₂c => by
                constructor
                · intro h; exact congrArg Prod.snd h
                · intro h; exact Prod.ext hm1 h
              simp [hm1, this]
            · have : ∀ m₂c : Fin M₂, dec y ≠ (m₁c, m₂c) := fun m₂c h =>
                hm1 (congrArg Prod.fst h)
              simp [hm1, this]
          simp_rw [h1]
          simp
      _ ≤ ∑ _y : Fin (n + d) → Y, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => hp_le_one _ _ _ _ _ _ y
      _ = (Fintype.card Y : ℝ) ^ (n + d) := by simp
  have hsum_le :
      (∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
          ∑ y : Fin (n + d) → Y,
            if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0) ≤
      (((M₁ * M₂ : ℕ) ^ 2 : ℕ) : ℝ) * (Fintype.card Y : ℝ) ^ (n + d) := by
    have hrearr :
        (∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
          ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
            ∑ y : Fin (n + d) → Y,
              if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0) =
        ∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂,
          ∑ m₁c : Fin M₁, ∑ m₂c : Fin M₂, ∑ y : Fin (n + d) → Y,
            if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0 := by
      refine Finset.sum_congr rfl fun m₁p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂p _ => ?_
      have hswap : ∀ m₁c : Fin M₁,
          (∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂, ∑ y : Fin (n + d) → Y,
            if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0) =
          ∑ m₂n : Fin M₂, ∑ m₂c : Fin M₂, ∑ y : Fin (n + d) → Y,
            if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0 :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      exact Finset.sum_comm
    rw [hrearr]
    calc (∑ m₁p : Fin M₁, ∑ m₁n : Fin M₁, ∑ m₂p : Fin M₂, ∑ m₂n : Fin M₂,
            ∑ m₁c : Fin M₁, ∑ m₂c : Fin M₂, ∑ y : Fin (n + d) → Y,
              if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0)
        ≤ ∑ _m₁p : Fin M₁, ∑ _m₁n : Fin M₁, ∑ _m₂p : Fin M₂, ∑ _m₂n : Fin M₂,
            (Fintype.card Y : ℝ) ^ (n + d) :=
          Finset.sum_le_sum fun m₁p _ => Finset.sum_le_sum fun m₁n _ =>
            Finset.sum_le_sum fun m₂p _ => Finset.sum_le_sum fun m₂n _ =>
              hinner_le m₁p m₁n m₂p m₂n
      _ = (((M₁ * M₂ : ℕ) ^ 2 : ℕ) : ℝ) * (Fintype.card Y : ℝ) ^ (n + d) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  rw [herr, sub_sub_cancel, one_div_mul_eq_div]
  calc (∑ m₁p : Fin M₁, ∑ m₁c : Fin M₁, ∑ m₁n : Fin M₁,
          ∑ m₂p : Fin M₂, ∑ m₂c : Fin M₂, ∑ m₂n : Fin M₂,
            ∑ y : Fin (n + d) → Y,
              if dec y = (m₁c, m₂c) then p m₁p m₁c m₁n m₂p m₂c m₂n y else 0) /
          (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ)
      ≤ ((((M₁ * M₂ : ℕ) ^ 2 : ℕ) : ℝ) * (Fintype.card Y : ℝ) ^ (n + d)) /
          (((M₁ * M₂ : ℕ) ^ 3 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hM3_pos.le
    _ = (Fintype.card Y : ℝ) ^ (n + d) / ((M₁ * M₂ : ℕ) : ℝ) := by
        have hMne : ((M₁ * M₂ : ℕ) : ℝ) ≠ 0 := hMprod_pos.ne'
        push_cast
        field_simp

/-- Every rate pair achievable over a partially asynchronous DM-MAC satisfies
    `R₁ + R₂ ≤ (1 + α) · log₂ |Y|`. -/
theorem sum_le_of_isPartAsyncMacAchievable [Nonempty Y] (W : MACChannel X₁ X₂ Y)
    {α R₁ R₂ : ℝ} (hα : 0 ≤ α) (h : IsPartAsyncMacAchievable W α R₁ R₂) :
    R₁ + R₂ ≤ (1 + α) * log2 (Fintype.card Y : ℝ) := by
  rcases h with ⟨hR1, hR2, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN1, hN⟩
  have hcardY_ge1 : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  have hcardY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by linarith
  have hlogY_nonneg : 0 ≤ log2 (Fintype.card Y : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg hcardY_ge1) (Real.log_pos one_lt_two).le
  have hforn : ∀ n : ℕ, N ≤ n →
      (n : ℝ) * (R₁ + R₂) - 3 ≤ (n : ℝ) * ((1 + α) * log2 (Fintype.card Y : ℝ)) := by
    intro n hn
    set d := min (Nat.floor (α * (n : ℝ))) (n - 1)
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    rcases hN n hn with ⟨enc₁, enc₂, dec, herrAll⟩
    have herr := herrAll 0 0 (Nat.zero_le d) (Nat.zero_le d)
    have hM1pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM2pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hsucc := asyncMacSuccess_le W hM1pos hM2pos
      (Nat.lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n))
      enc₁ enc₂ dec 0 0 (Nat.zero_le d) (Nat.zero_le d)
    have hhalf : (1 / 2 : ℝ) ≤ (Fintype.card Y : ℝ) ^ (n + d) / ((M₁ * M₂ : ℕ) : ℝ) := by linarith
    have hMprod_pos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by positivity
    have hMprod_le : ((M₁ * M₂ : ℕ) : ℝ) ≤ 2 * (Fintype.card Y : ℝ) ^ (n + d) := by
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
    have hineq : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) ≤ 8 * (Fintype.card Y : ℝ) ^ (n + d) := by
      linarith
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
    have hrhs : log2 (8 * (Fintype.card Y : ℝ) ^ (n + d)) =
        3 + ((n + d : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ) := by
      unfold log2 at hlog8 ⊢
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, mul_div_assoc]
      linarith
    rw [hlhs, hrhs] at hlog
    have hd_le : (d : ℝ) ≤ α * (n : ℝ) := by
      have hmin : d ≤ Nat.floor (α * (n : ℝ)) := min_le_left _ _
      exact le_trans (by exact_mod_cast hmin) (Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg n)))
    have hnd_le : ((n + d : ℕ) : ℝ) ≤ (n : ℝ) * (1 + α) := by
      push_cast
      linarith
    have hmul_le : ((n + d : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ) ≤
        (n : ℝ) * ((1 + α) * log2 (Fintype.card Y : ℝ)) := by
      calc ((n + d : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ)
          ≤ ((n : ℝ) * (1 + α)) * log2 (Fintype.card Y : ℝ) :=
            mul_le_mul_of_nonneg_right hnd_le hlogY_nonneg
        _ = (n : ℝ) * ((1 + α) * log2 (Fintype.card Y : ℝ)) := by ring
    linarith
  by_contra hgt
  push Not at hgt
  set δ := (R₁ + R₂) - (1 + α) * log2 (Fintype.card Y : ℝ)
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
  set n := max N m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N m
  have h3lt : 3 < (n : ℝ) * δ := by
    have : 3 / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

theorem sum_le_of_mem_partAsyncMacCapacityRegion [Nonempty Y] (W : MACChannel X₁ X₂ Y)
    {α : ℝ} (hα : 0 ≤ α) {p : ℝ × ℝ} (hp : p ∈ partAsyncMacCapacityRegion W α) :
    p.1 + p.2 ≤ (1 + α) * log2 (Fintype.card Y : ℝ) := by
  have hclosed : IsClosed { q : ℝ × ℝ | q.1 + q.2 ≤ (1 + α) * log2 (Fintype.card Y : ℝ) } :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have hsub : { q : ℝ × ℝ | IsPartAsyncMacAchievable W α q.1 q.2 } ⊆
      { q : ℝ × ℝ | q.1 + q.2 ≤ (1 + α) * log2 (Fintype.card Y : ℝ) } :=
    fun _ hq => sum_le_of_isPartAsyncMacAchievable W hα hq
  exact closure_minimal hsub hclosed hp

theorem partAsyncMacRayCapacity_nonneg [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ : ℝ} (hα : 0 ≤ α) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    0 ≤ partAsyncMacRayCapacity W α w₁ w₂ := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ partAsyncMacCapacityRegion W α :=
    subset_closure (isPartAsyncMacAchievable_zero_zero W α)
  have h0 : (0 : ℝ) ∈ { R : ℝ | 0 ≤ R ∧ (w₁ * R, w₂ * R) ∈ partAsyncMacCapacityRegion W α } := by
    refine ⟨le_rfl, ?_⟩
    simpa using h00
  have hwpos : 0 < w₁ + w₂ := by linarith
  have hbdd : BddAbove { R : ℝ | 0 ≤ R ∧ (w₁ * R, w₂ * R) ∈ partAsyncMacCapacityRegion W α } := by
    refine ⟨((1 + α) * log2 (Fintype.card Y : ℝ)) / (w₁ + w₂), fun R ⟨_, hmem⟩ => ?_⟩
    have hsum := sum_le_of_mem_partAsyncMacCapacityRegion W hα hmem
    dsimp only at hsum
    rw [le_div_iff₀ hwpos]
    linarith
  exact le_csSup hbdd h0

theorem partAsyncMacRayCapacity_le [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α w₁ w₂ : ℝ} (hα : 0 ≤ α) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    partAsyncMacRayCapacity W α w₁ w₂ ≤ ((1 + α) * log2 (Fintype.card Y : ℝ)) / (w₁ + w₂) := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ partAsyncMacCapacityRegion W α :=
    subset_closure (isPartAsyncMacAchievable_zero_zero W α)
  have hne : ({ R : ℝ | 0 ≤ R ∧ (w₁ * R, w₂ * R) ∈ partAsyncMacCapacityRegion W α }).Nonempty := by
    refine ⟨0, le_rfl, ?_⟩
    simpa using h00
  have hwpos : 0 < w₁ + w₂ := by linarith
  exact csSup_le hne fun R ⟨_, hmem⟩ => by
    have hsum := sum_le_of_mem_partAsyncMacCapacityRegion W hα hmem
    dsimp only at hsum
    rw [le_div_iff₀ hwpos]
    linarith

/-- Bounds for every rational partially asynchronous DM-MAC instance quantified in `Statement`. -/
theorem instance_bounds {kX₁ kX₂ kY : ℕ} (v : Fin kX₁ → Fin kX₂ → Fin kY → ℕ)
    (a b w₁ w₂ : ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hk₁ : 0 < kX₁) (hk₂ : 0 < kX₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    0 ≤ partAsyncMacRayCapacity (macOfWeights v hv) ((a : ℝ) / (b : ℝ)) (w₁ : ℝ) (w₂ : ℝ) ∧
    partAsyncMacRayCapacity (macOfWeights v hv) ((a : ℝ) / (b : ℝ)) (w₁ : ℝ) (w₂ : ℝ) ≤
      ((1 + (a : ℝ) / (b : ℝ)) * log2 (kY : ℝ)) / ((w₁ : ℝ) + (w₂ : ℝ)) := by
  have : Nonempty (Fin kX₁) := ⟨⟨0, hk₁⟩⟩
  have : Nonempty (Fin kX₂) := ⟨⟨0, hk₂⟩⟩
  have hkY : 0 < kY := by
    have := hv ⟨0, hk₁⟩ ⟨0, hk₂⟩
    rcases Nat.eq_zero_or_pos kY with h | h
    · subst h; simp at this
    · exact h
  have : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  have hα : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
  have hw₁' : (0 : ℝ) < (w₁ : ℝ) := Nat.cast_pos.mpr hw₁
  have hw₂' : (0 : ℝ) < (w₂ : ℝ) := Nat.cast_pos.mpr hw₂
  refine ⟨partAsyncMacRayCapacity_nonneg _ hα hw₁' hw₂', ?_⟩
  simpa using partAsyncMacRayCapacity_le (macOfWeights v hv) hα hw₁' hw₂'

end InfoTheory.Known.Certificates.PartiallyAsynchronousMac
