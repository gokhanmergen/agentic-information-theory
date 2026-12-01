import InfoTheory.Problems.RelayWithoutDelay
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.RelayWithoutDelay`

The frozen statement asks whether the capacity `C_RWD(W₁, W₂) = rwdCapacity W₁ W₂` of a
factorized discrete memoryless relay channel without delay `p(y₁ | x) p(y | x, x₁, y₁)` is
algorithmically computable from rational transition weights `(v₁, v₂)`.

## Certified (about exactly these objects)
* `rwdJointProb_nonneg`, `rwdJointProb_sum_one` — the induced joint distribution on
  `(Fin n → Y₁) × (Fin n → Y)` sums to `1` for every source codeword `x` and instantaneous
  relay strategy `relay`.
* `rwdJointProb_sum_y1_le_one` — marginalizing over `y₁` gives a destination output probability
  bounded above by `1` for every `(x, y)`.
* `isRwdAchievable_zero` — rate `0` is always achievable (when `X, X₁` are nonempty), so the
  achievable set is nonempty and contains `0`.
* `rwdSuccess_le` — elementary counting converse: any `(n, M)` code with `M > 0` has average
  success probability `1 - P_e` at most `|Y|ⁿ / M`.
* `le_log2_of_isRwdAchievable`, `rwdCapacity_nonneg`, `rwdCapacity_le` — hence
  `0 ≤ C_RWD(W₁, W₂) ≤ log₂ |Y|` (so `rwdCapacity` is a genuine supremum, not a junk value).
* `instance_bounds` — `0 ≤ C_RWD(dmcOfWeights v₁ hv₁, dmcOfWeights v₂ hv₂) ≤ log₂ kY` for
  every rational instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.RelayWithoutDelay

open InfoTheory InfoTheory.Problems.RelayWithoutDelay

private lemma trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) (y : β) :
    W.trans x y ≤ 1 := by
  rw [← W.sum_one x]
  exact Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

variable {X X₁ Y₁ Y : Type*} [Fintype X] [Fintype X₁] [Fintype Y₁] [Fintype Y]

theorem rwdJointProb_nonneg (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {n : ℕ}
    (x : Fin n → X) (relay : RwdRelay n Y₁ X₁) (y₁ : Fin n → Y₁) (y : Fin n → Y) :
    0 ≤ rwdJointProb W₁ W₂ x relay y₁ y :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (W₁.nonneg _ _) (W₂.nonneg _ _)

/-- The joint output probability distribution `rwdJointProb` sums to `1` over `(y₁, y)`. -/
theorem rwdJointProb_sum_one (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {n : ℕ}
    (x : Fin n → X) (relay : RwdRelay n Y₁ X₁) :
    ∑ y₁ : Fin n → Y₁, ∑ y : Fin n → Y, rwdJointProb W₁ W₂ x relay y₁ y = 1 := by
  have hfactor : ∀ (y₁ : Fin n → Y₁) (y : Fin n → Y),
      rwdJointProb W₁ W₂ x relay y₁ y =
        (W₁.power n).trans x y₁ *
          (W₂.power n).trans
            (fun i => (x i, relay i (fun j => y₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩), y₁ i)) y := by
    intro y₁ y
    unfold rwdJointProb DMC.power
    exact Finset.prod_mul_distrib
  simp_rw [hfactor, ← Finset.mul_sum, (W₂.power n).sum_one, mul_one]
  exact (W₁.power n).sum_one x

/-- Marginalizing `rwdJointProb` over `y₁` yields a probability bounded above by `1`. -/
theorem rwdJointProb_sum_y1_le_one (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {n : ℕ}
    (x : Fin n → X) (relay : RwdRelay n Y₁ X₁) (y : Fin n → Y) :
    ∑ y₁ : Fin n → Y₁, rwdJointProb W₁ W₂ x relay y₁ y ≤ 1 := by
  calc ∑ y₁ : Fin n → Y₁, rwdJointProb W₁ W₂ x relay y₁ y
      ≤ ∑ y₁ : Fin n → Y₁, (W₁.power n).trans x y₁ := by
        refine Finset.sum_le_sum fun y₁ _ => ?_
        unfold rwdJointProb DMC.power
        rw [Finset.prod_mul_distrib]
        have hW2_le :
            (∏ i : Fin n,
              W₂.trans (x i, relay i (fun j => y₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩), y₁ i)
                (y i)) ≤ 1 := by
          calc (∏ i : Fin n,
                  W₂.trans (x i, relay i (fun j => y₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩), y₁ i)
                    (y i))
              ≤ ∏ _i : Fin n, (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ => W₂.nonneg _ _) (fun _ _ => trans_le_one W₂ _ _)
            _ = 1 := by simp
        have hW1_nonneg : 0 ≤ ∏ i : Fin n, W₁.trans (x i) (y₁ i) :=
          Finset.prod_nonneg fun _ _ => W₁.nonneg _ _
        calc (∏ i : Fin n, W₁.trans (x i) (y₁ i)) *
              (∏ i : Fin n,
                W₂.trans (x i, relay i (fun j => y₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩), y₁ i)
                  (y i))
            ≤ (∏ i : Fin n, W₁.trans (x i) (y₁ i)) * 1 :=
              mul_le_mul_of_nonneg_left hW2_le hW1_nonneg
          _ = ∏ i : Fin n, W₁.trans (x i) (y₁ i) := mul_one _
    _ = 1 := (W₁.power n).sum_one x

/-- Rate `0` is achievable whenever `X` and `X₁` are nonempty. -/
theorem isRwdAchievable_zero [Nonempty X] [Nonempty X₁]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    IsRwdAchievable W₁ W₂ 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  rw [hM]
  let enc0 : Fin 1 → Fin n → X := fun _ _ => Classical.arbitrary X
  let relay0 : RwdRelay n Y₁ X₁ := fun _ _ => Classical.arbitrary X₁
  let dec0 : (Fin n → Y) → Fin 1 := fun _ => ⟨0, Nat.zero_lt_one⟩
  refine ⟨enc0, relay0, dec0, ?_⟩
  have herr : rwdAvgError W₁ W₂ enc0 relay0 dec0 = 0 := by
    unfold rwdAvgError
    simp only [one_ne_zero, ↓reduceIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y _ => ?_)
    have hm : dec0 y = m := Subsingleton.elim _ _
    simp [hm]
  rw [herr]
  exact hε.le

/-- **Elementary counting converse.** For any `(n, M)` code with `M > 0`, the average success
    probability `1 - P_e` is at most `|Y|ⁿ / M`. -/
theorem rwdSuccess_le (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {n M : ℕ}
    (hM : 0 < M) (enc : Fin M → Fin n → X) (relay : RwdRelay n Y₁ X₁)
    (dec : (Fin n → Y) → Fin M) :
    1 - rwdAvgError W₁ W₂ enc relay dec ≤ (Fintype.card Y : ℝ) ^ n / (M : ℝ) := by
  classical
  have hMne : M ≠ 0 := hM.ne'
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have herr : rwdAvgError W₁ W₂ enc relay dec =
      1 - ((1 : ℝ) / (M : ℝ)) *
        ∑ m : Fin M, ∑ y₁ : Fin n → Y₁, ∑ y : Fin n → Y,
          if dec y = m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0 := by
    unfold rwdAvgError
    simp only [hMne, ↓reduceIte]
    have hinner : ∀ m : Fin M,
        (∑ y₁ : Fin n → Y₁, ∑ y : Fin n → Y,
          if dec y ≠ m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0) =
        1 - ∑ y₁ : Fin n → Y₁, ∑ y : Fin n → Y,
          if dec y = m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0 := by
      intro m
      rw [← rwdJointProb_sum_one W₁ W₂ (enc m) relay, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : dec y = m <;> simp [h]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub, one_div_mul_cancel hMpos.ne']
  have hsum_le :
      (∑ m : Fin M, ∑ y₁ : Fin n → Y₁, ∑ y : Fin n → Y,
        if dec y = m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0) ≤
      (Fintype.card Y : ℝ) ^ n := by
    calc (∑ m : Fin M, ∑ y₁ : Fin n → Y₁, ∑ y : Fin n → Y,
            if dec y = m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0)
        = ∑ m : Fin M, ∑ y : Fin n → Y, ∑ y₁ : Fin n → Y₁,
            if dec y = m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y : Fin n → Y, ∑ m : Fin M, ∑ y₁ : Fin n → Y₁,
            if dec y = m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0 := Finset.sum_comm
      _ = ∑ y : Fin n → Y, ∑ y₁ : Fin n → Y₁,
            rwdJointProb W₁ W₂ (enc (dec y)) relay y₁ y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h1 : ∀ m : Fin M,
              (∑ y₁ : Fin n → Y₁,
                if dec y = m then rwdJointProb W₁ W₂ (enc m) relay y₁ y else 0) =
              if dec y = m then ∑ y₁ : Fin n → Y₁, rwdJointProb W₁ W₂ (enc m) relay y₁ y
              else 0 := by
            intro m
            by_cases hm : dec y = m <;> simp [hm]
          simp_rw [h1]
          simp
      _ ≤ ∑ _y : Fin n → Y, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => rwdJointProb_sum_y1_le_one W₁ W₂ (enc (dec y)) relay y
      _ = (Fintype.card Y : ℝ) ^ n := by simp
  rw [herr, sub_sub_cancel, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_le hMpos.le

/-- Every achievable rate satisfies `R ≤ log₂ |Y|`. -/
theorem le_log2_of_isRwdAchievable [Nonempty Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) {R : ℝ}
    (h : IsRwdAchievable W₁ W₂ R) :
    R ≤ log2 (Fintype.card Y : ℝ) := by
  rcases h with ⟨hR, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hforn : ∀ n : ℕ, max N 1 ≤ n →
      (n : ℝ) * R - 2 ≤ (n : ℝ) * log2 (Fintype.card Y : ℝ) := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    rcases hN n hnN with ⟨enc, relay, dec, herr⟩
    have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hsucc := rwdSuccess_le W₁ W₂ hMpos enc relay dec
    have hhalf : (1 / 2 : ℝ) ≤ (Fintype.card Y : ℝ) ^ n / (M : ℝ) := by linarith
    have hMrealpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM_le : (M : ℝ) ≤ 2 * (Fintype.card Y : ℝ) ^ n := by
      have := (le_div_iff₀ hMrealpos).mp hhalf
      linarith
    have hM_ge : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M : ℝ) := by
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 <;> linarith
    have hineq : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 4 * (Fintype.card Y : ℝ) ^ n := by linarith
    have hcardpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
    have hlog := log2_mono (by positivity) hineq
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hlhs : log2 ((2 : ℝ) ^ ((n : ℝ) * R)) = (n : ℝ) * R := by
      unfold log2
      rw [Real.log_rpow (by norm_num)]
      field_simp
    have hlog4 : log2 4 = 2 := by
      unfold log2
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      field_simp
    have hrhs : log2 (4 * (Fintype.card Y : ℝ) ^ n) = 2 + (n : ℝ) * log2 (Fintype.card Y : ℝ) := by
      unfold log2 at hlog4 ⊢
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, mul_div_assoc]
      linarith
    rw [hlhs, hrhs] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  set δ := R - log2 (Fintype.card Y : ℝ) with hδ
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  set n := max (max N 1) m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 1) m
  have h2lt : 2 < (n : ℝ) * δ := by
    have : 2 / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

theorem rwdCapacity_nonneg [Nonempty X] [Nonempty X₁] [Nonempty Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    0 ≤ rwdCapacity W₁ W₂ := by
  have hbdd : BddAbove { R : ℝ | IsRwdAchievable W₁ W₂ R } :=
    ⟨log2 (Fintype.card Y : ℝ), fun _ h => le_log2_of_isRwdAchievable W₁ W₂ h⟩
  exact le_csSup hbdd (isRwdAchievable_zero W₁ W₂)

theorem rwdCapacity_le [Nonempty X] [Nonempty X₁] [Nonempty Y]
    (W₁ : DMC X Y₁) (W₂ : DMC (X × X₁ × Y₁) Y) :
    rwdCapacity W₁ W₂ ≤ log2 (Fintype.card Y : ℝ) := by
  have hne : ({ R : ℝ | IsRwdAchievable W₁ W₂ R }).Nonempty :=
    ⟨0, isRwdAchievable_zero W₁ W₂⟩
  exact csSup_le hne fun _ h => le_log2_of_isRwdAchievable W₁ W₂ h

/-- Bounds for every rational factorized DM-RC without delay instance quantified in `Statement`. -/
theorem instance_bounds {kX kX₁ kY₁ kY : ℕ}
    (v₁ : Fin kX → Fin kY₁ → ℕ)
    (v₂ : Fin kX × Fin kX₁ × Fin kY₁ → Fin kY → ℕ)
    (hv₁ : ∀ x, 0 < ∑ y₁ : Fin kY₁, v₁ x y₁)
    (hv₂ : ∀ t, 0 < ∑ y : Fin kY, v₂ t y)
    (hkX : 0 < kX) (hkX1 : 0 < kX₁) :
    0 ≤ rwdCapacity (dmcOfWeights v₁ hv₁) (dmcOfWeights v₂ hv₂) ∧
      rwdCapacity (dmcOfWeights v₁ hv₁) (dmcOfWeights v₂ hv₂) ≤ log2 (kY : ℝ) := by
  have hkY1 : 0 < kY₁ := by
    have := hv₁ ⟨0, hkX⟩
    rcases Nat.eq_zero_or_pos kY₁ with h | h
    · subst h; simp at this
    · exact h
  have hkY : 0 < kY := by
    have := hv₂ (⟨0, hkX⟩, ⟨0, hkX1⟩, ⟨0, hkY1⟩)
    rcases Nat.eq_zero_or_pos kY with h | h
    · subst h; simp at this
    · exact h
  have : Nonempty (Fin kX) := ⟨⟨0, hkX⟩⟩
  have : Nonempty (Fin kX₁) := ⟨⟨0, hkX1⟩⟩
  have : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  refine ⟨rwdCapacity_nonneg _ _, ?_⟩
  simpa using rwdCapacity_le (dmcOfWeights v₁ hv₁) (dmcOfWeights v₂ hv₂)

end InfoTheory.Known.Certificates.RelayWithoutDelay
