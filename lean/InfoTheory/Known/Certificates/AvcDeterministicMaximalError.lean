import InfoTheory.Problems.AvcDeterministicMaximalError
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.AvcDeterministicMaximalError`

The frozen statement asks whether the deterministic-code maximal-error capacity
`avcDetMaxCapacity W` of a finite-alphabet arbitrarily varying channel (AVC) is algorithmically
computable from integer transition weights specifying `W`.

## Certified (about exactly these objects)
* `isAvcDetMaxAchievable_zero` — rate `0` is always achievable whenever `X` is nonempty, so
  `{ R | IsAvcDetMaxAchievable W R }` is nonempty.
* `avcConstStateSuccess_sum_le` — elementary counting converse at any fixed constant state
  `s₀ : S`: summing `1 - avcMsgStateError W n M enc dec m (fun _ => s₀)` over all `m : Fin M`
  yields at most `|Y|ⁿ`.
* `rate_le_of_isAvcDetMaxAchievable` — hence every achievable rate satisfies `R ≤ log₂ |Y|`.
* `avcDetMaxCapacity_nonneg`, `avcDetMaxCapacity_le` — `0 ≤ avcDetMaxCapacity W ≤ log₂ |Y|`
  (so `avcDetMaxCapacity` is a genuine supremum, not a junk value).
* `instance_bounds` — `0 ≤ avcDetMaxCapacity (avcOfWeights v hv) ≤ log₂ kY` for every rational
  AVC instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.AvcDeterministicMaximalError

open InfoTheory InfoTheory.Problems.AvcDeterministicMaximalError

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

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

/-- Rate `0` is always achievable for deterministic codes with maximal error when `X` is nonempty. -/
theorem isAvcDetMaxAchievable_zero [Nonempty X] (W : AVC S X Y) :
    IsAvcDetMaxAchievable W 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  dsimp only
  rw [hM]
  refine ⟨fun _ _ => Classical.arbitrary X, fun _ => ⟨0, Nat.zero_lt_one⟩, fun m s => ?_⟩
  have herr : avcMsgStateError W n 1 (fun _ _ => Classical.arbitrary X)
      (fun _ => ⟨0, Nat.zero_lt_one⟩) m s = 0 := by
    unfold avcMsgStateError
    refine Finset.sum_eq_zero fun _ _ => ?_
    have hm : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = m := Subsingleton.elim _ _
    simp [hm]
  rw [herr]
  exact hε.le

/-- **Elementary counting converse at a constant state `s₀`.** Summing the success probability
    `1 - err(m, s₀ⁿ)` over all messages `m : Fin M` is at most `|Y|ⁿ`. -/
theorem avcConstStateSuccess_sum_le (W : AVC S X Y) (s₀ : S) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M) :
    ∑ m : Fin M, (1 - avcMsgStateError W n M enc dec m (fun _ => s₀)) ≤
      (Fintype.card Y : ℝ) ^ n := by
  classical
  have hterm : ∀ m : Fin M,
      1 - avcMsgStateError W n M enc dec m (fun _ => s₀) =
        ∑ y : Fin n → Y, if dec y = m then ((W s₀).power n).trans (enc m) y else 0 := by
    intro m
    unfold avcMsgStateError
    have hsum1 : ∑ y : Fin n → Y, ((W s₀).power n).trans (enc m) y = 1 :=
      ((W s₀).power n).sum_one (enc m)
    rw [← hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    change ((W s₀).power n).trans (enc m) y -
        (if dec y ≠ m then ((W s₀).power n).trans (enc m) y else 0) = _
    by_cases h : dec y = m <;> simp [h]
  simp_rw [hterm]
  calc (∑ m : Fin M, ∑ y : Fin n → Y,
          if dec y = m then ((W s₀).power n).trans (enc m) y else 0)
      = ∑ y : Fin n → Y, ∑ m : Fin M,
          if dec y = m then ((W s₀).power n).trans (enc m) y else 0 := Finset.sum_comm
    _ = ∑ y : Fin n → Y, ((W s₀).power n).trans (enc (dec y)) y := by
        refine Finset.sum_congr rfl fun y _ => by simp
    _ ≤ ∑ _y : Fin n → Y, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ => power_trans_le_one (W s₀) n _ y
    _ = (Fintype.card Y : ℝ) ^ n := by simp

/-- Every achievable deterministic maximal-error rate satisfies `R ≤ log₂ |Y|`. -/
theorem rate_le_of_isAvcDetMaxAchievable [Nonempty S] [Nonempty Y] (W : AVC S X Y) {R : ℝ}
    (h : IsAvcDetMaxAchievable W R) : R ≤ log2 (Fintype.card Y : ℝ) := by
  rcases h with ⟨hR, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hforn : ∀ n : ℕ, max N 1 ≤ n →
      (n : ℝ) * R - 2 ≤ (n : ℝ) * log2 (Fintype.card Y : ℝ) := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    rcases hN n hnN with ⟨enc, dec, herr⟩
    have hsucc := avcConstStateSuccess_sum_le W s₀ enc dec
    have hlow : (M : ℝ) / 2 ≤ ∑ m : Fin M, (1 - avcMsgStateError W n M enc dec m (fun _ => s₀)) := by
      calc (M : ℝ) / 2
          = ∑ _m : Fin M, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ m : Fin M, (1 - avcMsgStateError W n M enc dec m (fun _ => s₀)) :=
            Finset.sum_le_sum fun m _ => by
              have := herr m (fun _ => s₀)
              linarith
    have hMle : (M : ℝ) ≤ 2 * (Fintype.card Y : ℝ) ^ n := by linarith
    have hMge : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M : ℝ) := by
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 <;> linarith
    have hineq : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 4 * (Fintype.card Y : ℝ) ^ n := by linarith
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

theorem avcDetMaxCapacity_nonneg [Nonempty X] [Nonempty S] [Nonempty Y] (W : AVC S X Y) :
    0 ≤ avcDetMaxCapacity W := by
  have hbdd : BddAbove { R : ℝ | IsAvcDetMaxAchievable W R } :=
    ⟨log2 (Fintype.card Y : ℝ), fun _ h => rate_le_of_isAvcDetMaxAchievable W h⟩
  exact le_csSup hbdd (isAvcDetMaxAchievable_zero W)

theorem avcDetMaxCapacity_le [Nonempty X] [Nonempty S] [Nonempty Y] (W : AVC S X Y) :
    avcDetMaxCapacity W ≤ log2 (Fintype.card Y : ℝ) := by
  have hne : ({ R : ℝ | IsAvcDetMaxAchievable W R }).Nonempty :=
    ⟨0, isAvcDetMaxAchievable_zero W⟩
  exact csSup_le hne fun _ h => rate_le_of_isAvcDetMaxAchievable W h

/-- Bounds for every rational AVC instance quantified in `Statement`. -/
theorem instance_bounds {kS kX kY : ℕ} (v : Fin kS → Fin kX → Fin kY → ℕ)
    (hv : ∀ s x, 0 < ∑ y, v s x y) (hkS : 0 < kS) (hkX : 0 < kX) :
    0 ≤ avcDetMaxCapacity (avcOfWeights v hv) ∧
      avcDetMaxCapacity (avcOfWeights v hv) ≤ log2 (kY : ℝ) := by
  have : Nonempty (Fin kS) := ⟨⟨0, hkS⟩⟩
  have : Nonempty (Fin kX) := ⟨⟨0, hkX⟩⟩
  have hkY : 0 < kY := by
    have := hv ⟨0, hkS⟩ ⟨0, hkX⟩
    rcases Nat.eq_zero_or_pos kY with h | h
    · subst h; simp at this
    · exact h
  have : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  refine ⟨avcDetMaxCapacity_nonneg _, ?_⟩
  simpa using avcDetMaxCapacity_le (avcOfWeights v hv)

end InfoTheory.Known.Certificates.AvcDeterministicMaximalError
