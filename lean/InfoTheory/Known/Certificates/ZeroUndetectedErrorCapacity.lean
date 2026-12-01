import InfoTheory.Problems.ZeroUndetectedErrorCapacity
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.ZeroUndetectedErrorCapacity`

The frozen statement asks whether the zero-undetected-error (erasures-only) capacity
`zeroUndetectedErrorCapacity W` of a finite-alphabet DMC `W` is algorithmically computable
from nonnegative integer transition weights specifying `W`.

## Certified (about exactly these objects)
* `isZueAchievable_zero` — rate `0` is always achievable whenever `X` is nonempty.
* `zue_enc_injective` — for any zero-undetected-error code with `zueMsgError m < 1` for all `m`,
  the encoder `enc` must be injective, forcing `M ≤ |X|ⁿ`.
* `zeroUndetectedErrorCapacity_nonneg`, `zeroUndetectedErrorCapacity_le_log_card` —
  `0 ≤ zeroUndetectedErrorCapacity W ≤ Real.logb 2 |X|`.
* `zeroUndetectedErrorCapacity_eq_zero_of_isPositive` — for every strictly positive DMC `W`,
  `zeroUndetectedErrorCapacity W = 0`.
* `zeroUndetectedErrorCapacity_noiseless_bool` — on the noiseless binary channel
  `idDMC : DMC Bool Bool`, `zeroUndetectedErrorCapacity idDMC = 1`.
* `instance_bounds` — `0 ≤ zeroUndetectedErrorCapacity (dmcOfWeights v hv) ≤ Real.logb 2 kX`
  for every rational instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.ZeroUndetectedErrorCapacity

open InfoTheory InfoTheory.Problems.ZeroUndetectedErrorCapacity

section General

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Rate `0` is always achievable with strictly zero undetected error when `X` is nonempty. -/
theorem isZueAchievable_zero [Nonempty X] (W : DMC X Y) :
    IsZueAchievable W 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  dsimp only
  rw [hM]
  refine ⟨fun _ _ => Classical.arbitrary X, fun _ => some ⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
  · intro m m' _ hne _
    exact (hne (Subsingleton.elim m m')).elim
  · intro m
    have herr : zueMsgError W n 1 (fun _ _ => Classical.arbitrary X)
        (fun _ => some ⟨0, Nat.zero_lt_one⟩) m = 0 := by
      unfold zueMsgError
      refine Finset.sum_eq_zero fun _ _ => ?_
      have hm : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = m := Subsingleton.elim _ _
      simp [hm]
    rw [herr]
    exact hε.le

/-- Any zero-undetected-error code with strictly sub-unit erasure probability for every message
    must have an injective encoder (hence `M ≤ |X|ⁿ`). -/
theorem zue_enc_injective (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M))
    (hzue : IsZeroUndetectedErrorCode W n M enc dec)
    (herr : ∀ m : Fin M, zueMsgError W n M enc dec m < 1) :
    Function.Injective enc := by
  intro m m' heq
  by_contra hne
  have hzero : ∀ y : Fin n → Y, dec y = some m' → (W.power n).trans (enc m') y = 0 := by
    intro y hdec
    rw [← heq]
    exact hzue m m' y hne hdec
  have hone : zueMsgError W n M enc dec m' = 1 := by
    unfold zueMsgError
    calc (∑ y : Fin n → Y, if dec y ≠ some m' then (W.power n).trans (enc m') y else 0)
        = ∑ y : Fin n → Y, (W.power n).trans (enc m') y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : dec y = some m'
          · simp [h, hzero y h]
          · simp [h]
      _ = 1 := (W.power n).sum_one (enc m')
  linarith [herr m']

/-- Every rate achievable with zero undetected error satisfies `R ≤ Real.logb 2 |X|`. -/
theorem rate_le_log_card_of_isZueAchievable [Nonempty X] (W : DMC X Y) {R : ℝ}
    (h : IsZueAchievable W R) : R ≤ Real.logb 2 (Fintype.card X : ℝ) := by
  rcases h with ⟨_, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hforn : ∀ n : ℕ, max N 1 ≤ n →
      (n : ℝ) * R - 1 ≤ (n : ℝ) * Real.logb 2 (Fintype.card X : ℝ) := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    rcases hN n hnN with ⟨enc, dec, hzue, herr⟩
    have hinj : Function.Injective enc :=
      zue_enc_injective W enc dec hzue (fun m => lt_of_le_of_lt (herr m) (by norm_num))
    have hcard : M ≤ Fintype.card X ^ n := by
      have hle := Fintype.card_le_of_injective enc hinj
      simpa only [Fintype.card_fin, Fintype.card_fun] using hle
    have hMle : (M : ℝ) ≤ (Fintype.card X : ℝ) ^ n := by exact_mod_cast hcard
    have hMge : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M : ℝ) := by
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 <;> linarith
    have hineq : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 * (Fintype.card X : ℝ) ^ n := by linarith
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hineq
    rw [Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (pow_pos hXpos n).ne',
      Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  set δ := R - Real.logb 2 (Fintype.card X : ℝ)
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  set n := max (max N 1) m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 1) m
  have h1lt : 1 < (n : ℝ) * δ := by
    have : 1 / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

theorem zeroUndetectedErrorCapacity_nonneg [Nonempty X] (W : DMC X Y) :
    0 ≤ zeroUndetectedErrorCapacity W := by
  have hbdd : BddAbove { R : ℝ | IsZueAchievable W R } :=
    ⟨Real.logb 2 (Fintype.card X : ℝ), fun _ h => rate_le_log_card_of_isZueAchievable W h⟩
  exact le_csSup hbdd (isZueAchievable_zero W)

theorem zeroUndetectedErrorCapacity_le_log_card [Nonempty X] (W : DMC X Y) :
    zeroUndetectedErrorCapacity W ≤ Real.logb 2 (Fintype.card X : ℝ) := by
  have hne : ({ R : ℝ | IsZueAchievable W R }).Nonempty := ⟨0, isZueAchievable_zero W⟩
  exact csSup_le hne fun _ h => rate_le_log_card_of_isZueAchievable W h

/-- For any strictly positive DMC `W`, `zeroUndetectedErrorCapacity W = 0`. -/
theorem zeroUndetectedErrorCapacity_eq_zero_of_isPositive [Nonempty X]
    (W : DMC X Y) (hW : W.IsPositive) :
    zeroUndetectedErrorCapacity W = 0 := by
  have hle : zeroUndetectedErrorCapacity W ≤ 0 := by
    have hne : ({ R : ℝ | IsZueAchievable W R }).Nonempty := ⟨0, isZueAchievable_zero W⟩
    refine csSup_le hne fun R hR => ?_
    by_contra hpos
    push Not at hpos
    rcases hR with ⟨_, hach⟩
    rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / R)
    set n := max N m
    have hnN : N ≤ n := le_max_left _ _
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N m
    have h1lt : 1 < (n : ℝ) * R := by
      have : 1 / R < (n : ℝ) := lt_of_lt_of_le hm hmn
      exact (div_lt_iff₀ hpos).mp this
    have h2lt : (2 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ < (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1lt
    set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    have hMge2 : 2 ≤ M := by
      have h2fl : 2 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) :=
        Nat.le_floor (by exact_mod_cast h2lt.le)
      exact le_trans h2fl (le_max_right 1 _)
    rcases hN n hnN with ⟨enc, dec, hzue, herr⟩
    have hdec_none : ∀ y : Fin n → Y, dec y = none := by
      intro y
      cases hdy : dec y with
      | none => rfl
      | some m' =>
        have hex : ∃ m : Fin M, m ≠ m' := by
          by_cases h0 : m' = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; exact absurd (congrArg Fin.val h) (by norm_num)⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
        rcases hex with ⟨m, hne⟩
        have hzero : (W.power n).trans (enc m) y = 0 := hzue m m' y hne hdy
        have hpos_pow : 0 < (W.power n).trans (enc m) y :=
          show 0 < ∏ i : Fin n, W.trans (enc m i) (y i) from
            Finset.prod_pos fun i _ => hW (enc m i) (y i)
        linarith
    have hone : zueMsgError W n M enc dec ⟨0, by omega⟩ = 1 := by
      unfold zueMsgError
      calc (∑ y : Fin n → Y, if dec y ≠ some ⟨0, by omega⟩ then (W.power n).trans (enc ⟨0, by omega⟩) y else 0)
          = ∑ y : Fin n → Y, (W.power n).trans (enc ⟨0, by omega⟩) y := by
            refine Finset.sum_congr rfl fun y _ => by simp [hdec_none y]
        _ = 1 := (W.power n).sum_one _
    linarith [herr ⟨0, by omega⟩]
  exact le_antisymm hle (zeroUndetectedErrorCapacity_nonneg W)

end General

/-! ### Explicit noiseless binary channel (`C_{0u}(idDMC) = 1`) -/

/-- Noiseless binary channel `idDMC : DMC Bool Bool`. -/
def idDMC : DMC Bool Bool where
  trans := fun x y => if x = y then 1 else 0
  nonneg := fun x y => by split_ifs <;> norm_num
  sum_one := fun x => by cases x <;> simp

private lemma idDMC_power_eq (n : ℕ) (x y : Fin n → Bool) :
    (idDMC.power n).trans x y = if x = y then 1 else 0 := by
  unfold DMC.power idDMC
  dsimp only
  by_cases h : x = y
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem isZueAchievable_idDMC_one : IsZueAchievable idDMC 1 := by
  refine ⟨zero_le_one, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have h2pow : ((2 : ℝ) ^ ((n : ℝ) * 1)) = ((2 ^ n : ℕ) : ℝ) := by
    rw [mul_one, Real.rpow_natCast]
    norm_cast
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 1))) = 2 ^ n := by
    rw [h2pow, Nat.floor_natCast]
    exact Nat.max_eq_right (Nat.one_le_two_pow)
  dsimp only
  rw [hM]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
  refine ⟨e.symm, fun y => some (e y), ?_, ?_⟩
  · intro m m' y hne hdec
    have hmy : e y = m' := Option.some.inj hdec
    have hxy : e.symm m ≠ y := by
      intro heq
      apply hne
      have : m = e y := by rw [← heq, Equiv.apply_symm_apply]
      rw [this, hmy]
    rw [idDMC_power_eq]
    simp [hxy]
  · intro m
    have herr : zueMsgError idDMC n (2 ^ n) e.symm (fun y => some (e y)) m = 0 := by
      unfold zueMsgError
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [idDMC_power_eq]
      by_cases h : e.symm m = y
      · subst h
        simp
      · simp [h]
    rw [herr]
    exact hε.le

/-- On the noiseless binary channel `idDMC`, `zeroUndetectedErrorCapacity idDMC = 1`. -/
theorem zeroUndetectedErrorCapacity_noiseless_bool :
    zeroUndetectedErrorCapacity idDMC = 1 := by
  have hbdd : BddAbove { R : ℝ | IsZueAchievable idDMC R } :=
    ⟨Real.logb 2 (Fintype.card Bool : ℝ), fun _ h => rate_le_log_card_of_isZueAchievable idDMC h⟩
  have hge : 1 ≤ zeroUndetectedErrorCapacity idDMC :=
    le_csSup hbdd isZueAchievable_idDMC_one
  have hle : zeroUndetectedErrorCapacity idDMC ≤ 1 := by
    have h := zeroUndetectedErrorCapacity_le_log_card idDMC
    have hlog : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
      simp
    linarith
  exact le_antisymm hle hge

/-- Bounds for every rational DMC instance quantified in `Statement`. -/
theorem instance_bounds {kX kY : ℕ} (v : Fin kX → Fin kY → ℕ)
    (hv : ∀ x, 0 < ∑ y, v x y) (hkX : 0 < kX) :
    0 ≤ zeroUndetectedErrorCapacity (dmcOfWeights v hv) ∧
      zeroUndetectedErrorCapacity (dmcOfWeights v hv) ≤ Real.logb 2 (kX : ℝ) := by
  have : Nonempty (Fin kX) := ⟨⟨0, hkX⟩⟩
  refine ⟨zeroUndetectedErrorCapacity_nonneg _, ?_⟩
  simpa using zeroUndetectedErrorCapacity_le_log_card (dmcOfWeights v hv)

end InfoTheory.Known.Certificates.ZeroUndetectedErrorCapacity
