import InfoTheory.Problems.TwoObserverDmcCapacity
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.TwoObserverDmcCapacity`

The frozen statement asks whether the capacity `twoObserverCapacity W R₁ R₂` of a finite-alphabet
DMC `W : DMC X (Y₁ × Y₂)` with two distributed rate-limited observers (link rates `R₁, R₂`) is
algorithmically computable from rational descriptions of `W`, `R₁`, and `R₂`.

## Certified (about exactly these objects)
* `isTwoObserverAchievable_zero` — rate `0` is always achievable whenever `X` is nonempty.
* `twoObserverCapacity_nonneg` — `0 ≤ twoObserverCapacity W R₁ R₂`.
* `twoObserverCapacity_le_sum_rates` — counting converse via `|im(dec)| ≤ K₁ * K₂`:
  `twoObserverCapacity W R₁ R₂ ≤ R₁ + R₂` for all `R₁, R₂ ≥ 0`.
* `twoObserverCapacity_le_log_card_input` — input-alphabet counting converse:
  `twoObserverCapacity W R₁ R₂ ≤ Real.logb 2 (Fintype.card X)`.
* `twoObserverCapacity_zero_rates` — exact value `twoObserverCapacity W 0 0 = 0`.
* `twoObserverCapacity_noiselessTwoObs` — exact evaluation on the noiseless 2-bit channel
  `noiselessTwoObs : DMC (Bool × Bool) (Bool × Bool)`:
  `twoObserverCapacity noiselessTwoObs 1 1 = 2`.
* `instance_bounds` — `0 ≤ cap ≤ min (r1Num / r1Den + r2Num / r2Den) (Real.logb 2 kX)` for every
  rational instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.TwoObserverDmcCapacity

open InfoTheory InfoTheory.Problems.TwoObserverDmcCapacity

private lemma logb_two_eq_log2 (x : ℝ) : Real.logb 2 x = log2 x := rfl

private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

private lemma log2_two_rpow (t : ℝ) : log2 ((2 : ℝ) ^ t) = t := by
  unfold log2
  rw [Real.log_rpow (by norm_num)]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

private lemma log2_four_mul {x : ℝ} (hx : 0 < x) : log2 (4 * x) = 2 + log2 x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog4 : log2 4 = 2 := by
    unfold log2
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    field_simp
  unfold log2 at hlog4 ⊢
  rw [Real.log_mul (by norm_num) hx.ne', add_div]
  linarith

private lemma floor_two_rpow_ge_half (t : ℝ) :
    (2 : ℝ) ^ t / 2 ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) := by
  have hfl : (2 : ℝ) ^ t - 1 < (Nat.floor ((2 : ℝ) ^ t) : ℝ) := Nat.sub_one_lt_floor _
  have hfl_le : (Nat.floor ((2 : ℝ) ^ t) : ℝ) ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) := by
    exact_mod_cast le_max_right 1 _
  have h1_le : (1 : ℝ) ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) := by
    exact_mod_cast le_max_left 1 _
  by_cases h2 : (2 : ℝ) ^ t ≤ 2 <;> linarith

private lemma max_one_floor_le_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (Nat.max 1 (Nat.floor x) : ℝ) ≤ x := by
  have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
  unfold Nat.max
  rw [Nat.cast_max]
  exact max_le (by exact_mod_cast hx) hfl

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- Rate `0` is always achievable for any 2-observer DMC with nonempty input alphabet `X`. -/
theorem isTwoObserverAchievable_zero [Nonempty X] (W : DMC X (Y₁ × Y₂)) (R₁ R₂ : ℝ) :
    IsTwoObserverAchievable W R₁ R₂ 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  dsimp only
  rw [hM]
  have hK1 : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε)))) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hK2 : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε)))) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  refine ⟨fun _ _ => Classical.arbitrary X,
    fun _ => ⟨0, hK1⟩, fun _ => ⟨0, hK2⟩, fun _ => ⟨0, Nat.zero_lt_one⟩, ?_⟩
  have herr : twoObserverAvgError W n 1 _ _
      (fun _ _ => Classical.arbitrary X)
      (fun _ => ⟨0, hK1⟩) (fun _ => ⟨0, hK2⟩) (fun _ => ⟨0, Nat.zero_lt_one⟩) = 0 := by
    unfold twoObserverAvgError
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, div_one, one_mul]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun _ _ => ?_
    have hm : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = m := Subsingleton.elim _ _
    simp [hm]
  rw [herr]
  exact hε.le

/-- Identity relating `M * (1 - twoObserverAvgError)` to the sum of per-message success
    probabilities. -/
private lemma mul_one_sub_twoObserverAvgError (W : DMC X (Y₁ × Y₂)) {n M K₁ K₂ : ℕ} (hM : M ≠ 0)
    (enc : Fin M → Fin n → X)
    (obs₁ : (Fin n → Y₁) → Fin K₁)
    (obs₂ : (Fin n → Y₂) → Fin K₂)
    (dec : Fin K₁ × Fin K₂ → Fin M) :
    (M : ℝ) * (1 - twoObserverAvgError W n M K₁ K₂ enc obs₁ obs₂ dec) =
      ∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
        if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
        then (W.power n).trans (enc m) y else 0 := by
  have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  unfold twoObserverAvgError
  simp only [hM, ↓reduceIte]
  have hcancel : (M : ℝ) * (1 - 1 / (M : ℝ) *
      ∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
        if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) ≠ m
        then ∏ i : Fin n, W.trans (enc m i) (y i) else 0) =
      (M : ℝ) - ∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
        if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) ≠ m
        then ∏ i : Fin n, W.trans (enc m i) (y i) else 0 := by
    field_simp
  rw [hcancel]
  have hMsum : (M : ℝ) = ∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂, (W.power n).trans (enc m) y := by
    have : ∀ m : Fin M, ∑ y : Fin n → Y₁ × Y₂, (W.power n).trans (enc m) y = 1 :=
      fun m => (W.power n).sum_one (enc m)
    simp [this]
  rw [hMsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (W.power n).trans (enc m) y -
      (if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) ≠ m
       then (W.power n).trans (enc m) y else 0) = _
  by_cases h : dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m <;> simp [h]

/-- **Observer-link counting converse.** Since `dec : Fin K₁ × Fin K₂ → Fin M` has image size at
    most `K₁ * K₂`, the total success mass across all `M` messages is at most `K₁ * K₂`. -/
theorem twoObserverSuccess_sum_le_mul_links (W : DMC X (Y₁ × Y₂)) {n M K₁ K₂ : ℕ}
    (enc : Fin M → Fin n → X)
    (obs₁ : (Fin n → Y₁) → Fin K₁)
    (obs₂ : (Fin n → Y₂) → Fin K₂)
    (dec : Fin K₁ × Fin K₂ → Fin M) :
    (∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
      if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
      then (W.power n).trans (enc m) y else 0) ≤ (K₁ : ℝ) * (K₂ : ℝ) := by
  let S : Finset (Fin M) := Finset.univ.image dec
  have hmsg : ∀ m : Fin M,
      (∑ y : Fin n → Y₁ × Y₂,
        if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
        then (W.power n).trans (enc m) y else 0) ≤
      if m ∈ S then (1 : ℝ) else 0 := by
    intro m
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte]
      calc (∑ y : Fin n → Y₁ × Y₂,
              if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
              then (W.power n).trans (enc m) y else 0)
          ≤ ∑ y : Fin n → Y₁ × Y₂, (W.power n).trans (enc m) y :=
              Finset.sum_le_sum fun y _ => by
                split_ifs
                · exact le_rfl
                · exact (W.power n).nonneg _ _
        _ = 1 := (W.power n).sum_one (enc m)
    · simp only [hm, ↓reduceIte]
      have hzero : ∀ y : Fin n → Y₁ × Y₂,
          dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) ≠ m := by
        intro y hy
        exact hm (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hy⟩)
      have hsum0 : (∑ y : Fin n → Y₁ × Y₂,
          if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
          then (W.power n).trans (enc m) y else 0) = 0 :=
        Finset.sum_eq_zero fun y _ => by simp [hzero y]
      rw [hsum0]
  calc (∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
          if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
          then (W.power n).trans (enc m) y else 0)
      ≤ ∑ m : Fin M, (if m ∈ S then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun m _ => hmsg m
    _ = (S.card : ℝ) := by simp
    _ ≤ ((Finset.univ : Finset (Fin K₁ × Fin K₂)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
    _ = (K₁ : ℝ) * (K₂ : ℝ) := by simp

/-- **Input-alphabet counting converse.** Grouping messages by their transmitted codeword
    `enc m : Fin n → X`, at most one message is decoded per channel output `y`, so the total
    success mass across all `M` messages is at most `|X|ⁿ`. -/
theorem twoObserverSuccess_sum_le_card_input (W : DMC X (Y₁ × Y₂)) {n M K₁ K₂ : ℕ}
    (enc : Fin M → Fin n → X)
    (obs₁ : (Fin n → Y₁) → Fin K₁)
    (obs₂ : (Fin n → Y₂) → Fin K₂)
    (dec : Fin K₁ × Fin K₂ → Fin M) :
    (∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
      if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
      then (W.power n).trans (enc m) y else 0) ≤ (Fintype.card X : ℝ) ^ n := by
  classical
  have hgroup :
      (∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
        if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
        then (W.power n).trans (enc m) y else 0) =
      ∑ x : Fin n → X, ∑ y : Fin n → Y₁ × Y₂, ∑ m : Fin M,
        if enc m = x ∧ dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
        then (W.power n).trans x y else 0 := by
    calc (∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
            if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
            then (W.power n).trans (enc m) y else 0)
        = ∑ m : Fin M, ∑ x : Fin n → X,
            if enc m = x then
              (∑ y : Fin n → Y₁ × Y₂,
                if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
                then (W.power n).trans x y else 0)
            else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_eq_single (enc m)]
            · simp
            · intro x _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ x : Fin n → X, ∑ m : Fin M,
            if enc m = x then
              (∑ y : Fin n → Y₁ × Y₂,
                if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
                then (W.power n).trans x y else 0)
            else 0 := Finset.sum_comm
      _ = ∑ x : Fin n → X, ∑ m : Fin M, ∑ y : Fin n → Y₁ × Y₂,
            if enc m = x ∧ dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
            then (W.power n).trans x y else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
            by_cases hmx : enc m = x
            · simp [hmx]
            · simp [hmx]
      _ = ∑ x : Fin n → X, ∑ y : Fin n → Y₁ × Y₂, ∑ m : Fin M,
            if enc m = x ∧ dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
            then (W.power n).trans x y else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hgroup]
  calc (∑ x : Fin n → X, ∑ y : Fin n → Y₁ × Y₂, ∑ m : Fin M,
          if enc m = x ∧ dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
          then (W.power n).trans x y else 0)
      ≤ ∑ x : Fin n → X, ∑ y : Fin n → Y₁ × Y₂, (W.power n).trans x y := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          calc (∑ m : Fin M,
                  if enc m = x ∧ dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
                  then (W.power n).trans x y else 0)
              ≤ ∑ m : Fin M,
                  if dec (obs₁ (fun i => (y i).1), obs₂ (fun i => (y i).2)) = m
                  then (W.power n).trans x y else 0 :=
                Finset.sum_le_sum fun m _ => by
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact absurd h1.2 h2
                  · exact (W.power n).nonneg _ _
                  · exact le_rfl
            _ = (W.power n).trans x y := by simp
    _ = ∑ _x : Fin n → X, (1 : ℝ) :=
          Finset.sum_congr rfl fun x _ => (W.power n).sum_one x
    _ = (Fintype.card X : ℝ) ^ n := by simp

/-- Every achievable rate satisfies `R_X ≤ Real.logb 2 (Fintype.card X)`. -/
theorem rate_le_log_card_input [Nonempty X] (W : DMC X (Y₁ × Y₂)) {R₁ R₂ R_X : ℝ}
    (h : IsTwoObserverAchievable W R₁ R₂ R_X) :
    R_X ≤ Real.logb 2 (Fintype.card X : ℝ) := by
  rw [logb_two_eq_log2]
  rcases h with ⟨_, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hforn : ∀ n : ℕ, N ≤ n →
      (n : ℝ) * R_X - 2 ≤ (n : ℝ) * log2 (Fintype.card X : ℝ) := by
    intro n hn
    set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R_X)))
    have hMne : M ≠ 0 := by
      have : 1 ≤ M := Nat.le_max_left _ _
      omega
    rcases hN n hn with ⟨enc, obs₁, obs₂, dec, herr⟩
    have hsucc := twoObserverSuccess_sum_le_card_input W enc obs₁ obs₂ dec
    rw [← mul_one_sub_twoObserverAvgError W hMne enc obs₁ obs₂ dec] at hsucc
    have hlow : (M : ℝ) / 2 ≤
        (M : ℝ) * (1 - twoObserverAvgError W n M _ _ enc obs₁ obs₂ dec) := by
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    have hMle : (M : ℝ) ≤ 2 * (Fintype.card X : ℝ) ^ n := by linarith
    have hMge : (2 : ℝ) ^ ((n : ℝ) * R_X) / 2 ≤ (M : ℝ) := floor_two_rpow_ge_half _
    have hineq : (2 : ℝ) ^ ((n : ℝ) * R_X) ≤ 4 * (Fintype.card X : ℝ) ^ n := by linarith
    have hlog := log2_mono (by positivity) hineq
    rw [log2_two_rpow, log2_four_mul (by positivity)] at hlog
    have hpow : log2 ((Fintype.card X : ℝ) ^ n) = (n : ℝ) * log2 (Fintype.card X : ℝ) := by
      unfold log2
      rw [Real.log_pow, mul_div_assoc]
    rw [hpow] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  set δ := R_X - log2 (Fintype.card X : ℝ)
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  set n := max N m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N m
  have h2lt : 2 < (n : ℝ) * δ := (div_lt_iff₀ hδpos).mp (lt_of_lt_of_le hm hmn)
  linarith

/-- Every achievable rate satisfies `R_X ≤ R₁ + R₂` whenever `0 ≤ R₁` and `0 ≤ R₂`. -/
theorem rate_le_sum_rates (W : DMC X (Y₁ × Y₂)) {R₁ R₂ R_X : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (h : IsTwoObserverAchievable W R₁ R₂ R_X) :
    R_X ≤ R₁ + R₂ := by
  rcases h with ⟨_, hach⟩
  by_contra hgt
  push Not at hgt
  set gap := R_X - (R₁ + R₂)
  have hgap : 0 < gap := sub_pos.mpr hgt
  set ε := min (1 / 2 : ℝ) (gap / 4)
  have hεpos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεgap : 2 * ε ≤ gap / 2 := by
    have : ε ≤ gap / 4 := min_le_right _ _
    linarith
  rcases hach ε hεpos with ⟨N, hN⟩
  have hforn : ∀ n : ℕ, N ≤ n →
      (n : ℝ) * R_X - 2 ≤ (n : ℝ) * (R₁ + R₂ + 2 * ε) := by
    intro n hn
    set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R_X)))
    set K₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
    set K₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε))))
    have hMne : M ≠ 0 := by
      have : 1 ≤ M := Nat.le_max_left _ _
      omega
    rcases hN n hn with ⟨enc, obs₁, obs₂, dec, herr⟩
    have hsucc := twoObserverSuccess_sum_le_mul_links W enc obs₁ obs₂ dec
    rw [← mul_one_sub_twoObserverAvgError W hMne enc obs₁ obs₂ dec] at hsucc
    have hlow : (M : ℝ) / 2 ≤
        (M : ℝ) * (1 - twoObserverAvgError W n M K₁ K₂ enc obs₁ obs₂ dec) := by
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    have hK1_le : (K₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₁ + ε)) :=
      max_one_floor_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
    have hK2_le : (K₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₂ + ε)) :=
      max_one_floor_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
    have hKprod : (K₁ : ℝ) * (K₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + 2 * ε)) := by
      calc (K₁ : ℝ) * (K₂ : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) * (R₁ + ε)) * (2 : ℝ) ^ ((n : ℝ) * (R₂ + ε)) :=
            mul_le_mul hK1_le hK2_le (Nat.cast_nonneg K₂) (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * (R₁ + ε) + (n : ℝ) * (R₂ + ε)) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + 2 * ε)) := by ring_nf
    have hMge : (2 : ℝ) ^ ((n : ℝ) * R_X) / 2 ≤ (M : ℝ) := floor_two_rpow_ge_half _
    have hineq : (2 : ℝ) ^ ((n : ℝ) * R_X) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂ + 2 * ε)) := by
      linarith
    have hlog := log2_mono (by positivity) hineq
    rw [log2_two_rpow, log2_four_mul (by positivity), log2_two_rpow] at hlog
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / gap)
  set n := max N m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N m
  have h4lt : 4 < (n : ℝ) * gap := (div_lt_iff₀ hgap).mp (lt_of_lt_of_le hm hmn)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : (n : ℝ) * (2 * ε) ≤ (n : ℝ) * (gap / 2) := mul_le_mul_of_nonneg_left hεgap hn_nn
  linarith

/-- Nonnegativity of `twoObserverCapacity` whenever `X` is nonempty. -/
theorem twoObserverCapacity_nonneg [Nonempty X] (W : DMC X (Y₁ × Y₂)) (R₁ R₂ : ℝ) :
    0 ≤ twoObserverCapacity W R₁ R₂ := by
  have hbdd : BddAbove { R_X : ℝ | IsTwoObserverAchievable W R₁ R₂ R_X } :=
    ⟨Real.logb 2 (Fintype.card X : ℝ), fun _ h => rate_le_log_card_input W h⟩
  exact le_csSup hbdd (isTwoObserverAchievable_zero W R₁ R₂)

/-- Sum-rate upper bound: `twoObserverCapacity W R₁ R₂ ≤ R₁ + R₂` for `R₁, R₂ ≥ 0`. -/
theorem twoObserverCapacity_le_sum_rates [Nonempty X] (W : DMC X (Y₁ × Y₂))
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    twoObserverCapacity W R₁ R₂ ≤ R₁ + R₂ := by
  have hne : ({ R_X : ℝ | IsTwoObserverAchievable W R₁ R₂ R_X }).Nonempty :=
    ⟨0, isTwoObserverAchievable_zero W R₁ R₂⟩
  exact csSup_le hne fun _ h => rate_le_sum_rates W hR₁ hR₂ h

/-- Input-alphabet upper bound: `twoObserverCapacity W R₁ R₂ ≤ Real.logb 2 |X|`. -/
theorem twoObserverCapacity_le_log_card_input [Nonempty X] (W : DMC X (Y₁ × Y₂)) (R₁ R₂ : ℝ) :
    twoObserverCapacity W R₁ R₂ ≤ Real.logb 2 (Fintype.card X : ℝ) := by
  have hne : ({ R_X : ℝ | IsTwoObserverAchievable W R₁ R₂ R_X }).Nonempty :=
    ⟨0, isTwoObserverAchievable_zero W R₁ R₂⟩
  exact csSup_le hne fun _ h => rate_le_log_card_input W h

/-- Zero observer link rates yield zero capacity: `C(W, 0, 0) = 0`. -/
theorem twoObserverCapacity_zero_rates [Nonempty X] (W : DMC X (Y₁ × Y₂)) :
    twoObserverCapacity W 0 0 = 0 := by
  have hle := twoObserverCapacity_le_sum_rates W (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  have hge := twoObserverCapacity_nonneg W 0 0
  linarith

/-- Noiseless 2-bit channel `W((y₁, y₂) | (x₁, x₂)) = 1{(y₁, y₂) = (x₁, x₂)}`:
    observer 1 sees `x₁` noiselessly and observer 2 sees `x₂` noiselessly. -/
def noiselessTwoObs : DMC (Bool × Bool) (Bool × Bool) where
  trans := fun x y => if y = x then 1 else 0
  nonneg := fun _ _ => by split_ifs <;> norm_num
  sum_one := fun x => by simp

/-- Exact evaluation: on `noiselessTwoObs` with observer rates `R₁ = 1, R₂ = 1`,
    the capacity is exactly `2` bits per channel use. -/
theorem twoObserverCapacity_noiselessTwoObs :
    twoObserverCapacity noiselessTwoObs 1 1 = 2 := by
  have hle : twoObserverCapacity noiselessTwoObs 1 1 ≤ 2 := by
    have := twoObserverCapacity_le_sum_rates noiselessTwoObs (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hach2 : IsTwoObserverAchievable noiselessTwoObs 1 1 2 := by
    refine ⟨by norm_num, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    dsimp only
    have hM_eq : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 2))) = 2 ^ n * 2 ^ n := by
      have hpow : (2 : ℝ) ^ ((n : ℝ) * 2) = ((2 ^ n * 2 ^ n : ℕ) : ℝ) := by
        rw [show (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ) by push_cast; ring]
        rw [Real.rpow_natCast]
        push_cast
        rw [← pow_add, two_mul]
      rw [hpow, Nat.floor_natCast]
      have hpos : 1 ≤ 2 ^ n * 2 ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact Nat.max_eq_right hpos
    have h2n_le_K : 2 ^ n ≤ Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (1 + ε)))) := by
      have hpow : ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ε)) := by
        calc ((2 ^ n : ℕ) : ℝ)
            = (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ε)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith
      exact le_trans (Nat.le_floor hpow) (Nat.le_max_right _ _)
    rw [hM_eq]
    set K := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (1 + ε))))
    let eB : (Fin n → Bool) ≃ Fin (2 ^ n) :=
      Fintype.equivFinOfCardEq (by simp)
    let ePair : Fin (2 ^ n) × Fin (2 ^ n) ≃ Fin (2 ^ n * 2 ^ n) := finProdFinEquiv
    let enc : Fin (2 ^ n * 2 ^ n) → Fin n → Bool × Bool :=
      fun m i =>
        let p := ePair.symm m
        (eB.symm p.1 i, eB.symm p.2 i)
    let obs₁ : (Fin n → Bool) → Fin K :=
      fun y₁ => ⟨(eB y₁).1, Nat.lt_of_lt_of_le (eB y₁).2 h2n_le_K⟩
    let obs₂ : (Fin n → Bool) → Fin K :=
      fun y₂ => ⟨(eB y₂).1, Nat.lt_of_lt_of_le (eB y₂).2 h2n_le_K⟩
    let dec : Fin K × Fin K → Fin (2 ^ n * 2 ^ n) :=
      fun kk =>
        if h : kk.1.1 < 2 ^ n ∧ kk.2.1 < 2 ^ n then
          ePair (⟨kk.1.1, h.1⟩, ⟨kk.2.1, h.2⟩)
        else
          ⟨0, by positivity⟩
    refine ⟨enc, obs₁, obs₂, dec, ?_⟩
    have herr0 : twoObserverAvgError noiselessTwoObs n (2 ^ n * 2 ^ n) K K enc obs₁ obs₂ dec = 0 := by
      unfold twoObserverAvgError
      have hMne : 2 ^ n * 2 ^ n ≠ 0 := by positivity
      simp only [hMne, ↓reduceIte]
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y = enc m
      · subst hy
        have hdec : dec (obs₁ (fun i => (enc m i).1), obs₂ (fun i => (enc m i).2)) = m := by
          have h1 : (fun i => (enc m i).1) = eB.symm (ePair.symm m).1 := rfl
          have h2 : (fun i => (enc m i).2) = eB.symm (ePair.symm m).2 := rfl
          dsimp only [dec, obs₁, obs₂]
          rw [h1, h2, eB.apply_symm_apply, eB.apply_symm_apply]
          have hlt : (ePair.symm m).1.1 < 2 ^ n ∧ (ePair.symm m).2.1 < 2 ^ n :=
            ⟨(ePair.symm m).1.2, (ePair.symm m).2.2⟩
          simp [hlt]
        simp [hdec]
      · split_ifs
        · have hex : ∃ i : Fin n, y i ≠ enc m i := by
            by_contra hall
            push Not at hall
            exact hy (funext hall)
          rcases hex with ⟨i, hi⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [noiselessTwoObs, hi])
        · rfl
    rw [herr0]
    exact hε.le
  have hge : 2 ≤ twoObserverCapacity noiselessTwoObs 1 1 := by
    have hbdd : BddAbove { R_X : ℝ | IsTwoObserverAchievable noiselessTwoObs 1 1 R_X } :=
      ⟨2, fun _ h => by
        have := rate_le_sum_rates noiselessTwoObs (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 1) h
        linarith⟩
    exact le_csSup hbdd hach2
  exact le_antisymm hle hge

/-- Bounds for every rational 2-observer DMC instance quantified in `Statement`. -/
theorem instance_bounds {kX k1 k2 : ℕ} (v : Fin kX → Fin k1 → Fin k2 → ℕ)
    (r1Num r1Den r2Num r2Den : ℕ)
    (hv : ∀ x, 0 < ∑ y1 : Fin k1, ∑ y2 : Fin k2, v x y1 y2)
    (hkX : 0 < kX) :
    let cap := twoObserverCapacity (dmc2OfWeights v hv)
      ((r1Num : ℝ) / (r1Den : ℝ)) ((r2Num : ℝ) / (r2Den : ℝ))
    0 ≤ cap ∧
      cap ≤ (r1Num : ℝ) / (r1Den : ℝ) + (r2Num : ℝ) / (r2Den : ℝ) ∧
      cap ≤ Real.logb 2 (kX : ℝ) := by
  have _ : Nonempty (Fin kX) := ⟨⟨0, hkX⟩⟩
  refine ⟨twoObserverCapacity_nonneg _ _ _,
    twoObserverCapacity_le_sum_rates _ (by positivity) (by positivity), ?_⟩
  simpa using twoObserverCapacity_le_log_card_input (dmc2OfWeights v hv)
    ((r1Num : ℝ) / (r1Den : ℝ)) ((r2Num : ℝ) / (r2Den : ℝ))

end InfoTheory.Known.Certificates.TwoObserverDmcCapacity
