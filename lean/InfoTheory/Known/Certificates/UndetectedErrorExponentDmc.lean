import InfoTheory.Problems.UndetectedErrorExponentDmc
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.UndetectedErrorExponentDmc`

The frozen statement asks whether the optimal undetected-error exponent
`undetectedErrorExponent W R` (under vanishing total maximal error probability) is
algorithmically computable on strictly positive rational DMCs `W` and rational rates
`0 < R < C(W)`.

## Certified (about exactly these objects)
* `undetectedErrorExponent_nonneg` — `0 ≤ undetectedErrorExponent W R` unconditionally.
* `undetectedErrorExponent_le_neg_log_min` — for every strictly positive DMC `W` with positive
  lower bound `c ≤ W(y | x)` and `0 < R`, `undetectedErrorExponent W R ≤ -Real.logb 2 c`
  (showing that strict positivity makes `undetectedErrorExponent W R` a genuine finite supremum).
* `undetectedErrorExponent_antitone` — for strictly positive `W` and `0 < R₁ ≤ R₂`,
  `undetectedErrorExponent W R₂ ≤ undetectedErrorExponent W R₁` (via direct codebook truncation).
* `undetectedErrorExponent_eq_zero_of_gt_log_card` — if `Real.logb 2 |Y| < R`, the achievable
  exponent set is empty and `undetectedErrorExponent W R = 0`.
* `instance_bounds` — every strictly positive rational DMC instance in `Statement` is positive
  and satisfies `0 ≤ undetectedErrorExponent W R ≤ -Real.logb 2 minW`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.UndetectedErrorExponentDmc

open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc

section General

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma ite_le_ite_of_imp {P Q : Prop} [Decidable P] [Decidable Q] {a : ℝ}
    (ha : 0 ≤ a) (hPQ : P → Q) :
    (if P then a else 0) ≤ (if Q then a else 0) := by
  by_cases hP : P
  · simp [hP, hPQ hP]
  · by_cases hQ : Q <;> simp [hP, hQ, ha]

private lemma exists_pos_lower [Nonempty X] [Nonempty Y] (W : DMC X Y) (hW : W.IsPositive) :
    ∃ c > 0, ∀ x y, c ≤ W.trans x y := by
  obtain ⟨xy, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (X × Y))
    (fun xy => W.trans xy.1 xy.2) Finset.univ_nonempty
  exact ⟨_, hW xy.1 xy.2, fun x y => hmin (x, y) (Finset.mem_univ _)⟩

private lemma totalMsgError_le_totalMaxError (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) (m : Fin M) :
    (∑ y : Fin n → Y, if dec y ≠ some m then (W.power n).trans (enc m) y else 0) ≤
      totalMaxError W n M enc dec := by
  have hM : 0 < M := Fin.pos m
  unfold totalMaxError
  simp only [hM, ↓reduceDIte]
  exact Finset.le_sup' (f := fun m' =>
    ∑ y : Fin n → Y, if dec y ≠ some m' then (W.power n).trans (enc m') y else 0)
    (Finset.mem_univ m)

private lemma undetectedMsgError_le_undetectedMaxError (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) (m : Fin M) :
    (∑ y : Fin n → Y,
      if ∃ m' : Fin M, dec y = some m' ∧ m' ≠ m then (W.power n).trans (enc m) y else 0) ≤
      undetectedMaxError W n M enc dec := by
  have hM : 0 < M := Fin.pos m
  unfold undetectedMaxError
  simp only [hM, ↓reduceDIte]
  exact Finset.le_sup' (f := fun m' =>
    ∑ y : Fin n → Y,
      if ∃ m'' : Fin M, dec y = some m'' ∧ m'' ≠ m' then (W.power n).trans (enc m') y else 0)
    (Finset.mem_univ m)

/-- Unconditional nonnegativity `0 ≤ undetectedErrorExponent W R`. -/
theorem undetectedErrorExponent_nonneg [DecidableEq Y] (W : DMC X Y) (R : ℝ) :
    0 ≤ undetectedErrorExponent W R := by
  exact Real.sSup_nonneg fun _ h => h.1

/-- Every achievable undetected-error exponent is at most `-Real.logb 2 c` whenever
    `0 < c ≤ W(y | x)` and `0 < R`. -/
theorem undetectedExponent_le_neg_logb [Nonempty X] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) {c : ℝ} (hc : 0 < c) (hcle : ∀ x y, c ≤ W.trans x y)
    {R E : ℝ} (hR : 0 < R) (hE : IsUndetectedExponentAchievable W R E) :
    E ≤ -Real.logb 2 c := by
  rcases hE with ⟨_, hach⟩
  by_contra hgt
  push Not at hgt
  set δ := E - (-Real.logb 2 c) with hδ
  have hδpos : 0 < δ := sub_pos.mpr hgt
  set ε := min (1 / 2 : ℝ) (δ / 2)
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεdelta : ε ≤ δ / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := hach ε hεpos
  set n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_pos hn_r hR)
  set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
  have hMge2 : 2 ≤ M := by
    by_contra hlt
    push Not at hlt
    have hle1 : (M : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hlt
    linarith [Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R))]
  obtain ⟨enc, dec, htot, hund⟩ := hN n hnN
  let m0 : Fin M := ⟨0, by omega⟩
  let m1 : Fin M := ⟨1, by omega⟩
  have hm10 : m1 ≠ m0 := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  have hex_y : ∃ y : Fin n → Y, dec y = some m1 := by
    by_contra hno
    push Not at hno
    have hone :
        (∑ y : Fin n → Y, if dec y ≠ some m1 then (W.power n).trans (enc m1) y else 0) = 1 := by
      calc (∑ y : Fin n → Y, if dec y ≠ some m1 then (W.power n).trans (enc m1) y else 0)
          = ∑ y : Fin n → Y, (W.power n).trans (enc m1) y :=
            Finset.sum_congr rfl fun y _ => by simp [hno y]
        _ = 1 := (W.power n).sum_one (enc m1)
    have hle := le_trans (totalMsgError_le_totalMaxError W enc dec m1) htot
    linarith only [hle, hεhalf, hone]
  obtain ⟨y0, hy0⟩ := hex_y
  have hterm_ge : c ^ n ≤ (W.power n).trans (enc m0) y0 := by
    calc c ^ n
        = ∏ _i : Fin n, c := by simp
      _ ≤ ∏ i : Fin n, W.trans (enc m0 i) (y0 i) :=
          Finset.prod_le_prod₀ (fun _ _ => hc.le) (fun i _ => hcle _ _)
      _ = (W.power n).trans (enc m0) y0 := rfl
  have hsingle : (W.power n).trans (enc m0) y0 ≤
      ∑ y : Fin n → Y,
        if ∃ m' : Fin M, dec y = some m' ∧ m' ≠ m0 then (W.power n).trans (enc m0) y else 0 := by
    have hcond : ∃ m' : Fin M, dec y0 = some m' ∧ m' ≠ m0 := ⟨m1, hy0, hm10⟩
    calc (W.power n).trans (enc m0) y0
        = (if ∃ m' : Fin M, dec y0 = some m' ∧ m' ≠ m0 then (W.power n).trans (enc m0) y0 else 0) := by
          simp only [hcond, ↓reduceIte]
      _ ≤ _ := Finset.single_le_sum
          (f := fun y =>
            if ∃ m' : Fin M, dec y = some m' ∧ m' ≠ m0 then (W.power n).trans (enc m0) y else 0)
          (fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl)
          (Finset.mem_univ y0)
  have hpow_le : c ^ n ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) :=
    le_trans hterm_ge (le_trans hsingle
      (le_trans (undetectedMsgError_le_undetectedMaxError W enc dec m0) hund))
  have hlog := Real.logb_le_logb_of_le one_lt_two (pow_pos hc n) hpow_le
  rw [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have h1 : (n : ℝ) * (E - ε) ≤ (n : ℝ) * (-Real.logb 2 c) := by linarith only [hlog]
  have h2 : E - ε ≤ -Real.logb 2 c := le_of_mul_le_mul_left h1 hn_r
  linarith only [h2, hεdelta, hδ, hδpos]

/-- Finite upper bound `undetectedErrorExponent W R ≤ -Real.logb 2 c` for every strictly
    positive lower bound `0 < c ≤ W(y | x)` and `0 < R`. -/
theorem undetectedErrorExponent_le_neg_log_min [Nonempty X] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) {c : ℝ} (hc : 0 < c) (hcle : ∀ x y, c ≤ W.trans x y)
    {R : ℝ} (hR : 0 < R) :
    undetectedErrorExponent W R ≤ -Real.logb 2 c := by
  have hc_le1 : c ≤ 1 := by
    obtain ⟨x0⟩ := ‹Nonempty X›
    obtain ⟨y0⟩ := ‹Nonempty Y›
    calc c ≤ W.trans x0 y0 := hcle x0 y0
      _ ≤ ∑ y : Y, W.trans x0 y :=
          Finset.single_le_sum (fun y _ => W.nonneg x0 y) (Finset.mem_univ y0)
      _ = 1 := W.sum_one x0
  have hnonneg : 0 ≤ -Real.logb 2 c := by
    have hle0 : Real.logb 2 c ≤ 0 := by
      calc Real.logb 2 c ≤ Real.logb 2 1 := Real.logb_le_logb_of_le one_lt_two hc hc_le1
        _ = 0 := Real.logb_one
    linarith
  by_cases hne : ({ E : ℝ | IsUndetectedExponentAchievable W R E }).Nonempty
  · exact csSup_le hne fun _ hE => undetectedExponent_le_neg_logb W hc hcle hR hE
  · unfold undetectedErrorExponent
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hnonneg

/-- Truncating an `(n, M₂)` erasure-option code to its first `M₁` messages (`0 < M₁ ≤ M₂`)
    does not increase maximal total error or maximal undetected error. -/
private lemma truncate_code_errors (W : DMC X Y) (n : ℕ) {M₁ M₂ : ℕ}
    (hM₁pos : 0 < M₁) (hMle : M₁ ≤ M₂)
    (enc : Fin M₂ → Fin n → X) (dec : (Fin n → Y) → Option (Fin M₂)) :
    ∃ (enc' : Fin M₁ → Fin n → X) (dec' : (Fin n → Y) → Option (Fin M₁)),
      totalMaxError W n M₁ enc' dec' ≤ totalMaxError W n M₂ enc dec ∧
      undetectedMaxError W n M₁ enc' dec' ≤ undetectedMaxError W n M₂ enc dec := by
  let enc' : Fin M₁ → Fin n → X := fun m => enc (Fin.castLE hMle m)
  let dec' : (Fin n → Y) → Option (Fin M₁) := fun y =>
    match dec y with
    | none => none
    | some m' => if h : m'.1 < M₁ then some ⟨m'.1, h⟩ else none
  refine ⟨enc', dec', ?_, ?_⟩
  · unfold totalMaxError
    simp only [hM₁pos, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun m _ => ?_
    have hper :
        (∑ y : Fin n → Y, if dec' y ≠ some m then (W.power n).trans (enc' m) y else 0) ≤
        (∑ y : Fin n → Y, if dec y ≠ some (Fin.castLE hMle m)
          then (W.power n).trans (enc (Fin.castLE hMle m)) y else 0) := by
      refine Finset.sum_le_sum fun y _ =>
        ite_le_ite_of_imp ((W.power n).nonneg _ _) fun h1 heq => h1 ?_
      simp only [dec', heq, Fin.val_castLE, m.2, ↓reduceDIte, Fin.eta]
    exact le_trans hper (totalMsgError_le_totalMaxError W enc dec (Fin.castLE hMle m))
  · unfold undetectedMaxError
    simp only [hM₁pos, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun m _ => ?_
    have hper :
        (∑ y : Fin n → Y, if ∃ m' : Fin M₁, dec' y = some m' ∧ m' ≠ m
          then (W.power n).trans (enc' m) y else 0) ≤
        (∑ y : Fin n → Y, if ∃ m' : Fin M₂, dec y = some m' ∧ m' ≠ Fin.castLE hMle m
          then (W.power n).trans (enc (Fin.castLE hMle m)) y else 0) := by
      refine Finset.sum_le_sum fun y _ =>
        ite_le_ite_of_imp ((W.power n).nonneg _ _) ?_
      rintro ⟨m', hm'dec, hm'ne⟩
      cases hdy : dec y with
      | none => simp [dec', hdy] at hm'dec
      | some m'' =>
        simp only [dec', hdy] at hm'dec
        by_cases hlt : m''.1 < M₁
        · simp only [hlt, ↓reduceDIte] at hm'dec
          have hm'eq : (⟨m''.1, hlt⟩ : Fin M₁) = m' := Option.some.inj hm'dec
          refine ⟨m'', rfl, fun heq => hm'ne ?_⟩
          rw [← hm'eq]
          exact Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val heq)
        · simp only [hlt, ↓reduceDIte] at hm'dec
          exact absurd hm'dec (by simp)
    exact le_trans hper (undetectedMsgError_le_undetectedMaxError W enc dec (Fin.castLE hMle m))

/-- Direct codebook truncation preserves maximal total error and maximal undetected error,
    yielding antitonicity of `undetectedErrorExponent W R` in `R > 0`. -/
theorem undetectedErrorExponent_antitone [Nonempty X] [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) (hW : W.IsPositive) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    undetectedErrorExponent W R₂ ≤ undetectedErrorExponent W R₁ := by
  have hsub :
      { E : ℝ | IsUndetectedExponentAchievable W R₂ E } ⊆
      { E : ℝ | IsUndetectedExponentAchievable W R₁ E } := by
    intro E hE
    refine ⟨hE.1, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hE.2 ε hε
    refine ⟨N, fun n hn => ?_⟩
    set M₁ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁))
    set M₂ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂))
    have hM₁pos : 0 < M₁ := by
      by_contra h0
      have hM₁0 : M₁ = 0 := Nat.eq_zero_of_not_pos h0
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R₁) := by positivity
      have hle := Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R₁))
      rw [show Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁)) = 0 from hM₁0, Nat.cast_zero] at hle
      linarith only [hpos, hle]
    have hMle : M₁ ≤ M₂ :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)))
    obtain ⟨enc, dec, htot, hund⟩ := hN n hn
    obtain ⟨enc', dec', htot', hund'⟩ := truncate_code_errors W n hM₁pos hMle enc dec
    exact ⟨enc', dec', le_trans htot' htot, le_trans hund' hund⟩
  by_cases hne₂ : ({ E : ℝ | IsUndetectedExponentAchievable W R₂ E }).Nonempty
  · obtain ⟨c, hc, hcle⟩ := exists_pos_lower W hW
    have hbdd₁ : BddAbove { E : ℝ | IsUndetectedExponentAchievable W R₁ E } :=
      ⟨-Real.logb 2 c, fun _ hE => undetectedExponent_le_neg_logb W hc hcle hR₁ hE⟩
    exact csSup_le_csSup hbdd₁ hne₂ hsub
  · unfold undetectedErrorExponent
    rw [Set.not_nonempty_iff_eq_empty.mp hne₂, Real.sSup_empty]
    exact undetectedErrorExponent_nonneg W R₁

/-- Above `log₂ |Y|`, no sequence of codes can achieve total maximal error `≤ 1/2` (each
    message requires a distinct decoded output `y_m`), so the achievable exponent set is empty
    and `undetectedErrorExponent W R = 0`. -/
theorem undetectedErrorExponent_eq_zero_of_gt_log_card [Nonempty Y] [DecidableEq Y]
    (W : DMC X Y) {R : ℝ} (hR : Real.logb 2 (Fintype.card Y : ℝ) < R) :
    undetectedErrorExponent W R = 0 := by
  have hempty : { E : ℝ | IsUndetectedExponentAchievable W R E } = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro E hE
    rcases hE with ⟨_, hach⟩
    obtain ⟨N, hN⟩ := hach (1 / 2) (by norm_num)
    set n := max N 1
    have hn1 : 1 ≤ n := le_max_right N 1
    have hnN : N ≤ n := le_max_left N 1
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpow_lt : (Fintype.card Y : ℝ) ^ n < (2 : ℝ) ^ ((n : ℝ) * R) := by
      have hlog : Real.logb 2 ((Fintype.card Y : ℝ) ^ n) <
          Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * R)) := by
        rw [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)]
        exact mul_lt_mul_of_pos_left hR hn_r
      by_contra hge
      push Not at hge
      have := Real.logb_le_logb_of_le one_lt_two (by positivity) hge
      linarith
    set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
    have hMgt : Fintype.card Y ^ n < M := by
      have hlt : ((Fintype.card Y ^ n : ℕ) : ℝ) < (M : ℝ) := by
        calc ((Fintype.card Y ^ n : ℕ) : ℝ)
            = (Fintype.card Y : ℝ) ^ n := by push_cast; rfl
          _ < (2 : ℝ) ^ ((n : ℝ) * R) := hpow_lt
          _ ≤ (M : ℝ) := Nat.le_ceil _
      exact_mod_cast hlt
    obtain ⟨enc, dec, htot, _⟩ := hN n hnN
    have hex_y : ∀ m : Fin M, ∃ y : Fin n → Y, dec y = some m := by
      intro m
      by_contra hno
      push Not at hno
      have hone :
          (∑ y : Fin n → Y, if dec y ≠ some m then (W.power n).trans (enc m) y else 0) = 1 := by
        calc (∑ y : Fin n → Y, if dec y ≠ some m then (W.power n).trans (enc m) y else 0)
            = ∑ y : Fin n → Y, (W.power n).trans (enc m) y :=
              Finset.sum_congr rfl fun y _ => by simp [hno y]
          _ = 1 := (W.power n).sum_one (enc m)
      have hle := le_trans (totalMsgError_le_totalMaxError W enc dec m) htot
      linarith only [hle, hone]
    choose f hf using hex_y
    have hinj : Function.Injective f := by
      intro m₁ m₂ heq
      have h1 : some m₁ = some m₂ := by rw [← hf m₁, heq, hf m₂]
      exact Option.some.inj h1
    have hcard : M ≤ Fintype.card Y ^ n := by
      have hle := Fintype.card_le_of_injective f hinj
      simpa only [Fintype.card_fin, Fintype.card_fun] using hle
    exact Nat.not_lt.mpr hcard hMgt
  unfold undetectedErrorExponent
  rw [hempty, Real.sSup_empty]

end General

/-- Every strictly positive rational DMC instance quantified in `Statement` is strictly positive
    and has a finite, nonnegative undetected-error exponent bounded above by `-Real.logb 2 c`. -/
theorem instance_bounds {kX kY rNum rDen : ℕ} (v : Fin kX → Fin kY → ℕ)
    (hv : ∀ x, 0 < ∑ y, v x y) (hkX : 0 < kX) (hkY : 0 < kY)
    (hvpos : ∀ x y, 0 < v x y) (hrNum : 0 < rNum) (hrDen : 0 < rDen) :
    (dmcOfWeights v hv).IsPositive ∧
    ∃ c > 0, (∀ x y, c ≤ (dmcOfWeights v hv).trans x y) ∧
      0 ≤ undetectedErrorExponent (dmcOfWeights v hv) ((rNum : ℝ) / (rDen : ℝ)) ∧
      undetectedErrorExponent (dmcOfWeights v hv) ((rNum : ℝ) / (rDen : ℝ)) ≤ -Real.logb 2 c := by
  have : Nonempty (Fin kX) := ⟨⟨0, hkX⟩⟩
  have : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  have hpos : (dmcOfWeights v hv).IsPositive := by
    intro x y
    unfold dmcOfWeights
    dsimp only
    have hnum : (0 : ℝ) < (v x y : ℝ) := Nat.cast_pos.mpr (hvpos x y)
    have hden : (0 : ℝ) < ∑ y', (v x y' : ℝ) := by exact_mod_cast hv x
    exact div_pos hnum hden
  obtain ⟨c, hc, hcle⟩ := exists_pos_lower (dmcOfWeights v hv) hpos
  have hR : (0 : ℝ) < (rNum : ℝ) / (rDen : ℝ) :=
    div_pos (Nat.cast_pos.mpr hrNum) (Nat.cast_pos.mpr hrDen)
  exact ⟨hpos, c, hc, hcle,
    undetectedErrorExponent_nonneg _ _,
    undetectedErrorExponent_le_neg_log_min (dmcOfWeights v hv) hc hcle hR⟩

end InfoTheory.Known.Certificates.UndetectedErrorExponentDmc
