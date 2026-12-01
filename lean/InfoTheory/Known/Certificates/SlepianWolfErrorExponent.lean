import InfoTheory.Problems.SlepianWolfErrorExponent
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.SlepianWolfErrorExponent`

The frozen statement asks whether the optimal Slepian–Wolf error exponent
`slepianWolfErrorExponent P R₁ R₂` is algorithmically computable for strictly positive rational
joint sources `P` (`2 ≤ kX, 2 ≤ kY`) and rational rates `0 ≤ R₁ < log₂ kX`, `0 ≤ R₂ < log₂ kY`.

## Certified (about exactly these objects)
* `slepianWolfErrorExponent_nonneg` — `0 ≤ slepianWolfErrorExponent P R₁ R₂` for every source `P`
  on nonempty alphabets `X, Y` and every `(R₁, R₂)`.
* `slepianWolfErrorExponent_le_neg_log_min` — pigeonhole finiteness bound: for strictly positive
  `P` and `0 ≤ R₁ < Real.logb 2 (Fintype.card X)`,
  `slepianWolfErrorExponent P R₁ R₂ ≤ -Real.logb 2 (minP P)`.
* `slepianWolfErrorExponent_monotone` — for strictly positive `P`, if `R₁ ≤ R₁'`, `R₂ ≤ R₂'`,
  and `0 ≤ R₁' < Real.logb 2 (Fintype.card X)`, then
  `slepianWolfErrorExponent P R₁ R₂ ≤ slepianWolfErrorExponent P R₁' R₂'`.
* `slepianWolfErrorExponent_zero_zero` — exact evaluation at zero rates: for strictly positive `P`
  with `2 ≤ Fintype.card X`, `slepianWolfErrorExponent P 0 0 = 0`.
* `instance_bounds` — `0 ≤ slepianWolfErrorExponent P R₁ R₂ ≤ -Real.logb 2 (minP P)` for every
  rational instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.SlepianWolfErrorExponent

open InfoTheory InfoTheory.Problems.SlepianWolfErrorExponent

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Minimum joint probability `min_{(x,y)} P(x, y)` on nonempty finite alphabets `X, Y`. -/
noncomputable def minP [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)

lemma minP_le [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) (x : X) (y : Y) :
    minP P ≤ P.pmf (x, y) :=
  Finset.inf'_le (f := fun p : X × Y => P.pmf p) (Finset.mem_univ (x, y))

lemma minP_pos [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) : 0 < minP P := by
  unfold minP
  rw [Finset.lt_inf'_iff]
  intro p _
  exact hpos p.1 p.2

/-- Product probability law `P^n` sums to `1` over `(Fin n → X) × (Fin n → Y)`. -/
private lemma swProd_sum_one (P : ProbDist (X × Y)) (n : ℕ) :
    ∑ x : Fin n → X, ∑ y : Fin n → Y, ∏ i : Fin n, P.pmf (x i, y i) = 1 := by
  let e : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    { toFun := fun xy i => (xy.1 i, xy.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type']
  have h1 : ∑ p : (Fin n → X) × (Fin n → Y), ∏ i : Fin n, P.pmf (p.1 i, p.2 i) =
      ∑ z : Fin n → X × Y, ∏ i : Fin n, P.pmf (z i) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [h1, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => P.sum_one

variable [DecidableEq X] [DecidableEq Y]

lemma swCodeError_nonneg (P : ProbDist (X × Y)) (n M₁ M₂ : ℕ)
    (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
    (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)) :
    0 ≤ swCodeError P n M₁ M₂ f g dec := by
  unfold swCodeError
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => P.nonneg _
  · exact le_rfl

lemma swCodeError_le_one (P : ProbDist (X × Y)) (n M₁ M₂ : ℕ)
    (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
    (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)) :
    swCodeError P n M₁ M₂ f g dec ≤ 1 := by
  unfold swCodeError
  calc ∑ x : Fin n → X, ∑ y : Fin n → Y,
        (if dec (f x, g y) ≠ (x, y) then ∏ i : Fin n, P.pmf (x i, y i) else 0)
      ≤ ∑ x : Fin n → X, ∑ y : Fin n → Y, ∏ i : Fin n, P.pmf (x i, y i) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact le_rfl
        · exact Finset.prod_nonneg fun i _ => P.nonneg _
    _ = 1 := swProd_sum_one P n

private lemma swMinError_bddBelow (P : ProbDist (X × Y)) (n M₁ M₂ : ℕ) :
    BddBelow { e : ℝ | ∃ (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
      (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)),
      e = swCodeError P n M₁ M₂ f g dec } := by
  refine ⟨0, ?_⟩
  rintro e ⟨f, g, dec, rfl⟩
  exact swCodeError_nonneg P n M₁ M₂ f g dec

private lemma swMinError_le_one [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (n M₁ M₂ : ℕ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    swMinError P n M₁ M₂ ≤ 1 := by
  unfold swMinError
  let f₀ : (Fin n → X) → Fin M₁ := fun _ => ⟨0, hM₁⟩
  let g₀ : (Fin n → Y) → Fin M₂ := fun _ => ⟨0, hM₂⟩
  let dec₀ : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y) :=
    fun _ => (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y)
  have hmem : swCodeError P n M₁ M₂ f₀ g₀ dec₀ ∈
      { e : ℝ | ∃ (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
        (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)),
        e = swCodeError P n M₁ M₂ f g dec } :=
    ⟨f₀, g₀, dec₀, rfl⟩
  exact le_trans (csInf_le (swMinError_bddBelow P n M₁ M₂) hmem)
    (swCodeError_le_one P n M₁ M₂ f₀ g₀ dec₀)

/-- Helper: `0` always belongs to the Slepian–Wolf achievable-exponent set. -/
private lemma zero_mem_swExpSet [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) (R₁ R₂ : ℝ) :
    (0 : ℝ) ∈ { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
      swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  have hM₁ : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂ : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (0 - ε)) := by
    have hexp : 0 ≤ -(n : ℝ) * (0 - ε) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact Real.one_le_rpow (by norm_num) hexp
  exact le_trans (swMinError_le_one P n _ _ hM₁ hM₂) hpow

/-- **Nonnegativity:** `0 ≤ slepianWolfErrorExponent P R₁ R₂` on nonempty finite alphabets. -/
theorem slepianWolfErrorExponent_nonneg [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (R₁ R₂ : ℝ) :
    0 ≤ slepianWolfErrorExponent P R₁ R₂ := by
  unfold slepianWolfErrorExponent
  set S := { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }
  by_cases hbdd : BddAbove S
  · exact le_csSup hbdd (zero_mem_swExpSet P R₁ R₂)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- **Pigeonhole error lower bound:** whenever `M₁ < |X|^n`, some pair `(x*, y₀)` is misdecoded,
    forcing `swMinError P n M₁ M₂ ≥ (minP P) ^ n`. -/
theorem swMinError_ge_minP_pow [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (n M₁ M₂ : ℕ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hlt : M₁ < (Fintype.card X) ^ n) :
    (minP P) ^ n ≤ swMinError P n M₁ M₂ := by
  have hmin_nonneg : 0 ≤ minP P := (minP_pos P hpos).le
  unfold swMinError
  have hne : ({ e : ℝ | ∃ (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
      (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)),
      e = swCodeError P n M₁ M₂ f g dec }).Nonempty :=
    ⟨swCodeError P n M₁ M₂ (fun _ => ⟨0, hM₁⟩) (fun _ => ⟨0, hM₂⟩)
      (fun _ => (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y)),
      ⟨_, _, _, rfl⟩⟩
  refine le_csInf hne ?_
  rintro e ⟨f, g, dec, rfl⟩
  have hcard : Fintype.card (Fin M₁) < Fintype.card (Fin n → X) := by
    simp [hlt]
  obtain ⟨x₁, x₂, hne_x, hfx⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let y₀ : Fin n → Y := fun _ => Classical.arbitrary Y
  have hex : ∃ x : Fin n → X, dec (f x, g y₀) ≠ (x, y₀) := by
    by_cases h1 : dec (f x₁, g y₀) = (x₁, y₀)
    · refine ⟨x₂, ?_⟩
      rw [← hfx, h1]
      intro hpair
      exact hne_x (Prod.mk.inj hpair).1
    · exact ⟨x₁, h1⟩
  obtain ⟨xstar, hxstar⟩ := hex
  have hprod_ge : (minP P) ^ n ≤ ∏ i : Fin n, P.pmf (xstar i, y₀ i) := by
    calc (minP P) ^ n
        = ∏ _i : Fin n, minP P := by simp
      _ ≤ ∏ i : Fin n, P.pmf (xstar i, y₀ i) :=
          Finset.prod_le_prod₀ (fun _ _ => hmin_nonneg) fun i _ => minP_le P (xstar i) (y₀ i)
  unfold swCodeError
  calc (minP P) ^ n
      ≤ ∏ i : Fin n, P.pmf (xstar i, y₀ i) := hprod_ge
    _ = (if dec (f xstar, g y₀) ≠ (xstar, y₀) then ∏ i : Fin n, P.pmf (xstar i, y₀ i) else 0) := by
        simp [hxstar]
    _ ≤ ∑ y : Fin n → Y,
          if dec (f xstar, g y) ≠ (xstar, y) then ∏ i : Fin n, P.pmf (xstar i, y i) else 0 :=
        Finset.single_le_sum
          (f := fun y : Fin n → Y =>
            if dec (f xstar, g y) ≠ (xstar, y) then ∏ i : Fin n, P.pmf (xstar i, y i) else 0)
          (fun y _ => by
            split_ifs
            · exact Finset.prod_nonneg fun i _ => P.nonneg _
            · exact le_rfl) (Finset.mem_univ y₀)
    _ ≤ ∑ x : Fin n → X, ∑ y : Fin n → Y,
          if dec (f x, g y) ≠ (x, y) then ∏ i : Fin n, P.pmf (x i, y i) else 0 :=
        Finset.single_le_sum
          (f := fun x : Fin n → X => ∑ y : Fin n → Y,
            if dec (f x, g y) ≠ (x, y) then ∏ i : Fin n, P.pmf (x i, y i) else 0)
          (fun x _ => Finset.sum_nonneg fun y _ => by
            split_ifs
            · exact Finset.prod_nonneg fun i _ => P.nonneg _
            · exact le_rfl) (Finset.mem_univ xstar)

/-- Helper: every achievable exponent satisfies `E ≤ -Real.logb 2 (minP P)` when
    `P > 0` and `0 ≤ R₁ < Real.logb 2 |X|`. -/
private lemma swExp_le_neg_log_minP [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) {R₁ R₂ E : ℝ}
    (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < Real.logb 2 (Fintype.card X : ℝ))
    (hE : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
      swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) :
    E ≤ -Real.logb 2 (minP P) := by
  have hmin_pos : 0 < minP P := minP_pos P hpos
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlogX_pos : 0 < Real.logb 2 (Fintype.card X : ℝ) := lt_of_le_of_lt hR₁_nonneg hR₁_lt
  have hXgt1 : (1 : ℝ) < (Fintype.card X : ℝ) := by
    by_contra hle
    push Not at hle
    have h1 : Real.logb 2 (Fintype.card X : ℝ) ≤ Real.logb 2 1 :=
      Real.logb_le_logb_of_le one_lt_two hXpos hle
    simp at h1
    linarith
  have hX2 : 2 ≤ Fintype.card X := by
    have : 1 < Fintype.card X := by exact_mod_cast hXgt1
    omega
  by_contra hgt
  push Not at hgt
  set δ := (E - (-Real.logb 2 (minP P))) / 2 with hδ_def
  have hδpos : 0 < δ := by linarith
  rcases hE δ hδpos with ⟨N, hN⟩
  set n := max N 1
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₁_lt : M₁ < (Fintype.card X) ^ n := by
    refine max_lt ?_ ?_
    · calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
        _ ≤ (Fintype.card X) ^ n := Nat.pow_le_pow_left hX2 n
    · have hrpow_lt : (2 : ℝ) ^ ((n : ℝ) * R₁) < ((Fintype.card X : ℝ)) ^ n := by
        have h1 : (2 : ℝ) ^ ((n : ℝ) * R₁) <
            (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Fintype.card X : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left hR₁_lt hn_pos)
        have h2 : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Fintype.card X : ℝ)) =
            ((Fintype.card X : ℝ)) ^ n := by
          rw [mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hXpos, Real.rpow_natCast]
        linarith
      have hfl : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
        Nat.floor_le (by positivity)
      have hlt_real : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) < (((Fintype.card X) ^ n : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hlt_real
  have hlow := swMinError_ge_minP_pow P hpos n M₁ M₂ hM₁pos hM₂pos hM₁_lt
  have hup := hN n hnN
  have hineq : (minP P) ^ n ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - δ)) := le_trans hlow hup
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hineq
  rw [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hEd : E - δ = -Real.logb 2 (minP P) + δ := by linarith
  rw [hEd] at hlog
  nlinarith

/-- **Finiteness upper bound:** for strictly positive `P` and `0 ≤ R₁ < Real.logb 2 |X|`,
    `slepianWolfErrorExponent P R₁ R₂ ≤ -Real.logb 2 (minP P)`. -/
theorem slepianWolfErrorExponent_le_neg_log_min [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y)) {R₁ R₂ : ℝ}
    (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < Real.logb 2 (Fintype.card X : ℝ)) :
    slepianWolfErrorExponent P R₁ R₂ ≤ -Real.logb 2 (minP P) := by
  unfold slepianWolfErrorExponent
  have hne : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
      swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, zero_mem_swExpSet P R₁ R₂⟩
  exact csSup_le hne fun E hE => swExp_le_neg_log_minP P hpos hR₁_nonneg hR₁_lt hE

/-- Monotonicity of `swMinError` in the codebook sizes `(M₁, M₂)`. -/
lemma swMinError_antitone [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) (n : ℕ)
    {M₁ M₁' M₂ M₂' : ℕ} (hM₁pos : 0 < M₁) (hM₂pos : 0 < M₂)
    (h1 : M₁ ≤ M₁') (h2 : M₂ ≤ M₂') :
    swMinError P n M₁' M₂' ≤ swMinError P n M₁ M₂ := by
  unfold swMinError
  have hne : ({ e : ℝ | ∃ (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
      (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)),
      e = swCodeError P n M₁ M₂ f g dec }).Nonempty :=
    ⟨swCodeError P n M₁ M₂ (fun _ => ⟨0, hM₁pos⟩) (fun _ => ⟨0, hM₂pos⟩)
      (fun _ => (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y)),
      ⟨_, _, _, rfl⟩⟩
  refine csInf_le_csInf (swMinError_bddBelow P n M₁' M₂') hne ?_
  rintro e ⟨f, g, dec, rfl⟩
  let f' : (Fin n → X) → Fin M₁' := fun x => Fin.castLE h1 (f x)
  let g' : (Fin n → Y) → Fin M₂' := fun y => Fin.castLE h2 (g y)
  let dec' : Fin M₁' × Fin M₂' → (Fin n → X) × (Fin n → Y) := fun m =>
    if h : m.1.1 < M₁ ∧ m.2.1 < M₂ then dec (⟨m.1.1, h.1⟩, ⟨m.2.1, h.2⟩)
    else (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y)
  refine ⟨f', g', dec', ?_⟩
  unfold swCodeError
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hdec : dec' (f' x, g' y) = dec (f x, g y) := by
    simp only [dec', f', g', Fin.val_castLE, (f x).2, (g y).2, and_self, ↓reduceDIte, Fin.eta]
  rw [hdec]

/-- **Monotonicity in rates:** for strictly positive `P`, if `R₁ ≤ R₁'`, `R₂ ≤ R₂'`, and
    `0 ≤ R₁' < Real.logb 2 |X|`, then
    `slepianWolfErrorExponent P R₁ R₂ ≤ slepianWolfErrorExponent P R₁' R₂'`. -/
theorem slepianWolfErrorExponent_monotone [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y))
    {R₁ R₂ R₁' R₂' : ℝ} (h1 : R₁ ≤ R₁') (h2 : R₂ ≤ R₂')
    (hR₁'_nonneg : 0 ≤ R₁') (hR₁'_lt : R₁' < Real.logb 2 (Fintype.card X : ℝ)) :
    slepianWolfErrorExponent P R₁ R₂ ≤ slepianWolfErrorExponent P R₁' R₂' := by
  unfold slepianWolfErrorExponent
  have hne : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
      swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, zero_mem_swExpSet P R₁ R₂⟩
  have hbdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁')))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂')))
      swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } :=
    ⟨-Real.logb 2 (minP P), fun E hE => swExp_le_neg_log_minP P hpos hR₁'_nonneg hR₁'_lt hE⟩
  refine csSup_le_csSup hbdd hne ?_
  intro E hE ε hε
  rcases hE ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  have hM₁le : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) ≤
      Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁'))) := by
    refine max_le_max_left 1 (Nat.floor_mono ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n))
  have hM₂le : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) ≤
      Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂'))) := by
    refine max_le_max_left 1 (Nat.floor_mono ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
  have hM₁pos : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂pos : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact le_trans (swMinError_antitone P n hM₁pos hM₂pos hM₁le hM₂le) (hN n hn)

/-- **Exact value at zero rates:** for strictly positive `P` with `2 ≤ |X|`,
    `slepianWolfErrorExponent P 0 0 = 0`. -/
theorem slepianWolfErrorExponent_zero_zero [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hX2 : 2 ≤ Fintype.card X) :
    slepianWolfErrorExponent P 0 0 = 0 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm ?_ (slepianWolfErrorExponent_nonneg P 0 0)
  unfold slepianWolfErrorExponent
  have hne : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ))))
      swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, zero_mem_swExpSet P 0 0⟩
  refine csSup_le hne fun E hE => ?_
  by_contra hgt
  push Not at hgt
  -- Every single-letter probability satisfies `P.pmf (x, y) ≤ 1 - minP P < 1`.
  have hmin_pos : 0 < minP P := minP_pos P hpos
  have hpmf_le : ∀ x : X, ∀ y : Y, P.pmf (x, y) ≤ 1 - minP P := by
    intro x y
    have hex : ∃ x' : X, x' ≠ x := by
      have hcard : 1 < Fintype.card X := by omega
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hcard
      by_cases hax : a = x
      · exact ⟨b, by rw [← hax]; exact hab.symm⟩
      · exact ⟨a, hax⟩
    obtain ⟨x', hx'⟩ := hex
    have hne_pair : (x', y) ≠ (x, y) := fun h => hx' (Prod.mk.inj h).1
    have hpair_sum : P.pmf (x, y) + P.pmf (x', y) ≤ 1 := by
      rw [← P.sum_one]
      have hsub : ({(x, y), (x', y)} : Finset (X × Y)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => P.nonneg p
      rw [Finset.sum_pair hne_pair.symm] at hle
      exact hle
    have hmin_le' : minP P ≤ P.pmf (x', y) := minP_le P x' y
    linarith
  set c := 1 - minP P
  have hc0 : 0 ≤ c := by
    have h1 := hpmf_le (Classical.arbitrary X) (Classical.arbitrary Y)
    linarith [P.nonneg (Classical.arbitrary X, Classical.arbitrary Y)]
  have hc1 : c < 1 := by linarith
  -- At `R₁ = R₂ = 0`, `M₁ = M₂ = 1`, so `swMinError P n 1 1 ≥ 1 - c ^ n`.
  have hlow_err : ∀ n : ℕ, 1 - c ^ n ≤ swMinError P n 1 1 := by
    intro n
    unfold swMinError
    have hne_code : ({ e : ℝ | ∃ (f : (Fin n → X) → Fin 1) (g : (Fin n → Y) → Fin 1)
        (dec : Fin 1 × Fin 1 → (Fin n → X) × (Fin n → Y)),
        e = swCodeError P n 1 1 f g dec }).Nonempty :=
      ⟨swCodeError P n 1 1 (fun _ => 0) (fun _ => 0)
        (fun _ => (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y)),
        ⟨_, _, _, rfl⟩⟩
    refine le_csInf hne_code ?_
    rintro e ⟨f, g, dec, rfl⟩
    set x₀ := (dec (0, 0)).1
    set y₀ := (dec (0, 0)).2
    have hcompl : swCodeError P n 1 1 f g dec = 1 - ∏ i : Fin n, P.pmf (x₀ i, y₀ i) := by
      have htot := swProd_sum_one P n
      have hdec_const : ∀ x y, dec (f x, g y) = (x₀, y₀) := fun x y => by
        have hf : f x = 0 := Subsingleton.elim _ _
        have hg : g y = 0 := Subsingleton.elim _ _
        rw [hf, hg]
      have hsum_eq : swCodeError P n 1 1 f g dec + ∏ i : Fin n, P.pmf (x₀ i, y₀ i) = 1 := by
        rw [← htot]
        unfold swCodeError
        have hsingle : ∏ i : Fin n, P.pmf (x₀ i, y₀ i) =
            ∑ x : Fin n → X, ∑ y : Fin n → Y,
              if dec (f x, g y) = (x, y) then ∏ i : Fin n, P.pmf (x i, y i) else 0 := by
          simp_rw [hdec_const]
          rw [Finset.sum_eq_single x₀]
          · rw [Finset.sum_eq_single y₀]
            · simp
            · intro y _ hy; simp [hy.symm]
            · intro hy; exact absurd (Finset.mem_univ y₀) hy
          · intro x _ hx
            refine Finset.sum_eq_zero fun y _ => ?_
            have : (x₀, y₀) ≠ (x, y) := fun h => hx (Prod.mk.inj h).1.symm
            simp [this]
          · intro hx; exact absurd (Finset.mem_univ x₀) hx
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : dec (f x, g y) = (x, y) <;> simp [h]
      linarith
    rw [hcompl]
    have hprod_le : ∏ i : Fin n, P.pmf (x₀ i, y₀ i) ≤ c ^ n := by
      calc ∏ i : Fin n, P.pmf (x₀ i, y₀ i)
          ≤ ∏ _i : Fin n, c :=
            Finset.prod_le_prod₀ (fun i _ => P.nonneg _) fun i _ => hpmf_le (x₀ i) (y₀ i)
        _ = c ^ n := by simp
    linarith
  -- Apply `hE` with `ε = E / 2 > 0`, yielding `1 - c^n ≤ ((2 : ℝ) ^ (-(E/2))) ^ n`, contradiction!
  rcases hE (E / 2) (by linarith) with ⟨N, hN⟩
  set r := (2 : ℝ) ^ (-(E / 2))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have : (2 : ℝ) ^ (-(E / 2)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    simpa using this
  have htc := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  have htr := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have htc' := (Metric.tendsto_atTop.mp htc) (1 / 2) (by norm_num)
  have htr' := (Metric.tendsto_atTop.mp htr) (1 / 2) (by norm_num)
  rcases htc' with ⟨N₁, hN₁⟩
  rcases htr' with ⟨N₂, hN₂⟩
  set n := max N (max N₁ N₂)
  have hnN : N ≤ n := le_max_left _ _
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hcn : c ^ n < 1 / 2 := by
    have := hN₁ n hnN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hc0 n)] at this
    exact this
  have hrn : r ^ n < 1 / 2 := by
    have := hN₂ n hnN₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr0 n)] at this
    exact this
  have hup := hN n hnN
  dsimp only at hup
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ)))) = 1 := by simp
  rw [hM] at hup
  have hrhs_eq : (2 : ℝ) ^ (-(n : ℝ) * (E - E / 2)) = r ^ n := by
    have hexp : -(n : ℝ) * (E - E / 2) = -(E / 2) * (n : ℝ) := by ring
    rw [hexp, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hrhs_eq] at hup
  have hlow := hlow_err n
  linarith

/-- Bounds for every rational instance quantified in `Statement`. -/
theorem instance_bounds {kX kY r1Num r1Den r2Num r2Den : ℕ}
    (v : Fin kX → Fin kY → ℕ) (hv : ∀ x y, 0 < v x y)
    (hkX : 2 ≤ kX) (hkY : 2 ≤ kY) (_hr1Den : 0 < r1Den) (_hr2Den : 0 < r2Den)
    (hR₁_lt : (r1Num : ℝ) / (r1Den : ℝ) < log2 (kX : ℝ)) :
    let P := jointDistOfPosWeights v hv (by omega) (by omega)
    let R₁ := (r1Num : ℝ) / (r1Den : ℝ)
    let R₂ := (r2Num : ℝ) / (r2Den : ℝ)
    have : Nonempty (Fin kX) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin kY) := ⟨⟨0, by omega⟩⟩
    0 ≤ slepianWolfErrorExponent P R₁ R₂ ∧
      slepianWolfErrorExponent P R₁ R₂ ≤ -Real.logb 2 (minP P) := by
  intro P R₁ R₂ hneX hneY
  have hpos : ∀ (x : Fin kX) (y : Fin kY), 0 < P.pmf (x, y) := by
    intro x y
    change 0 < (v x y : ℝ) / ∑ p : Fin kX × Fin kY, (v p.1 p.2 : ℝ)
    have hnum : (0 : ℝ) < (v x y : ℝ) := by exact_mod_cast hv x y
    have hden : (0 : ℝ) < ∑ p : Fin kX × Fin kY, (v p.1 p.2 : ℝ) :=
      lt_of_lt_of_le hnum (Finset.single_le_sum (fun p _ => Nat.cast_nonneg (v p.1 p.2))
        (Finset.mem_univ (x, y)))
    exact div_pos hnum hden
  have hR₁_nonneg : 0 ≤ R₁ := by positivity
  have hR₁_lt' : R₁ < Real.logb 2 (Fintype.card (Fin kX) : ℝ) := by
    simpa [R₁, log2, Real.logb] using hR₁_lt
  exact ⟨slepianWolfErrorExponent_nonneg P R₁ R₂,
    slepianWolfErrorExponent_le_neg_log_min P hpos hR₁_nonneg hR₁_lt'⟩

end InfoTheory.Known.Certificates.SlepianWolfErrorExponent
