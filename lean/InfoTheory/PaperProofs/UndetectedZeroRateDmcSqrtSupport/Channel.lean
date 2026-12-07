import InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrtSupport.Minoration

/-! # Row divergences and Telatar's zero-rate value for a strictly positive DMC

All logarithms are natural.  `rowDiv W s t = D(W_s ‖ W_t)` and
`zeroRateValue W = F_W = sup_P ∑_{x,x'} P(x) P(x') D(W_x ‖ W_{x'})`. -/

namespace InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

open scoped BigOperators
open InfoTheory

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Single-letter log-likelihood ratio `ln (W(y|s) / W(y|t))`. -/
noncomputable def llr (W : DMC X Y) (s t : X) (y : Y) : ℝ :=
  Real.log (W.trans s y / W.trans t y)

/-- Row divergence `D(W_s ‖ W_t)` in nats. -/
noncomputable def rowDiv (W : DMC X Y) (s t : X) : ℝ := ∑ y, W.trans s y * llr W s t y

/-- Probability vectors on the input alphabet. -/
def IsProb (P : X → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- The quadratic form `∑_{x,x'} P(x) P(x') D(W_x ‖ W_{x'})`. -/
noncomputable def quadForm (W : DMC X Y) (P : X → ℝ) : ℝ :=
  ∑ x, ∑ x', P x * P x' * rowDiv W x x'

/-- **Telatar's zero-rate value** `F_W = sup_P ∑ P(x)P(x') D(W_x ‖ W_{x'})`, in nats. -/
noncomputable def zeroRateValue (W : DMC X Y) : ℝ :=
  sSup {F : ℝ | ∃ P : X → ℝ, IsProb P ∧ F = quadForm W P}

theorem llr_self (W : DMC X Y) (s : X) (y : Y) (h : 0 < W.trans s y) : llr W s s y = 0 := by
  simp [llr, div_self h.ne']

theorem rowDiv_self (W : DMC X Y) (hW : W.IsPositive) (s : X) : rowDiv W s s = 0 := by
  unfold rowDiv
  exact Finset.sum_eq_zero fun y _ => by rw [llr_self W s y (hW s y), mul_zero]

/-- A uniform bound on single-letter log-likelihood ratios. -/
theorem exists_llr_bound (W : DMC X Y) (hW : W.IsPositive) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s t y, |llr W s t y| ≤ B := by
  classical
  refine ⟨1 + ∑ s : X, ∑ t : X, ∑ y : Y, |llr W s t y|, ?_, ?_⟩
  · have : 0 ≤ ∑ s : X, ∑ t : X, ∑ y : Y, |llr W s t y| := by positivity
    linarith
  · intro s t y
    have h1 : |llr W s t y| ≤ ∑ y' : Y, |llr W s t y'| :=
      Finset.single_le_sum (f := fun y' => |llr W s t y'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ y)
    have h2 : ∑ y' : Y, |llr W s t y'| ≤ ∑ t' : X, ∑ y' : Y, |llr W s t' y'| :=
      Finset.single_le_sum (f := fun t' => ∑ y' : Y, |llr W s t' y'|)
        (fun _ _ => by positivity) (Finset.mem_univ t)
    have h3 : ∑ t' : X, ∑ y' : Y, |llr W s t' y'| ≤
        ∑ s' : X, ∑ t' : X, ∑ y' : Y, |llr W s' t' y'| :=
      Finset.single_le_sum (f := fun s' => ∑ t' : X, ∑ y' : Y, |llr W s' t' y'|)
        (fun _ _ => by positivity) (Finset.mem_univ s)
    linarith

theorem rowDiv_abs_le (W : DMC X Y) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B) (s t : X) :
    |rowDiv W s t| ≤ B := by
  unfold rowDiv
  calc
    _ ≤ ∑ y, |W.trans s y * llr W s t y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, W.trans s y * B := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (W.nonneg s y)]
        exact mul_le_mul_of_nonneg_left (hB s t y) (W.nonneg s y)
    _ = B := by rw [← Finset.sum_mul, W.sum_one, one_mul]

/-- The divergence-centred ratio `D(W_s‖W_t) − ln (W(y|s)/W(y|t))` is centred under `W_s`. -/
theorem centred_llr (W : DMC X Y) (s t : X) :
    ∑ y, W.trans s y * (rowDiv W s t - llr W s t y) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, W.sum_one, one_mul]
  unfold rowDiv
  ring

theorem llr_sub (W : DMC X Y) (hW : W.IsPositive) (a s s' : X) (y : Y) :
    llr W a s' y - llr W a s y = llr W s s' y := by
  have ha := hW a y; have hs := hW s y; have hs' := hW s' y
  unfold llr
  rw [Real.log_div ha.ne' hs.ne', Real.log_div ha.ne' hs'.ne', Real.log_div hs.ne' hs'.ne']
  ring

/-- Likelihood-ratio identity for product channels. -/
theorem power_trans_llr (W : DMC X Y) (hW : W.IsPositive) {n : ℕ} (a b : Fin n → X)
    (y : Fin n → Y) :
    (W.power n).trans b y =
      (W.power n).trans a y * Real.exp (-∑ k, llr W (a k) (b k) (y k)) := by
  change ∏ k, W.trans (b k) (y k) = (∏ k, W.trans (a k) (y k)) * _
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  have ha := hW (a k) (y k); have hb := hW (b k) (y k)
  unfold llr
  rw [Real.exp_neg, Real.exp_log (div_pos ha hb)]
  field_simp

theorem quadForm_le_bound (W : DMC X Y) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B)
    {P : X → ℝ} (hP : IsProb P) : quadForm W P ≤ B := by
  unfold quadForm
  calc
    _ ≤ ∑ x, ∑ x', P x * P x' * B := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (rowDiv_abs_le W hB x x'))
          (mul_nonneg (hP.1 x) (hP.1 x'))
    _ = B := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hP.2]; ring

theorem zeroRateValue_bdd (W : DMC X Y) (hW : W.IsPositive) :
    BddAbove {F : ℝ | ∃ P : X → ℝ, IsProb P ∧ F = quadForm W P} := by
  obtain ⟨B, -, hB⟩ := exists_llr_bound W hW
  exact ⟨B, fun F ⟨P, hP, hF⟩ => hF ▸ quadForm_le_bound W hB hP⟩

theorem quadForm_le_zeroRateValue (W : DMC X Y) (hW : W.IsPositive) {P : X → ℝ}
    (hP : IsProb P) : quadForm W P ≤ zeroRateValue W :=
  le_csSup (zeroRateValue_bdd W hW) ⟨P, hP, rfl⟩

/-- Point masses. -/
theorem isProb_point [DecidableEq X] (a : X) : IsProb (fun x => if x = a then (1 : ℝ) else 0) :=
  ⟨fun x => by dsimp only; split_ifs <;> norm_num, by simp⟩

theorem exists_quadForm_gt [Nonempty X] (W : DMC X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : X → ℝ, IsProb P ∧ zeroRateValue W - ε < quadForm W P := by
  classical
  have hne : ({F : ℝ | ∃ P : X → ℝ, IsProb P ∧ F = quadForm W P}).Nonempty :=
    ⟨_, _, isProb_point (Classical.arbitrary X), rfl⟩
  obtain ⟨F, ⟨P, hP, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (by linarith : zeroRateValue W - ε <
    zeroRateValue W)
  exact ⟨P, hP, hlt⟩

/-- Two distinct rows make the zero-rate value positive. -/
theorem zeroRateValue_pos (W : DMC X Y) (hW : W.IsPositive)
    {a b : X} (hab : W.trans a ≠ W.trans b) : 0 < zeroRateValue W := by
  classical
  have hne : a ≠ b := fun h => hab (h ▸ rfl)
  let P : X → ℝ := fun x => (if x = a then 1 / 2 else 0) + (if x = b then 1 / 2 else 0)
  have hP : IsProb P := by
    refine ⟨fun x => by dsimp [P]; split_ifs <;> norm_num, ?_⟩
    simp only [P, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hq : quadForm W P = (rowDiv W a b + rowDiv W b a) / 4 := by
    unfold quadForm
    simp only [P, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [rowDiv_self W hW a, rowDiv_self W hW b]
    ring
  have hsum : rowDiv W a b + rowDiv W b a =
      ∑ y, (W.trans a y - W.trans b y) *
        (Real.log (W.trans a y) - Real.log (W.trans b y)) := by
    unfold rowDiv llr
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [Real.log_div (hW a y).ne' (hW b y).ne', Real.log_div (hW b y).ne' (hW a y).ne']
    ring
  have hterm : ∀ y, 0 ≤ (W.trans a y - W.trans b y) *
      (Real.log (W.trans a y) - Real.log (W.trans b y)) := by
    intro y
    rcases le_total (W.trans a y) (W.trans b y) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by linarith [Real.log_le_log (hW a y) h])
    · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log (hW b y) h])
  obtain ⟨y₀, hy₀⟩ : ∃ y, W.trans a y ≠ W.trans b y := by
    by_contra h
    push Not at h
    exact hab (funext h)
  have hpos : 0 < (W.trans a y₀ - W.trans b y₀) *
      (Real.log (W.trans a y₀) - Real.log (W.trans b y₀)) := by
    rcases lt_or_gt_of_ne hy₀ with h | h
    · exact mul_pos_of_neg_of_neg (by linarith)
        (by linarith [Real.log_lt_log (hW a y₀) h])
    · exact mul_pos (by linarith) (by linarith [Real.log_lt_log (hW b y₀) h])
  have hJ : 0 < rowDiv W a b + rowDiv W b a := by
    rw [hsum]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun y =>
      (W.trans a y - W.trans b y) * (Real.log (W.trans a y) - Real.log (W.trans b y)))
      (fun y _ => hterm y) (Finset.mem_univ y₀))
  have := quadForm_le_zeroRateValue W hW hP
  rw [hq] at this
  linarith

theorem zeroRateValue_nonneg [Nonempty X] (W : DMC X Y) (hW : W.IsPositive) :
    0 ≤ zeroRateValue W := by
  classical
  let a := Classical.arbitrary X
  have h := quadForm_le_zeroRateValue W hW (isProb_point a)
  have hq : quadForm W (fun x => if x = a then (1 : ℝ) else 0) = 0 := by
    unfold quadForm
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact rowDiv_self W hW a
  linarith

/-- Second moments of shifted log-likelihood ratios dominate a multiple of the divergence. -/
theorem exists_variance_constant (W : DMC X Y) (hW : W.IsPositive) :
    ∃ v : ℝ, 0 < v ∧ ∀ a s s' : X, ∀ c : ℝ,
      v * rowDiv W s s' ≤ ∑ y, W.trans a y * (c - llr W s s' y) ^ 2 := by
  classical
  let mean (a s s' : X) : ℝ := ∑ y, W.trans a y * llr W s s' y
  let var (a s s' : X) : ℝ := ∑ y, W.trans a y * (llr W s s' y - mean a s s') ^ 2
  have hsplit : ∀ a s s' c, ∑ y, W.trans a y * (c - llr W s s' y) ^ 2 =
      var a s s' + (c - mean a s s') ^ 2 := by
    intro a s s' c
    have h : ∀ y, W.trans a y * (c - llr W s s' y) ^ 2 =
        W.trans a y * (llr W s s' y - mean a s s') ^ 2 +
          W.trans a y * (c - mean a s s') ^ 2 -
          2 * (c - mean a s s') * (W.trans a y * llr W s s' y - W.trans a y * mean a s s') := by
      intro y; ring
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, W.sum_one]
    simp only [var, mean]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, W.sum_one]
    ring
  have hvar_nonneg : ∀ a s s', 0 ≤ var a s s' := fun a s s' =>
    Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg a y) (sq_nonneg _)
  -- zero variance forces equal rows, hence zero divergence
  have hvar_pos : ∀ a s s', 0 < rowDiv W s s' → 0 < var a s s' := by
    intro a s s' hD
    rcases (hvar_nonneg a s s').lt_or_eq with h | h
    · exact h
    exfalso
    have hz : ∀ y, llr W s s' y = mean a s s' := by
      intro y
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (W.nonneg a y)
        (sq_nonneg (llr W s s' y - mean a s s')))).mp h.symm y (Finset.mem_univ y)
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (hW a y).ne'
      · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
    have hrow : ∀ y, W.trans s y = Real.exp (mean a s s') * W.trans s' y := by
      intro y
      have := hz y
      unfold llr at this
      rw [← this, Real.exp_log (div_pos (hW s y) (hW s' y))]
      field_simp [(hW s' y).ne']
    have hm : Real.exp (mean a s s') = 1 := by
      have h1 := W.sum_one s
      simp_rw [hrow, ← Finset.mul_sum, W.sum_one, mul_one] at h1
      exact h1
    have hD0 : rowDiv W s s' = 0 := by
      unfold rowDiv
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hz y, show mean a s s' = 0 by simpa using hm, mul_zero]
    linarith
  let vt : X × X × X → ℝ := fun t =>
    if 0 < rowDiv W t.2.1 t.2.2 then var t.1 t.2.1 t.2.2 / rowDiv W t.2.1 t.2.2 else 1
  have hvt : ∀ t, 0 < vt t := by
    intro t
    dsimp [vt]
    split_ifs with h
    · exact div_pos (hvar_pos _ _ _ h) h
    · norm_num
  by_cases hX : Nonempty X
  · let v := Finset.univ.inf' Finset.univ_nonempty vt
    have hv : 0 < v := by
      obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty vt
      have hvt' : v = vt t := ht
      rw [hvt']; exact hvt t
    refine ⟨v, hv, fun a s s' c => ?_⟩
    have hle : v ≤ vt (a, s, s') := Finset.inf'_le vt (Finset.mem_univ _)
    rw [hsplit]
    by_cases hD : 0 < rowDiv W s s'
    · have he : vt (a, s, s') = var a s s' / rowDiv W s s' := by simp [vt, hD]
      rw [he] at hle
      have := mul_le_mul_of_nonneg_right hle hD.le
      rw [div_mul_cancel₀ _ hD.ne'] at this
      linarith [sq_nonneg (c - mean a s s')]
    · have : v * rowDiv W s s' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv.le (not_lt.mp hD)
      linarith [hvar_nonneg a s s', sq_nonneg (c - mean a s s')]
  · exact ⟨1, one_pos, fun a => absurd ⟨a⟩ hX⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
