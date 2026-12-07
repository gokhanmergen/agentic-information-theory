import InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrtSupport.Channel
import InfoTheory.Known.Certificates.UndetectedErrorExponentDmc

/-! # Message-level error probabilities of erasure-option codes over a DMC

Links the frozen `totalMaxError` and `undetectedMaxError` with product-law probabilities, and
proves the change-of-measure bound and the averaging inequality used by the converse. -/

namespace InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

open scoped BigOperators
open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Word log-likelihood ratio `ln (W^n(y|a) / W^n(y|b))`. -/
noncomputable def wordLlr (W : DMC X Y) {n : ℕ} (a b : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ k, llr W (a k) (b k) (y k)

/-- Additive divergence cost `∑ₖ D(W_{aₖ} ‖ W_{bₖ})`. -/
noncomputable def wordDiv (W : DMC X Y) {n : ℕ} (a b : Fin n → X) : ℝ :=
  ∑ k, rowDiv W (a k) (b k)

theorem wordLlr_swap (W : DMC X Y) (hW : W.IsPositive) {n : ℕ} (a b : Fin n → X)
    (y : Fin n → Y) : wordLlr W b a y = -wordLlr W a b y := by
  unfold wordLlr llr
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Real.log_div (hW _ _).ne' (hW _ _).ne', Real.log_div (hW _ _).ne' (hW _ _).ne']
  ring

theorem wordDiv_self (W : DMC X Y) (hW : W.IsPositive) {n : ℕ} (a : Fin n → X) :
    wordDiv W a a = 0 := by
  unfold wordDiv
  exact Finset.sum_eq_zero fun k _ => rowDiv_self W hW (a k)

/-- **Change of measure.** Under `W^n(·|b)`, a log-likelihood ratio in favour of `a` of at
least `T` has probability at most `e^{-T}`. -/
theorem pprob_llr_ge_le (W : DMC X Y) (hW : W.IsPositive) {n : ℕ} (a b : Fin n → X) (T : ℝ) :
    pprob (outLaw W b) (fun y => T ≤ wordLlr W a b y) ≤ Real.exp (-T) := by
  classical
  unfold pprob pmean
  calc
    _ ≤ ∑ y, pmass (outLaw W a) y * Real.exp (-T) := by
      apply Finset.sum_le_sum
      intro y _
      rw [← power_trans_eq, ← power_trans_eq, power_trans_llr W hW a b y]
      change _ * (if T ≤ wordLlr W a b y then (1 : ℝ) else 0) ≤ _
      split_ifs with h
      · rw [mul_one]
        apply mul_le_mul_of_nonneg_left _ ((W.power n).nonneg _ _)
        exact Real.exp_le_exp.mpr (by unfold wordLlr at h; linarith)
      · rw [mul_zero]
        exact mul_nonneg ((W.power n).nonneg _ _) (Real.exp_pos _).le
    _ = Real.exp (-T) := by rw [← Finset.sum_mul, pmass_sum (outLaw_isLaw W a), one_mul]

theorem msgTotal_le (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (dec : (Fin n → Y) → Option (Fin M)) (j : Fin M) :
    pprob (outLaw W (enc j)) (fun y => dec y ≠ some j) ≤ totalMaxError W n M enc dec := by
  classical
  unfold totalMaxError
  simp only [Fin.pos j, ↓reduceDIte]
  refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun m => ∑ y : Fin n → Y,
    if dec y ≠ some m then (W.power n).trans (enc m) y else 0) (Finset.mem_univ j))
  unfold pprob pmean
  apply Finset.sum_congr rfl
  intro y _
  rw [power_trans_eq]
  by_cases h : dec y = some j <;> simp [h]

theorem msgUndet_le (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (dec : (Fin n → Y) → Option (Fin M)) (i : Fin M) :
    pprob (outLaw W (enc i)) (fun y => ∃ j, dec y = some j ∧ j ≠ i) ≤
      undetectedMaxError W n M enc dec := by
  classical
  unfold undetectedMaxError
  simp only [Fin.pos i, ↓reduceDIte]
  refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun m => ∑ y : Fin n → Y,
    if ∃ m' : Fin M, dec y = some m' ∧ m' ≠ m then (W.power n).trans (enc m) y else 0)
    (Finset.mem_univ i))
  unfold pprob pmean
  apply Finset.sum_congr rfl
  intro y _
  rw [power_trans_eq]
  by_cases h : ∃ j, dec y = some j ∧ j ≠ i <;> simp only [h, if_true, if_false, mul_one,
    mul_zero, ite_true, ite_false]

theorem totalMax_le_of (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (dec : (Fin n → Y) → Option (Fin M)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j, pprob (outLaw W (enc j)) (fun y => dec y ≠ some j) ≤ t) :
    totalMaxError W n M enc dec ≤ t := by
  classical
  unfold totalMaxError
  split_ifs
  · apply Finset.sup'_le
    intro j _
    refine le_trans (le_of_eq ?_) (h j)
    unfold pprob pmean
    apply Finset.sum_congr rfl
    intro y _
    rw [power_trans_eq]
    by_cases h : dec y = some j <;> simp [h]
  · exact ht

theorem undetMax_le_of (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (dec : (Fin n → Y) → Option (Fin M)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, pprob (outLaw W (enc i)) (fun y => ∃ j, dec y = some j ∧ j ≠ i) ≤ t) :
    undetectedMaxError W n M enc dec ≤ t := by
  classical
  unfold undetectedMaxError
  split_ifs
  · apply Finset.sup'_le
    intro i _
    refine le_trans (le_of_eq ?_) (h i)
    unfold pprob pmean
    apply Finset.sum_congr rfl
    intro y _
    rw [power_trans_eq]
    by_cases h : ∃ j, dec y = some j ∧ j ≠ i <;> simp only [h, if_true, if_false, mul_one,
      mul_zero, ite_true, ite_false]
  · exact ht

open scoped Classical in
/-- Probability that message `j` is decoded under codeword `x`. -/
noncomputable def decodeProb (W : DMC X Y) {n M : ℕ} (x : Fin n → X)
    (dec : (Fin n → Y) → Option (Fin M)) (j : Fin M) : ℝ :=
  pprob (outLaw W x) (fun y => dec y = some j)

/-- Summing the wrong-decoding probabilities over all ordered pairs is at most
`M · P_u,max`. -/
theorem sum_wrong_le (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (dec : (Fin n → Y) → Option (Fin M)) :
    (∑ j, ∑ i ∈ Finset.univ.erase j, decodeProb W (enc i) dec j) ≤
      (M : ℝ) * undetectedMaxError W n M enc dec := by
  classical
  have hsum (i : Fin M) :
      (∑ j ∈ Finset.univ.erase i, decodeProb W (enc i) dec j) =
        pprob (outLaw W (enc i)) (fun y => ∃ j, dec y = some j ∧ j ≠ i) := by
    unfold decodeProb pprob
    rw [← pmean_sum]
    congr 1
    funext y
    rcases hdy : dec y with _ | j
    · simp [hdy]
    · by_cases hji : j = i
      · subst hji; simp [hdy]
      · simp [hdy, hji]
  have erase_filter (j : Fin M) :
      Finset.univ.erase j = Finset.univ.filter (fun i => i ≠ j) := by
    ext i; simp
  calc
    _ = ∑ j, ∑ i, if i ≠ j then decodeProb W (enc i) dec j else 0 := by
      simp only [erase_filter, Finset.sum_filter]
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, decodeProb W (enc i) dec j := by
      rw [Finset.sum_comm]
      simp only [erase_filter, Finset.sum_filter, ne_comm]
    _ ≤ ∑ _ : Fin M, undetectedMaxError W n M enc dec := by
      simp_rw [hsum]
      exact Finset.sum_le_sum fun i _ => msgUndet_le W enc dec i
    _ = _ := by simp

/-- Wrong decodings into `j` are at least `e^{-T}` times the probability, under `j`, of being
decoded correctly while some competitor is within log-likelihood `T`. -/
theorem wrong_into_ge (W : DMC X Y) (hW : W.IsPositive) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) (j : Fin M) (T : ℝ) :
    Real.exp (-T) * pprob (outLaw W (enc j)) (fun y => dec y = some j ∧
        ∃ i, i ≠ j ∧ wordLlr W (enc j) (enc i) y ≤ T) ≤
      ∑ i ∈ Finset.univ.erase j, decodeProb W (enc i) dec j := by
  classical
  unfold decodeProb pprob pmean
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : dec y = some j ∧ ∃ i, i ≠ j ∧ wordLlr W (enc j) (enc i) y ≤ T
  · obtain ⟨i, hi, hT⟩ := hy.2
    simp only [if_pos hy, mul_one, if_pos hy.1]
    have hle : Real.exp (-T) * pmass (outLaw W (enc j)) y ≤ pmass (outLaw W (enc i)) y := by
      rw [← power_trans_eq, ← power_trans_eq, power_trans_llr W hW (enc j) (enc i) y, mul_comm]
      apply mul_le_mul_of_nonneg_left _ ((W.power n).nonneg _ _)
      exact Real.exp_le_exp.mpr (by unfold wordLlr at hT; linarith)
    exact hle.trans (Finset.single_le_sum (f := fun k => pmass (outLaw W (enc k)) y)
      (fun k _ => pmass_nonneg (outLaw_isLaw W (enc k)) y)
      (by simp [hi] : i ∈ Finset.univ.erase j))
  · simp only [if_neg hy, mul_zero]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (pmass_nonneg (outLaw_isLaw W (enc k)) y)
      (by split_ifs <;> norm_num)

/-- Exceeding a linear threshold eventually. -/
theorem eventually_ge_mul {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, b ≤ (n : ℝ) * c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (b / c)
  refine ⟨N, fun n hn => (div_le_iff₀ hc).mp ?_⟩
  exact hN.le.trans (by exact_mod_cast hn)

/-- `M = ⌈2^{nR}⌉` is between `e^{nρ}` and `2e^{nρ}` with `ρ = R ln 2`. -/
theorem msgCount_bounds {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    Real.exp (n * (R * Real.log 2)) ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ∧
      (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ 2 * Real.exp (n * (R * Real.log 2)) := by
  have he : (2 : ℝ) ^ ((n : ℝ) * R) = Real.exp (n * (R * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [he]
  have h1 : 1 ≤ Real.exp (n * (R * Real.log 2)) :=
    Real.one_le_exp (by have := Real.log_pos one_lt_two; positivity)
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (Real.exp_pos (n * (R * Real.log 2))).le]⟩

/-- A positive lower bound on the transition probabilities. -/
theorem exists_pos_lower [Nonempty X] [Nonempty Y] (W : DMC X Y) (hW : W.IsPositive) :
    ∃ c > 0, ∀ x y, c ≤ W.trans x y := by
  obtain ⟨xy, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (X × Y))
    (fun xy => W.trans xy.1 xy.2) Finset.univ_nonempty
  exact ⟨_, hW xy.1 xy.2, fun x y => hmin (x, y) (Finset.mem_univ _)⟩

theorem undetected_bdd [Nonempty X] [Nonempty Y] [DecidableEq Y] (W : DMC X Y)
    (hW : W.IsPositive) {R : ℝ} (hR : 0 < R) :
    BddAbove {E : ℝ | IsUndetectedExponentAchievable W R E} := by
  obtain ⟨c, hc, hcle⟩ := exists_pos_lower W hW
  exact ⟨-Real.logb 2 c, fun _ h =>
    Known.Certificates.UndetectedErrorExponentDmc.undetectedExponent_le_neg_logb W hc hcle hR h⟩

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
