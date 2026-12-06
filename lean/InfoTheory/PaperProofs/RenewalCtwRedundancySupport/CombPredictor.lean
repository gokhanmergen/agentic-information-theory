import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Oracle
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.RenewalLikelihood

/-! The finite comb predictor for renewal hazards and a terminal Bernoulli coin. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped ENNReal

noncomputable def paramPrediction : ParamTree → List Bool → Bool → ℝ
  | .leaf q, _, b => if b then (q : ℝ) else 1 - (q : ℝ)
  | .split _ _, [], _ => 2⁻¹
  | .split t _, false :: past, b => paramPrediction t past b
  | .split _ t, true :: past, b => paramPrediction t past b

theorem paramPrediction_nonneg (tree : ParamTree) (past : List Bool) (b : Bool) :
    0 ≤ paramPrediction tree past b := by
  induction tree generalizing past with
  | leaf q => cases b <;> simp [paramPrediction, q.2.1, q.2.2]
  | split _ _ h0 h1 =>
    cases past with
    | nil => norm_num [paramPrediction]
    | cons a past =>
      cases a
      · exact h0 past
      · exact h1 past

theorem paramWeight_append_row (tree : ParamTree) (rs : List Row) (past : List Bool) (b : Bool) :
    paramWeight tree (rs ++ [(past, b)]) =
      paramWeight tree rs * paramPrediction tree past b := by
  induction tree generalizing rs past with
  | leaf q =>
    cases b <;> simp [paramWeight, paramPrediction, List.count_append, pow_add] <;> ring
  | split t₀ t₁ ih₀ ih₁ =>
    cases past with
    | nil =>
      simp [paramWeight, paramPrediction, child_append, child, missing_append, missing,
        List.count_append, pow_add]
      ring
    | cons a past =>
      cases a <;>
        simp [paramWeight, paramPrediction, child_append, missing_append, missing,
          show ∀ p : List Bool, child false [(false :: p, b)] = [(p, b)] from fun _ => rfl,
          show ∀ p : List Bool, child true [(true :: p, b)] = [(p, b)] from fun _ => rfl,
          show ∀ p : List Bool, child false [(true :: p, b)] = [] from fun _ => rfl,
          show ∀ p : List Bool, child true [(false :: p, b)] = [] from fun _ => rfl,
          ih₀, ih₁] <;> ring

theorem paramWeight_snoc (tree : ParamTree) (w : List Bool) (b : Bool) :
    paramWeight tree (rows (w ++ [b])) =
      paramWeight tree (rows w) * paramPrediction tree w.reverse b := by
  rw [show rows (w ++ [b]) = rows w ++ [(w.reverse, b)] by simp [rows, rowsFrom_append_bit]]
  exact paramWeight_append_row _ _ _ _

noncomputable def hazardCoin (gap : PMF ℕ) (a : ℕ) : unitInterval :=
  ⟨(hazard gap a).toReal, ENNReal.toReal_nonneg, by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hazard_le_one gap a)⟩

/-- The all-zero branch continues for `K` levels. Its side leaves encode the
true hazards at ages below the cutoff. -/
noncomputable def hazardComb (gap : PMF ℕ) (q : unitInterval) (a : ℕ) : ℕ → ParamTree
  | 0 => .leaf q
  | K + 1 => .split (hazardComb gap q (a + 1) K) (.leaf (hazardCoin gap a))

theorem hazardComb_shape (gap : PMF ℕ) (q : unitInterval) (a K : ℕ) :
    (hazardComb gap q a K).shape = comb K := by
  induction K generalizing a with
  | zero => rfl
  | succ K ih => simp [hazardComb, ParamTree.shape, comb, ih]

theorem comb_leaves (K : ℕ) : (comb K).leaves = K + 1 := by
  have h := (comb K).nodes_eq
  rw [comb_nodes] at h
  omega

theorem hazardComb_predict_observed (gap : PMF ℕ) (q : unitInterval)
    (a K : ℕ) (past : List Bool) {r : ℕ} (hr : r < K) (ha : observedAge past = some r) (b : Bool) :
    ENNReal.ofReal (paramPrediction (hazardComb gap q a K) past b) =
      if b then hazard gap (a + r) else 1 - hazard gap (a + r) := by
  induction K generalizing a r past with
  | zero => omega
  | succ K ih =>
    cases past with
    | nil => simp [observedAge] at ha
    | cons head rest =>
      cases head with
      | false =>
        cases hh : observedAge rest with
        | none => simp [observedAge, hh] at ha
        | some t =>
          have he : t + 1 = r := by simpa [observedAge, hh] using ha
          subst r
          simpa only [hazardComb, paramPrediction, Nat.add_right_comm a 1 t, Nat.add_assoc] using
            ih (a + 1) rest (r := t) (by omega) hh
      | true =>
        have he : r = 0 := by simpa [observedAge, eq_comm] using ha
        subst r
        have hfin : hazard gap a ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (hazard_le_one gap a)
        cases b <;> simp only [hazardComb, paramPrediction, hazardCoin, Nat.add_zero,
          Bool.false_eq_true, ite_false, ite_eq_left rfl]
        · rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hfin]
        · exact ENNReal.ofReal_toReal hfin

theorem hazardComb_predict_terminal (gap : PMF ℕ) (q : unitInterval)
    (a K : ℕ) (past : List Bool) (h : (afterZeros K past).isSome = true) (b : Bool) :
    paramPrediction (hazardComb gap q a K) past b = if b then (q : ℝ) else 1 - (q : ℝ) := by
  induction K generalizing a past with
  | zero => rfl
  | succ K ih =>
    cases past with
    | nil => simp [afterZeros] at h
    | cons head rest =>
      cases head
      · exact ih _ rest h
      · simp [afterZeros] at h

theorem hazardComb_predict_missing (gap : PMF ℕ) (q : unitInterval)
    (a K : ℕ) (past : List Bool) (hlen : past.length < K)
    (ha : observedAge past = none) (b : Bool) :
    paramPrediction (hazardComb gap q a K) past b = 2⁻¹ := by
  induction K generalizing a past with
  | zero => omega
  | succ K ih =>
    cases past with
    | nil => rfl
    | cons head rest =>
      cases head
      · cases hh : observedAge rest with
        | none => exact ih _ rest (by simpa using hlen) hh
        | some r => simp [observedAge, hh] at ha
      · simp [observedAge] at ha

theorem afterZeros_isSome_of_no_age {K : ℕ} {past : List Bool}
    (ha : observedAge past = none) (hlen : K ≤ past.length) :
    (afterZeros K past).isSome = true := by
  induction K generalizing past with
  | zero => rfl
  | succ K ih =>
    cases past with
    | nil => simp at hlen
    | cons head rest =>
      cases head
      · cases hh : observedAge rest with
        | none => exact ih hh (by simpa using hlen)
        | some r => simp [observedAge, hh] at ha
      · simp [observedAge] at ha

end InfoTheory.PaperProofs.RenewalCtwRedundancy
