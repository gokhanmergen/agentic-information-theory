import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CombPredictor

/-! Pointwise comparison of the renewal likelihood with the fixed comb. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped ENNReal

/-- Count the ones predicted at the terminal leaf of the renewal comb. -/
def terminalHits (K : ℕ) (w : List Bool) : ℕ :=
  (rows w).countP fun r => r.2 && (afterZeros K r.1).isSome

theorem terminalHits_snoc (K : ℕ) (w : List Bool) (b : Bool) :
    terminalHits K (w ++ [b]) =
      terminalHits K w + if b && (afterZeros K w.reverse).isSome then 1 else 0 := by
  simp [terminalHits, rows, rowsFrom_append_bit]

private theorem paramWeight_nil (tree : ParamTree) : paramWeight tree [] = 1 := by
  induction tree <;> simp_all [paramWeight, missing, child]

private theorem ofReal_inv_one_le {x : ℝ} (hp : 0 < x) (hle : x ≤ 1) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal x⁻¹ := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_inv_iff₀.mpr ⟨hp, hle⟩)

/-- At most the first `K` symbols can pay for missing history. Terminal zeros
are covered by a factor for every symbol, and terminal ones alone pay the
inverse terminal one probability. -/
theorem wordMass_le_hazardComb (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤)
    (q : unitInterval) (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) (K : ℕ) (w : List Bool) :
    wordMass gap hμ w ≤
      (2 : ℝ≥0∞) ^ min K w.length *
        ENNReal.ofReal (1 - (q : ℝ))⁻¹ ^ w.length *
        ENNReal.ofReal (q : ℝ)⁻¹ ^ terminalHits K w *
        ENNReal.ofReal (paramWeight (hazardComb gap q 0 K) (rows w)) := by
  let A := ENNReal.ofReal (1 - (q : ℝ))⁻¹
  let B := ENNReal.ofReal (q : ℝ)⁻¹
  let T := hazardComb gap q 0 K
  have hA : 1 ≤ A := ofReal_inv_one_le (by linarith) (by linarith)
  have hB : 1 ≤ B := ofReal_inv_one_le hq hq'.le
  induction w using List.reverseRecOn with
  | nil => simp [wordMass_nil, terminalHits, rows, rowsFrom, paramWeight_nil]
  | append_singleton w b ih =>
    let delta := min K (w.length + 1) - min K w.length
    let hit := if b && (afterZeros K w.reverse).isSome then 1 else 0
    let pred := ENNReal.ofReal (paramPrediction T w.reverse b)
    have hf : 1 ≤ (2 : ℝ≥0∞) ^ delta * A * B ^ hit :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA) (one_le_pow₀ hB)
    have hstep : wordMass gap hμ (w ++ [b]) ≤
        wordMass gap hμ w * ((2 : ℝ≥0∞) ^ delta * A * B ^ hit * pred) := by
      have hterminal (ht : (afterZeros K w.reverse).isSome = true) :
          wordMass gap hμ (w ++ [b]) ≤
            wordMass gap hμ w * ((2 : ℝ≥0∞) ^ delta * A * B ^ hit * pred) := by
        refine (wordMass_snoc_le gap hμ w b).trans ?_
        conv_lhs => rw [← mul_one (wordMass gap hμ w)]
        apply mul_le_mul_of_nonneg_left _ zero_le
        have hp := hazardComb_predict_terminal gap q 0 K w.reverse ht b
        have he : A * B ^ hit * pred ≥ 1 := by
          cases b
          · change 1 ≤ A * B ^ (if false && (afterZeros K w.reverse).isSome then 1 else 0) *
                ENNReal.ofReal (paramPrediction T w.reverse false)
            rw [hp]
            simp only [Bool.false_and, Bool.false_eq_true, ite_false, pow_zero, mul_one, A]
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by linarith), ENNReal.ofReal_one]
          · change 1 ≤ A * B ^ (if true && (afterZeros K w.reverse).isSome then 1 else 0) *
                ENNReal.ofReal (paramPrediction T w.reverse true)
            rw [hp]
            simp only [ht, Bool.true_and, ite_eq_left rfl, ite_true, pow_one, B, mul_assoc]
            rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hq.ne', ENNReal.ofReal_one, mul_one]
            exact hA
        simpa only [mul_assoc] using
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)) he
      cases ha : observedAge w.reverse with
      | none =>
        by_cases hs : K ≤ w.length
        · exact hterminal (afterZeros_isSome_of_no_age ha (by simpa using hs))
        · refine (wordMass_snoc_le gap hμ w b).trans ?_
          conv_lhs => rw [← mul_one (wordMass gap hμ w)]
          apply mul_le_mul_of_nonneg_left _ zero_le
          have hδ : delta = 1 := by
            dsimp [delta]
            rw [min_eq_right (by omega), min_eq_right (by omega)]
            omega
          have hp : pred = (2 : ℝ≥0∞)⁻¹ := by
            dsimp [pred, T]
            rw [hazardComb_predict_missing gap q 0 K w.reverse (by simpa using (not_le.mp hs)) ha,
              ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
          rw [hδ, pow_one, hp, show (2 : ℝ≥0∞) * A * B ^ hit * 2⁻¹ =
            (A * B ^ hit) * (2 * 2⁻¹) by ac_rfl,
            ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
          exact one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hB)
      | some r =>
        by_cases hs : r < K
        · have hp := hazardComb_predict_observed gap q 0 K w.reverse hs ha b
          simp only [Nat.zero_add] at hp
          rw [wordMass_snoc_hazard gap hμ w ha b, ← hp]
          calc
            _ = wordMass gap hμ w * (1 * pred) := by simp [pred, T]
            _ ≤ _ := by gcongr
        · exact hterminal (afterZeros_isSome_of_age (not_lt.mp hs) ha)
    refine hstep.trans ?_
    have hi := mul_le_mul_of_nonneg_right ih (show 0 ≤ (2 : ℝ≥0∞) ^ delta * A * B ^ hit * pred from zero_le)
    have hl : min K (w.length + 1) = min K w.length + delta := by
      dsimp [delta]
      exact (Nat.add_sub_of_le (min_le_min_left _ (Nat.le_succ _))).symm
    rw [List.length_append, List.length_singleton, hl, terminalHits_snoc, paramWeight_snoc,
      ENNReal.ofReal_mul (paramWeight_nonneg _ _), pow_add, pow_add, pow_add]
    simpa only [A, B, T, pred, hit, pow_one, mul_assoc, mul_left_comm, mul_comm] using hi

end InfoTheory.PaperProofs.RenewalCtwRedundancy
