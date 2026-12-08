import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Rewards
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Finset

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]

noncomputable def posteriorStep (z : ℝ) (w : α → ℝ) (a : Option α) (y : Bool) : α → ℝ :=
  fun i => w i * z ^ mismatch a y i

/-- Greediness in posterior masses, including labels with zero prior mass. -/
def SingletonTree.posteriorGreedy (z : ℝ) : {n : ℕ} → SingletonTree α n → (α → ℝ) → Prop
  | _, .leaf, _ => True
  | _, .ask a next, w =>
    (∃ i, a = some i ∧ ∀ j, w j ≤ w i) ∧
      ∀ y, (next y).posteriorGreedy z (posteriorStep z w a y)

/-- Total MAP success mass, with the common BSC factor `(1-p)^n` omitted. -/
noncomputable def SingletonTree.mapMass (z : ℝ) : {n : ℕ} → SingletonTree α n → (α → ℝ) → ℝ
  | _, .leaf, w => univ.sup' univ_nonempty w
  | _, .ask a next, w =>
    (next false).mapMass z (posteriorStep z w a false) +
      (next true).mapMass z (posteriorStep z w a true)

private theorem posteriorStep_rpow {z : ℝ} (hz : 0 < z) (d : α → ℝ) (a : Option α) (y : Bool) :
    posteriorStep z (fun i => z^(d i)) a y = fun i => z^(update d a y i) := by
  funext i
  simp [posteriorStep, update, Real.rpow_add hz, Real.rpow_natCast]

private theorem posterior_of_scores {z : ℝ} (hz : 0 < z) (hz' : z < 1) {n : ℕ}
    (T : SingletonTree α n) (d : α → ℝ) :
    (T.posteriorGreedy z (fun i => z^(d i)) ↔ T.greedy d) ∧
      T.mapMass z (fun i => z^(d i)) = T.value (fun s => z^s) d := by
  have hr : StrictAnti (fun s : ℝ => z^s) :=
    fun _ _ h => Real.rpow_lt_rpow_of_exponent_gt hz hz' h
  induction T generalizing d with
  | leaf =>
    refine ⟨Iff.rfl, ?_⟩
    obtain ⟨i, hi⟩ := minimum_attained d
    change (univ.sup' univ_nonempty fun j => z ^ d j) = z ^ minimum d
    refine le_antisymm (sup'_le _ _ (fun j _ => hr.antitone (minimum_le d j))) ?_
    rw [← hi]
    exact le_sup' (fun j => z ^ d j) (mem_univ i)
  | ask a next ih =>
    simp only [SingletonTree.posteriorGreedy, SingletonTree.greedy, SingletonTree.mapMass,
      SingletonTree.value, posteriorStep_rpow hz, (ih _ _).1, (ih _ _).2, and_true]
    refine and_congr_left (fun _ => ?_)
    apply exists_congr
    intro i
    simp only [hr.le_iff_ge]
    exact and_congr_right (fun _ => ⟨fun hi => (minimum_eq hi).symm,
      fun hi j => hi ▸ minimum_le d j⟩)

private theorem prior_replace_zeros {z : ℝ} (hz : 0 < z) (hz' : z < 1)
    {n : ℕ} (T : SingletonTree α n) (w v : α → ℝ) (i : α) (hi : 0 < w i)
    (hw : ∀ j, w j ≠ 0 → v j = w j)
    (hv : ∀ j, w j = 0 → v j ≤ w i * z^n) :
    T.mapMass z v = T.mapMass z w ∧ (T.posteriorGreedy z w → T.posteriorGreedy z v) := by
  have hzle (m : ℕ) : z^m ≤ 1 := pow_le_one₀ hz.le hz'.le
  induction T generalizing w v with
  | leaf =>
    have htemp (j : α) : v j ≤ univ.sup' univ_nonempty w := by
      by_cases h : w j = 0
      · exact ((hv j h).trans (mul_le_of_le_one_right hi.le (hzle _))).trans
          (le_sup' w (mem_univ i))
      · rw [hw j h]
        exact le_sup' w (mem_univ j)
    refine ⟨le_antisymm (sup'_le _ _ (fun j _ => htemp j)) (sup'_le _ _ (fun j _ => ?_)), id⟩
    by_cases h : w j = 0
    · rw [h]
      exact hi.le.trans ((hw i hi.ne').ge.trans (le_sup' v (mem_univ i)))
    · rw [← hw j h]
      exact le_sup' v (mem_univ j)
  | @ask n a next ih =>
    have hM (y : Bool) := ih y (posteriorStep z w a y) (posteriorStep z v a y)
      (mul_pos hi (pow_pos hz _)) (fun j hj => by
        have h : w j ≠ 0 := fun e => hj (by simp [posteriorStep, e])
        simp [posteriorStep, hw j h]) (fun j hj => by
        have h : w j = 0 := (mul_eq_zero.mp hj).resolve_right (pow_ne_zero _ hz.ne')
        change v j * z ^ mismatch a y j ≤ (w i * z ^ mismatch a y i) * z^n
        have hzj : 0 ≤ z ^ mismatch a y j := pow_nonneg hz.le _
        have hzi : z ≤ z^mismatch a y i := by
          unfold mismatch
          split <;> simp [hz'.le]
        calc
          _ ≤ (w i*z^(n+1)) * z ^ mismatch a y j := mul_le_mul_of_nonneg_right (hv j h) hzj
          _ ≤ w i*z^(n+1) := mul_le_of_le_one_right (by positivity) (hzle _)
          _ = (w i*z^n)*z := by rw [pow_succ, mul_assoc]
          _ ≤ (w i*z^n)*z^mismatch a y i := mul_le_mul_of_nonneg_left hzi (by positivity)
          _ = _ := by ring)
    refine ⟨congrArg₂ (· + ·) (hM false).1 (hM true).1, ?_⟩
    rintro ⟨⟨j, rfl, hj⟩, hnext⟩
    have hj' : 0 < w j := hi.trans_le (hj i)
    refine ⟨⟨j, rfl, fun t => ?_⟩, fun y => (hM y).2 (hnext y)⟩
    rw [hw j hj'.ne']
    by_cases ht : w t = 0
    · exact ((hv t ht).trans (mul_le_of_le_one_right hi.le (hzle _))).trans (hj i)
    · exact (hw t ht).le.trans (hj t)

/-- Most-probable-message singleton feedback maximizes MAP success for every
nonnegative nonzero prior, with arbitrary tie-breaking and zero entries permitted. -/
theorem singleton_prior_optimal {z : ℝ} (hz : 0 < z) (hz' : z < 1) {n : ℕ}
    (G T : SingletonTree α n) (w : α → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hpos : ∃ i, 0 < w i) (hG : G.posteriorGreedy z w) : T.mapMass z w ≤ G.mapMass z w := by
  obtain ⟨i, hi⟩ := hpos
  let v j := if w j = 0 then w i * z^n else w j
  have he (j : α) (hj : w j ≠ 0) : v j = w j := if_neg hj
  have hv (j : α) (hj : w j = 0) : v j ≤ w i * z^n := by simp [v, hj]
  have hp (j : α) : 0 < v j := by
    by_cases hj : w j = 0
    · simp [v, hj, mul_pos hi (pow_pos hz _)]
    · rw [he j hj]
      exact lt_of_le_of_ne (hw j) (Ne.symm hj)
  have hGreedy := prior_replace_zeros hz hz' G w v i hi he hv
  rw [← hGreedy.1, ← (prior_replace_zeros hz hz' T w v i hi he hv).1]
  let d j := Real.logb z (v j)
  have hd : v = fun j => z^(d j) := by
    funext j
    exact (Real.rpow_logb hz hz'.ne (hp j)).symm
  have hGreedy' := hGreedy.2 hG
  rw [hd] at hGreedy' ⊢
  rw [(posterior_of_scores hz hz' T d).2, (posterior_of_scores hz hz' G d).2]
  exact singleton_reward_optimal G T ((posterior_of_scores hz hz' G d).1.mp hGreedy')
    _ (fun _ _ h => Real.rpow_le_rpow_of_exponent_ge hz hz'.le h)

end InfoTheory.PaperProofs.BscFeedbackSingleton
