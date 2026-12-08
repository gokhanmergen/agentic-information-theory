import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Prefactor
import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Priors

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Finset

private theorem posteriorStep_pow {k : ℕ} (a : ℝ) (d : Fin (k+2) → ℕ)
    (q : Option (Fin (k+2))) (y : Bool) :
    posteriorStep (a^(k+2)) (fun i => a^((k+2)*d i)) q y =
      fun i => a^((k+2)*update d q y i) := by
  funext i
  simp only [posteriorStep, update, Nat.cast_id, Nat.mul_add, pow_add, pow_mul]

private theorem max_pow_eq {k : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (d : Fin (k+2) → ℕ) :
    (univ.sup' univ_nonempty fun i => a^((k+2)*d i)) = a^((k+2)*minimum d) := by
  obtain ⟨i, hi⟩ := minimum_attained d
  refine le_antisymm (sup'_le _ _ (fun j _ => ?_)) ?_
  · exact pow_le_pow_of_le_one ha.le ha' (Nat.mul_le_mul_left _ (minimum_le d j))
  · rw [← hi]
    exact le_sup' (fun i => a^((k+2)*d i)) (mem_univ i)

private theorem singletonLoss_eq {k n : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (T : SingletonTree (Fin (k+2)) n) (d : Fin (k+2) → ℕ) :
    singletonLoss a T d =
      (1+a^(k+2))^n * (∑ i, a^((k+2)*d i)) -
        T.mapMass (a^(k+2)) (fun i => a^((k+2)*d i)) := by
  induction T generalizing d with
  | leaf =>
    simp [singletonLoss, leafLoss, SingletonTree.mapMass, max_pow_eq ha ha']
  | @ask n q next ih =>
    have hmass (i : Fin (k+2)) :
        a^((k+2)*update d q false i) + a^((k+2)*update d q true i) =
        (1+a^(k+2))*a^((k+2)*d i) := by
      by_cases h : q = some i <;> simp [update, mismatch, h, Nat.mul_add, pow_add] <;> ring
    simp only [singletonLoss, SingletonTree.mapMass, ih, posteriorStep_pow]
    have hsum : (∑ i, a^((k+2)*update d q false i)) + (∑ i, a^((k+2)*update d q true i)) =
        (1+a^(k+2)) * (∑ i, a^((k+2)*d i)) := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl (fun i _ => hmass i)
    rw [pow_succ (1+a^(k+2)) n]
    linear_combination (1+a^(k+2))^n * hsum

private theorem greedy_pow {k n : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (T : SingletonTree (Fin (k+2)) n) (d : Fin (k+2) → ℕ) (hT : T.greedy d) :
    T.posteriorGreedy (a^(k+2)) (fun i => a^((k+2)*d i)) := by
  induction T generalizing d with
  | leaf => trivial
  | ask q next ih =>
    obtain ⟨⟨i, rfl, hi⟩, hnext⟩ := hT
    refine ⟨⟨i,rfl,fun j => ?_⟩,fun y => ?_⟩
    · change a^((k+2)*d j) ≤ a^((k+2)*d i)
      rw [hi]
      exact pow_le_pow_of_le_one ha.le ha' (Nat.mul_le_mul_left _ (minimum_le d j))
    · rw [posteriorStep_pow]
      exact ih y _ (hnext y)

/-- The uniform-prior error appearing in the prefactor theorems is the minimum
over all singleton strategies. -/
theorem fixedMessage_optimal {k n : ℕ} {a q : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hq : 0 ≤ q) (G T : SingletonTree (Fin (k+2)) n) (hG : G.greedy (fun _ => (0 : ℕ))) :
    singletonError a q G ≤ singletonError a q T := by
  have h := singleton_prior_optimal (pow_pos ha (k+2))
    (pow_lt_one₀ ha.le ha' (by omega : k+2 ≠ 0)) G T (fun i => a^((k+2)*(0 : ℕ)))
    (fun _ => by positivity) ⟨0, by positivity⟩ (greedy_pow ha ha'.le G _ hG)
  unfold singletonError
  rw [singletonLoss_eq ha ha'.le, singletonLoss_eq ha ha'.le]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by positivity)

end InfoTheory.PaperProofs.BscFeedbackSingleton
