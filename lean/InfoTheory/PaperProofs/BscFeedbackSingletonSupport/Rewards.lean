import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Exchange
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Finset

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]

/-- Terminal scores for a specified output word. -/
def SingletonTree.scores {R : Type*} [AddMonoidWithOne R] :
    {n : ℕ} → SingletonTree α n → (α → R) → (Fin n → Bool) → (α → R)
  | _, .leaf, d, _ => d
  | _, .ask a next, d, y => (next (y 0)).scores (update d a (y 0)) (Fin.tail y)

theorem SingletonTree.value_eq_sum {R : Type*} [LinearOrder R] [AddMonoidWithOne R]
    {n : ℕ} (T : SingletonTree α n) (reward : R → ℝ) (d : α → R) :
    T.value reward d = ∑ y, reward (minimum (T.scores d y)) := by
  classical
  induction T generalizing d with
  | leaf =>
    simp [value, scores]
  | @ask n a next ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp [scores, value, ih, add_comm]

private theorem sum_antitone_of_cutoffs {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (r : ℝ → ℝ) (hr : Antitone r)
    (h : ∀ t, ∑ i, cutoffReward t (x i) ≤ ∑ i, cutoffReward t (y i)) :
    ∑ i, r (x i) ≤ ∑ i, r (y i) := by
  classical
  suffices aux : ∀ (S : Finset ℝ) (x y : ι → ℝ), (∀ i, x i ∈ S) → (∀ i, y i ∈ S) →
      (∀ t, ∑ i, cutoffReward t (x i) ≤ ∑ i, cutoffReward t (y i)) →
      ∑ i, r (x i) ≤ ∑ i, r (y i) by
    exact aux (univ.image x ∪ univ.image y) x y
      (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))) h
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro x y hx hy h
    by_cases hS : S.Nonempty
    · let s := S.min' hS
      have hs : s ∈ S := min'_mem _ _
      let S' := S.erase s
      by_cases hS' : S'.Nonempty
      · let t := S'.min' hS'
        have ht : t ∈ S' := min'_mem _ _
        have hst : s ≤ t := min'_le _ _ (mem_of_mem_erase ht)
        have hmax (z : ℝ) (hz : z ∈ S) : max z t ∈ S' := by
          by_cases hz' : z = s
          · simpa [hz', max_eq_right hst] using ht
          · have hz'' : z ∈ S' := mem_erase.mpr ⟨hz', hz⟩
            have htz : t ≤ z := min'_le _ _ hz''
            rwa [max_eq_left htz]
        have hc (z : ℝ) (hz : z ∈ S) :
            r z = r (max z t) + (r s - r t) * cutoffReward s z := by
          by_cases hz' : z = s
          · rw [hz', max_eq_right hst]
            simp [cutoffReward]
          · have hs' : s < z := lt_of_le_of_ne (min'_le _ _ hz) (Ne.symm hz')
            have htz : t ≤ z := min'_le _ _ (mem_erase.mpr ⟨hz', hz⟩)
            simp [max_eq_left htz, cutoffReward, not_le.mpr hs']
        have htrim : ∑ i, r (max (x i) t) ≤ ∑ i, r (max (y i) t) := by
          refine ih S' (erase_ssubset hs) _ _ (fun i => hmax _ (hx i))
            (fun i => hmax _ (hy i)) fun u => ?_
          by_cases htu : t ≤ u
          · simpa only [cutoffReward, max_le_iff, htu, and_true] using h u
          · simp [cutoffReward, max_le_iff, htu]
        simp_rw [fun i => hc (x i) (hx i), fun i => hc (y i) (hy i), sum_add_distrib, ← mul_sum]
        exact add_le_add htrim (mul_le_mul_of_nonneg_left (h s) (sub_nonneg.mpr (hr hst)))
      · have heq (z : ℝ) (hz : z ∈ S) : z = s :=
          by_contra fun hne => hS' ⟨z, mem_erase.mpr ⟨hne, hz⟩⟩
        simp [fun i => heq _ (hx i), fun i => heq _ (hy i)]
    · have hfalse (i : ι) : False := hS ⟨_, hx i⟩
      let _ : IsEmpty ι := ⟨hfalse⟩
      simp

/-- Stochastic dominance gives optimality for every real nonincreasing terminal reward. -/
theorem singleton_reward_optimal {n : ℕ} {d : α → ℝ} (G T : SingletonTree α n)
    (hG : G.greedy d) (reward : ℝ → ℝ) (hr : Antitone reward) :
    T.value reward d ≤ G.value reward d := by
  simp only [SingletonTree.value_eq_sum]
  refine sum_antitone_of_cutoffs _ _ reward hr fun t => ?_
  simpa only [SingletonTree.value_eq_sum] using singleton_threshold_optimal G T hG t

/-- BSC MAP success in likelihood coordinates. The initial mass of label `i` is
`z ^ d i`, with `z = p / (1-p)`. The common factor `(1-p)^n` is omitted. -/
theorem singleton_MAP_optimal {n : ℕ} {d : α → ℝ} {z : ℝ}
    (hz : 0 < z) (hz' : z ≤ 1) (G T : SingletonTree α n) (hG : G.greedy d) :
    (∑ y, univ.sup' univ_nonempty fun i => z ^ T.scores d y i) ≤
      ∑ y, univ.sup' univ_nonempty fun i => z ^ G.scores d y i := by
  have hr : Antitone (fun s : ℝ => z ^ s) := fun _ _ h => Real.rpow_le_rpow_of_exponent_ge hz hz' h
  have hsup (s : α → ℝ) : (univ.sup' univ_nonempty fun i => z ^ s i) = z ^ minimum s := by
    obtain ⟨i, hi⟩ := minimum_attained s
    exact le_antisymm (sup'_le _ _ (fun j _ => hr (minimum_le s j))) (hi ▸ le_sup'
      (fun j => z ^ s j) (mem_univ i))
  simpa only [SingletonTree.value_eq_sum, hsup] using singleton_reward_optimal G T hG _ hr

end InfoTheory.PaperProofs.BscFeedbackSingleton
