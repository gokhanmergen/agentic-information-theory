import InfoTheory.Solutions.MacWithFeedbackSupport.GenieEntropy
import InfoTheory.Solutions.MacWithFeedbackSupport.ContextInformation

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Bridge (map_comp_eq shannonEntropy_map_injective sum_pmf_mul_comp dmcRow dmcPrecomp)

variable {Ω A B C D Y : Type*}
  [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Y]

/-- Conditional entropy of two functions on one finite probability space. -/
noncomputable def projectedEntropy (P : ProbDist Ω) (x : Ω → A) (z : Ω → C) : ℝ :=
  condEntropy (P.map fun t => (x t,z t))

theorem projectedEntropy_map (P : ProbDist Ω) (f : Ω → D) (x : D → A) (z : D → C) :
    projectedEntropy (P.map f) x z = projectedEntropy P (x ∘ f) (z ∘ f) := by
  unfold projectedEntropy
  rw [map_comp_eq]
  rfl

theorem projectedEntropy_restrict (P : ProbDist Ω) (x : Ω → A) (z : Ω → C) (f : C → D) :
    projectedEntropy P x z ≤ projectedEntropy P x (f ∘ z) := by
  unfold projectedEntropy
  simpa only [map_comp_eq, Function.comp_def] using
    (condEntropy_le_of_context_map (P.map fun t => (x t,z t)) f)

theorem projectedEntropy_chain (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    projectedEntropy P (fun t => (x t,y t)) z =
      projectedEntropy P x (fun t => (y t,z t)) + projectedEntropy P y z := by
  unfold projectedEntropy
  simpa only [map_comp_eq, Function.comp_def] using
    (condEntropy_pair_chain (P.map fun t => (x t,y t,z t)))

theorem projectedEntropy_nonneg (P : ProbDist Ω) (x : Ω → A) (z : Ω → C) :
    0 ≤ projectedEntropy P x z := Bridge.condEntropy_nonneg _

theorem projectedEntropy_condInfo (P : ProbDist Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    condMutualInfo (P.map fun t => (x t,y t,z t)) =
      projectedEntropy P y z - projectedEntropy P y (fun t => (x t,z t)) := by
  unfold projectedEntropy
  simpa only [map_comp_eq, Function.comp_def] using
    (condMutualInfo_sub_condEntropy (P.map fun t => (x t,y t,z t)))

theorem projectedEntropy_vector {n : ℕ} (P : ProbDist Ω) (x : Ω → (Fin n → A)) (z : Ω → C) :
    projectedEntropy P x z =
      ∑ i : Fin n, projectedEntropy P (fun t => x t i) (fun t => (blockPrefix (x t) i,z t)) := by
  unfold projectedEntropy
  simp only [condEntropy_vector (P := P.map fun t => (x t,z t)), map_comp_eq, Function.comp_def]

open Classical in
/-- If a projected context determines the channel input, its output entropy is the
average entropy of the corresponding channel row. -/
theorem projectedEntropy_fresh (P : ProbDist Ω) (W : DMC A Y)
    (input : Ω → A) (ctx : Ω → C) (recover : C → A) (h : ∀ t, recover (ctx t) = input t) :
    projectedEntropy ((dmcPrecomp W input).joint P) Prod.snd (ctx ∘ Prod.fst) =
      ∑ t, P.pmf t * shannonEntropy (dmcRow W (input t)) := by
  unfold projectedEntropy
  rw [context_condEntropy (P.map ctx) (fun c => dmcRow W (recover c))]
  · rw [← sum_pmf_mul_comp]
    simp only [h]
  · intro y c
    simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq, Function.comp_apply,
      DMC.joint, dmcPrecomp, dmcRow]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : ctx t = c
    · simp [ht, ← h t]
    · simp [ht]

end InfoTheory.Solutions.MacWithFeedbackSupport

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Bridge (map_comp_eq shannonEntropy_map_injective)
open Known.Operational (map_snd_eq_snd map_fst_eq_fst)

variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

theorem projectedEntropy_relabel_value (P : ProbDist Ω) (x : Ω → A) (z : Ω → C) (e : A ≃ B) :
    projectedEntropy P (e ∘ x) z = projectedEntropy P x z := by
  unfold projectedEntropy condEntropy
  have h : P.map (fun t => (e (x t),z t)) =
      (P.map fun t => (x t,z t)).map (Prod.map e id) := by rw [map_comp_eq]; rfl
  change shannonEntropy (P.map (fun t => (e (x t),z t))) - _ = _
  rw [h, shannonEntropy_map_injective _ (show Function.Injective (Prod.map e (id : C → C)) from
    fun _ _ h => Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun q : B × C => q.2) h))]
  simp only [← map_snd_eq_snd, map_comp_eq]
  rfl

theorem projectedEntropy_mutualInfo (P : ProbDist Ω) (x : Ω → A) (z : Ω → C) :
    mutualInfo (P.map fun t => (z t,x t)) = shannonEntropy (P.map x) - projectedEntropy P x z := by
  unfold mutualInfo projectedEntropy condEntropy
  rw [← map_fst_eq_fst, ← map_snd_eq_snd, ← map_snd_eq_snd]
  simp only [map_comp_eq, Function.comp_def]
  have h : P.map (fun t => (x t,z t)) =
      (P.map (fun t => (z t,x t))).map (Equiv.prodComm C A) := by rw [map_comp_eq]; rfl
  rw [h, Bridge.shannonEntropy_map_equiv]
  ring

end InfoTheory.Solutions.MacWithFeedbackSupport
