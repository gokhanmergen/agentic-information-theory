import InfoTheory.Solutions.MacWithFeedbackSupport.VectorConditionalEntropy
import InfoTheory.Bridge.ContinuityAndShearer

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open scoped BigOperators

open InfoTheory.Bridge (map_comp_eq condMutualInfo_nonneg shannonEntropy_map_injective
  shannonEntropy_map_equiv)
open InfoTheory.Known.Operational (map_snd_eq_snd)

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

open Classical in
/-- Forgetting part of a conditioning variable can only increase conditional entropy. -/
theorem condEntropy_le_of_context_map (P : ProbDist (A × B)) (f : B → C) :
    condEntropy P ≤ condEntropy (P.map (fun t => (t.1, f t.2))) := by
  let e : A × B → A × B × C := fun t => (t.1, t.2, f t.2)
  let g : B → B × C := fun b => (b, f b)
  let J := P.map e
  have h := condMutualInfo_nonneg J
  have h₁ : J.map (fun t => (t.1, t.2.2)) = P.map (fun t => (t.1, f t.2)) :=
    map_comp_eq _ _ _
  have h₂ : J.map (fun t => (t.2.1, t.2.2)) = P.snd.map g := by
    rw [← map_snd_eq_snd, map_comp_eq, map_comp_eq]
    rfl
  have h₃ : J.map (fun t => t.2.2) = (P.map (fun t => (t.1, f t.2))).snd := by
    rw [← map_snd_eq_snd, map_comp_eq, map_comp_eq]
    rfl
  have he : Function.Injective e := fun x y he => Prod.ext (congrArg (fun z : A × B × C => z.1) he)
    (congrArg (fun z : A × B × C => z.2.1) he)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  simp only [condMutualInfo, h₁, h₂, h₃, shannonEntropy_map_injective _ hg,
    show shannonEntropy J = shannonEntropy P from shannonEntropy_map_injective P he] at h
  unfold condEntropy
  linarith only [h]

open Classical in
/-- Expand conditional entropy of a pair into conditional entropy of its first
coordinate under the second and the conditional entropy of the second. -/
theorem condEntropy_pair_chain (P : ProbDist (A × B × C)) :
    condEntropy (P.map (fun t => ((t.1, t.2.1), t.2.2))) =
      condEntropy P + condEntropy (P.map Prod.snd) := by
  let e : A × B × C ≃ (A × B) × C :=
    { toFun := fun t => ((t.1, t.2.1), t.2.2)
      invFun := fun t => (t.1.1, t.1.2, t.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := shannonEntropy_map_equiv e P
  have hs : (P.map e).snd = (P.map Prod.snd).snd := by
    rw [← map_snd_eq_snd, ← map_snd_eq_snd]
    rw [map_comp_eq, map_comp_eq]
    rfl
  change condEntropy (P.map e) = _
  unfold condEntropy
  rw [he, hs, map_snd_eq_snd]
  ring

open Classical in
/-- Conditional mutual information as the change in the second variable's entropy
when the first variable is additionally known. -/
theorem condMutualInfo_sub_condEntropy (P : ProbDist (A × B × C)) :
    condMutualInfo P = condEntropy (P.map Prod.snd) -
      condEntropy (P.map (fun t => (t.2.1, t.1, t.2.2))) := by
  let e : A × B × C ≃ B × A × C :=
    { toFun := fun t => (t.2.1, t.1, t.2.2)
      invFun := fun t => (t.2.1, t.1, t.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hE := shannonEntropy_map_equiv e P
  change condMutualInfo P = condEntropy (P.map Prod.snd) - condEntropy (P.map e)
  rw [condEntropy, condEntropy, hE]
  rw [← map_snd_eq_snd, ← map_snd_eq_snd, map_comp_eq, map_comp_eq]
  unfold condMutualInfo
  change _ = shannonEntropy (P.map Prod.snd) -
    shannonEntropy (P.map (fun t => t.2.2)) - (shannonEntropy P -
      shannonEntropy (P.map (fun t => (t.1, t.2.2))))
  ring

open Classical in
/-- A symbol that is a deterministic function of the conditioning variable has
zero conditional entropy. -/
theorem condEntropy_deterministic (P : ProbDist B) (f : B → A) :
    condEntropy (P.map (fun b => (f b, b))) = 0 := by
  have he : Function.Injective (fun b => (f b, b)) := fun _ _ h => congrArg Prod.snd h
  have hs : (P.map (fun b => (f b, b))).snd = P := by
    rw [← map_snd_eq_snd, map_comp_eq]
    unfold ProbDist.map
    congr 1
    funext b
    change (∑ a : B, if a = b then P.pmf a else 0) = _
    simp
  rw [condEntropy, hs, shannonEntropy_map_injective _ he, sub_self]

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.condEntropy_le_of_context_map,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.condEntropy_pair_chain] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
