import InfoTheory.Solutions.MacWithFeedbackSupport.MacPrivateInformation
import InfoTheory.Solutions.MacWithFeedbackSupport.FlaggedInformation

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (dmcPrecomp dmcPrecomp_mutualInfo_eq sum_pmf_mul_comp)

variable {U A B Y A' B' Y' : Type*}
  [Fintype U] [Fintype A] [Fintype B] [Fintype Y] [Fintype A'] [Fintype B'] [Fintype Y']

/-- Push the two independent priors through their respective deterministic input maps. -/
theorem macInputMixture_map (p : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B)
    (f : A → A') (g : B → B') :
    (macInputMixture p P₁ P₂).map (Prod.map f g) =
      macInputMixture p (fun u => (P₁ u).map f) (fun u => (P₂ u).map g) := by
  classical
  unfold ProbDist.map macInputMixture
  congr 1
  funext ⟨a', b'⟩
  simp only [Fintype.sum_prod_type, Prod.map, Prod.mk.injEq]
  trans ∑ a : A, ∑ b : B, ∑ u : U,
    if f a = a' ∧ g b = b' then p.pmf u * (P₁ u).pmf a * (P₂ u).pmf b else 0
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h <;> simp [h]
  · trans ∑ a : A, ∑ u : U, ∑ b : B,
        if f a = a' ∧ g b = b' then p.pmf u * (P₁ u).pmf a * (P₂ u).pmf b else 0
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      let F (a : A) := if f a = a' then (P₁ u).pmf a else 0
      let G (b : B) := if g b = b' then (P₂ u).pmf b else 0
      change _ = p.pmf u * (∑ a, F a) * (∑ b, G b)
      rw [Finset.mul_sum Finset.univ F, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h₁ : f a = a' <;> by_cases h₂ : g b = b' <;> simp [F, G, h₁, h₂]

/-- Transport the first private information along input maps and a bijective output relabeling. -/
theorem firstPrivate_symbolMaps (V : MACChannel A B Y) (W : MACChannel A' B' Y')
    (f : A → A') (g : B → B') (e : Y ≃ Y')
    (h : ∀ a b y, V.trans (a, b) y = W.trans (f a, g b) (e y))
    (p : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) :
    firstPrivate V p P₁ P₂ =
      firstPrivate W p (fun u => (P₁ u).map f) (fun u => (P₂ u).map g) := by
  unfold firstPrivate
  refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  rw [← sum_pmf_mul_comp]
  refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
  rw [← dmcPrecomp_mutualInfo_eq]
  exact channel_mutualInfo_of_output_equiv _ _ e (fun a y => h a b y) _

/-- Transport the second private information along the same alphabet maps. -/
theorem secondPrivate_symbolMaps (V : MACChannel A B Y) (W : MACChannel A' B' Y')
    (f : A → A') (g : B → B') (e : Y ≃ Y')
    (h : ∀ a b y, V.trans (a, b) y = W.trans (f a, g b) (e y))
    (p : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) :
    secondPrivate V p P₁ P₂ =
      secondPrivate W p (fun u => (P₁ u).map f) (fun u => (P₂ u).map g) := by
  unfold secondPrivate
  refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
  rw [← sum_pmf_mul_comp]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  rw [← dmcPrecomp_mutualInfo_eq]
  exact channel_mutualInfo_of_output_equiv _ _ e (fun b y => h a b y) _

/-- Transport the joint information of the mixed input law along the alphabet maps. -/
theorem jointInformation_symbolMaps (V : MACChannel A B Y) (W : MACChannel A' B' Y')
    (f : A → A') (g : B → B') (e : Y ≃ Y')
    (h : ∀ a b y, V.trans (a, b) y = W.trans (f a, g b) (e y))
    (p : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) :
    mutualInfo (V.joint (macInputMixture p P₁ P₂)) =
      mutualInfo (W.joint (macInputMixture p (fun u => (P₁ u).map f) (fun u => (P₂ u).map g))) := by
  rw [← macInputMixture_map, ← dmcPrecomp_mutualInfo_eq]
  exact channel_mutualInfo_of_output_equiv _ _ e (fun x y => h x.1 x.2 y) _

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.firstPrivate_symbolMaps,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.secondPrivate_symbolMaps,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.jointInformation_symbolMaps] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
