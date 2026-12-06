import InfoTheory.Solutions.MacWithFeedbackSupport.MacSymbolMaps

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (dmcPrecomp dmcPrecomp_mutualInfo_eq sum_pmf_mul_comp
  mutualInfo_map_right_le)

variable {U A B Y A' B' Y' : Type*}
  [Fintype U] [Fintype A] [Fintype B] [Fintype Y] [Fintype A'] [Fintype B'] [Fintype Y']

open Classical in
private theorem channel_mutualInfo_of_postcomp_le {C : Type*} [Fintype C]
    (V : DMC C Y) (W : DMC C Y') (f : Y' → Y)
    (h : ∀ a y, (∑ z, if f z = y then W.trans a z else 0) = V.trans a y)
    (P : ProbDist C) : mutualInfo (V.joint P) ≤ mutualInfo (W.joint P) := by
  classical
  have hm : (W.joint P).map (Prod.map id f) = V.joint P := by
    unfold ProbDist.map DMC.joint
    congr 1
    funext ⟨a, y⟩
    simp only [Fintype.sum_prod_type, Prod.map, id_eq, Prod.mk.injEq]
    rw [Finset.sum_eq_single a]
    · simp only [true_and]
      trans ∑ z, P.pmf a * (if f z = y then W.trans a z else 0)
      · exact Finset.sum_congr rfl fun z _ => by by_cases hz : f z = y <;> simp [hz]
      · rw [← Finset.mul_sum, h]
    · intro b _ hb
      simp [hb]
    · simp
  rw [← hm]
  exact mutualInfo_map_right_le _ f

open Classical in
/-- Recovering the original output from a larger output cannot increase its first
private-information constraint. The input laws may also be pushed through fixed maps. -/
theorem firstPrivate_le_of_output_processing (V : MACChannel A B Y) (W : MACChannel A' B' Y')
    (f : A → A') (g : B → B') (e : Y' → Y)
    (h : ∀ a b y, (∑ z, if e z = y then W.trans (f a, g b) z else 0) = V.trans (a, b) y)
    (p : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) :
    firstPrivate V p P₁ P₂ ≤
      firstPrivate W p (fun u => (P₁ u).map f) (fun u => (P₂ u).map g) := by
  unfold firstPrivate
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg u)
  rw [← sum_pmf_mul_comp]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ((P₂ u).nonneg b)
  rw [← dmcPrecomp_mutualInfo_eq]
  exact channel_mutualInfo_of_postcomp_le _ _ e (fun a y => h a b y) _

open Classical in
/-- The paired second private-information constraint under the same postprocessing. -/
theorem secondPrivate_le_of_output_processing (V : MACChannel A B Y) (W : MACChannel A' B' Y')
    (f : A → A') (g : B → B') (e : Y' → Y)
    (h : ∀ a b y, (∑ z, if e z = y then W.trans (f a, g b) z else 0) = V.trans (a, b) y)
    (p : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) :
    secondPrivate V p P₁ P₂ ≤
      secondPrivate W p (fun u => (P₁ u).map f) (fun u => (P₂ u).map g) := by
  unfold secondPrivate
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg u)
  rw [← sum_pmf_mul_comp]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((P₁ u).nonneg a)
  rw [← dmcPrecomp_mutualInfo_eq]
  exact channel_mutualInfo_of_postcomp_le _ _ e (fun b y => h a b y) _

open Classical in
/-- The joint-information constraint under the same postprocessing. -/
theorem jointInformation_le_of_output_processing (V : MACChannel A B Y)
    (W : MACChannel A' B' Y') (f : A → A') (g : B → B') (e : Y' → Y)
    (h : ∀ a b y, (∑ z, if e z = y then W.trans (f a, g b) z else 0) = V.trans (a, b) y)
    (p : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) :
    mutualInfo (V.joint (macInputMixture p P₁ P₂)) ≤
      mutualInfo (W.joint (macInputMixture p (fun u => (P₁ u).map f) (fun u => (P₂ u).map g))) := by
  rw [← macInputMixture_map, ← dmcPrecomp_mutualInfo_eq]
  exact channel_mutualInfo_of_postcomp_le _ _ e (fun x y => h x.1 x.2 y) _

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.firstPrivate_le_of_output_processing,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.secondPrivate_le_of_output_processing,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.jointInformation_le_of_output_processing] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
