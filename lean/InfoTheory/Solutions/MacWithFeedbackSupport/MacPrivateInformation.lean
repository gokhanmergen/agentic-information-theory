import InfoTheory.Solutions.MacWithFeedbackSupport.ContextInformation

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (dmcPrecomp)

variable {U A B Y : Type*} [Fintype U] [Fintype A] [Fintype B] [Fintype Y]

/-- Slice-based expression for the first private information of a product law given an auxiliary. -/
noncomputable def firstPrivate (W : MACChannel A B Y)
    (P : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) : ℝ :=
  ∑ u, P.pmf u * ∑ b, (P₂ u).pmf b * mutualInfo ((dmcPrecomp W (fun a => (a, b))).joint (P₁ u))

/-- Slice-based expression for the second private information of a product law given an auxiliary. -/
noncomputable def secondPrivate (W : MACChannel A B Y)
    (P : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) : ℝ :=
  ∑ u, P.pmf u * ∑ a, (P₁ u).pmf a * mutualInfo ((dmcPrecomp W (fun b => (a, b))).joint (P₂ u))

private def contextPrior {D : Type*} [Fintype D]
    (P : ProbDist U) (Q : U → ProbDist D) : ProbDist (D × U) where
  pmf x := P.pmf x.2 * (Q x.2).pmf x.1
  nonneg x := mul_nonneg (P.nonneg x.2) ((Q x.2).nonneg x.1)
  sum_one := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]
    exact P.sum_one

open Classical in
private theorem mapEquiv_pmf_at {D E : Type*} [Fintype D] [Fintype E]
    (P : ProbDist D) (e : D ≃ E) (x : D) : (P.map e).pmf (e x) = P.pmf x := by
  unfold ProbDist.map
  simp [e.injective.eq_iff]

open Classical in
/-- Rewrite the first frozen private information as an average over fixed second inputs. -/
theorem mac_firstPrivate_eq (W : MACChannel A B Y)
    (P : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B)
    (J : ProbDist (U × A × B × Y))
    (hJ : ∀ u a b y, J.pmf (u, a, b, y) =
      P.pmf u * (P₁ u).pmf a * (P₂ u).pmf b * W.trans (a, b) y) :
    condMutualInfo (J.map (fun t => (t.2.1, t.2.2.2, (t.2.2.1, t.1)))) =
      firstPrivate W P P₁ P₂ := by
  let e : (U × A × B × Y) ≃ (A × Y × (B × U)) :=
    { toFun := fun t => (t.2.1, t.2.2.2, (t.2.2.1, t.1))
      invFun := fun t => (t.2.2.2, t.1, t.2.2.1, t.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change condMutualInfo (J.map e) = _
  let Q (c : B × U) : ProbDist (A × Y) :=
    (dmcPrecomp W (fun a => (a, c.1))).joint (P₁ c.2)
  rw [context_condMutualInfo (contextPrior P P₂) Q (J.map e)]
  · unfold firstPrivate
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [contextPrior, Q, Finset.mul_sum, mul_assoc]
  · intro a y c
    rcases c with ⟨b, u⟩
    change (J.map e).pmf (e (u, a, b, y)) = _
    rw [mapEquiv_pmf_at, hJ]
    simp only [contextPrior, Q, DMC.joint, dmcPrecomp]
    ring

open Classical in
/-- Rewrite the second frozen private information as an average over fixed first inputs. -/
theorem mac_secondPrivate_eq (W : MACChannel A B Y)
    (P : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B)
    (J : ProbDist (U × A × B × Y))
    (hJ : ∀ u a b y, J.pmf (u, a, b, y) =
      P.pmf u * (P₁ u).pmf a * (P₂ u).pmf b * W.trans (a, b) y) :
    condMutualInfo (J.map (fun t => (t.2.2.1, t.2.2.2, (t.2.1, t.1)))) =
      secondPrivate W P P₁ P₂ := by
  let e : (U × A × B × Y) ≃ (B × Y × (A × U)) :=
    { toFun := fun t => (t.2.2.1, t.2.2.2, (t.2.1, t.1))
      invFun := fun t => (t.2.2.2, t.2.2.1, t.1, t.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change condMutualInfo (J.map e) = _
  let Q (c : A × U) : ProbDist (B × Y) :=
    (dmcPrecomp W (fun b => (c.1, b))).joint (P₂ c.2)
  rw [context_condMutualInfo (contextPrior P P₁) Q (J.map e)]
  · unfold secondPrivate
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [contextPrior, Q, Finset.mul_sum, mul_assoc]
  · intro b y c
    rcases c with ⟨a, u⟩
    change (J.map e).pmf (e (u, a, b, y)) = _
    rw [mapEquiv_pmf_at, hJ]
    simp only [contextPrior, Q, DMC.joint, dmcPrecomp]
    ring

/-- The unconditional joint input law from conditionally independent priors. -/
def macInputMixture (P : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B) :
    ProbDist (A × B) where
  pmf x := ∑ u, P.pmf u * (P₁ u).pmf x.1 * (P₂ u).pmf x.2
  nonneg x := Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (P.nonneg u) ((P₁ u).nonneg x.1)) ((P₂ u).nonneg x.2)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (P₂ _).sum_one, mul_one,
      ← Finset.mul_sum, (P₁ _).sum_one, mul_one]
    exact P.sum_one

open Classical in
/-- Joint output information of the auxiliary-input law after forgetting the auxiliary. -/
theorem mac_jointLaw_eq (W : MACChannel A B Y)
    (P : ProbDist U) (P₁ : U → ProbDist A) (P₂ : U → ProbDist B)
    (J : ProbDist (U × A × B × Y))
    (hJ : ∀ u a b y, J.pmf (u, a, b, y) =
      P.pmf u * (P₁ u).pmf a * (P₂ u).pmf b * W.trans (a, b) y) :
    J.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2)) =
      W.joint (macInputMixture P P₁ P₂) := by
  unfold ProbDist.map DMC.joint macInputMixture
  congr 1
  funext ⟨⟨a, b⟩, y⟩
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, hJ]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb
      simp [hb]
    · simp
  · intro a' _ ha
    simp [ha]
  · simp

theorem mutualInfo_eq_output_sub_rows {A Y : Type*} [Fintype A] [Fintype Y]
    (W : DMC A Y) (p : ProbDist A) :
    mutualInfo (W.joint p) = shannonEntropy (W.joint p).snd -
      ∑ x, p.pmf x * shannonEntropy (Bridge.dmcRow W x) := by
  rw [mutualInfo, Bridge.dmc_joint_fst, Bridge.dmc_joint_shannonEntropy]
  ring


end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.mac_firstPrivate_eq,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.mac_secondPrivate_eq,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.mac_jointLaw_eq] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
