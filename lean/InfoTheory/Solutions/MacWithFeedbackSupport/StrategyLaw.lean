import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyChannel
import InfoTheory.Solutions.MacWithFeedbackSupport.MacPrivateInformation

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat coverLeungKLetterRegion)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

open Classical in
/-- The exact joint distribution required by the frozen Cover–Leung definition. -/
noncomputable def strategyLaw [DecidableEq Y] {k u : ℕ} (W : MACChannel X₁ X₂ Y)
    (Pu : ProbDist (Fin u))
    (P₁ : Fin u → ProbDist (MACFeedbackStrat k X₁ Y))
    (P₂ : Fin u → ProbDist (MACFeedbackStrat k X₂ Y)) :
    ProbDist (Fin u × MACFeedbackStrat k X₁ Y × MACFeedbackStrat k X₂ Y × (Fin k → Y)) where
  pmf x := Pu.pmf x.1 * (P₁ x.1).pmf x.2.1 * (P₂ x.1).pmf x.2.2.1 *
    (strategyChannel W k).trans (x.2.1, x.2.2.1) x.2.2.2
  nonneg x := mul_nonneg (mul_nonneg (mul_nonneg (Pu.nonneg _) ((P₁ _).nonneg _))
    ((P₂ _).nonneg _)) ((strategyChannel W k).nonneg _ _)
  sum_one := by
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, DMC.sum_one, mul_one]
    simp_rw [← Finset.mul_sum, (P₂ _).sum_one, mul_one]
    simp_rw [← Finset.mul_sum, (P₁ _).sum_one, mul_one]
    exact Pu.sum_one

open Classical in
theorem strategyLaw_firstPrivate_eq [DecidableEq Y] {k u : ℕ} (W : MACChannel X₁ X₂ Y)
    (P : ProbDist (Fin u)) (P₁ : Fin u → ProbDist (MACFeedbackStrat k X₁ Y))
    (P₂ : Fin u → ProbDist (MACFeedbackStrat k X₂ Y)) :
    condMutualInfo ((strategyLaw W P P₁ P₂).map
      (fun t => (t.2.1, t.2.2.2, (t.2.2.1, t.1)))) =
      firstPrivate (strategyChannel W k) P P₁ P₂ :=
  mac_firstPrivate_eq _ _ _ _ _ (fun _ _ _ _ => rfl)

open Classical in
theorem strategyLaw_secondPrivate_eq [DecidableEq Y] {k u : ℕ} (W : MACChannel X₁ X₂ Y)
    (P : ProbDist (Fin u)) (P₁ : Fin u → ProbDist (MACFeedbackStrat k X₁ Y))
    (P₂ : Fin u → ProbDist (MACFeedbackStrat k X₂ Y)) :
    condMutualInfo ((strategyLaw W P P₁ P₂).map
      (fun t => (t.2.2.1, t.2.2.2, (t.2.1, t.1)))) =
      secondPrivate (strategyChannel W k) P P₁ P₂ :=
  mac_secondPrivate_eq _ _ _ _ _ (fun _ _ _ _ => rfl)

open Classical in
theorem strategyLaw_joint_eq [DecidableEq Y] {k u : ℕ} (W : MACChannel X₁ X₂ Y)
    (P : ProbDist (Fin u)) (P₁ : Fin u → ProbDist (MACFeedbackStrat k X₁ Y))
    (P₂ : Fin u → ProbDist (MACFeedbackStrat k X₂ Y)) :
    (strategyLaw W P P₁ P₂).map (fun t => ((t.2.1, t.2.2.1), t.2.2.2)) =
      (strategyChannel W k).joint (macInputMixture P P₁ P₂) :=
  mac_jointLaw_eq _ _ _ _ _ (fun _ _ _ _ => rfl)

open Classical in
/-- Rewrite membership in the exact frozen region using the canonical strategy law. -/
theorem region_eq_strategyLaw (k : ℕ) (W : MACChannel X₁ X₂ Y) :
    coverLeungKLetterRegion k W =
      closure { r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
        ∃ (u : ℕ) (Pu : ProbDist (Fin u))
          (P₁ : Fin u → ProbDist (MACFeedbackStrat k X₁ Y))
          (P₂ : Fin u → ProbDist (MACFeedbackStrat k X₂ Y)),
          let J := strategyLaw W Pu P₁ P₂
          r.1 ≤ (1 / (k : ℝ)) *
            condMutualInfo (J.map (fun t => (t.2.1, t.2.2.2, (t.2.2.1, t.1)))) ∧
          r.2 ≤ (1 / (k : ℝ)) *
            condMutualInfo (J.map (fun t => (t.2.2.1, t.2.2.2, (t.2.1, t.1)))) ∧
          r.1 + r.2 ≤ (1 / (k : ℝ)) *
            mutualInfo (J.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2))) } := by
  unfold coverLeungKLetterRegion
  congr 1
  ext r
  constructor
  · rintro ⟨h₁, h₂, u, Pu, P₁, P₂, J, hJ, h⟩
    have heq : J = strategyLaw W Pu P₁ P₂ := by
      cases J with
      | mk pmf nonneg sum_one =>
        congr 1
        funext x
        exact hJ x.1 x.2.1 x.2.2.1 x.2.2.2
    exact ⟨h₁, h₂, u, Pu, P₁, P₂, heq ▸ h⟩
  · rintro ⟨h₁, h₂, u, Pu, P₁, P₂, h⟩
    exact ⟨h₁, h₂, u, Pu, P₁, P₂, strategyLaw W Pu P₁ P₂, fun _ _ _ _ => rfl, h⟩

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.region_eq_strategyLaw
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
