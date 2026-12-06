import InfoTheory.Solutions.MacWithFeedbackSupport.FeedbackSuperchannel
import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyRegionNesting

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set InfoTheory.Problems.MacWithFeedback
open InfoTheory.Bridge (dmcPrecomp)

variable {A B Y A' B' Y' : Type*} [Fintype A] [Fintype B] [Fintype Y]
  [Fintype A'] [Fintype B'] [Fintype Y']

/-- Apply the alphabet equivalences to a feedback encoder and to its history. -/
def relabelStrategy {n : ℕ} (a : A ≃ A') (e : Y ≃ Y')
    (s : MACFeedbackStrat n A Y) : MACFeedbackStrat n A' Y' :=
  fun i h => a (s i (e.symm ∘ h))

theorem relabelStrategy_likelihood (V : MACChannel A B Y) (W : MACChannel A' B' Y')
    (a : A ≃ A') (b : B ≃ B') (e : Y ≃ Y')
    (h : ∀ x z y, V.trans (x,z) y = W.trans (a x,b z) (e y))
    {n : ℕ} (s : MACFeedbackStrat n A Y) (t : MACFeedbackStrat n B Y) (y : Fin n → Y) :
    strategyLikelihood V (s,t) y =
      strategyLikelihood W (relabelStrategy a e s, relabelStrategy b e t) (e ∘ y) := by
  unfold strategyLikelihood
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : (e.symm ∘ fun j : Fin i.val => e (y ⟨j.val, j.isLt.trans i.isLt⟩)) =
      (fun j => y ⟨j.val, j.isLt.trans i.isLt⟩) := by
    funext j
    exact e.symm_apply_apply _
  simp only [relabelStrategy, Function.comp_apply, he]
  exact h _ _ _

open Classical in
theorem capacity_relabel_subset (V : MACChannel A B Y) (W : MACChannel A' B' Y')
    (a : A ≃ A') (b : B ≃ B') (e : Y ≃ Y')
    (h : ∀ x z y, V.trans (x,z) y = W.trans (a x,b z) (e y)) :
    macFeedbackCapacityRegion V ⊆ macFeedbackCapacityRegion W := by
  apply closure_mono
  intro r hr
  change IsMACFeedbackAchievable V r.1 r.2 at hr
  change IsMACFeedbackAchievable W r.1 r.2
  rw [FeedbackCode.achievable_iff] at hr ⊢
  obtain ⟨hr₁, hr₂, he⟩ := hr
  refine ⟨hr₁, hr₂, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := he ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hN n hn
  let d : FeedbackCode n _ _ A' B' Y' :=
    ⟨fun i m hist => a (c.enc₁ i m (e.symm ∘ hist)),
     fun i m hist => b (c.enc₂ i m (e.symm ∘ hist)),
     fun y => c.dec (e.symm ∘ y)⟩
  refine ⟨d, ?_⟩
  have herr (m₁ m₂) : c.errorAt V m₁ m₂ = d.errorAt W m₁ m₂ := by
    unfold FeedbackCode.errorAt
    let E : (Fin n → Y) ≃ (Fin n → Y') := Equiv.arrowCongr (.refl _) e
    apply Fintype.sum_equiv E
    intro y
    have hy : d.dec (E y) = c.dec y := by
      change c.dec (e.symm ∘ (e ∘ y)) = c.dec y
      congr 1
      funext i
      exact e.symm_apply_apply _
    rw [hy]
    split_ifs
    · exact relabelStrategy_likelihood V W a b e h _ _ y
    · rfl
  unfold FeedbackCode.avgError at hc ⊢
  simpa only [← herr] using hc

private def singleStrategy (a : A) : MACFeedbackStrat 1 A Y := fun _ _ => a

private def singleOutput : Y ≃ (Fin 1 → Y) where
  toFun y := fun _ => y
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by funext i; exact congrArg y (Subsingleton.elim (0 : Fin 1) i)

open Classical in
theorem coverLeung_subset_one [DecidableEq Y] (W : MACChannel A B Y) :
    coverLeungRegion W ⊆ coverLeungKLetterRegion 1 W := by
  rw [region_eq_closure_rawStrategyRegion]
  apply closure_mono
  rintro r ⟨h₁,h₂,u,p,P₁,P₂,ha,hb,hd⟩
  have h (a : A) (b : B) (y : Y) :
      W.trans (a,b) y =
        (strategyChannel W 1).trans (singleStrategy a,singleStrategy b) (singleOutput y) := by
    change _ = strategyLikelihood W (singleStrategy a,singleStrategy b) (singleOutput y)
    rw [strategyLikelihood, Fin.prod_univ_one]
    rfl
  refine ⟨h₁,h₂,u,p,fun i => (P₁ i).map singleStrategy,
    fun i => (P₂ i).map singleStrategy, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, div_one, one_mul]
    rw [← firstPrivate_symbolMaps W (strategyChannel W 1) _ _ _ h]
    exact ha.trans_eq (mac_firstPrivate_eq W p P₁ P₂ _ (fun _ _ _ _ => rfl))
  · simp only [Nat.cast_one, div_one, one_mul]
    rw [← secondPrivate_symbolMaps W (strategyChannel W 1) _ _ _ h]
    exact hb.trans_eq (mac_secondPrivate_eq W p P₁ P₂ _ (fun _ _ _ _ => rfl))
  · simp only [Nat.cast_one, div_one, one_mul]
    rw [← jointInformation_symbolMaps W (strategyChannel W 1) _ _ _ h]
    exact hd.trans_eq (congrArg mutualInfo (mac_jointLaw_eq W p P₁ P₂ _ (fun _ _ _ _ => rfl)))

open Classical in
theorem one_letter_achievable_of_statement (hStmt : Statement) (W : MACChannel A B Y) :
    coverLeungRegion W ⊆ macFeedbackCapacityRegion W := by
  let a := Fintype.equivFin A
  let b := Fintype.equivFin B
  let e := Fintype.equivFin Y
  let V : MACChannel (Fin (Fintype.card A)) (Fin (Fintype.card B)) (Fin (Fintype.card Y)) :=
    { trans := fun x y => W.trans (a.symm x.1,b.symm x.2) (e.symm y)
      nonneg := fun _ _ => W.nonneg _ _
      sum_one := fun x => (e.symm.sum_comp (W.trans (a.symm x.1,b.symm x.2))).trans (W.sum_one _) }
  have h (x : A) (z : B) (y : Y) : W.trans (x,z) y = V.trans (a x,b z) (e y) := by
    simp [V]
  have hcl : coverLeungRegion W ⊆ coverLeungRegion V := by
    apply closure_mono
    rintro r ⟨h₁,h₂,u,p,P₁,P₂,ha,hb,hd⟩
    let Q₁ := fun i => (P₁ i).map a
    let Q₂ := fun i => (P₂ i).map b
    refine ⟨h₁,h₂,u,p,Q₁,Q₂,?_,?_,?_⟩
    · rw [mac_firstPrivate_eq V p Q₁ Q₂ _ (fun _ _ _ _ => rfl),
        ← firstPrivate_symbolMaps W V a b e h]
      exact ha.trans_eq (mac_firstPrivate_eq W p P₁ P₂ _ (fun _ _ _ _ => rfl))
    · rw [mac_secondPrivate_eq V p Q₁ Q₂ _ (fun _ _ _ _ => rfl),
        ← secondPrivate_symbolMaps W V a b e h]
      exact hb.trans_eq (mac_secondPrivate_eq W p P₁ P₂ _ (fun _ _ _ _ => rfl))
    · rw [mac_jointLaw_eq V p Q₁ Q₂ _ (fun _ _ _ _ => rfl),
        ← jointInformation_symbolMaps W V a b e h]
      exact hd.trans_eq (congrArg mutualInfo (mac_jointLaw_eq W p P₁ P₂ _ (fun _ _ _ _ => rfl)))
  obtain ⟨j,hj,hcap⟩ := hStmt _ _ _ V
  have H : coverLeungKLetterRegion 1 V ⊆ coverLeungKLetterRegion j V := by
    simpa using strategyRegion_divisibility (by decide : 0 < (1 : ℕ)) j hj V
  rw [← hcap] at H
  exact hcl.trans ((coverLeung_subset_one V).trans (H.trans
    (capacity_relabel_subset V W a.symm b.symm e.symm (fun _ _ _ => rfl))))

open Classical in
/-- The universal stabilization assertion implies the entire achievable hierarchy,
without an independent random-coding achievability theorem. -/
theorem strategy_region_achievable_of_statement [Nonempty A] [Nonempty B]
    (hStmt : Statement) (W : MACChannel A B Y) (k : ℕ) (hk : 0 < k) :
    coverLeungKLetterRegion k W ⊆ macFeedbackCapacityRegion W :=
  strategy_region_achievable_of_superchannel hk W (one_letter_achievable_of_statement hStmt _)

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.strategy_region_achievable_of_statement
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
