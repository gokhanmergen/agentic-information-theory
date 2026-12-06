import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyLaw
import InfoTheory.Solutions.MacWithFeedbackSupport.StrategyMarginal
import InfoTheory.Solutions.MacWithFeedbackSupport.ProjectedEntropy

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)
open Bridge (map_comp_eq dmcPrecomp dmc_joint_fst)

variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y] [DecidableEq Y]

abbrev StrategySample (u k : ℕ) (A B Y : Type*) :=
  Fin u × MACFeedbackStrat k A Y × MACFeedbackStrat k B Y × (Fin k → Y)

abbrev StrategyHistory (u : ℕ) {k : ℕ} (i : Fin k) (A B Y : Type*) :=
  Fin u × MACFeedbackStrat k A Y × MACFeedbackStrat k B Y × (Fin i.val → Y)

def stepHistory {u k : ℕ} (i : Fin k) (t : StrategySample u k A B Y) :
    StrategyHistory u i A B Y :=
  (t.1,t.2.1,t.2.2.1,blockPrefix t.2.2.2 i)

def stepInput {u k : ℕ} (i : Fin k) (t : StrategyHistory u i A B Y) : A × B :=
  (t.2.1 i t.2.2.2,t.2.2.1 i t.2.2.2)

def stepOutput {u k : ℕ} (i : Fin k) (t : StrategySample u k A B Y) : Y :=
  t.2.2.2 i

open Classical in
private theorem map_last_pmf {U S T Z Z' : Type*}
    [Fintype U] [Fintype S] [Fintype T] [Fintype Z] [Fintype Z']
    (J : ProbDist (U × S × T × Z)) (f : Z → Z') (u : U) (s : S) (t : T) (z' : Z') :
    (J.map (fun w => (w.1,w.2.1,w.2.2.1,f w.2.2.2))).pmf (u,s,t,z') =
      ∑ z, if f z = z' then J.pmf (u,s,t,z) else 0 := by
  simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'
        simp [ht']
      · simp
    · intro s' _ hs'
      simp [hs']
    · simp
  · intro u' _ hu'
    simp [hu']
  · simp

open Classical in
theorem stepHistory_pmf {u k : ℕ} (W : MACChannel A B Y) (p : ProbDist (Fin u))
    (P₁ : Fin u → ProbDist (MACFeedbackStrat k A Y))
    (P₂ : Fin u → ProbDist (MACFeedbackStrat k B Y))
    (i : Fin k) (l : StrategyHistory u i A B Y) :
    ((strategyLaw W p P₁ P₂).map (stepHistory i)).pmf l =
      p.pmf l.1 * (P₁ l.1).pmf l.2.1 * (P₂ l.1).pmf l.2.2.1 *
        strategyLikelihood W (strategyPrefix i.isLt.le l.2.1,
          strategyPrefix i.isLt.le l.2.2.1) l.2.2.2 := by
  rcases l with ⟨a,s,t,y⟩
  unfold stepHistory
  rw [map_last_pmf (strategyLaw W p P₁ P₂) (fun z => blockPrefix z i) a s t y]
  let c := p.pmf a * (P₁ a).pmf s * (P₂ a).pmf t
  have heq (z : Fin k → Y) : (strategyLaw W p P₁ P₂).pmf (a,s,t,z) =
      c * strategyLikelihood W (s,t) z := rfl
  trans ∑ z, c * (if blockPrefix z i = y then strategyLikelihood W (s,t) z else 0)
  · exact Finset.sum_congr rfl fun z _ => by by_cases h : blockPrefix z i = y <;> simp [h,heq]
  · rw [← Finset.mul_sum]
    exact congrArg (c * ·) (strategyLikelihood_prefix_marginal i.isLt.le W s t y)

open Classical in
theorem stepLaw_fresh {u k : ℕ} (W : MACChannel A B Y) (p : ProbDist (Fin u))
    (P₁ : Fin u → ProbDist (MACFeedbackStrat k A Y))
    (P₂ : Fin u → ProbDist (MACFeedbackStrat k B Y)) (i : Fin k) :
    let J := strategyLaw W p P₁ P₂
    J.map (fun t => (stepHistory i t,stepOutput i t)) =
      (dmcPrecomp W (stepInput i)).joint (J.map (stepHistory i)) := by
  dsimp only
  let J := strategyLaw W p P₁ P₂
  let e : ((Fin u × MACFeedbackStrat k A Y × MACFeedbackStrat k B Y) ×
      ((Fin i.val → Y) × Y)) ≃ (StrategyHistory u i A B Y × Y) :=
    { toFun := fun x => ((x.1.1,x.1.2.1,x.1.2.2,x.2.1),x.2.2)
      invFun := fun x => ((x.1.1,x.1.2.1,x.1.2.2.1),x.1.2.2.2,x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : J.map (fun t => (stepHistory i t,stepOutput i t)) =
      (J.map (fun (x : StrategySample u k A B Y) =>
        (x.1,x.2.1,x.2.2.1,(blockPrefix x.2.2.2 i,x.2.2.2 i)))).map
        (fun x => e ((x.1,x.2.1,x.2.2.1),x.2.2.2)) := by
    rw [map_comp_eq]; rfl
  rw [hm]
  apply Known.Operational.probDist_eq_of_pmf
  intro q
  rcases q with ⟨⟨a,s,t,y⟩,z⟩
  let w := (a,s,t,(y,z))
  have he (x : Fin u × MACFeedbackStrat k A Y × MACFeedbackStrat k B Y ×
      ((Fin i.val → Y) × Y)) :
      e ((x.1,x.2.1,x.2.2.1),x.2.2.2) = ((a,s,t,y),z) ↔ x = w := by
    change e _ = e ((a,s,t),(y,z)) ↔ _
    rw [e.injective.eq_iff]
    rcases x with ⟨a',s',t',q'⟩
    simp only [w, Prod.mk.injEq, and_assoc]
  let H := J.map (fun x => (x.1,x.2.1,x.2.2.1,(blockPrefix x.2.2.2 i,x.2.2.2 i)))
  have houter : (H.map (fun x => e ((x.1,x.2.1,x.2.2.1),x.2.2.2))).pmf ((a,s,t,y),z) =
      H.pmf w := by
    classical
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single w]
    · simp [he]
    · intro x _ hx
      simp [he,hx]
    · simp
  rw [houter]
  dsimp only [H,w]
  rw [map_last_pmf J (fun b => (blockPrefix b i,b i)) a s t (y,z)]
  -- The history and current output together form a prefix of length i + 1.
  have hy (b : Fin k → Y) : (blockPrefix b i,b i) = (y,z) ↔
      (fun j : Fin (i.val + 1) => b (j.castLE i.isLt)) = Fin.snoc (α := fun _ => Y) y z := by
    constructor
    · intro h
      funext j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · rw [Fin.snoc_last]
        exact congrArg Prod.snd h
      · rw [Fin.snoc_castSucc]
        exact congrFun (congrArg Prod.fst h) l
    · intro h
      apply Prod.ext
      · funext j
        have hh := congrFun h j.castSucc
        rw [Fin.snoc_castSucc] at hh
        exact hh
      · have hh := congrFun h (Fin.last i.val)
        rwa [Fin.snoc_last] at hh
  let c := p.pmf a * (P₁ a).pmf s * (P₂ a).pmf t
  have hJ (b : Fin k → Y) : J.pmf (a,s,t,b) = c * strategyLikelihood W (s,t) b := rfl
  trans c * strategyLikelihood W (strategyPrefix i.isLt s,strategyPrefix i.isLt t) (Fin.snoc y z)
  · rw [← strategyLikelihood_prefix_marginal i.isLt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : (blockPrefix b i,b i) = (y,z)
    · rw [ite_eq_left h, ite_eq_left ((hy b).mp h), hJ]
    · rw [ite_eq_right h, ite_eq_right (fun hb => h ((hy b).mpr hb)), mul_zero]
  · rw [strategyLikelihood_snoc]
    change _ = (J.map (stepHistory i)).pmf (a,s,t,y) * W.trans (s i y,t i y) z
    rw [stepHistory_pmf]
    exact (mul_assoc c
      (strategyLikelihood W (strategyPrefix i.isLt.le s, strategyPrefix i.isLt.le t) y)
      (W.trans (s i y,t i y) z)).symm

end InfoTheory.Solutions.MacWithFeedbackSupport
