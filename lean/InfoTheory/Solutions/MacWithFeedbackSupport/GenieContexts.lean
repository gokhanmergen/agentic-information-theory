import InfoTheory.Solutions.MacWithFeedbackSupport.GenieStep

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)
open Bridge (map_comp_eq dmcPrecomp)
open Known.Operational (probDist_eq_of_pmf map_fst_eq_fst)

variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y] [DecidableEq Y]

abbrev GenieContext (u : ℕ) {k : ℕ} (i : Fin k) (A Y : Type*) :=
  Fin u × (Fin i.val → Y) × (Fin i.val → A)

def firstGenie {u k : ℕ} (i : Fin k) (h : StrategyHistory u i A B Y) :
    GenieContext u i A Y :=
  (h.1,h.2.2.2,strategyInputPath (strategyPrefix i.isLt.le h.2.1) h.2.2.2)

def historyStrategies {u k : ℕ} (i : Fin k) (h : StrategyHistory u i A B Y) :
    GenieContext u i A Y × MACFeedbackStrat k A Y × MACFeedbackStrat k B Y :=
  (firstGenie i h,h.2.1,h.2.2.1)

open Classical in
private theorem genie_strategies_pmf {u k : ℕ} (W : MACChannel A B Y) (p : ProbDist (Fin u))
    (P₁ : Fin u → ProbDist (MACFeedbackStrat k A Y)) (P₂ : Fin u → ProbDist (MACFeedbackStrat k B Y))
    (i : Fin k) (c : GenieContext u i A Y) (s : MACFeedbackStrat k A Y) (t : MACFeedbackStrat k B Y) :
    (((strategyLaw W p P₁ P₂).map (stepHistory i)).map (historyStrategies i)).pmf (c,s,t) =
      p.pmf c.1 * (if strategyInputPath (strategyPrefix i.isLt.le s) c.2.1 = c.2.2 then
        (P₁ c.1).pmf s * (P₂ c.1).pmf t *
          strategyLikelihood W (strategyPrefix i.isLt.le s,strategyPrefix i.isLt.le t) c.2.1
        else 0) := by
  rcases c with ⟨a,y,x⟩
  let L := (strategyLaw W p P₁ P₂).map (stepHistory i)
  change (L.map (historyStrategies i)).pmf ((a,y,x),s,t) = _
  have H (l : StrategyHistory u i A B Y) :
      historyStrategies i l = ((a,y,x),s,t) ↔
        l = (a,s,t,y) ∧ strategyInputPath (strategyPrefix i.isLt.le s) y = x := by
    rcases l with ⟨a',s',t',y'⟩
    simp only [historyStrategies,firstGenie,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl,rfl,h⟩,rfl,rfl⟩
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,h⟩
    · rintro ⟨⟨rfl,rfl,rfl,rfl⟩,h⟩
      exact ⟨⟨rfl,rfl,h⟩,rfl,rfl⟩
  unfold ProbDist.map
  simp only [H]
  rw [Finset.sum_eq_single (a,s,t,y)]
  · simp only [true_and, L, stepHistory_pmf]
    split_ifs <;> ring
  · intro l _ hl
    simp [hl]
  · simp

open Classical in
/-- After recording the genie transcript, the conditional law of the pair of
strategies factors. At zero-mass transcripts one can use any two priors. -/
theorem genie_strategies_product [Nonempty A] [Nonempty B]
    {u k : ℕ} (W : MACChannel A B Y) (p : ProbDist (Fin u))
    (P₁ : Fin u → ProbDist (MACFeedbackStrat k A Y)) (P₂ : Fin u → ProbDist (MACFeedbackStrat k B Y))
    (i : Fin k) :
    let L := (strategyLaw W p P₁ P₂).map (stepHistory i)
    let G := L.map (historyStrategies i)
    ∃ (Q₁ : GenieContext u i A Y → ProbDist (MACFeedbackStrat k A Y))
      (Q₂ : GenieContext u i A Y → ProbDist (MACFeedbackStrat k B Y)),
      ∀ c s t, G.pmf (c,s,t) = G.fst.pmf c * (Q₁ c).pmf s * (Q₂ c).pmf t := by
  dsimp only
  let G := ((strategyLaw W p P₁ P₂).map (stepHistory i)).map (historyStrategies i)
  change ∃ (Q₁ : GenieContext u i A Y → ProbDist (MACFeedbackStrat k A Y))
    (Q₂ : GenieContext u i A Y → ProbDist (MACFeedbackStrat k B Y)), ∀ c s t, G.pmf (c,s,t) = G.fst.pmf c * (Q₁ c).pmf s * (Q₂ c).pmf t
  suffices H : ∀ c, ∃ (Q₁ : ProbDist (MACFeedbackStrat k A Y)) (Q₂ : ProbDist (MACFeedbackStrat k B Y)),
      ∀ s t, G.pmf (c,s,t) = G.fst.pmf c * Q₁.pmf s * Q₂.pmf t by
    choose Q₁ Q₂ h using H
    exact ⟨Q₁,Q₂,h⟩
  intro c
  let weight := fun st : MACFeedbackStrat k A Y × MACFeedbackStrat k B Y =>
    if strategyInputPath (strategyPrefix i.isLt.le st.1) c.2.1 = c.2.2 then
      (P₁ c.1).pmf st.1 * (P₂ c.1).pmf st.2 *
        strategyLikelihood W (strategyPrefix i.isLt.le st.1,strategyPrefix i.isLt.le st.2) c.2.1
    else 0
  have he (s t) : G.pmf (c,s,t) = p.pmf c.1 * weight (s,t) :=
    genie_strategies_pmf W p P₁ P₂ i c s t
  have hc : G.fst.pmf c = p.pmf c.1 * ∑ st, weight st := by
    unfold ProbDist.fst
    exact (Finset.sum_congr rfl fun x _ => he x.1 x.2).trans (Finset.mul_sum ..).symm
  by_cases hn : 0 < ∑ st, weight st
  · obtain ⟨q₁,q₂,hq⟩ := genie_conditional_product W i.isLt.le (P₁ c.1) (P₂ c.1) c.2.2 c.2.1 hn
    refine ⟨q₁,q₂,fun s t => ?_⟩
    have hq' : weight (s,t) = (q₁.pmf s * q₂.pmf t) * ∑ st, weight st :=
      (div_eq_iff hn.ne').1 (hq s t)
    rw [he,hc,hq']
    ring
  · have hp (st) : 0 ≤ weight st := by
      unfold weight
      split_ifs
      · exact mul_nonneg (mul_nonneg ((P₁ c.1).nonneg st.1) ((P₂ c.1).nonneg st.2))
          ((strategyChannel W i.val).nonneg
            (strategyPrefix i.isLt.le st.1,strategyPrefix i.isLt.le st.2) c.2.1)
      · exact le_rfl
    have hz : ∑ st, weight st = 0 := le_antisymm (le_of_not_gt hn) (Finset.sum_nonneg fun st _ => hp st)
    have hzero (st) : weight st = 0 :=
      le_antisymm ((Finset.single_le_sum (fun t _ => hp t) (Finset.mem_univ st)).trans_eq hz) (hp st)
    refine ⟨P₁ c.1,P₂ c.1,fun s t => ?_⟩
    simp [he,hc,hzero]

end InfoTheory.Solutions.MacWithFeedbackSupport
