import InfoTheory.Solutions.MacWithFeedbackSupport.GenieContexts
import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorOneStep
import InfoTheory.Solutions.MacWithFeedbackSupport.GenieRateBound

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Bridge (map_comp_eq dmcPrecomp dmcRow sum_pmf_mul_comp pmf_le_one dmc_joint_fst)
open Known.Operational (map_fst_eq_fst)
open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)

variable {Ω A B C Y S T : Type*}
  [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype Y] [Fintype S] [Fintype T]

open Classical in
theorem push_conditional_product (G : ProbDist (C × S × T))
    (q₁ : C → ProbDist S) (q₂ : C → ProbDist T)
    (h : ∀ c s t, G.pmf (c,s,t) = G.fst.pmf c * (q₁ c).pmf s * (q₂ c).pmf t)
    (f : C → S → A) (g : C → T → B) (c : C) (a : A) (b : B) :
    (G.map (fun v => (v.1, f v.1 v.2.1, g v.1 v.2.2))).pmf (c,a,b) =
      G.fst.pmf c * ((q₁ c).map (f c)).pmf a * ((q₂ c).map (g c)).pmf b := by
  simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq, h]
  rw [Finset.sum_eq_single c]
  · simp only [true_and]
    conv_rhs => lhs; rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : f c s = a <;> by_cases ht : g c t = b <;> simp [hs,ht]
  · intro d _ hd
    simp [hd]
  · simp

open Classical in
theorem project_fresh_joint_pmf (P : ProbDist Ω) (W : MACChannel A B Y)
    (ctx : Ω → C) (f : Ω → A) (g : Ω → B) (c : C) (a : A) (b : B) (y : Y) :
    (((dmcPrecomp W (fun t => (f t,g t))).joint P).map
      (fun q => (ctx q.1,f q.1,g q.1,q.2))).pmf (c,a,b,y) =
      (P.map (fun t => (ctx t,f t,g t))).pmf (c,a,b) * W.trans (a,b) y := by
  simp only [ProbDist.map,Fintype.sum_prod_type,Prod.mk.injEq,DMC.joint,dmcPrecomp]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single y]
  · by_cases h₁ : ctx t = c <;> by_cases h₂ : f t = a <;> by_cases h₃ : g t = b <;> simp [h₁,h₂,h₃]
  · intro z _ hz
    simp [hz]
  · simp

open Classical in
theorem project_mac_input_entropy (J : ProbDist (C × A × B × Y)) (W : MACChannel A B Y)
    (p : ProbDist C) (q₁ : C → ProbDist A) (q₂ : C → ProbDist B)
    (h : ∀ c a b y, J.pmf (c,a,b,y) = p.pmf c * (q₁ c).pmf a * (q₂ c).pmf b * W.trans (a,b) y) :
    projectedEntropy J (fun q => q.2.1) Prod.fst = ∑ c, p.pmf c * shannonEntropy (q₁ c) := by
  unfold projectedEntropy
  apply context_condEntropy
  intro a c
  simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq, h]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single a]
    · simp only [and_self, ite_true]
      simp only [← Finset.mul_sum, W.sum_one, mul_one, (q₂ c).sum_one]
    · intro a' _ ha
      simp [ha]
    · simp
  · intro c' _ hc
    simp [hc]
  · simp

open Classical in
private theorem selector_local_bound {cap : ℝ}
    (hcap : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) a b ≤ cap)
    (P : ProbDist Ω) (ctx : Ω → C)
    (f g : Ω → Fin 2) (p : ProbDist C) (q₁ q₂ : C → ProbDist (Fin 2))
    (h : ∀ c a b, (P.map (fun t => (ctx t,f t,g t))).pmf (c,a,b) =
      p.pmf c * (q₁ c).pmf a * (q₂ c).pmf b) :
    let W := randomSelector
    let J := (dmcPrecomp W (fun t => (f t,g t))).joint P
    let E := ∑ t, P.pmf t * shannonEntropy (dmcRow W (f t,g t))
    (1954 / 100000 : ℝ) * projectedEntropy P f ctx +
      (75199 / 100000 : ℝ) * (projectedEntropy J Prod.snd (fun t => (f t.1,ctx t.1)) - E) +
      (22847 / 200000 : ℝ) * (1 - E) ≤ cap := by
  dsimp only
  let W := randomSelector
  let J := (dmcPrecomp W (fun t => (f t,g t))).joint P
  let K := J.map (fun t => (ctx t.1,f t.1,g t.1,t.2))
  have hK (c a b y) : K.pmf (c,a,b,y) = p.pmf c * (q₁ c).pmf a * (q₂ c).pmf b * W.trans (a,b) y := by
    unfold K J
    rw [project_fresh_joint_pmf,h]
  have hfst : projectedEntropy K (fun q => q.2.1) Prod.fst = projectedEntropy P f ctx := by
    simp only [K,projectedEntropy_map,Function.comp_def]
    unfold projectedEntropy
    rw [← dmc_joint_fst (dmcPrecomp W (fun t => (f t,g t))) P]
    rw [← map_fst_eq_fst,map_comp_eq]
    rfl
  have hfirst := (hfst.symm.trans (project_mac_input_entropy K W p q₁ q₂ hK))
  simp_rw [finTwo_entropy] at hfirst
  have hsecond := mac_secondPrivate_eq W p q₁ q₂ K hK
  have hs :
      condMutualInfo (K.map (fun t => (t.2.2.1,t.2.2.2,(t.2.1,t.1)))) =
        projectedEntropy J Prod.snd (fun t => (f t.1,ctx t.1)) -
          ∑ t, P.pmf t * shannonEntropy (dmcRow W (f t,g t)) := by
    rw [condMutualInfo_sub_condEntropy]
    have ha : condEntropy ((K.map (fun t => (t.2.2.1,t.2.2.2,(t.2.1,t.1)))).map Prod.snd) =
        projectedEntropy J Prod.snd (fun t => (f t.1,ctx t.1)) := by
      simp only [K,projectedEntropy,map_comp_eq]
      rfl
    rw [ha]
    have hb : condEntropy ((K.map (fun t => (t.2.2.1,t.2.2.2,(t.2.1,t.1)))).map
          (fun q => (q.2.1,q.1,q.2.2))) =
        projectedEntropy J Prod.snd (fun t => (g t.1,f t.1,ctx t.1)) := by
      simp only [K,projectedEntropy,map_comp_eq]
      rfl
    rw [hb]
    congr 1
    exact projectedEntropy_fresh P W (fun t => (f t,g t))
      (fun t => (g t,f t,ctx t)) (fun q => (q.2.1,q.1)) (fun _ => rfl)
  rw [hs, selector_secondPrivate_formula] at hsecond
  have hrow :
      (∑ t, P.pmf t * shannonEntropy (dmcRow W (f t,g t))) =
      ∑ c, p.pmf c * ((q₁ c).pmf 1 + (q₂ c).pmf 1 - 2 * (q₁ c).pmf 1 * (q₂ c).pmf 1) := by
    have he := sum_pmf_mul_comp P (fun t => (ctx t,f t,g t))
      (fun x => shannonEntropy (dmcRow W (x.2.1,x.2.2)))
    rw [he,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Fintype.sum_prod_type, h, W, selector_row_entropy]
    simp_rw [Fin.sum_univ_two]
    rw [finTwo_pmf_zero (q₁ c), finTwo_pmf_zero (q₂ c)]
    norm_num
    ring
  have hone : (1 : ℝ) = ∑ c, p.pmf c := p.sum_one.symm
  change (1954 / 100000 : ℝ) * projectedEntropy P f ctx +
      (75199 / 100000 : ℝ) * (projectedEntropy J Prod.snd (fun t => (f t.1,ctx t.1)) - _) +
      (22847 / 200000 : ℝ) * (1 - _) ≤ cap
  rw [hfirst,hsecond,hrow]
  conv_lhs => arg 2; arg 2; arg 1; rw [hone]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ c, p.pmf c * selectorObjective (22847 / 200000) (1954 / 100000) 0
        (75199 / 100000) ((q₁ c).pmf 1) ((q₂ c).pmf 1) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold selectorObjective
      ring
    _ ≤ ∑ c, p.pmf c * cap := by
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hcap _ ?_ _ ?_) (p.nonneg c)
      · exact ⟨(q₁ c).nonneg 1, pmf_le_one _ _⟩
      · exact ⟨(q₂ c).nonneg 1, pmf_le_one _ _⟩
    _ = cap := by rw [← Finset.sum_mul, p.sum_one, one_mul]

open Classical in
theorem genie_step_bound {u k : ℕ} {cap : ℝ}
    (hcap : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) a b ≤ cap)
    (p : ProbDist (Fin u))
    (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 2))) (i : Fin k) :
    let J := strategyLaw randomSelector p P₁ P₂
    let L := J.map (stepHistory i)
    let f := fun l : StrategyHistory u i (Fin 2) (Fin 2) (Fin 2) => (stepInput i l).1
    let ctx := firstGenie (u := u) (Y := Fin 2) (A := Fin 2) (B := Fin 2) i
    let E := ∑ l, L.pmf l * shannonEntropy (dmcRow randomSelector (stepInput i l))
    (1954 / 100000 : ℝ) * projectedEntropy L f ctx +
      (75199 / 100000 : ℝ) * (projectedEntropy J (stepOutput i)
        (fun t => (f (stepHistory i t),ctx (stepHistory i t))) - E) +
      (22847 / 200000 : ℝ) * (1 - E) ≤ cap := by
  dsimp only
  let J := strategyLaw randomSelector p P₁ P₂
  let L := J.map (stepHistory i)
  let G := L.map (historyStrategies i)
  let F := fun (c : GenieContext u i (Fin 2) (Fin 2)) (s : MACFeedbackStrat k (Fin 2) (Fin 2)) => s i c.2.1
  obtain ⟨q₁,q₂,hq⟩ := genie_strategies_product randomSelector p P₁ P₂ i
  change ∀ c s t, G.pmf (c,s,t) = G.fst.pmf c * (q₁ c).pmf s * (q₂ c).pmf t at hq
  have hp (c a b) :
      (L.map (fun t => (firstGenie i t,(stepInput i t).1,(stepInput i t).2))).pmf (c,a,b) =
        G.fst.pmf c * ((q₁ c).map (F c)).pmf a * ((q₂ c).map (F c)).pmf b := by
    have he : (G.map (fun v => (v.1,F v.1 v.2.1,F v.1 v.2.2))) =
        L.map (fun t => (firstGenie i t,(stepInput i t).1,(stepInput i t).2)) := by
      simp only [G,map_comp_eq]
      rfl
    rw [← he]
    exact push_conditional_product G q₁ q₂ hq F F c a b
  have hl := selector_local_bound hcap L (firstGenie i) (fun t => (stepInput i t).1)
    (fun t => (stepInput i t).2) G.fst (fun c => (q₁ c).map (F c))
    (fun c => (q₂ c).map (F c)) hp
  dsimp only at hl
  have hfresh : J.map (fun t => (stepHistory i t, stepOutput i t)) =
      (dmcPrecomp randomSelector (fun t => ((stepInput i t).1, (stepInput i t).2))).joint L :=
    stepLaw_fresh randomSelector p P₁ P₂ i
  rw [← hfresh] at hl
  simp only [L, J, projectedEntropy_map, Function.comp_def] at hl ⊢
  exact hl

end InfoTheory.Solutions.MacWithFeedbackSupport
