import InfoTheory.Solutions.MacWithFeedbackSupport.GenieLocalInformation

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)
open Bridge (dmcPrecomp dmcRow zipEquiv)

private abbrev K := Fin 2
private abbrev Sample (u k : ℕ) := StrategySample u k K K K
private abbrev History (u : ℕ) {k : ℕ} (i : Fin k) := StrategyHistory u i K K K

private def words {u k : ℕ} (q : Sample u k) : Fin k → K × K :=
  fun j => (q.2.2.2 j,strategyInputPath q.2.1 q.2.2.2 j)

private def pastWords {u k : ℕ} (i : Fin k) (l : History u i) : Fin i.val → K × K :=
  fun j => (l.2.2.2 j,strategyInputPath (strategyPrefix i.isLt.le l.2.1) l.2.2.2 j)

private theorem step_fresh_entropy {u k : ℕ} (p : ProbDist (Fin u))
    (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k K K)) (i : Fin k)
    {C : Type*} [Fintype C] (c : History u i → C) (a : C → K × K)
    (h : ∀ q, a (c q) = stepInput i q) :
    let J := strategyLaw randomSelector p P₁ P₂
    projectedEntropy J (stepOutput i) (c ∘ stepHistory i) =
      ∑ l, (J.map (stepHistory i)).pmf l *
        shannonEntropy (dmcRow randomSelector (stepInput i l)) := by
  dsimp only
  have hr := projectedEntropy_fresh ((strategyLaw randomSelector p P₁ P₂).map (stepHistory i))
    randomSelector (stepInput i) c a h
  rw [← stepLaw_fresh randomSelector p P₁ P₂ i] at hr
  simpa only [projectedEntropy_map,Function.comp_def] using hr

private theorem selector_output_entropy_le {u k : ℕ} (J : ProbDist (Sample u k)) :
    shannonEntropy (J.map fun t => t.2.2.2) ≤ (k : ℝ) := by
  refine (Bridge.shannonEntropy_le_log2_card _).trans_eq ?_
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,log2,Real.log_pow]
  field_simp [ne_of_gt (Real.log_pos one_lt_two)]

set_option maxHeartbeats 1500000 in
open Classical in
/-- One direction of the strategy-level genie bound, before interchanging users. -/
private theorem selector_genie_direction {u k : ℕ} {cap : ℝ}
    (hcap : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) a b ≤ cap)
    (hk : 0 < k) (p : ProbDist (Fin u))
    (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k K K)) (r₁ r₂ : ℝ)
    (h₁ : (k : ℝ) * r₁ ≤ firstPrivate (strategyChannel randomSelector k) p P₁ P₂)
    (h₂ : (k : ℝ) * r₂ ≤ secondPrivate (strategyChannel randomSelector k) p P₁ P₂)
    (h₁₂ : (k : ℝ) * (r₁ + r₂) ≤ mutualInfo
      ((strategyChannel randomSelector k).joint (macInputMixture p P₁ P₂))) :
    (1954 / 100000 : ℝ) * r₁ + (75199 / 100000 : ℝ) * r₂ +
      (22847 / 200000 : ℝ) * (r₁ + r₂) ≤ cap := by
  let J := strategyLaw randomSelector p P₁ P₂
  let L (i : Fin k) := J.map (stepHistory i)
  let E (i : Fin k) := ∑ l, (L i).pmf l * shannonEntropy (dmcRow randomSelector (stepInput i l))
  let H (i : Fin k) := projectedEntropy (L i) (fun l => (stepInput i l).1) (firstGenie i)
  let H' (i : Fin k) := projectedEntropy J (stepOutput i)
    (fun t => ((stepInput i (stepHistory i t)).1,firstGenie i (stepHistory i t)))
  let y : Sample u k → (Fin k → K) := fun q => q.2.2.2
  let s : Sample u k → MACFeedbackStrat k K K := fun q => q.2.1
  let t : Sample u k → MACFeedbackStrat k K K := fun q => q.2.2.1
  let z : Sample u k → Fin u := Prod.fst
  have hden₁ : projectedEntropy J y (fun q => (s q,t q,z q)) = ∑ i, E i := by
    rw [projectedEntropy_vector]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact step_fresh_entropy p P₁ P₂ i
      (fun l => (l.2.2.2,l.2.1,l.2.2.1,l.1))
      (fun (c : (Fin i.val → K) × MACFeedbackStrat k K K × MACFeedbackStrat k K K × Fin u) =>
        (c.2.1 i c.1,c.2.2.1 i c.1)) (fun _ => rfl)
  have hden₂ : projectedEntropy J y (fun q => (t q,s q,z q)) = ∑ i, E i := by
    rw [projectedEntropy_vector]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact step_fresh_entropy p P₁ P₂ i
      (fun l => (l.2.2.2,l.2.2.1,l.2.1,l.1))
      (fun (c : (Fin i.val → K) × MACFeedbackStrat k K K × MACFeedbackStrat k K K × Fin u) =>
        (c.2.2.1 i c.1,c.2.1 i c.1)) (fun _ => rfl)
  have hden₁₂ : projectedEntropy J y (fun q => (s q,t q)) = ∑ i, E i := by
    rw [projectedEntropy_vector]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact step_fresh_entropy p P₁ P₂ i
      (fun l => (l.2.2.2,l.2.1,l.2.2.1))
      (fun (c : (Fin i.val → K) × MACFeedbackStrat k K K × MACFeedbackStrat k K K) =>
        (c.2.1 i c.1,c.2.2 i c.1)) (fun _ => rfl)
  have hn₁ : projectedEntropy J y (fun q => (t q,z q)) ≤ ∑ i, (H i + E i) := by
    let X : Sample u k → (Fin k → K) := fun q => strategyInputPath (s q) (y q)
    have hz := projectedEntropy_relabel_value J (fun q => (y q,X q))
      (fun q => (t q,z q)) (zipEquiv K K k)
    change projectedEntropy J (words (u := u) (k := k)) (fun q => (t q,z q)) = _ at hz
    have hx := projectedEntropy_chain J X y (fun q => (t q,z q))
    -- The paired-word entropy is no smaller than the entropy of the output word.
    have hle : projectedEntropy J y (fun q => (t q,z q)) ≤
        projectedEntropy J (words (u := u) (k := k)) (fun q => (t q,z q)) := by
      have hswap := projectedEntropy_relabel_value J (fun q => (X q,y q))
        (fun q => (t q,z q)) (Equiv.prodComm _ _)
      change projectedEntropy J (fun q => (y q,X q)) (fun q => (t q,z q)) = _ at hswap
      rw [hz,hswap,hx]
      exact le_add_of_nonneg_left (projectedEntropy_nonneg _ _ _)
    refine hle.trans ?_
    rw [projectedEntropy_vector]
    apply Finset.sum_le_sum
    intro i _
    let c : History u i → (Fin i.val → K × K) × MACFeedbackStrat k K K × Fin u :=
      fun l => (pastWords i l,l.2.2.1,l.1)
    let g : Sample u k → (Fin i.val → K × K) × MACFeedbackStrat k K K × Fin u :=
      c ∘ stepHistory i
    change projectedEntropy J (fun q => (stepOutput i q,(stepInput i (stepHistory i q)).1)) g ≤ _
    rw [projectedEntropy_chain]
    have hyE : projectedEntropy J (stepOutput i) (fun q => ((stepInput i (stepHistory i q)).1,g q)) =
        E i :=
      step_fresh_entropy p P₁ P₂ i (fun l => ((stepInput i l).1,c l))
        (fun v => (v.1,v.2.2.1 i (fun j => (v.2.1 j).1))) (fun _ => rfl)
    rw [hyE, add_comm (E i)]
    refine add_le_add ?_ le_rfl
    have hh := projectedEntropy_restrict J (fun q => (stepInput i (stepHistory i q)).1) g
      (fun c => (c.2.2,fun j => (c.1 j).1,fun j => (c.1 j).2))
    dsimp only [H,L]
    rw [projectedEntropy_map]
    exact hh
  have hn₂ : projectedEntropy J y (fun q => (s q,z q)) ≤ ∑ i, H' i := by
    rw [projectedEntropy_vector]
    apply Finset.sum_le_sum
    intro i _
    let f : (Fin i.val → K) × MACFeedbackStrat k K K × Fin u → K × GenieContext u i K K :=
      fun c => (c.2.1 i c.1,(c.2.2,c.1,strategyInputPath (strategyPrefix i.isLt.le c.2.1) c.1))
    exact projectedEntropy_restrict J (stepOutput i) (fun q => (blockPrefix (y q) i,s q,z q)) f
  have hd₁ := strategyLaw_firstPrivate_eq randomSelector p P₁ P₂
  have hd₂ := strategyLaw_secondPrivate_eq randomSelector p P₁ P₂
  change condMutualInfo (J.map fun q => (s q,y q,(t q,z q))) = _ at hd₁
  change condMutualInfo (J.map fun q => (t q,y q,(s q,z q))) = _ at hd₂
  rw [projectedEntropy_condInfo,hden₁] at hd₁
  rw [projectedEntropy_condInfo,hden₂] at hd₂
  have hJ := strategyLaw_joint_eq randomSelector p P₁ P₂
  change J.map (fun q => ((s q,t q),y q)) = _ at hJ
  have hsum₁ : (k : ℝ) * r₁ ≤ ∑ i, H i := by
    have hh := h₁.trans_eq hd₁.symm
    rw [Finset.sum_add_distrib] at hn₁
    linarith only [hh,hn₁]
  have hsum₂ : (k : ℝ) * r₂ ≤ ∑ i, (H' i - E i) := by
    rw [Finset.sum_sub_distrib]
    exact (h₂.trans_eq hd₂.symm).trans (sub_le_sub_right hn₂ _)
  have hsum₁₂ : (k : ℝ) * (r₁ + r₂) ≤ ∑ i, (1 - E i) := by
    rw [← hJ,projectedEntropy_mutualInfo,hden₁₂] at h₁₂
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact h₁₂.trans (sub_le_sub_right (selector_output_entropy_le J) _)
  have hlocal (i : Fin k) : (1954 / 100000 : ℝ) * H i +
      (75199 / 100000 : ℝ) * (H' i - E i) + (22847 / 200000 : ℝ) * (1 - E i) ≤ cap :=
    genie_step_bound hcap p P₁ P₂ i
  have ht := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin k) _ => hlocal i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ht
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine le_of_mul_le_mul_left ?_ hk'
  nlinarith only [ht, mul_le_mul_of_nonneg_left hsum₁ (by norm_num : 0 ≤ (1954/100000:ℝ)),
    mul_le_mul_of_nonneg_left hsum₂ (by norm_num : 0 ≤ (75199/100000:ℝ)),
    mul_le_mul_of_nonneg_left hsum₁₂ (by norm_num : 0 ≤ (22847/200000:ℝ))]

end InfoTheory.Solutions.MacWithFeedbackSupport

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Problems.MacWithFeedback (MACFeedbackStrat)
open Bridge (dmcPrecomp dmcPrecomp_mutualInfo_eq)

private theorem selector_strategy_swap {k : ℕ} (s t : MACFeedbackStrat k (Fin 2) (Fin 2))
    (y : Fin k → Fin 2) :
    (strategyChannel randomSelector k).trans (s,t) y =
      (strategyChannel randomSelector k).trans (t,s) y := by
  change strategyLikelihood randomSelector (s,t) y = strategyLikelihood randomSelector (t,s) y
  unfold strategyLikelihood
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [randomSelector_trans, selectorCount, Nat.add_comm]

private theorem selector_private_swap {u k : ℕ} (p : ProbDist (Fin u))
    (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 2))) :
    firstPrivate (strategyChannel randomSelector k) p P₁ P₂ =
      secondPrivate (strategyChannel randomSelector k) p P₂ P₁ := by
  unfold firstPrivate secondPrivate
  refine Finset.sum_congr rfl fun c _ => congrArg (p.pmf c * ·) ?_
  refine Finset.sum_congr rfl fun t _ => congrArg ((P₂ c).pmf t * ·) ?_
  have hs : dmcPrecomp (strategyChannel randomSelector k) (fun s => (s,t)) =
      dmcPrecomp (strategyChannel randomSelector k) (fun s => (t,s)) := by
    unfold dmcPrecomp
    congr 1
    funext s y
    exact selector_strategy_swap s t y
  rw [hs]

open Classical in
private theorem selector_joint_swap {u k : ℕ} (p : ProbDist (Fin u))
    (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 2))) :
    mutualInfo ((strategyChannel randomSelector k).joint (macInputMixture p P₁ P₂)) =
      mutualInfo ((strategyChannel randomSelector k).joint (macInputMixture p P₂ P₁)) := by
  let W := strategyChannel randomSelector k
  have hch : dmcPrecomp W Prod.swap = W := by
    unfold dmcPrecomp
    congr 1
    funext x y
    exact selector_strategy_swap x.2 x.1 y
  have hP : (macInputMixture p P₁ P₂).map Prod.swap = macInputMixture p P₂ P₁ := by
    apply Known.Operational.probDist_eq_of_pmf
    rintro ⟨s,t⟩
    simp only [ProbDist.map,Prod.swap,Prod.mk.injEq,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single s]
      · simp only [and_self,ite_true,macInputMixture]
        exact Finset.sum_congr rfl fun x _ => by ring
      · intro s' _ h
        simp [h]
      · simp
    · intro t' _ h
      simp [h]
    · simp
  change mutualInfo (W.joint (macInputMixture p P₁ P₂)) = _
  calc
    _ = mutualInfo ((dmcPrecomp W Prod.swap).joint (macInputMixture p P₁ P₂)) := by
      rw [hch]
    _ = _ := by rw [dmcPrecomp_mutualInfo_eq,hP]

theorem selector_strategy_cuts_sum_le {u k : ℕ} {cap : ℝ}
    (hcap : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) a b ≤ cap)
    (hk : 0 < k) (p : ProbDist (Fin u))
    (P₁ P₂ : Fin u → ProbDist (MACFeedbackStrat k (Fin 2) (Fin 2))) (r₁ r₂ : ℝ)
    (h₁ : (k : ℝ) * r₁ ≤ firstPrivate (strategyChannel randomSelector k) p P₁ P₂)
    (h₂ : (k : ℝ) * r₂ ≤ secondPrivate (strategyChannel randomSelector k) p P₁ P₂)
    (h₁₂ : (k : ℝ) * (r₁ + r₂) ≤ mutualInfo
      ((strategyChannel randomSelector k).joint (macInputMixture p P₁ P₂))) :
    r₁ + r₂ ≤ 2 * cap := by
  have ha := selector_genie_direction hcap hk p P₁ P₂ r₁ r₂ h₁ h₂ h₁₂
  have hb := selector_genie_direction hcap hk p P₂ P₁ r₂ r₁
    (h₂.trans_eq (selector_private_swap p P₂ P₁).symm)
    (h₁.trans_eq (selector_private_swap p P₁ P₂))
    (by rw [add_comm r₂, ← selector_joint_swap p P₁ P₂]; exact h₁₂)
  linarith only [ha,hb]

end InfoTheory.Solutions.MacWithFeedbackSupport
