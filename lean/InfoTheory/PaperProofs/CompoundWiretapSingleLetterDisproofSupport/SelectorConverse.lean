import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorModel
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel
import InfoTheory.Known.Certificates.GrayWynerLossy

/-! A block converse that charges one bit only when Bob's tag differs from Eve's. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof

open InfoTheory.Solutions.WiretapChannelCompoundSecrecy (selectorChannel pairCode coord bob)
open InfoTheory.Problems.WiretapChannelCompoundSecrecy
open InfoTheory.Known.Certificates.GrayWynerLossy (mutualInfo_add_condMutualInfo)
open InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
  (condDist condDist_pmf_of_ne_zero condEntropy_eq_sum_condDist)

private theorem entropy_cap_of_support_point {A : Type*} [Fintype A] (Q : ProbDist A)
    (a : A) (hQ : ∀ b ≠ a, Q.pmf b = 0) : shannonEntropy Q = 0 := by
  classical
  have h := Q.sum_one
  rw [Finset.sum_eq_single a (fun b _ hb => hQ b hb) (by simp)] at h
  unfold shannonEntropy
  rw [Finset.sum_eq_single a, h]
  · simp [negPLogP, log2]
  · intro b _ hb
    simp [hQ b hb, negPLogP]
  · simp

private theorem selector_payload_condEntropy (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (s : Fin 2)
    (hdet : ∀ b z, b ≠ z → P.pmf (b,s,z) = 0)
    (htag : (P.snd.map Prod.fst).pmf s = (1:ℝ)/2) :
    condEntropy P ≤ (1:ℝ)/2 := by
  classical
  rw [condEntropy_eq_sum_condDist]
  have hbound (c : Fin 2 × Fin 2) :
      P.snd.pmf c * shannonEntropy (condDist P c) ≤
        P.snd.pmf c * (if c.1 = s then 0 else 1) := by
    by_cases hp : P.snd.pmf c = 0
    · simp [hp]
    apply mul_le_mul_of_nonneg_left _ (P.snd.nonneg c)
    by_cases hc : c.1 = s
    · rw [if_pos hc]
      apply le_of_eq
      apply entropy_cap_of_support_point _ c.2
      intro b hb
      rw [condDist_pmf_of_ne_zero P hp]
      have hh := hdet b c.2 hb
      obtain ⟨j,z⟩ := c
      simp only at hc
      subst j
      simp [hh]
    · rw [if_neg hc]
      have h := shannonEntropy_le_log2_card (condDist P c)
      simpa [log2, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using h
  have hsum : (∑ c : Fin 2 × Fin 2, P.snd.pmf c * (if c.1 = s then 0 else 1)) =
      1 - (P.snd.map Prod.fst).pmf s := by
    unfold ProbDist.map
    conv_rhs => rw [← P.snd.sum_one, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : c.1 = s <;> simp [h]
  exact (Finset.sum_le_sum fun c _ => hbound c).trans
    (by rw [hsum,htag]; norm_num)

private theorem selector_fst_prod {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (Q : ProbDist B) : (P.prod Q).fst = P := by
  apply selector_dist_ext
  intro a
  change (∑ b, P.pmf a * Q.pmf b) = _
  rw [← Finset.mul_sum,Q.sum_one,mul_one]

private theorem selector_snd_prod {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (Q : ProbDist B) : (P.prod Q).snd = Q := by
  apply selector_dist_ext
  intro b
  change (∑ a, P.pmf a * Q.pmf b) = _
  rw [← Finset.sum_mul,P.sum_one,one_mul]

private theorem selector_mi_append_independent {A B C : Type*} [Fintype A] [Fintype B]
    [Fintype C] (P : ProbDist (A × B)) (W : ProbDist C) :
    mutualInfo ((P.prod W).map (fun t => (t.1.1,t.1.2,t.2))) = mutualInfo P := by
  let R := (P.prod W).map (fun t => (t.1.1,t.1.2,t.2))
  have hfst : R.fst = P.fst := by
    rw [← map_fst_eq_fst]
    unfold R
    rw [map_comp_eq]
    calc
      _ = ((P.prod W).map Prod.fst).map Prod.fst := by rw [map_comp_eq]; rfl
      _ = _ := by rw [map_fst_eq_fst (P.prod W),selector_fst_prod,map_fst_eq_fst]
  have hsnd : R.snd = P.snd.prod W := by
    unfold R
    rw [← map_snd_eq_snd,map_comp_eq]
    change (P.prod W).map (fun t => (t.1.2,id t.2)) = _
    rw [selector_prod_map,map_snd_eq_snd,selector_map_id]
  have hent : shannonEntropy R = shannonEntropy P + shannonEntropy W := by
    unfold R
    exact (shannonEntropy_map_equiv (Equiv.prodAssoc A B C) _).trans (shannonEntropy_prod P W)
  unfold mutualInfo
  rw [hfst,hsnd,hent,shannonEntropy_prod]
  ring

private theorem selector_condMutualInfo_le_payload {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (P : ProbDist D)
    (a : D → A) (b : D → B) (c : D → C) :
    condMutualInfo (P.map (fun t => (a t,b t,c t))) ≤
      condEntropy (P.map (fun t => (b t,c t))) := by
  let R := P.map (fun t => (b t,a t,c t))
  have hn : 0 ≤ condEntropy R := condEntropy_nonneg R
  have hEq : shannonEntropy R = shannonEntropy (P.map (fun t => (a t,b t,c t))) := by
    let e : (A × B × C) ≃ (B × A × C) :=
      (Equiv.prodAssoc A B C).symm.trans (((Equiv.prodComm A B).prodCongr
        (Equiv.refl C)).trans (Equiv.prodAssoc B A C))
    rw [← shannonEntropy_map_equiv e (P.map (fun t => (a t,b t,c t))),map_comp_eq]
    rfl
  unfold condEntropy at hn ⊢
  rw [hEq, ← map_snd_eq_snd, map_comp_eq] at hn
  change 0 ≤ shannonEntropy (P.map (fun t => (a t,b t,c t))) -
    shannonEntropy (P.map (fun t => (a t,c t))) at hn
  unfold condMutualInfo
  simp only [← map_snd_eq_snd, map_comp_eq, Function.comp_apply]
  change shannonEntropy (P.map (fun t => (a t,c t))) +
      shannonEntropy (P.map (fun t => (b t,c t))) -
      shannonEntropy (P.map (fun t => (a t,b t,c t))) -
      shannonEntropy (P.map c) ≤
    shannonEntropy (P.map (fun t => (b t,c t))) - shannonEntropy (P.map c)
  linarith only [hn]

private theorem selector_payload_bound {n : ℕ} {V : Type*} [Fintype V]
    (P : ProbDist (V × (Fin n → Fin 4))) (s : Fin 2) :
    let Q := P.prod (ProbDist.uniform : ProbDist (Fin n → Fin 2))
    condEntropy (Q.map (fun t => ((fun i => coord (t.1.2 i) (t.2 i)),
      (t.2, fun i => coord (t.1.2 i) s)))) ≤ (n:ℝ)/2 := by
  dsimp only
  let U : ProbDist (Fin n → Fin 2) := ProbDist.uniform
  let Q := P.prod U
  let a (t : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) (i : Fin n) := coord (t.1.2 i) (t.2 i)
  let z (t : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) (i : Fin n) := coord (t.1.2 i) s
  let f (t : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) := (t.2,z t)
  change condEntropy (Q.map (fun t => (a t,f t))) ≤ _
  refine (condEntropy_pi_le_sum n _).trans ?_
  have h (i : Fin n) : condEntropy ((Q.map (fun t => (a t,f t))).map
      (fun xy => (xy.1 i,xy.2))) ≤ (1:ℝ)/2 := by
    let T := Q.map (fun t => (a t i,t.2 i,z t i))
    have hlep := condEntropy_le_map_right ((Q.map (fun t => (a t,f t))).map
        (fun xy => (xy.1 i,xy.2))) (fun p => (p.1 i,p.2 i))
    rw [map_comp_eq,map_comp_eq] at hlep
    change condEntropy (Q.map (fun t => (a t i,f t))) ≤ condEntropy T at hlep
    rw [map_comp_eq]
    change condEntropy (Q.map (fun t => (a t i,f t))) ≤ _
    refine hlep.trans (selector_payload_condEntropy T s ?_ ?_)
    · intro b e hb
      classical
      unfold T
      simp only [ProbDist.map]
      apply Finset.sum_eq_zero
      intro t _
      have ht : (a t i,t.2 i,z t i) ≠ (b,s,e) := by
        intro he
        have hy : t.2 i = s := congrArg (fun p : Fin 2 × Fin 2 × Fin 2 => p.2.1) he
        have hz : z t i = e := congrArg (fun p : Fin 2 × Fin 2 × Fin 2 => p.2.2) he
        have ha : a t i = b := congrArg Prod.fst he
        unfold a at ha
        rw [hy] at ha
        exact hb (ha.symm.trans hz)
      exact if_neg ht
    · unfold T
      rw [← map_snd_eq_snd,map_comp_eq,map_comp_eq]
      change (Q.map (fun t => t.2 i)).pmf s = _
      rw [← show (Q.map Prod.snd).map (fun t => t i) =
          Q.map (fun t => t.2 i) by rw [map_comp_eq]; rfl,
        map_snd_eq_snd,selector_snd_prod,selector_uniform_tag]
      rfl
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring)

/-- The mutual information difference in each fixed state is at most half
a bit per use for every finite prefix and every block input distribution. -/
theorem selector_trial_score_le {n : ℕ} {V : Type*} [Fintype V]
    (P : ProbDist (V × (Fin n → Fin 4))) (s : Fin 2) :
    let T := selectorTrial P s
    mutualInfo (T.map (fun t => (t.1,fun i => (t.2.2 i).1))) -
      mutualInfo (T.map (fun t => (t.1,fun i => (t.2.2 i).2))) ≤ (n:ℝ)/2 := by
  let U : ProbDist (Fin n → Fin 2) := ProbDist.uniform
  let Q := P.prod U
  let v (t : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) := t.1.1
  let a (t : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) (i : Fin n) := coord (t.1.2 i) (t.2 i)
  let z (t : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) (i : Fin n) := coord (t.1.2 i) s
  let f (t : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) := (z t,t.2)
  let obs (t : (V × (Fin n → Fin 4)) × (Fin n → Fin 2)) (i : Fin n) := bob (t.1.2 i) (t.2 i)
  let π (q : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) (i : Fin n) :=
    pairCode (q.2.2 i,q.1 i)
  have hObs : Q.map (fun t => (v t,obs t)) = (Q.map (fun t => (v t,a t,f t))).map (Prod.map id π) := by
    rw [map_comp_eq]
    rfl
  have hmiObs := mutualInfo_map_right_le (Q.map (fun t => (v t,a t,f t))) π
  change mutualInfo ((Q.map (fun t => (v t,a t,f t))).map (Prod.map id π)) ≤ _ at hmiObs
  rw [← hObs] at hmiObs
  have hZd : Q.map (fun t => (v t,z t)) = P.map (fun t => (t.1,fun i => coord (t.2 i) s)) := by
    rw [← show (Q.map Prod.fst).map (fun t => (t.1,fun i => coord (t.2 i) s)) =
        Q.map (fun t => (v t,z t)) by rw [map_comp_eq]; rfl,map_fst_eq_fst,selector_fst_prod]
  have hInd : mutualInfo (Q.map (fun t => (v t,f t))) = mutualInfo (Q.map (fun t => (v t,z t))) := by
    unfold f
    let A := P.map (fun t => (t.1,fun i => coord (t.2 i) s))
    have hJ : Q.map (fun t => (v t,z t,t.2)) = (A.prod U).map (fun t => (t.1.1,t.1.2,t.2)) := by
      rw [← selector_map_id U,← selector_prod_map,map_comp_eq]
      rfl
    rw [hJ,hZd,selector_mi_append_independent]
  have hchain := mutualInfo_add_condMutualInfo Q v f a
  rw [hInd] at hchain
  have hcmi := selector_condMutualInfo_le_payload Q v a f
  have hrelabel : condEntropy (Q.map (fun t => (a t,f t))) =
      condEntropy (Q.map (fun t => (a t,t.2,z t))) := by
    let e := (Equiv.refl (Fin n → Fin 2)).prodCongr (Equiv.prodComm (Fin n → Fin 2) (Fin n → Fin 2))
    have hm : (Q.map (fun t => (a t,f t))).map e = Q.map (fun t => (a t,t.2,z t)) := by
      rw [map_comp_eq]; rfl
    unfold condEntropy
    have hE := shannonEntropy_map_equiv e (Q.map (fun t => (a t,f t)))
    rw [hm] at hE
    have hS := shannonEntropy_map_equiv (Equiv.prodComm (Fin n → Fin 2) (Fin n → Fin 2))
      (Q.map f)
    rw [map_comp_eq] at hS
    rw [hE, ← map_snd_eq_snd, ← map_snd_eq_snd, map_comp_eq, map_comp_eq]
    congr 1
    exact hS.symm
  rw [hrelabel] at hcmi
  have hb := selector_payload_bound P s
  change condEntropy (Q.map (fun t => (a t,t.2,z t))) ≤ _ at hb
  dsimp only [selectorTrial]
  rw [map_comp_eq,map_comp_eq]
  change mutualInfo (Q.map (fun t => (v t,obs t))) - mutualInfo (Q.map (fun t => (v t,z t))) ≤ _
  linarith only [hmiObs,hchain,hcmi,hb]

/-- The regularized selector secrecy capacity is at most one half bit/use. -/
theorem selector_capacity_upper : compoundSecrecyCapacity selectorChannel ≤ (1:ℝ)/2 := by
  unfold compoundSecrecyCapacity
  refine Real.sSup_le (fun r hr => ?_) (by norm_num)
  obtain ⟨n,hn,rfl⟩ := hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  unfold compoundWiretapRateN
  refine Real.sSup_le (fun a ha => ?_) (by positivity)
  obtain ⟨kV,P,J,hJ,rfl⟩ := ha
  have hJT (s : Fin 2) : J s = selectorTrial P s := by
    exact selector_dist_ext fun t => (hJ s t).trans (selectorTrial_pmf P s t).symm
  simp only [hJT]
  let a (s : Fin 2) := mutualInfo ((selectorTrial P s).map (fun t => (t.1,fun i => (t.2.2 i).1)))
  let b (s : Fin 2) := mutualInfo ((selectorTrial P s).map (fun t => (t.1,fun i => (t.2.2 i).2)))
  have hlo : sInf {x | ∃ s : Fin 2, x = a s} ≤ a 0 :=
    csInf_le ⟨0,fun x ⟨s,hx⟩ => hx ▸ mutualInfo_nonneg _⟩ ⟨0,rfl⟩
  have hhi : b 0 ≤ sSup {x | ∃ s : Fin 2, x = b s} :=
    le_csSup ⟨log2 (Fintype.card (Fin n → Fin 2)),fun x ⟨s,hx⟩ => hx ▸
      (mutualInfo_le_entropy_snd _).trans (shannonEntropy_le_log2_card _)⟩ ⟨0,rfl⟩
  have h := selector_trial_score_le P 0
  change a 0 - b 0 ≤ (n:ℝ)/2 at h
  change sInf {x | ∃ s : Fin 2, x = a s} - sSup {x | ∃ s : Fin 2, x = b s} ≤ 1/2*(n:ℝ)
  linarith only [hlo,hhi,h]

end InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof
