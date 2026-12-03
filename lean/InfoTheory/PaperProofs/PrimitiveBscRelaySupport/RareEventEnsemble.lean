import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventLimits
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SuperLetterCf

/-! Averaging over the codebook and selection of a deterministic threshold relay. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known Filter
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (probDist_ext)
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

section FiniteFamily

variable {C Ω A J Y : Type} [Fintype C] [Fintype Ω] [Fintype A] [Fintype J] [Fintype Y]

def familyChannel (P : C → ProbDist Ω) : DMC C Ω where
  trans c x := (P c).pmf x
  nonneg c := (P c).nonneg
  sum_one c := (P c).sum_one

theorem family_joint_map (pC : ProbDist C) (P : C → ProbDist Ω)
    (f : C → Ω → A) :
    ((familyChannel P).joint pC).map (fun x => (x.1, f x.1 x.2)) =
      (familyChannel (fun c => (P c).map (f c))).joint pC := by
  classical
  apply probDist_ext
  rintro ⟨c,a⟩
  simp only [ProbDist.map, DMC.joint, familyChannel, Prod.mk.injEq, Fintype.sum_prod_type]
  have hs (b : C) :
      (∑ x, if b = c ∧ f b x = a then pC.pmf b * (P b).pmf x else 0) =
        if b = c then pC.pmf b * ∑ x, if f b x = a then (P b).pmf x else 0 else 0 := by
    by_cases h : b = c
    · simp [h, Finset.mul_sum, mul_ite]
    · simp [h]
  simp_rw [hs]
  simp

private theorem family_joint_kept_entropy (pC : ProbDist C) (P : C → ProbDist Ω)
    (f : C → Ω → A) :
    shannonEntropy (((familyChannel P).joint pC).map (fun x => (x.1, f x.1 x.2))) =
      shannonEntropy pC + ∑ c, pC.pmf c * shannonEntropy ((P c).map (f c)) := by
  rw [family_joint_map, dmc_joint_shannonEntropy]
  rfl

private theorem family_conditionalEntropy (pC : ProbDist C) (P : C → ProbDist Ω)
    (u : C → Ω → A) (y : C → Ω → Y) :
    relayConditionalEntropy ((familyChannel P).joint pC) (fun t => u t.1 t.2)
      (fun t => (y t.1 t.2,t.1)) =
      ∑ c, pC.pmf c * relayConditionalEntropy (P c) (u c) (y c) := by
  let Q := (familyChannel P).joint pC
  let f (t : C × Ω) := (t.1,(u t.1 t.2,y t.1 t.2))
  let e := (Equiv.prodComm C (A × Y)).trans (Equiv.prodAssoc A Y C)
  let g (t : C × Ω) := (t.1,y t.1 t.2)
  let d := Equiv.prodComm C Y
  unfold relayConditionalEntropy
  change shannonEntropy (Q.map (e ∘ f))-shannonEntropy (Q.map (d ∘ g)) = _
  rw [H_map_relabel Q f e, H_map_relabel Q g d,
    family_joint_kept_entropy pC P (fun c x => (u c x,y c x)),
    family_joint_kept_entropy pC P y]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

private theorem family_conditionalMutualInfo (pC : ProbDist C) (P : C → ProbDist Ω)
    (u : C → Ω → A) (j : C → Ω → J) (y : C → Ω → Y) :
    condMutualInfo (((familyChannel P).joint pC).map
      (fun t => (u t.1 t.2,j t.1 t.2,y t.1 t.2,t.1))) =
      ∑ c, pC.pmf c * condMutualInfo ((P c).map (fun x => (u c x,j c x,y c x))) := by
  let Q := (familyChannel P).joint pC
  let s (x : C × Ω) := j x.1 x.2
  let g (x : C × Ω) := (y x.1 x.2,x.1)
  let v (x : C × Ω) := u x.1 x.2
  change condMutualInfo (Q.map (fun x => (v x,s x,g x))) = _
  rw [relayConditionalMI_eq_difference Q v s g,
    family_conditionalEntropy pC P u y]
  let e := Equiv.prodAssoc J Y C
  have hrel : relayConditionalEntropy Q v (fun x => (s x,g x)) =
      relayConditionalEntropy Q v (fun x => ((s x,y x.1 x.2),x.1)) := by
    let q (x : C × Ω) := ((s x,y x.1 x.2),x.1)
    let f (x : C × Ω) := (v x,q x)
    let E := (Equiv.refl A).prodCongr e
    unfold relayConditionalEntropy
    change shannonEntropy (Q.map (E ∘ f)) - shannonEntropy (Q.map (e ∘ q)) = _
    rw [H_map_relabel Q f E, H_map_relabel Q q e]
  rw [hrel, family_conditionalEntropy pC P u (fun c x => (j c x,y c x))]
  simp_rw [relayConditionalMI_eq_difference, mul_sub]
  rw [Finset.sum_sub_distrib]

private theorem relay_map_equiv_pmf {B : Type} [Fintype B]
    (P : ProbDist A) (e : A ≃ B) (b : B) : (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ hne
    have : e a ≠ b := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
    simp [this]
  · simp

end FiniteFamily

/-- The fixed-codebook law of the uniform label and the two block observations. -/
noncomputable def relayCodebookBlockLaw {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M : ℕ} [Nonempty (Fin M)] (C : RelayCodebook n M) :
    ProbDist (Fin M × RelayWord n × RelayWord n) :=
  let W := primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) n
  (dmcPrecomp W C).joint ProbDist.uniform

theorem symmetric_bsc_block_trans {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) {n : ℕ}
    (x y z : RelayWord n) :
    (primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) n).trans x (y,z) =
      ((bsc p hp.le (by linarith)).power n).trans x y *
      ((bsc p hp.le (by linarith)).power n).trans x z := by
  change (∏ i : Fin n, (if x i = y i then 1-p else p)*(if x i = z i then 1-p else p)) =
    (∏ i : Fin n, if x i = y i then 1-p else p)*(∏ i : Fin n, if x i = z i then 1-p else p)
  exact Finset.prod_mul_distrib

private def relayCodebookEquiv (n M : ℕ) :
    RelayCodebook n M × (Fin M × RelayWord n × RelayWord n) ≃ RelayTrial n M where
  toFun t := (((t.2.1,t.1),t.2.2.1),t.2.2.2)
  invFun t := (t.1.1.2,(t.1.1.1,t.1.2,t.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bscOrdinaryTrial_eq_family {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M : ℕ) [Nonempty (Fin M)] :
    bscOrdinaryTrial hp hp' n M =
      (((familyChannel (relayCodebookBlockLaw hp hp')).joint
        (iidDist ProbDist.uniform M)).map (relayCodebookEquiv n M)) := by
  apply probDist_ext
  rintro ⟨⟨⟨m,C⟩,y⟩,z⟩
  rw [relay_map_equiv_pmf]
  change ProbDist.uniform.pmf m * (iidDist ProbDist.uniform M).pmf C *
      ((bsc p hp.le (by linarith)).power n).trans (C m) y *
      ((bsc p hp.le (by linarith)).power n).trans (C m) z =
    (iidDist ProbDist.uniform M).pmf C *
      (ProbDist.uniform.pmf m *
        (primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) n).trans (C m) (y,z))
  rw [symmetric_bsc_block_trans hp hp']
  ring

/-- Per-codebook information gain from the relay, conditioned on the
destination output. -/
noncomputable def bscCodebookGain {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M : ℕ} [Nonempty (Fin M)] (w : ℕ) (C : RelayCodebook n M) : ℝ :=
  condMutualInfo ((relayCodebookBlockLaw hp hp' C).map
    (fun x => (x.1,thresholdErasureDecoder C w x.2.2,x.2.1)))

/-- Per-codebook threshold relay entropy conditioned on the destination. -/
noncomputable def bscCodebookCost {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M : ℕ} [Nonempty (Fin M)] (w : ℕ) (C : RelayCodebook n M) : ℝ :=
  relayConditionalEntropy (relayCodebookBlockLaw hp hp' C)
    (fun x => thresholdErasureDecoder C w x.2.2) (fun x => x.2.1)

set_option maxHeartbeats 1000000 in
/-- Both actual ensemble quantities are exactly expectations of the
fixed-codebook information gain and cost. -/
theorem bscEnsemble_eq_codebook_average {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M w : ℕ) [Nonempty (Fin M)] :
    bscEnsembleGain hp hp' n M w =
      ∑ C : RelayCodebook n M, (iidDist ProbDist.uniform M).pmf C * bscCodebookGain hp hp' w C ∧
    bscEnsembleCost hp hp' n M w =
      ∑ C : RelayCodebook n M, (iidDist ProbDist.uniform M).pmf C * bscCodebookCost hp hp' w C := by
  constructor
  · unfold bscEnsembleGain
    rw [bscOrdinaryTrial_eq_family, map_comp_eq]
    unfold bscCodebookGain
    exact family_conditionalMutualInfo (iidDist ProbDist.uniform M) (relayCodebookBlockLaw hp hp')
      (fun _ x => x.1) (fun C x => thresholdErasureDecoder C w x.2.2) (fun _ x => x.2.1)
  · let Q : ProbDist (RelayCodebook n M × (Fin M × RelayWord n × RelayWord n)) :=
      (familyChannel (relayCodebookBlockLaw hp hp')).joint (iidDist ProbDist.uniform M)
    let j (x : RelayCodebook n M × (Fin M × RelayWord n × RelayWord n)) :=
      thresholdErasureDecoder x.1 w x.2.2.2
    let d (x : RelayCodebook n M × (Fin M × RelayWord n × RelayWord n)) := (x.2.2.1,x.1)
    have hJ : (bscOrdinaryTrial hp hp' n M).map (fun x =>
        (relayTrialDecision w x, relayTrialSide x)) = Q.map (fun x => (j x,d x)) := by
      rw [bscOrdinaryTrial_eq_family, map_comp_eq]
      rfl
    have hD : (bscOrdinaryTrial hp hp' n M).map relayTrialSide = Q.map d := by
      rw [bscOrdinaryTrial_eq_family, map_comp_eq]
      rfl
    unfold bscEnsembleCost relayConditionalEntropy
    rw [hJ,hD]
    exact family_conditionalEntropy (iidDist ProbDist.uniform M) (relayCodebookBlockLaw hp hp')
      (fun C x => thresholdErasureDecoder C w x.2.2) (fun _ x => x.2.1)

/-- The divergence of the destination output of one codebook from the uniform
law on its block alphabet. -/
noncomputable def bscCodebookOutputKL {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M : ℕ} [Nonempty (Fin M)] (C : RelayCodebook n M) : ℝ :=
  let W := (bsc p hp.le (by linarith)).power n
  klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd ProbDist.uniform

/-- The fixed-codebook difference between gain and the sum of relative
entropy and the weighted pipe cost. -/
noncomputable def bscCodebookScore {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M : ℕ} [Nonempty (Fin M)] (w : ℕ) (slope : ℝ) (C : RelayCodebook n M) : ℝ :=
  bscCodebookGain hp hp' w C - bscCodebookOutputKL hp hp' C -
    slope*bscCodebookCost hp hp' w C

private theorem bscEnsemble_score_eq {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M w : ℕ) [Nonempty (Fin M)] (slope : ℝ) :
    bscEnsembleGain hp hp' n M w - bscCodebookMeanOutputKL hp hp' n M -
      slope*bscEnsembleCost hp hp' n M w =
    ∑ C : RelayCodebook n M, (iidDist ProbDist.uniform M).pmf C *
      bscCodebookScore hp hp' w slope C := by
  rw [(bscEnsemble_eq_codebook_average hp hp' n M w).1,
      (bscEnsemble_eq_codebook_average hp hp' n M w).2]
  unfold bscCodebookScore bscCodebookMeanOutputKL bscCodebookOutputKL
  have hm (C : RelayCodebook n M) :
      slope*((iidDist ProbDist.uniform M).pmf C * bscCodebookCost hp hp' w C) =
        (iidDist ProbDist.uniform M).pmf C * (slope*bscCodebookCost hp hp' w C) := by ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, hm]

/-- A deterministic threshold relay has strictly positive rare-event score
at every nonnegative slope below the limiting gain-to-cost comparison.
The selected codebook has a test alphabet fitting the super-letter bound. -/
theorem exists_bscCodebook_positive_score {p t slope : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (ht : 0 < t) (ht' : t < p)
    (htail : p^2/(p^2+(1-p)^2) < t) (hslope : 0 ≤ slope)
    (hgap : let δ := log2 ((1-p)/p)*(p-t)
      slope*(δ+binaryRelativeEntropy t p) < δ) :
    ∃ (n : ℕ) (hn : 0 < n) (w : ℕ), let R := 1-binaryEntropy p+log2 ((1-p)/p)*(p-t)
      let M := primitiveCodeSize n R
      M ≤ (2:ℕ)^n ∧
        ∃ C : RelayCodebook n M, 0 < bscCodebookScore hp hp' w slope C := by
  let c := log2 ((1-p)/p)
  let δ := c*(p-t)
  let R := 1-binaryEntropy p+δ
  let D := binaryRelativeEntropy t p
  have hp1 : p < 1 := by linarith
  have hc : 0 < c := positive_log_odds hp hp'
  have hR : 0 < R := add_pos_of_nonneg_of_pos
    (sub_nonneg.mpr (binaryEntropy_le_one hp.le hp1.le)) (mul_pos hc (sub_pos.mpr ht'))
  have hR' : R < 1 := by
    apply slope_codebook_rate_lt_one hp hp'
    have hw : 0 < p^2+(1-p)^2 := by positivity
    have htail' := (div_lt_iff₀ hw).mp htail
    apply (lt_div_iff₀ hw).mpr
    change c*(p-t)*(p^2+(1-p)^2) < p*(1-p)*(1-2*p)*c
    nlinarith only [mul_lt_mul_of_pos_left htail' hc]
  let η (K : ℕ) := (2:ℝ)^(-c*(K:ℝ))
  have hη : Tendsto η atTop (𝓝 0) := by
    have hbase : (2:ℝ)^(-c) < 1 := by
      rw [← Real.rpow_zero (2:ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hc)
    simpa only [η, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase
  let gap := δ-slope*(δ+D)
  have hgap' : 0 < gap := sub_pos.mpr hgap
  have hηsmall : ∀ᶠ K : ℕ in atTop, η K*(R+D+slope*(2*R+D)) < gap/2 := by
    have h := hη.mul_const (R+D+slope*(2*R+D))
    rw [zero_mul] at h
    exact h.eventually (eventually_lt_nhds (half_pos hgap'))
  obtain ⟨K, hK, hK'⟩ := ((hη.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))).and
    hηsmall).exists
  let ε := gap/(4*(1+slope))
  have hε : 0 < ε := div_pos hgap' (by positivity)
  have heq : ε*(1+slope) = gap/4 := by
    dsimp only [ε]
    field_simp [show (1+slope) ≠ 0 by linarith]
  let lo := δ-η K*(R+D)-ε
  let hi := δ+D+η K*(2*R+D)+ε
  have hlh : 0 < lo-slope*hi := by
    change 0 < δ-η K*(R+D)-ε-slope*(δ+D+η K*(2*R+D)+ε)
    change η K*(R+D+slope*(2*R+D)) < (δ-slope*(δ+D))/2 at hK'
    change ε*(1+slope) = (δ-slope*(δ+D))/4 at heq
    change 0 < δ-slope*(δ+D) at hgap'
    linarith only [hK', heq, hgap']
  let M (n : ℕ) := primitiveCodeSize n R
  let w (n : ℕ) := ⌊(n:ℝ)*t⌋₊ - K
  let norm (n : ℕ) := (n:ℝ)*bscHitMass p n (w n)
  have hM := eventually_primitiveCodeSize_bounds hR
  have hKL := bsc_resolvability_div_hit_tendsto_zero hp hp' ht ht' htail K M
    (hM.mono fun _ h => h.1)
  have hKL' := hKL.eventually (eventually_lt_nhds hlh)
  have hlim := eventually_bscEnsemble_gain_cost (lo := lo) (hi := hi)
    hp hp' ht ht' htail K hK (by dsimp only [lo]; linarith only [hε])
      (by dsimp only [hi]; linarith only [hε])
  have hevent : ∀ᶠ n : ℕ in atTop, 0 < n ∧ (M n:ℝ) ≤ (2:ℝ)^((n:ℝ)*R) ∧
      bscCodebookMeanOutputKL hp hp' n (M n)/norm n < lo-slope*hi ∧
      lo < bscEnsembleGain hp hp' n (M n) (w n)/norm n ∧
      bscEnsembleCost hp hp' n (M n) (w n)/norm n < hi := by
    filter_upwards [eventually_gt_atTop (0:ℕ), hM,hKL',hlim] with n hn hMn hKn hLn
    exact ⟨hn,hMn.2,hKn,hLn⟩
  obtain ⟨n, hn, hMn, hKn, hlo, hhi⟩ := hevent.exists
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm : 0 < norm n := mul_pos hn' (bscHitMass_pos hp hp1 n (w n))
  have hcard : M n ≤ (2:ℕ)^n := by
    have h := hMn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (n:ℝ)*R ≤ (n:ℝ) by simpa using mul_le_mul_of_nonneg_left hR'.le hn'.le))
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  refine ⟨n,hn,w n,hcard,?_⟩
  have hpos : 0 < bscEnsembleGain hp hp' n (M n) (w n) -
      bscCodebookMeanOutputKL hp hp' n (M n) - slope*bscEnsembleCost hp hp' n (M n) (w n) := by
    have h : 0 < (bscEnsembleGain hp hp' n (M n) (w n) -
        bscCodebookMeanOutputKL hp hp' n (M n) -
        slope*bscEnsembleCost hp hp' n (M n) (w n))/norm n := by
      rw [sub_div, sub_div, mul_div_assoc]
      linarith only [hKn,hlo,mul_le_mul_of_nonneg_left hhi.le hslope]
    exact (div_pos_iff_of_pos_right hnorm).mp h
  rw [bscEnsemble_score_eq] at hpos
  by_contra h
  push Not at h
  exact (not_lt_of_ge (Finset.sum_nonpos (fun C _ =>
    mul_nonpos_of_nonneg_of_nonpos ((iidDist _ _).nonneg C) (h C)))) hpos

end InfoTheory.PaperProofs.PrimitiveBscRelay
