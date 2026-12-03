import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventEnsemble

/-! Identify the selected threshold codebook's score with the operational
super-letter test's information and pipe budget. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (probDist_ext)
open scoped BigOperators

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

section Entropy

variable {Ω X Y Z U V M : Type}
  [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype M]

/-- Deterministic test with one output symbol for each relay observation. -/
noncomputable def deterministicRelayTest (f : Z → U) : DMC Z U := by
  classical
  exact ⟨fun z u => if f z = u then 1 else 0, fun z u => by split_ifs <;> norm_num,
    fun z => by simp⟩

private theorem primitiveTestJoint_det (W : DMC X (Y × Z)) (P : ProbDist X) (f : Z → U) :
    primitiveTestJoint W P (deterministicRelayTest f) =
      (W.joint P).map (fun t => (t,f t.2.2)) := by
  classical
  apply probDist_ext
  rintro ⟨t,u⟩
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single t]
  · by_cases h : f t.2.2 = u <;> simp [primitiveTestJoint, DMC.joint, testAt,
      deterministicRelayTest, h]
  · intro s _ hst
    simp [hst]
  · simp

private noncomputable def deterministicDestination (W : DMC X (Y × Z)) (f : Z → U) : DMC X (Y × U) :=
  familyChannel (fun x => (dmcRow W x).map (fun yz => (yz.1,f yz.2)))

private theorem destination_map_eq_joint (W : DMC X (Y × Z)) (P : ProbDist X) (f : Z → U) :
    (W.joint P).map (fun t => (t.1,t.2.1,f t.2.2)) =
      (deterministicDestination W f).joint P := by
  exact family_joint_map P (dmcRow W) (fun _ yz => (yz.1,f yz.2))

private theorem primitiveTestRate_det_precomp (W : DMC X (Y × Z)) (P : ProbDist M)
    (enc : M → X) (f : Z → U) :
    primitiveTestRate W (P.map enc) (deterministicRelayTest f) =
      mutualInfo (((dmcPrecomp W enc).joint P).map (fun t => (t.1,t.2.1,f t.2.2))) := by
  unfold primitiveTestRate
  rw [primitiveTestJoint_det, map_comp_eq]
  calc
    _ = mutualInfo ((deterministicDestination W f).joint (P.map enc)) :=
      congrArg mutualInfo (destination_map_eq_joint W (P.map enc) f)
    _ = mutualInfo ((dmcPrecomp (deterministicDestination W f) enc).joint P) :=
      (dmcPrecomp_mutualInfo_eq (deterministicDestination W f) P enc).symm
    _ = _ := (congrArg mutualInfo (destination_map_eq_joint (dmcPrecomp W enc) P f)).symm

private theorem dmcPrecomp_joint_map_left (W : DMC X Y) (P : ProbDist M) (enc : M → X) :
    ((dmcPrecomp W enc).joint P).map (fun t => (enc t.1,t.2)) = W.joint (P.map enc) :=
  test_joint_map P W enc id

private theorem conditionalMI_det_eq_cost (P : ProbDist Ω) (z : Ω → Z) (y : Ω → Y) (f : Z → U) :
    condMutualInfo (P.map (fun t => (z t,f (z t), y t))) =
      relayConditionalEntropy P (f ∘ z) y := by
  unfold condMutualInfo relayConditionalEntropy
  simp only [map_comp_eq, Function.comp_def]
  have h : shannonEntropy (P.map (fun t => (z t,f (z t),y t))) =
      shannonEntropy (P.map (fun t => (z t,y t))) := by
    let insert (t : Z × Y) : Z × U × Y := (t.1,f t.1,t.2)
    let R := P.map (fun t => (z t,y t))
    have hinj : Function.Injective insert := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      exact Prod.ext (congrArg (fun t : Z × U × Y => t.1) h)
        (congrArg (fun t : Z × U × Y => t.2.2) h)
    have he := shannonEntropy_map_injective R hinj
    rw [map_comp_eq] at he
    exact he
  rw [h]
  ring

private theorem primitiveTestCost_det_precomp (W : DMC X (Y × Z)) (P : ProbDist M)
    (enc : M → X) (f : Z → U) :
    primitiveTestCost W (P.map enc) (deterministicRelayTest f) =
      relayConditionalEntropy ((dmcPrecomp W enc).joint P) (fun t => f t.2.2) (fun t => t.2.1) := by
  unfold primitiveTestCost
  rw [primitiveTestJoint_det, map_comp_eq, ← dmcPrecomp_joint_map_left W P enc, map_comp_eq]
  exact conditionalMI_det_eq_cost ((dmcPrecomp W enc).joint P)
    (fun t => t.2.2) (fun t => t.2.1) f

private theorem testMI_chain (P : ProbDist Ω) (x : Ω → X) (y : Ω → Y) (u : Ω → U) :
    mutualInfo (P.map (fun t => (x t,y t,u t))) =
      mutualInfo (P.map (fun t => (x t,y t))) +
        condMutualInfo (P.map (fun t => (x t,u t,y t))) := by
  unfold mutualInfo condMutualInfo
  simp only [← InfoTheory.Known.Operational.map_fst_eq_fst,
    ← InfoTheory.Known.Operational.map_snd_eq_snd, map_comp_eq, Function.comp_def]
  have h1 : shannonEntropy (P.map (fun t => (y t,u t))) =
      shannonEntropy (P.map (fun t => (u t,y t))) :=
    H_map_relabel P (fun t => (u t,y t)) (Equiv.prodComm U Y)
  have h2 : shannonEntropy (P.map (fun t => (x t,y t,u t))) =
      shannonEntropy (P.map (fun t => (x t,u t,y t))) :=
    H_map_relabel P (fun t => (x t,u t,y t)) ((Equiv.refl X).prodCongr (Equiv.prodComm U Y))
  linarith only [h1,h2]

private theorem relayConditionalEntropy_relabel (P : ProbDist Ω)
    (u : Ω → U) (y : Ω → Y) (e : U ≃ V) :
    relayConditionalEntropy P (e ∘ u) y = relayConditionalEntropy P u y := by
  unfold relayConditionalEntropy
  simp only [Function.comp_apply]
  rw [show shannonEntropy (P.map (fun x => (e (u x),y x))) =
      shannonEntropy (P.map (fun x => (u x,y x))) from
    H_map_relabel P (fun x => (u x,y x)) (e.prodCongr (Equiv.refl Y))]

private theorem condMutualInfo_relabel_middle (P : ProbDist Ω)
    (x : Ω → X) (u : Ω → U) (y : Ω → Y) (e : U ≃ V) :
    condMutualInfo (P.map (fun t => (x t,e (u t),y t))) =
      condMutualInfo (P.map (fun t => (x t,u t,y t))) := by
  rw [relayConditionalMI_eq_difference, relayConditionalMI_eq_difference]
  have h : relayConditionalEntropy P x (fun t => (e (u t),y t)) =
      relayConditionalEntropy P x (fun t => (u t,y t)) := by
    unfold relayConditionalEntropy
    rw [show shannonEntropy (P.map (fun t => (x t,e (u t),y t))) =
        shannonEntropy (P.map (fun t => (x t,u t,y t))) from H_map_relabel P
      (fun t => (x t,u t,y t)) ((Equiv.refl X).prodCongr (e.prodCongr (Equiv.refl Y))),
      show shannonEntropy (P.map (fun t => (e (u t),y t))) =
        shannonEntropy (P.map (fun t => (u t,y t))) from H_map_relabel P
      (fun t => (u t,y t)) (e.prodCongr (Equiv.refl Y))]
  rw [h]

end Entropy

private theorem relayCodebook_destination_law {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M : ℕ} [Nonempty (Fin M)] (C : RelayCodebook n M) :
    (relayCodebookBlockLaw hp hp' C).map (fun t => (t.1,t.2.1)) =
      (dmcPrecomp ((bsc p hp.le (by linarith)).power n) C).joint ProbDist.uniform := by
  classical
  let W := primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) n
  let P (m : Fin M) := dmcRow W (C m)
  let Q := (bsc p hp.le (by linarith)).power n
  change ((familyChannel P).joint (ProbDist.uniform : ProbDist (Fin M))).map
      (fun t => (t.1,t.2.1)) = (dmcPrecomp Q C).joint ProbDist.uniform
  rw [family_joint_map (f := fun _ => Prod.fst)]
  apply probDist_ext
  rintro ⟨m,y⟩
  change ProbDist.uniform.pmf m * ((P m).map Prod.fst).pmf y =
    ProbDist.uniform.pmf m * Q.trans (C m) y
  congr 1
  simp only [P, ProbDist.map, dmcRow, Fintype.sum_prod_type]
  calc
    _ = ∑ y' : RelayWord n, if y' = y then Q.trans (C m) y' else 0 := by
      refine Finset.sum_congr rfl fun y' _ => ?_
      by_cases h : y' = y
      · simp only [h, ite_true, show ∀ z, W.trans (C m) (y,z) =
          Q.trans (C m) y * Q.trans (C m) z from symmetric_bsc_block_trans hp hp' (C m) y,
          ← Finset.mul_sum, DMC.sum_one, mul_one]
      · simp [h]
    _ = _ := by simp

private theorem route_log2_card_word (n : ℕ) : log2 (Fintype.card (RelayWord n) : ℝ) = n := by
  simp only [RelayWord, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  unfold log2
  rw [Real.log_pow, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]

private theorem relayCodebook_destination_mutualInfo {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M : ℕ} [Nonempty (Fin M)] (C : RelayCodebook n M) :
    mutualInfo ((relayCodebookBlockLaw hp hp' C).map (fun t => (t.1,t.2.1))) =
      (n:ℝ)*(1-binaryEntropy p)-bscCodebookOutputKL hp hp' C := by
  rw [relayCodebook_destination_law hp hp', mutualInfo, dmc_joint_fst, dmc_joint_shannonEntropy]
  unfold bscCodebookOutputKL
  dsimp only
  rw [klDivergence_uniform, route_log2_card_word]
  have hrow (m : Fin M) : shannonEntropy (dmcRow
      (dmcPrecomp ((bsc p hp.le (by linarith)).power n) C) m) = n*binaryEntropy p :=
    bsc_power_row_entropy hp (by linarith) (C m)
  simp_rw [hrow]
  simp only [← Finset.sum_mul, ProbDist.sum_one, one_mul]
  ring

/-- The actual grouped BSC channel, coded input, and finite erasure test have
exactly the selected score's rate and pipe cost. No injectivity of the
encoder is required. -/
theorem bscCodebookScore_superLetter_eq {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M : ℕ} [Nonempty (Fin M)] (w : ℕ) (slope : ℝ) (C : RelayCodebook n M) :
    let W := primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) n
    let P := (ProbDist.uniform : ProbDist (Fin M)).map C
    let Q := deterministicRelayTest (fun z => (finSuccEquiv M).symm (thresholdErasureDecoder C w z))
    primitiveTestCost W P Q = bscCodebookCost hp hp' w C ∧
    primitiveTestRate W P Q - (n:ℝ)*(1-binaryEntropy p) - slope*primitiveTestCost W P Q =
      bscCodebookScore hp hp' w slope C := by
  dsimp only
  let W := primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) n
  let A := relayCodebookBlockLaw hp hp' C
  let f := thresholdErasureDecoder C w
  let e := (finSuccEquiv M).symm
  let P := (ProbDist.uniform : ProbDist (Fin M)).map C
  let Q := deterministicRelayTest (e ∘ f)
  have hcost : primitiveTestCost W P Q = bscCodebookCost hp hp' w C := by
    unfold P Q
    rw [primitiveTestCost_det_precomp]
    exact relayConditionalEntropy_relabel A (fun t => f t.2.2) (fun t => t.2.1) e
  have hrate : primitiveTestRate W P Q = (n:ℝ)*(1-binaryEntropy p) -
      bscCodebookOutputKL hp hp' C + bscCodebookGain hp hp' w C := by
    unfold P Q
    rw [primitiveTestRate_det_precomp, testMI_chain]
    have hI := relayCodebook_destination_mutualInfo hp hp' C
    change mutualInfo (((dmcPrecomp W C).joint ProbDist.uniform).map (fun t => (t.1,t.2.1))) = _ at hI
    rw [hI]
    congr 1
    exact condMutualInfo_relabel_middle A Prod.fst (fun t => f t.2.2) (fun t => t.2.1) e
  change primitiveTestCost W P Q = _ ∧
    primitiveTestRate W P Q - (n:ℝ)*(1-binaryEntropy p) - slope*primitiveTestCost W P Q = _
  exact ⟨hcost, by rw [hrate,hcost,bscCodebookScore]; ring⟩

end InfoTheory.PaperProofs.PrimitiveBscRelay
