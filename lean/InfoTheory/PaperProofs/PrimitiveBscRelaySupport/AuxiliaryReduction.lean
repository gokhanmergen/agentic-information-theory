import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.AuxiliarySparsity
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.OperationalSlope
import InfoTheory.Known.Certificates.GrayWynerLossy

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc (primitiveBscRelayCapacity_zero)
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (probDist_ext)
open scoped ENNReal

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

section ColumnEntropy

variable {Ω Z U A B : Type} [Fintype Ω] [Fintype Z] [Fintype U] [Fintype A] [Fintype B]

private noncomputable def columnMass
    (P : ProbDist Ω) (Q : DMC Z U) (z : Ω → Z) (f : Ω → A) (u : U) (a : A) : ℝ := by
  classical
  exact ∑ o, if f o = a then P.pmf o * Q.trans (z o) u else 0

omit [Fintype A] in
private theorem columnMass_nonneg
    (P : ProbDist Ω) (Q : DMC Z U) (z : Ω → Z) (f : Ω → A) (u : U) (a : A) :
    0 ≤ columnMass P Q z f u a := by
  classical
  exact Finset.sum_nonneg fun o _ => by
    split_ifs
    · exact mul_nonneg (P.nonneg o) (Q.nonneg _ _)
    · exact le_rfl

private theorem columnMass_sum
    (P : ProbDist Ω) (Q : DMC Z U) (z : Ω → Z) (f : Ω → A) (u : U) :
    ∑ a, columnMass P Q z f u a = ∑ o, P.pmf o * Q.trans (z o) u := by
  classical
  unfold columnMass
  rw [Finset.sum_comm]
  simp

private theorem columnMass_eq_map
    (P : ProbDist Ω) (Q : DMC Z U) (z : Ω → Z) (f : Ω → A) (u : U) (a : A) :
    (((testAt Q z).joint P).map (fun p => (f p.1, p.2))).pmf (a,u) =
      columnMass P Q z f u a := by
  classical
  simp only [ProbDist.map, DMC.joint, testAt, Prod.mk.injEq, columnMass, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : f o = a <;> simp [h]

private noncomputable def columnEntropy
    (P : ProbDist Ω) (Q : DMC Z U) (z : Ω → Z) (f : Ω → A) (u : U) : ℝ :=
  ∑ a, negPLogP (columnMass P Q z f u a)

private theorem entropy_test_columns
    (P : ProbDist Ω) (Q : DMC Z U) (z : Ω → Z) (f : Ω → A) :
    shannonEntropy (((testAt Q z).joint P).map (fun p => (f p.1,p.2))) =
      ∑ u, columnEntropy P Q z f u := by
  unfold shannonEntropy columnEntropy
  simp_rw [Fintype.sum_prod_type, columnMass_eq_map]
  exact Finset.sum_comm

private theorem columnEntropy_scaled
    (P : ProbDist Ω) (Q Q' : DMC Z U) (z : Ω → Z) (f : Ω → A)
    {b : U → ℝ} (hb : ∀ u, 0 ≤ b u) (hQ : ∀ a u, Q'.trans a u = b u * Q.trans a u)
    (u : U) :
    columnEntropy P Q' z f u =
      b u * columnEntropy P Q z f u +
        (∑ o, P.pmf o * Q.trans (z o) u) * negPLogP (b u) := by
  classical
  have hmass (a : A) : columnMass P Q' z f u a = b u * columnMass P Q z f u a := by
    simp only [columnMass, hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> ring
  have hlog (a : A) := negPLogP_mul (hb u) (columnMass_nonneg P Q z f u a)
  simp_rw [columnEntropy, hmass, hlog, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, columnMass_sum]

private theorem columnEntropy_difference_scaled
    (P : ProbDist Ω) (Q Q' : DMC Z U) (z : Ω → Z) (f : Ω → A) (g : Ω → B)
    {b : U → ℝ} (hb : ∀ u, 0 ≤ b u) (hQ : ∀ a u, Q'.trans a u = b u * Q.trans a u)
    (u : U) :
    columnEntropy P Q' z f u - columnEntropy P Q' z g u =
      b u * (columnEntropy P Q z f u - columnEntropy P Q z g u) := by
  rw [columnEntropy_scaled P Q Q' z f hb hQ, columnEntropy_scaled P Q Q' z g hb hQ]
  ring

private theorem columnEntropy_zero
    (P : ProbDist Ω) (Q : DMC Z U) (z : Ω → Z) (f : Ω → A) (u : U)
    (h0 : ∀ a, Q.trans a u = 0) : columnEntropy P Q z f u = 0 := by
  classical
  simp [columnEntropy, columnMass, h0, negPLogP]

private theorem test_map_first
    (P : ProbDist Ω) (Q : DMC Z U) (z : Ω → Z) (f : Ω → A) :
    (((testAt Q z).joint P).map (fun p => f p.1)) = P.map f := by
  rw [← show (((testAt Q z).joint P).map Prod.fst).map f =
      ((testAt Q z).joint P).map (fun p => f p.1) by rw [map_comp_eq]; rfl,
    map_fst_eq_fst, dmc_joint_fst]

end ColumnEntropy

section Reduction

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

private theorem primitiveTestRate_columns (W : DMC X (Y × Z)) (P : ProbDist X) (Q : DMC Z U) :
    let L := W.joint P
    let f (p : X × (Y × Z)) := (p.1,p.2.1)
    let g (p : X × (Y × Z)) := p.2.1
    primitiveTestRate W P Q =
      shannonEntropy P - ∑ u, (columnEntropy L Q (fun p => p.2.2) f u -
        columnEntropy L Q (fun p => p.2.2) g u) := by
  let J := primitiveTestJoint W P Q
  let M := J.map (fun p => (p.1.1,p.1.2.1,p.2))
  have hfst : M.fst = P := by
    rw [← map_fst_eq_fst, map_comp_eq]
    change ((testAt Q (fun p : X × (Y × Z) => p.2.2)).joint (W.joint P)).map
      (fun p => p.1.1) = _
    rw [test_map_first, map_fst_eq_fst, dmc_joint_fst]
  have hsnd : M.snd = J.map (fun p => (p.1.2.1,p.2)) := by
    rw [← map_snd_eq_snd, map_comp_eq]
    rfl
  have hM : shannonEntropy M = shannonEntropy (J.map (fun p => ((p.1.1,p.1.2.1),p.2))) := by
    rw [← shannonEntropy_map_equiv (Equiv.prodAssoc X Y U).symm, map_comp_eq]
    rfl
  change mutualInfo M = _
  unfold mutualInfo
  rw [hfst, hsnd, hM]
  unfold J primitiveTestJoint
  rw [entropy_test_columns (W.joint P) Q (fun p => p.2.2) (fun p => p.2.1),
    entropy_test_columns (W.joint P) Q (fun p => p.2.2) (fun p => (p.1,p.2.1)),
    Finset.sum_sub_distrib]
  ring

private theorem primitiveTestCost_columns (W : DMC X (Y × Z)) (P : ProbDist X) (Q : DMC Z U) :
    let L := W.joint P
    let f (p : X × (Y × Z)) := (p.2.2,p.2.1)
    let g (p : X × (Y × Z)) := p.2.1
    primitiveTestCost W P Q =
      condEntropy (L.map f) - ∑ u, (columnEntropy L Q (fun p => p.2.2) f u -
        columnEntropy L Q (fun p => p.2.2) g u) := by
  let J := primitiveTestJoint W P Q
  let M := J.map (fun p => (p.1.2.2,p.2,p.1.2.1))
  have hf : M.map (fun p => (p.1,p.2.2)) = (W.joint P).map (fun p => (p.2.2,p.2.1)) := by
    dsimp only [M]
    rw [map_comp_eq]
    exact test_map_first (W.joint P) Q (fun p => p.2.2) (fun p => (p.2.2,p.2.1))
  have hg : M.map (fun p => p.2.2) = (W.joint P).map (fun p => p.2.1) := by
    dsimp only [M]
    rw [map_comp_eq]
    exact test_map_first (W.joint P) Q (fun p => p.2.2) (fun p => p.2.1)
  have hs : shannonEntropy (M.map (fun p => (p.2.1,p.2.2))) =
      shannonEntropy (J.map (fun p => (p.1.2.1,p.2))) := by
    rw [← shannonEntropy_map_equiv (Equiv.prodComm U Y)]
    dsimp only [M]
    rw [map_comp_eq, map_comp_eq]
    rfl
  let e : Z × U × Y ≃ (Z × Y) × U :=
    { toFun := fun p => ((p.1,p.2.2),p.2.1)
      invFun := fun p => (p.1.1,p.2,p.1.2)
      left_inv := by rintro ⟨_,_,_⟩; rfl
      right_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl }
  have he : shannonEntropy M = shannonEntropy (J.map (fun p => ((p.1.2.2,p.1.2.1),p.2))) := by
    rw [← shannonEntropy_map_equiv e]
    dsimp only [M]
    rw [map_comp_eq]
    rfl
  change condMutualInfo M = _
  unfold condMutualInfo
  dsimp only
  rw [hf, hg, hs, he]
  unfold condEntropy J primitiveTestJoint
  rw [← map_snd_eq_snd, map_comp_eq,
    entropy_test_columns (W.joint P) Q (fun p => p.2.2) (fun p => p.2.1),
    entropy_test_columns (W.joint P) Q (fun p => p.2.2) (fun p => (p.2.2,p.2.1)),
    Finset.sum_sub_distrib]
  change _ = shannonEntropy ((W.joint P).map (fun p => (p.2.2,p.2.1))) -
    shannonEntropy ((W.joint P).map (fun p => p.2.1)) - _
  ring

private theorem mutualInfo_map_second_injective {A B C : Type}
    [Fintype A] [Fintype B] [Fintype C] (R : ProbDist (A × B))
    (g : B → C) (hg : Function.Injective g) :
    mutualInfo (R.map (Prod.map id g)) = mutualInfo R := by
  have hf : (R.map (Prod.map id g)).fst = R.fst := by
    rw [← map_fst_eq_fst, ← map_fst_eq_fst, map_comp_eq]
    rfl
  have hs : (R.map (Prod.map id g)).snd = R.snd.map g := by
    rw [← map_snd_eq_snd, ← map_snd_eq_snd, map_comp_eq, map_comp_eq]
    rfl
  unfold mutualInfo
  rw [hf, hs, shannonEntropy_map_injective _ hg,
    shannonEntropy_map_injective _ (Function.Injective.prodMap Function.injective_id hg)]

private theorem scaled_test_map_support (W : DMC X (Y × Z)) (P : ProbDist X)
    (Qb : DMC Z U) {k : ℕ} (Q' : DMC Z (Fin k)) (g : Fin k → U)
    (hg : Function.Injective g) (hin : ∀ z j, Q'.trans z j = Qb.trans z (g j))
    (hout : ∀ z u, u ∉ Set.range g → Qb.trans z u = 0) :
    (primitiveTestJoint W P Q').map (Prod.map id g) = primitiveTestJoint W P Qb := by
  classical
  apply probDist_ext
  intro ⟨a,u⟩
  have hQ' (p : (X × Y × Z) × Fin k) :
      (primitiveTestJoint W P Q').pmf p = (W.joint P).pmf p.1 * Q'.trans p.1.2.2 p.2 := rfl
  have hQb (p : (X × Y × Z) × U) :
      (primitiveTestJoint W P Qb).pmf p = (W.joint P).pmf p.1 * Qb.trans p.1.2.2 p.2 := rfl
  simp only [ProbDist.map, hQ', hQb]
  rw [Fintype.sum_prod_type]
  have hsum (p : X × Y × Z) :
      (∑ i : Fin k, if p = a ∧ g i = u then (W.joint P).pmf p * Q'.trans p.2.2 i else 0) =
        if p = a then (W.joint P).pmf p * Qb.trans p.2.2 u else 0 := by
    by_cases hpa : p = a
    · by_cases hu : u ∈ Set.range g
      · obtain ⟨i,rfl⟩ := hu
        simp [hpa,hg.eq_iff,hin]
      · have hh (i : Fin k) : g i ≠ u := fun h => hu ⟨i,h⟩
        simp [hh, hpa, hout _ _ hu]
    · simp [hpa]
  calc
    _ = ∑ p : X × Y × Z,
        if p = a then (W.joint P).pmf p * Qb.trans p.2.2 u else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← hsum p]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : p = a ∧ g i = u <;> simp [Prod.map, h]
    _ = _ := by simp

/-- An arbitrary finite relay test can be replaced by a test on at most
`|Z| + 1` symbols with identical pipe cost and no decrease in rate.
The reweighting uses unnormalized observation columns, so relay letters
of marginal mass zero require no conditional law or division. -/
theorem primitiveTest_reduce_auxiliary (W : DMC X (Y × Z)) (P : ProbDist X) (Q : DMC Z U) :
    ∃ k : ℕ, ∃ Q' : DMC Z (Fin k), k ≤ Fintype.card Z + 1 ∧
      primitiveTestCost W P Q' = primitiveTestCost W P Q ∧
      primitiveTestRate W P Q ≤ primitiveTestRate W P Q' := by
  classical
  let L := W.joint P
  let rz (p : X × Y × Z) := p.2.2
  let ry (p : X × Y × Z) := p.2.1
  let rzy (p : X × Y × Z) := (p.2.2,p.2.1)
  let rxy (p : X × Y × Z) := (p.1,p.2.1)
  let a u z := Q.trans z u
  let F u := columnEntropy L Q rz rzy u - columnEntropy L Q rz ry u
  let G u := columnEntropy L Q rz rxy u - columnEntropy L Q rz ry u
  let w₀ (u : U) : ℝ := if ∃ z, 0 < Q.trans z u then 1 else 0
  have zeroCol {u : U} (h : ¬ ∃ z, 0 < Q.trans z u) (z : Z) : Q.trans z u = 0 :=
    le_antisymm (le_of_not_gt (fun hz => h ⟨z,hz⟩)) (Q.nonneg z u)
  have ha (z : Z) : (∑ u, w₀ u * a u z) = 1 := by
    rw [← Q.sum_one z]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : ∃ z, 0 < Q.trans z u
    · simp [w₀,a,h]
    · simp [w₀,a,h,zeroCol h z]
  have hF : (∑ u, w₀ u * F u) = ∑ u, F u := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : ∃ z, 0 < Q.trans z u
    · simp [w₀,h]
    · simp [w₀,F,h,columnEntropy_zero _ _ _ _ _ (zeroCol h)]
  have hG : (∑ u, w₀ u * G u) = ∑ u, G u := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : ∃ z, 0 < Q.trans z u
    · simp [w₀,h]
    · simp [w₀,G,h,columnEntropy_zero _ _ _ _ _ (zeroCol h)]
  obtain ⟨b,hb,ha',hF',hG',hcard⟩ := sparse_auxiliary_weights a F G w₀
    (fun u z => Q.nonneg z u) (by intro u; unfold w₀; split <;> norm_num)
    (by
      intro u hu
      by_contra hn
      change ¬ ∃ z, 0 < Q.trans z u at hn
      simp [w₀,hn] at hu)
  let Qb : DMC Z U := {
    trans := fun z u => b u * Q.trans z u
    nonneg := fun z u => mul_nonneg (hb u) (Q.nonneg z u)
    sum_one := fun z => (ha' z).trans (ha z) }
  have hQc (z : Z) (u : U) : Qb.trans z u = b u * Q.trans z u := rfl
  have hCostB : primitiveTestCost W P Qb = primitiveTestCost W P Q := by
    rw [primitiveTestCost_columns W P Qb, primitiveTestCost_columns W P Q]
    change _ - (∑ u, (columnEntropy L Qb rz rzy u - columnEntropy L Qb rz ry u)) =
      _ - (∑ u, F u)
    simp_rw [columnEntropy_difference_scaled L Q Qb rz rzy ry hb hQc]
    rw [show (∑ u, b u * (columnEntropy L Q rz rzy u - columnEntropy L Q rz ry u)) =
      ∑ u, F u from hF'.trans hF]
  have hRateB : primitiveTestRate W P Q ≤ primitiveTestRate W P Qb := by
    rw [primitiveTestRate_columns W P Q, primitiveTestRate_columns W P Qb]
    change _ - (∑ u, G u) ≤
      _ - (∑ u, (columnEntropy L Qb rz rxy u - columnEntropy L Qb rz ry u))
    simp_rw [columnEntropy_difference_scaled L Q Qb rz rxy ry hb hQc]
    exact sub_le_sub_left (hG'.trans_eq hG) _
  let S := Finset.univ.filter fun u => 0 < b u
  let k := Fintype.card S
  let e : S ≃ Fin k := Fintype.equivFin S
  let g : Fin k → U := Subtype.val ∘ e.symm
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have hgr : Set.range g = (S : Set U) := by
    ext u
    constructor
    · rintro ⟨j,rfl⟩
      exact (e.symm j).property
    · intro hu
      exact ⟨e ⟨u,hu⟩,by simp [g]⟩
  have hzero (z : Z) (u : U) (hu : u ∉ Set.range g) : Qb.trans z u = 0 := by
    rw [hgr] at hu
    have hn : ¬ 0 < b u := fun h => hu (by simp [S,h])
    simp [Qb,le_antisymm (le_of_not_gt hn) (hb u)]
  let Q' : DMC Z (Fin k) := {
    trans := fun z i => Qb.trans z (g i)
    nonneg := fun z i => Qb.nonneg z (g i)
    sum_one := fun z => by
      have hsum : ∑ i : Fin k, Qb.trans z (g i) = ∑ u : S, Qb.trans z u :=
        e.symm.sum_comp (fun u : S => Qb.trans z u)
      rw [hsum]
      change (∑ u ∈ S.attach, Qb.trans z u) = 1
      rw [Finset.sum_attach S, ← Qb.sum_one z]
      exact Finset.sum_subset (Finset.subset_univ S) fun u _ hu =>
        hzero z u (by rwa [hgr]) }
  have hJoint := scaled_test_map_support W P Qb Q' g hg (fun _ _ => rfl) hzero
  have hcost : primitiveTestCost W P Qb = primitiveTestCost W P Q' := by
    unfold primitiveTestCost
    rw [← hJoint, map_comp_eq]
    have hmap :
        (primitiveTestJoint W P Q').map ((fun t : ((X × Y × Z) × U) => (t.1.2.2,t.2,t.1.2.1))
          ∘ Prod.map id g) =
        ((primitiveTestJoint W P Q').map (fun t => (t.1.2.2,t.2,t.1.2.1))).map
          (fun t => (t.1,g t.2.1,t.2.2)) := by rw [map_comp_eq]; rfl
    rw [hmap, InfoTheory.Known.Certificates.GrayWynerLossy.condMutualInfo_map_mid_injective _ hg]
  have hrate : primitiveTestRate W P Qb = primitiveTestRate W P Q' := by
    unfold primitiveTestRate
    rw [← hJoint, map_comp_eq]
    have hmap :
        (primitiveTestJoint W P Q').map ((fun t : ((X × Y × Z) × U) => (t.1.1,t.1.2.1,t.2))
          ∘ Prod.map id g) =
        ((primitiveTestJoint W P Q').map (fun t => (t.1.1,t.1.2.1,t.2))).map
          (Prod.map id (Prod.map (id : Y → Y) g)) := by rw [map_comp_eq]; rfl
    rw [hmap, mutualInfo_map_second_injective _ _ (Function.Injective.prodMap Function.injective_id hg)]
  have hk : k ≤ Fintype.card Z + 1 := by simpa [k, Fintype.card_coe, S] using hcard
  exact ⟨k,Q',hk,hcost.symm.trans hCostB,hRateB.trans_eq hrate⟩

/-- Lemma 1(b) for any finite test alphabet at the exact physical pipe
cost. Young-Han Kim, Allerton 2007, Proposition 3, Eq. (6), p. 132 enters
only after the test has been reduced to the cardinality in that result. -/
theorem primitiveCapacity_ge_superLetterCf {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] (W : DMC X (Y × Z))
    {n : ℕ} (hn : 0 < n) (kim : KimPrimitiveCfBound (primitiveBlockChannel W n))
    (P : ProbDist (Fin n → X)) (Q : DMC (Fin n → Z) U) :
    let B := primitiveBlockChannel W n
    primitiveTestRate B P Q / n ≤ primitiveCapacity W (primitiveTestCost B P Q / n) := by
  let B := primitiveBlockChannel W n
  let r₀ := primitiveTestCost B P Q / n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr₀ : 0 ≤ r₀ := div_nonneg (condMutualInfo_nonneg _) hn'.le
  obtain ⟨k,Q',hk,hc,hr⟩ := primitiveTest_reduce_auxiliary B P Q
  have hpipe : primitiveTestCost B P Q' ≤ r₀ * n := by
    rw [hc, show r₀ * n = primitiveTestCost B P Q by
      dsimp only [r₀]; exact div_mul_cancel₀ _ hn'.ne']
  exact (div_le_div_of_nonneg_right hr hn'.le).trans
    (primitiveCapacity_ge_superLetterCf_of_card W hr₀ hn kim P Q' hk hpipe)

/-- The BSC secant conclusion of Lemma 1(b), in the extended
nonnegative codomain of the right derivative from Lemma 1(a). -/
theorem primitiveBscRelaySlope_ge_superLetterCf
    {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) (kim : BscBlockKimBound hp hp')
    {n : ℕ} (hn : 0 < n) (P : ProbDist (Fin n → Bool)) (Q : DMC (Fin n → Bool) U) :
    let W := bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)
    let B := primitiveBlockChannel W n
    let C := primitiveCapacity W
    let R₀ := primitiveTestCost B P Q / n
    let R := primitiveTestRate B P Q / n
    let secant (r : ℝ) := ENNReal.ofReal ((C r - C 0) / r)
    0 < R₀ →
      ENNReal.ofReal ((C R₀ - (1 - binaryEntropy p)) / R₀) ≤
        sSup (secant '' Set.Ioi 0) ∧
      (R - (1 - binaryEntropy p)) / R₀ ≤ (C R₀ - (1 - binaryEntropy p)) / R₀ := by
  dsimp only
  let W := bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)
  let r₀ := primitiveTestCost (primitiveBlockChannel W n) P Q / n
  let secant (r : ℝ) :=
    ENNReal.ofReal ((primitiveCapacity W r - primitiveCapacity W 0) / r)
  intro hr₀
  have hzero : primitiveCapacity W 0 = 1 - binaryEntropy p :=
    primitiveBscRelayCapacity_zero hp.le (by linarith) hp.le (by linarith)
  refine ⟨?_, ?_⟩
  · change _ ≤ sSup (secant '' Set.Ioi 0)
    rw [← hzero]
    exact le_sSup (show secant r₀ ∈ secant '' Set.Ioi 0 from ⟨r₀,hr₀,rfl⟩)
  · apply div_le_div_of_nonneg_right _ hr₀.le
    apply sub_le_sub_right
    exact primitiveCapacity_ge_superLetterCf W hn (kim n hn) P Q

end Reduction

end InfoTheory.PaperProofs.PrimitiveBscRelay
