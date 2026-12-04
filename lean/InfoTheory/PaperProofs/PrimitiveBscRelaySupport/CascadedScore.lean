import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.CascadedDither
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventDecoder
import InfoTheory.Known.Certificates.GrayWynerLossy

/-! Projection and entropy identities for the reverse-cascade law. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.GrayWynerLossy (map_id_eq)
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (probDist_ext)

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

variable {A U : Type} [Fintype A] [Fintype U]

private theorem extendRelayCascade_map_ZUY (R : ProbDist (A × U)) (B₂ B₁ : DMC A A) :
    (extendRelayCascade R B₂ B₁).map (fun a => (a.1.1,a.2)) =
      (testAt (dmcComp B₂ B₁) (Prod.fst : A × U → A)).joint R := by
  classical
  apply probDist_ext
  rintro ⟨⟨z,u⟩,y⟩
  simp only [extendRelayCascade,ProbDist.map,DMC.joint,testAt,dmcComp,Fintype.sum_prod_type,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single u]
    · simp only [true_and,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp [mul_assoc]
    · intro u' _ hu
      simp [hu]
    · simp
  · intro z' _ hz
    simp [hz]
  · simp

/-- The three conditional marginals in the reverse chain are the posterior
relay law, its first BSC image, and its twice-transmitted image. -/
theorem extendRelayCascade_map_test_observations (R : ProbDist (A × U)) (B₂ B₁ : DMC A A) :
    let J := extendRelayCascade R B₂ B₁
    J.map (fun a => (a.1.2,a.1.1.2)) = posteriorExtension R B₂ ∧
      J.map (fun a => (a.2,a.1.1.2)) = posteriorExtension R (dmcComp B₂ B₁) ∧
      J.map (fun a => (a.1.1.1,a.1.1.2)) = R := by
  let J := extendRelayCascade R B₂ B₁
  let K := (testAt B₂ (Prod.fst : A × U → A)).joint R
  dsimp only
  have hfst : J.map Prod.fst = K := by
    rw [map_fst_eq_fst]
    exact dmc_joint_fst _ _
  constructor
  · change J.map (fun a => (a.1.2,a.1.1.2)) = _
    rw [← show (J.map Prod.fst).map (fun a => (a.2,a.1.2)) =
      J.map (fun a => (a.1.2,a.1.1.2)) by rw [map_comp_eq]; rfl,hfst]
    rfl
  constructor
  · change J.map (fun a => (a.2,a.1.1.2)) = _
    rw [← show (J.map (fun a => (a.1.1,a.2))).map (fun a => (a.2,a.1.2)) =
      J.map (fun a => (a.2,a.1.1.2)) by rw [map_comp_eq]; rfl,
      extendRelayCascade_map_ZUY]
    rfl
  · change J.map (fun a => (a.1.1.1,a.1.1.2)) = _
    rw [← show (J.map Prod.fst).map Prod.fst =
      J.map (fun a => (a.1.1.1,a.1.1.2)) by rw [map_comp_eq]; rfl,hfst,map_fst_eq_fst,dmc_joint_fst]

private theorem projected_test_entropy {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
    (P : ProbDist Ω) (W : DMC A B) (z : Ω → A) :
    let J := (testAt W z).joint P
    shannonEntropy (J.map (fun a => (z a.1,a.2)))-shannonEntropy (P.map z) =
      ∑ a, P.pmf a * shannonEntropy (dmcRow W (z a)) := by
  dsimp only
  have hj := test_joint_map P W z id
  change ((testAt W z).joint P).map (fun a => (z a.1,a.2)) = W.joint (P.map z) at hj
  rw [hj,dmc_joint_shannonEntropy,add_sub_cancel_left]
  exact InfoTheory.Known.MarkovSource.sum_map_mul _ P _

/-- In the reverse cascade, the entropy increment of the destination
observation given the relay observation is unchanged when the auxiliary
letter is retained. -/
theorem extendRelayCascade_entropy_ZY (R : ProbDist (A × U)) (B₂ B₁ : DMC A A) :
    let J := extendRelayCascade R B₂ B₁
    shannonEntropy (J.map (fun a => (a.1.1.1,a.2,a.1.1.2))) -
      shannonEntropy (J.map (fun a => (a.1.1.1,a.1.1.2))) =
    shannonEntropy (J.map (fun a => (a.1.1.1,a.2))) -
      shannonEntropy (J.map (fun a => a.1.1.1)) := by
  let J := extendRelayCascade R B₂ B₁
  let W := dmcComp B₂ B₁
  let K := (testAt W (Prod.fst : A × U → A)).joint R
  have h := extendRelayCascade_map_ZUY R B₂ B₁
  change J.map (fun a => (a.1.1,a.2)) = K at h
  have hR : J.map (fun a => a.1.1) = R := by
    have hh := congrArg (fun P : ProbDist ((A × U) × A) => P.map Prod.fst) h
    rw [map_comp_eq, map_fst_eq_fst, dmc_joint_fst] at hh
    exact hh
  let e : (A × U) × A ≃ A × A × U :=
    { toFun := fun a => (a.1.1,a.2,a.1.2)
      invFun := fun a => ((a.1,a.2.2),a.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hYZU := test_entropy R W (Prod.fst : A × U → A) Prod.snd
  have hYZ := projected_test_entropy R W (Prod.fst : A × U → A)
  have he : shannonEntropy (J.map (fun a => (a.1.1.1,a.2,a.1.1.2))) =
      shannonEntropy (K.map (fun a => (a.2,a.1.1,a.1.2))) := by
    rw [← show (J.map (fun a => (a.1.1,a.2))).map e =
      J.map (fun a => (a.1.1.1,a.2,a.1.1.2)) by rw [map_comp_eq]; rfl,h,
      shannonEntropy_map_equiv]
    symm
    exact shannonEntropy_map_equiv (Equiv.prodComm (A × U) A) K
  change shannonEntropy (J.map (fun a => (a.1.1.1,a.2,a.1.1.2))) -
    shannonEntropy (J.map (fun a => a.1.1)) = _
  rw [he,hR]
  have hyz : J.map (fun a => (a.1.1.1,a.2)) = K.map (fun a => (a.1.1,a.2)) := by
    rw [← h,map_comp_eq]
    rfl
  have hz : J.map (fun a => a.1.1.1) = R.map Prod.fst := by
    rw [← hR,map_comp_eq]
    rfl
  rw [hyz,hz]
  have hid : R.map (fun a => (a.1,a.2)) = R := by
    change R.map id = R
    exact map_id_eq R
  dsimp only at hYZU hYZ
  rw [hid] at hYZU
  linarith only [hYZU,hYZ]

/-- The conditional destination entropy given the input and auxiliary is
the expectation of the forward channel's row entropy. -/
theorem extendRelayCascade_entropy_XY (R : ProbDist (A × U)) (B₂ B₁ : DMC A A) :
    let J := extendRelayCascade R B₂ B₁
    let S := (testAt B₂ (Prod.fst : A × U → A)).joint R
    shannonEntropy (J.map (fun a => (a.1.2,a.2,a.1.1.2))) -
      shannonEntropy (J.map (fun a => (a.1.2,a.1.1.2))) =
    ∑ a, S.pmf a * shannonEntropy (dmcRow B₁ a.2) := by
  let S := (testAt B₂ (Prod.fst : A × U → A)).joint R
  let J := extendRelayCascade R B₂ B₁
  let f (a : (A × U) × A) := (a.2,a.1.2)
  have hm : J.map (fun a => (a.1.2,a.1.1.2)) = S.map f := by
    rw [← show (J.map Prod.fst).map f = J.map (fun a => (a.1.2,a.1.1.2)) by
      rw [map_comp_eq]; rfl, map_fst_eq_fst]
    rw [show J.fst = S from dmc_joint_fst _ _]
  have he : shannonEntropy (J.map (fun a => (a.1.2,a.2,a.1.1.2))) =
      shannonEntropy (J.map (fun a => (a.2,a.1.2,a.1.1.2))) := by
    symm
    exact H_map_relabel J (fun a => (a.1.2,a.2,a.1.1.2))
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  change shannonEntropy (J.map (fun a => (a.1.2,a.2,a.1.1.2))) -
    shannonEntropy (J.map (fun a => (a.1.2,a.1.1.2))) = _
  rw [hm,he]
  exact test_entropy S B₁ Prod.snd (fun a => a.1.2)

private theorem posteriorExtension_fst (R : ProbDist (A × U)) (W : DMC A A) :
    (posteriorExtension R W).fst = (W.joint R.fst).snd := by
  rw [← map_snd_eq_snd,← map_fst_eq_fst]
  have h := test_joint_map R W Prod.fst id
  rw [map_fst_eq_fst] at h
  change (((testAt W Prod.fst).joint R).map (fun a => (a.1.1,a.2))) = W.joint R.fst at h
  unfold posteriorExtension
  rw [← h,map_comp_eq,map_comp_eq]
  rfl

private theorem symmetric_uniform_output [Nonempty A] (W : DMC A A)
    (h : ∀ x y, W.trans x y = W.trans y x) :
    (W.joint ProbDist.uniform).snd = ProbDist.uniform := by
  apply probDist_ext
  intro y
  let c := (1:ℝ)/Fintype.card A
  change (∑ x, c*W.trans x y) = c
  simp_rw [h _ y]
  rw [← Finset.mul_sum,W.sum_one,mul_one]

open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (map_fst_eq map_snd_eq)

private theorem reverseCascade_score [Nonempty A] (Q : DMC A U) (B₂ B₁ : DMC A A)
    (h₂ : ∀ x y, B₂.trans x y = B₂.trans y x) (h₁ : ∀ x y, B₁.trans x y = B₁.trans y x)
    (lam E : ℝ) (hrow : ∀ x, shannonEntropy (dmcRow B₁ x) = E) :
    let R := Q.joint ProbDist.uniform
    let J := extendRelayCascade R B₂ B₁
    let X := posteriorExtension R B₂
    let Y := posteriorExtension R (dmcComp B₂ B₁)
    mutualInfo (J.map (fun a => (a.1.2,a.2,a.1.1.2))) -
      lam * condMutualInfo (J.map (fun a => (a.1.1.1,a.1.1.2,a.2))) =
    log2 (Fintype.card A)-E +
      ((1-lam)*condEntropy Y+lam*condEntropy R-condEntropy X) := by
  let P : ProbDist A := ProbDist.uniform
  let R := Q.joint P
  let J := extendRelayCascade R B₂ B₁
  let X := posteriorExtension R B₂
  let Y := posteriorExtension R (dmcComp B₂ B₁)
  let y (a : (((A × U) × A) × A)) := a.2
  let z (a : (((A × U) × A) × A)) := a.1.1.1
  let x (a : (((A × U) × A) × A)) := a.1.2
  let u (a : (((A × U) × A) × A)) := a.1.1.2
  obtain ⟨hx,hy,hz⟩ := extendRelayCascade_map_test_observations R B₂ B₁
  change J.map (fun a => (x a,u a)) = X at hx
  change J.map (fun a => (y a,u a)) = Y at hy
  change J.map (fun a => (z a,u a)) = R at hz
  have hu {S : ProbDist (A × U)} {f : (((A × U) × A) × A) → A}
      (h : J.map (fun a => (f a,u a)) = S) : S.snd = J.map u := by
    rw [← h,map_snd_eq]
  have hRf : R.fst = P := dmc_joint_fst Q P
  have hXf : X.fst = P := by
    rw [posteriorExtension_fst,hRf]
    exact symmetric_uniform_output B₂ h₂
  have hYf : Y.fst = P := by
    rw [posteriorExtension_fst,hRf]
    have hcomp : ((dmcComp B₂ B₁).joint P).snd =
        (B₁.joint (B₂.joint P).snd).snd := by
      apply probDist_ext
      intro b
      simp only [DMC.joint,ProbDist.snd,dmcComp,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hcomp,symmetric_uniform_output B₂ h₂,symmetric_uniform_output B₁ h₁]
  have hbase {S : ProbDist (A × U)} {f : (((A × U) × A) × A) → A}
      (hm : J.map (fun a => (f a,u a)) = S) (hf : S.fst = P) : J.map f = P := by
    rw [← show (J.map (fun a => (f a,u a))).fst = J.map f from map_fst_eq J f u,hm,hf]
  have hZF : J.map z = P := hbase hz hRf
  have hYF : J.map y = P := hbase hy hYf
  have hXF : J.map x = P := hbase hx hXf
  have hXY := extendRelayCascade_entropy_XY R B₂ B₁
  dsimp only at hXY
  simp_rw [hrow,← Finset.sum_mul,ProbDist.sum_one,one_mul] at hXY
  have hZY := extendRelayCascade_entropy_ZY R B₂ B₁
  dsimp only at hZY
  have hUY : shannonEntropy (J.map (fun a => (u a,y a))) =
      shannonEntropy (J.map (fun a => (y a,u a))) :=
    H_map_relabel J (fun a => (y a,u a)) (Equiv.prodComm _ _)
  have hZUY : shannonEntropy (J.map (fun a => (z a,u a,y a))) =
      shannonEntropy (J.map (fun a => (z a,y a,u a))) :=
    H_map_relabel J (fun a => (z a,y a,u a)) ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  change mutualInfo (J.map (fun a => (x a,y a,u a))) -
    lam*condMutualInfo (J.map (fun a => (z a,u a,y a))) = _
  unfold mutualInfo condMutualInfo condEntropy
  simp only [map_fst_eq,map_snd_eq,map_comp_eq,Function.comp_def,hXF,hYF,hy,hUY,hZUY]
  rw [hu hx, hu hy, hu hz]
  have hHp : shannonEntropy P = log2 (Fintype.card A) := shannonEntropy_uniform
  change shannonEntropy (J.map (fun a => (x a,y a,u a))) -
    shannonEntropy (J.map (fun a => (x a,u a))) = E at hXY
  change shannonEntropy (J.map (fun a => (z a,y a,u a))) -
    shannonEntropy (J.map (fun a => (z a,u a))) =
    shannonEntropy (J.map (fun a => (z a,y a))) - shannonEntropy (J.map z) at hZY
  rw [hZF,hz] at hZY
  rw [hx] at hXY
  rw [hHp] at hZY ⊢
  linear_combination -hXY + lam*hZY

private theorem bsc_symmetry {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (x y : Bool) :
    (bsc p h₀ h₁).trans x y = (bsc p h₀ h₁).trans y x := by
  change (if x = y then 1-p else p) = if y = x then 1-p else p
  simp only [eq_comm]

private theorem bsc_power_symmetry {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    {n : ℕ} (x y : Fin n → Bool) :
    ((bsc p h₀ h₁).power n).trans x y = ((bsc p h₀ h₁).power n).trans y x := by
  change (∏ i : Fin n, (bsc p h₀ h₁).trans (x i) (y i)) =
    ∏ i : Fin n, (bsc p h₀ h₁).trans (y i) (x i)
  exact Finset.prod_congr rfl fun i _ => bsc_symmetry h₀ h₁ (x i) (y i)

private theorem bool_row_entropy {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (x : Bool) :
    shannonEntropy (dmcRow (bsc p h₀ h₁) x) = binaryEntropy p := by
  cases x <;> simp [shannonEntropy,dmcRow,bsc,binaryEntropy,add_comm]

private theorem uniform_bsc_one_letter_score {p₁ p₂ : ℝ}
    (h₁ : p₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0:ℝ) 1)
    (Q : DMC Bool U) (lam : ℝ) :
    let W := bscRelayBroadcast p₁ p₂ h₁.1 h₁.2 h₂.1 h₂.2
    let P : ProbDist Bool := ProbDist.uniform
    let R := Q.joint P
    let X := posteriorExtension R (bsc p₂ h₂.1 h₂.2)
    let Y := posteriorExtension R (dmcComp (bsc p₂ h₂.1 h₂.2) (bsc p₁ h₁.1 h₁.2))
    primitiveTestRate W P Q-lam*primitiveTestCost W P Q =
      (1-binaryEntropy p₁)+((1-lam)*condEntropy Y+lam*condEntropy R-condEntropy X) := by
  dsimp only
  let W := bscRelayBroadcast p₁ p₂ h₁.1 h₁.2 h₂.1 h₂.2
  let B₁ := bsc p₁ h₁.1 h₁.2
  let B₂ := bsc p₂ h₂.1 h₂.2
  let P : ProbDist Bool := ProbDist.uniform
  let J := extendRelayCascade (Q.joint P) B₂ B₁
  let e : (((Bool × U) × Bool) × Bool) ≃ ((Bool × Bool × Bool) × U) :=
    { toFun := fun v => ((v.1.2,v.2,v.1.1.1),v.1.1.2)
      invFun := fun v => (((v.1.2.2,v.2),v.1.1),v.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmap : J.map e = primitiveTestJoint W P Q := by
    classical
    apply probDist_ext
    intro w
    have h := show (J.map e).pmf w = J.pmf (e.symm w) by
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (e.symm w)]
      · simp
      · intro t _ ht
        exact ite_eq_right fun he => ht (e.eq_symm_apply.mpr he)
      · simp
    rw [h]
    rcases w with ⟨⟨x,y,z⟩,u⟩
    change (1/2:ℝ)*Q.trans z u*B₂.trans z x*B₁.trans x y =
      (1/2:ℝ)*(B₁.trans x y*B₂.trans x z)*Q.trans z u
    rw [bsc_symmetry h₂.1 h₂.2 z x]
    ring
  change primitiveTestRate W P Q-lam*primitiveTestCost W P Q = _
  unfold primitiveTestRate primitiveTestCost
  rw [← hmap,map_comp_eq,map_comp_eq]
  change mutualInfo (J.map (fun a => (a.1.2,a.2,a.1.1.2))) -
    lam*condMutualInfo (J.map (fun a => (a.1.1.1,a.1.1.2,a.2))) =
      1-binaryEntropy p₁+
        ((1-lam)*condEntropy (posteriorExtension (Q.joint P) (dmcComp B₂ B₁))+
          lam*condEntropy (Q.joint P)-condEntropy (posteriorExtension (Q.joint P) B₂))
  have h := reverseCascade_score Q B₂ B₁ (bsc_symmetry h₂.1 h₂.2) (bsc_symmetry h₁.1 h₁.2)
    lam (binaryEntropy p₁) (bool_row_entropy h₁.1 h₁.2)
  have hlog : log2 (2:ℝ) = 1 := div_self (Real.log_pos one_lt_two).ne'
  simpa only [Fintype.card_bool,Nat.cast_ofNat,hlog] using h

private theorem uniform_bsc_block_score {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁' : p₁ < 1)
    (h₁ : p₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (Q : DMC (Fin n → Bool) U) (lam : ℝ) :
    let W := primitiveBlockChannel (bscRelayBroadcast p₁ p₂ h₁.1 h₁.2 h₂.1 h₂.2) n
    let P := piProdDist (fun _ : Fin n => (ProbDist.uniform : ProbDist Bool))
    let T := primitiveTestJoint W P Q
    primitiveTestRate W P Q-lam*primitiveTestCost W P Q =
      (n:ℝ)*(1-binaryEntropy p₁)+
        ((1-lam)*condEntropy (T.map (fun t => (t.1.2.1,t.2)))+
          lam*condEntropy (T.map (fun t => (t.1.2.2,t.2)))-
            condEntropy (T.map (fun t => (t.1.1,t.2)))) := by
  dsimp only
  let B₁ := (bsc p₁ h₁.1 h₁.2).power n
  let B₂ := (bsc p₂ h₂.1 h₂.2).power n
  let J := extendRelayCascade (Q.joint ProbDist.uniform) B₂ B₁
  have h := reverseCascade_score Q B₂ B₁ (bsc_power_symmetry h₂.1 h₂.2) (bsc_power_symmetry h₁.1 h₁.2)
    lam ((n:ℝ)*binaryEntropy p₁) (bsc_power_row_entropy hp₁ hp₁')
  obtain ⟨hx,hy,hz⟩ := extendRelayCascade_map_test_observations (Q.joint ProbDist.uniform) B₂ B₁
  unfold primitiveTestRate primitiveTestCost
  rw [← uniform_bsc_test_reverse_cascade h₁ h₂ Q]
  simp only [map_comp_eq]
  change mutualInfo (J.map (fun a => (a.1.2,a.2,a.1.1.2))) -
    lam*condMutualInfo (J.map (fun a => (a.1.1.1,a.1.1.2,a.2))) =
      (n:ℝ)*(1-binaryEntropy p₁)+((1-lam)*condEntropy (J.map (fun a => (a.2,a.1.1.2)))+
        lam*condEntropy (J.map (fun a => (a.1.1.1,a.1.1.2)))-
          condEntropy (J.map (fun a => (a.1.2,a.1.1.2))))
  dsimp only at hx hy hz h
  rw [hx,hy,hz,h]
  have hcard : log2 (Fintype.card (Fin n → Bool)) = (n:ℝ) := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    unfold log2
    rw [Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  rw [hcard]
  ring

/-- Corollary 1. For any dependent binary input word, independent BSC noise
in each of the two successive channels yields the stated entropy bound. -/
theorem cascaded_bsc_entropy_tensorization {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Ioo (0:ℝ) (1/2))
    (hp₂ : p₂ ∈ Set.Ioo (0:ℝ) (1/2)) {lam : ℝ} (_hlam : lam ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (_hn : 0 < n) (P : ProbDist (Fin n → Bool)) :
    let h₁ : p₁ ∈ Set.Icc (0:ℝ) 1 := ⟨hp₁.1.le,hp₁.2.le.trans (by norm_num)⟩
    let h₂ : p₂ ∈ Set.Icc (0:ℝ) 1 := ⟨hp₂.1.le,hp₂.2.le.trans (by norm_num)⟩
    let X := (((bsc p₂ h₂.1 h₂.2).power n).joint P).snd
    let Y := (((bsc p₁ h₁.1 h₁.2).power n).joint X).snd
    ∃ m ∈ Set.Icc (0:ℝ) (1/2), (∀ x ∈ Set.Icc (0:ℝ) (1/2),
        cascadedBscObjective p₁ p₂ lam x ≤ cascadedBscObjective p₁ p₂ lam m) ∧
      (1-lam)*shannonEntropy Y+lam*shannonEntropy P-shannonEntropy X ≤
        (n:ℝ)*cascadedBscObjective p₁ p₂ lam m := by
  let h₁ : p₁ ∈ Set.Icc (0:ℝ) 1 := ⟨hp₁.1.le,hp₁.2.le.trans (by norm_num)⟩
  let h₂ : p₂ ∈ Set.Icc (0:ℝ) 1 := ⟨hp₂.1.le,hp₂.2.le.trans (by norm_num)⟩
  let D := 1-binaryEntropy p₁
  let W := bscRelayBroadcast p₁ p₂ h₁.1 h₁.2 h₂.1 h₂.2
  let Q := cascadedDitherTest P
  let Pᵤ (i : Fin n) : ProbDist Bool := ProbDist.uniform
  obtain ⟨m,hm,hmax⟩ := cascadedBscObjective_max_exists lam h₁ h₂
  let F := cascadedBscObjective p₁ p₂ lam m
  have hscalar (i : Fin n) (V : Type) [Fintype V] (T : DMC Bool V) :
      primitiveTestRate W (Pᵤ i) T-lam*primitiveTestCost W (Pᵤ i) T ≤ D+F := by
    have hscore := uniform_bsc_one_letter_score h₁ h₂ T lam
    rw [hscore]
    obtain ⟨m',hm',_,hT⟩ := cascadedBsc_conditional_oneLetter_bound (U := V) lam h₁ h₂
    have hle := (hT (T.joint ProbDist.uniform)).trans (hmax m' ⟨hm'.1,hm'.2.trans (by norm_num)⟩)
    exact add_le_add le_rfl hle
  have h := primitive_product_test_lagrangian W Pᵤ Q lam (fun _ => D+F) hscalar
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hscore := uniform_bsc_block_score hp₁.1 (hp₁.2.trans (by norm_num)) h₁ h₂ n Q lam
  rw [hscore] at h
  obtain ⟨hx,hy,hz⟩ := cascadedDither_conditional_entropies P h₁ h₂
  rw [hx,hy,hz] at h
  refine ⟨m,hm,fun x hx => hmax x ⟨hx.1,hx.2.trans (by norm_num)⟩,?_⟩
  dsimp only [D] at h
  linarith only [h]

end InfoTheory.PaperProofs.PrimitiveBscRelay
