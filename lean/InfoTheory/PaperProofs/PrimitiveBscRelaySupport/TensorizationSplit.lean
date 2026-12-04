import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TensorizationEnvelope

/-! Conditioning a relay test on either side of an independent block split. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (probDist_ext)

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

section CoordinateTests

variable {A B Z₁ Z₂ U C D : Type}
  [Fintype A] [Fintype B] [Fintype Z₁] [Fintype Z₂] [Fintype U] [Fintype C] [Fintype D]

private noncomputable def leftBlockTest (P₂ : ProbDist B) (Q : DMC (Z₁ × Z₂) U)
    (z₂ : B → Z₂) (f₂ : B → C) : DMC Z₁ (C × U) := by
  classical
  refine {
    trans := fun z v => ∑ b, if f₂ b = v.1 then P₂.pmf b * Q.trans (z,z₂ b) v.2 else 0
    nonneg := fun z v => Finset.sum_nonneg fun b _ => ?_
    sum_one := fun z => ?_ }
  · split_ifs
    · exact mul_nonneg (P₂.nonneg b) (Q.nonneg _ _)
    · exact le_rfl
  · rw [Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type, Finset.sum_ite_irrel, ← Finset.mul_sum, Q.sum_one, mul_one]
    simpa using P₂.sum_one

private noncomputable def rightBlockTest (P₁ : ProbDist A) (Q : DMC (Z₁ × Z₂) U)
    (z₁ : A → Z₁) (f₁ : A → D) : DMC Z₂ (D × U) := by
  classical
  refine {
    trans := fun z v => ∑ a, if f₁ a = v.1 then P₁.pmf a * Q.trans (z₁ a,z) v.2 else 0
    nonneg := fun z v => Finset.sum_nonneg fun a _ => ?_
    sum_one := fun z => ?_ }
  · split_ifs
    · exact mul_nonneg (P₁.nonneg a) (Q.nonneg _ _)
    · exact le_rfl
  · rw [Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type, Finset.sum_ite_irrel, ← Finset.mul_sum, Q.sum_one, mul_one]
    simpa using P₁.sum_one

private theorem leftBlockTest_joint (P₁ : ProbDist A) (P₂ : ProbDist B) (Q : DMC (Z₁ × Z₂) U)
    (z₁ : A → Z₁) (z₂ : B → Z₂) (f₂ : B → C) :
    (((testAt Q (fun s : A × B => (z₁ s.1,z₂ s.2))).joint (P₁.prod P₂)).map
      (fun s => (s.1.1,f₂ s.1.2,s.2))) = (testAt (leftBlockTest P₂ Q z₂ f₂) z₁).joint P₁ := by
  classical
  apply probDist_ext
  intro ⟨a,c,u⟩
  simp only [ProbDist.map, DMC.joint, testAt, ProbDist.prod, leftBlockTest, Fintype.sum_prod_type,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · simp only [true_and]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : f₂ b = c
    · simp [h, mul_assoc]
    · simp [h]
  · intro a' _ h
    simp [h]
  · simp

private theorem rightBlockTest_joint (P₁ : ProbDist A) (P₂ : ProbDist B) (Q : DMC (Z₁ × Z₂) U)
    (z₁ : A → Z₁) (z₂ : B → Z₂) (f₁ : A → D) :
    (((testAt Q (fun s : A × B => (z₁ s.1,z₂ s.2))).joint (P₁.prod P₂)).map
      (fun s => (s.1.2,f₁ s.1.1,s.2))) = (testAt (rightBlockTest P₁ Q z₁ f₁) z₂).joint P₂ := by
  classical
  apply probDist_ext
  intro ⟨b,c,u⟩
  simp only [ProbDist.map, DMC.joint, testAt, ProbDist.prod, rightBlockTest, Fintype.sum_prod_type,
    Prod.mk.injEq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single b]
  · by_cases h : f₁ a = c
    · simp [h, mul_assoc, mul_left_comm]
    · simp [h]
  · intro b' _ h
    simp [h]
  · simp

end CoordinateTests

section ProductMarginals

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

private theorem prod_map_pair (P₁ : ProbDist A) (P₂ : ProbDist B) (f : A → C) (g : B → D) :
    (P₁.prod P₂).map (fun s => (f s.1,g s.2)) = (P₁.map f).prod (P₂.map g) := by
  classical
  apply probDist_ext
  intro ⟨c,d⟩
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h₁ : f a = c <;> by_cases h₂ : g b = d <;> simp [h₁,h₂]

private theorem test_map_base (P : ProbDist A) (Q : DMC B C) (z : A → B) (f : A → D) :
    ((testAt Q z).joint P).map (fun s => f s.1) = P.map f := by
  rw [← show (((testAt Q z).joint P).map Prod.fst).map f =
    ((testAt Q z).joint P).map (fun s => f s.1) by rw [map_comp_eq]; rfl,
    map_fst_eq_fst, dmc_joint_fst]

end ProductMarginals

section ConditionalFactorization

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

private theorem condMutualInfo_eq_zero_of_factorization
    (R : ProbDist (A × B × C)) (f : A → C → ℝ) (g : B → C → ℝ)
    (hf : ∀ a c, 0 ≤ f a c) (hg : ∀ b c, 0 ≤ g b c)
    (h : ∀ a b c, R.pmf (a,b,c) = f a c * g b c) :
    condMutualInfo R = 0 := by
  classical
  rw [condMutualInfo_eq_zero_iff]
  apply probDist_ext
  intro ⟨a,b,c⟩
  let F := ∑ a, f a c
  let G := ∑ b, g b c
  have hac : (R.map (fun t => (t.1,t.2.2))).pmf (a,c) = f a c * G := by
    simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq, h]
    rw [Finset.sum_eq_single a]
    · simp [G, Finset.mul_sum]
    · intro a' _ ha'
      simp [ha']
    · simp
  have hbc : (R.map (fun t => (t.2.1,t.2.2))).pmf (b,c) = F * g b c := by
    simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq, h, F, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a' _
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      simp [hb']
    · simp
  have hc : (R.map (fun t => t.2.2)).pmf c = F * G := by
    simp only [ProbDist.map, Fintype.sum_prod_type, h, F, G, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a' _
    simp [Finset.mul_sum]
  change R.pmf (a,b,c) =
    if (R.map (fun t => t.2.2)).pmf c = 0 then 0 else
      (R.map (fun t => (t.1,t.2.2))).pmf (a,c) *
        (R.map (fun t => (t.2.1,t.2.2))).pmf (b,c) / (R.map (fun t => t.2.2)).pmf c
  rw [h,hac,hbc,hc]
  by_cases hc' : F * G = 0
  · rw [ite_eq_left hc']
    rcases mul_eq_zero.mp hc' with hF | hG
    · have hle : f a c ≤ F := Finset.single_le_sum (fun i _ => hf i c) (Finset.mem_univ a)
      rw [le_antisymm (hle.trans_eq hF) (hf a c), zero_mul]
    · have hle : g b c ≤ G := Finset.single_le_sum (fun i _ => hg i c) (Finset.mem_univ b)
      rw [le_antisymm (hle.trans_eq hG) (hg b c), mul_zero]
  · rw [ite_eq_right hc']
    apply (eq_div_iff hc').mpr
    ring

end ConditionalFactorization

section ConditionalMaps

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

private noncomputable def conditionalMap (J : ProbDist Ω) (f : Ω → A) (g : Ω → B) : ℝ :=
  shannonEntropy (J.map (fun a => (f a,g a))) - shannonEntropy (J.map g)

private theorem conditionalMap_chain (J : ProbDist Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    conditionalMap J (fun a => (f a,g a)) h =
      conditionalMap J f h + conditionalMap J g (fun a => (f a,h a)) := by
  have he := H_map_relabel J (fun a => ((f a,g a),h a))
    ({ toFun := fun a => (a.1.2,a.1.1,a.2)
       invFun := fun a => ((a.2.1,a.1),a.2.2)
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : (A × B) × C ≃ B × A × C)
  unfold conditionalMap
  change shannonEntropy (J.map (fun a => (g a,f a,h a))) = _ at he
  linarith only [he]

private theorem conditionalMap_sub (J : ProbDist Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    conditionalMap J f h - conditionalMap J f (fun a => (g a,h a)) =
      condMutualInfo (J.map (fun a => (f a,g a,h a))) := by
  unfold conditionalMap condMutualInfo
  simp only [map_comp_eq, Function.comp_def]
  ring

private theorem conditionalMap_equiv (J : ProbDist Ω) (f : Ω → A) (g : Ω → B) (e : B ≃ C) :
    conditionalMap J f (e ∘ g) = conditionalMap J f g := by
  unfold conditionalMap
  have he := H_map_relabel J (fun a => (f a,g a)) ((Equiv.refl A).prodCongr e)
  change shannonEntropy (J.map (fun a => (f a,e (g a)))) = _ at he
  simp only [Function.comp_apply]
  rw [he,H_map_relabel]

end ConditionalMaps

section CoordinateInformation

variable {X₁ Y₁ Z₁ X₂ Y₂ Z₂ U : Type}
  [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂] [Fintype U]

private abbrev SplitSpace (X₁ Y₁ Z₁ X₂ Y₂ Z₂ U : Type) :=
  ((X₁ × Y₁ × Z₁) × (X₂ × Y₂ × Z₂)) × U

private noncomputable def splitJoint
    (P₁ : ProbDist (X₁ × Y₁ × Z₁)) (P₂ : ProbDist (X₂ × Y₂ × Z₂))
    (Q : DMC (Z₁ × Z₂) U) : ProbDist (SplitSpace X₁ Y₁ Z₁ X₂ Y₂ Z₂ U) :=
  (testAt Q (fun s : (X₁ × Y₁ × Z₁) × (X₂ × Y₂ × Z₂) => (s.1.2.2,s.2.2.2))).joint (P₁.prod P₂)

private theorem equiv_map_pmf {A B : Type} [Fintype A] [Fintype B]
    (R : ProbDist A) (e : A ≃ B) (b : B) : (R.map e).pmf b = R.pmf (e.symm b) := by
  classical
  change (∑ a, if e a = b then R.pmf a else 0) = _
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    exact ite_eq_right (fun he => ha ((e.eq_symm_apply).mpr he))
  · simp

private theorem split_right_conditional_indep
    (P₁ : ProbDist (X₁ × Y₁ × Z₁)) (P₂ : ProbDist (X₂ × Y₂ × Z₂))
    (Q : DMC (Z₁ × Z₂) U) :
    condMutualInfo ((splitJoint P₁ P₂ Q).map
      (fun w => (w.1.2.1,w.1.1.1,((w.1.1.2.1,w.1.1.2.2),(w.1.2.2.1,w.2))))) = 0 := by
  let e : SplitSpace X₁ Y₁ Z₁ X₂ Y₂ Z₂ U ≃
      ((X₂ × X₁ × ((Y₁ × Z₁) × (Y₂ × U))) × Z₂) :=
    { toFun := fun w => ((w.1.2.1,w.1.1.1,((w.1.1.2.1,w.1.1.2.2),(w.1.2.2.1,w.2))),w.1.2.2.2)
      invFun := fun w => (((w.1.2.1,w.1.2.2.1.1,w.1.2.2.1.2),(w.1.1,w.1.2.2.2.1,w.2)),w.1.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let J := splitJoint P₁ P₂ Q
  have hmap : J.map (fun w => (w.1.2.1,w.1.1.1,((w.1.1.2.1,w.1.1.2.2),(w.1.2.2.1,w.2)))) =
      (J.map e).fst := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
  rw [hmap]
  refine condMutualInfo_eq_zero_of_factorization _
    (fun x c => ∑ z, P₂.pmf (x,c.2.1,z) * Q.trans (c.1.2,z) c.2.2)
    (fun x c => P₁.pmf (x,c.1.1,c.1.2))
    (fun x c => Finset.sum_nonneg fun z _ => mul_nonneg (P₂.nonneg _) (Q.nonneg _ _))
    (fun x c => P₁.nonneg _) ?_
  rintro x₂ x₁ ⟨⟨y₁,z₁⟩,y₂,u⟩
  change (∑ z, (J.map e).pmf ((x₂,x₁,((y₁,z₁),(y₂,u))),z)) =
    (∑ z, P₂.pmf (x₂,y₂,z) * Q.trans (z₁,z) u) * P₁.pmf (x₁,y₁,z₁)
  simp only [equiv_map_pmf, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  change P₁.pmf (x₁,y₁,z₁) * P₂.pmf (x₂,y₂,z) * Q.trans (z₁,z) u = _
  ring

private noncomputable def splitLeftTest (P₂ : ProbDist (X₂ × Y₂ × Z₂))
    (Q : DMC (Z₁ × Z₂) U) : DMC Z₁ (Y₂ × U) :=
  leftBlockTest P₂ Q (fun a => a.2.2) (fun a => a.2.1)

private noncomputable def splitRightTest (P₁ : ProbDist (X₁ × Y₁ × Z₁))
    (Q : DMC (Z₁ × Z₂) U) : DMC Z₂ ((Y₁ × Z₁) × U) :=
  rightBlockTest P₁ Q (fun a => a.2.2) (fun a => a.2)

open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (map_fst_eq map_snd_eq)

/-- A relay test over an independent two-block law splits into valid tests.
The sum of the rates of the two tests dominates the original rate, and the
two pipe costs add exactly. -/
theorem independent_relay_test_split (W₁ : DMC X₁ (Y₁ × Z₁)) (W₂ : DMC X₂ (Y₂ × Z₂))
    (P₁ : ProbDist X₁) (P₂ : ProbDist X₂) (Q : DMC (Z₁ × Z₂) U) :
    let J := splitJoint (W₁.joint P₁) (W₂.joint P₂) Q
    let Q₁ := splitLeftTest (W₂.joint P₂) Q
    let Q₂ := splitRightTest (W₁.joint P₁) Q
    mutualInfo (J.map (fun w => ((w.1.1.1,w.1.2.1),(w.1.1.2.1,w.1.2.2.1),w.2))) ≤
      primitiveTestRate W₁ P₁ Q₁ + primitiveTestRate W₂ P₂ Q₂ ∧
    condMutualInfo (J.map (fun w => ((w.1.1.2.2,w.1.2.2.2),w.2,(w.1.1.2.1,w.1.2.2.1)))) =
      primitiveTestCost W₁ P₁ Q₁ + primitiveTestCost W₂ P₂ Q₂ := by
  dsimp only
  let Ω := SplitSpace X₁ Y₁ Z₁ X₂ Y₂ Z₂ U
  let L₁ := W₁.joint P₁
  let L₂ := W₂.joint P₂
  let J := splitJoint L₁ L₂ Q
  let Q₁ := splitLeftTest L₂ Q
  let Q₂ := splitRightTest L₁ Q
  let x₁ (w : Ω) := w.1.1.1
  let x₂ (w : Ω) := w.1.2.1
  let y₁ (w : Ω) := w.1.1.2.1
  let y₂ (w : Ω) := w.1.2.2.1
  let z₁ (w : Ω) := w.1.1.2.2
  let z₂ (w : Ω) := w.1.2.2.2
  let u (w : Ω) := w.2
  let x (w : Ω) := (x₁ w,x₂ w)
  let y (w : Ω) := (y₁ w,y₂ w)
  let z (w : Ω) := (z₁ w,z₂ w)
  let s (w : Ω) := (y₁ w,y₂ w,u w)
  let t (w : Ω) := ((y₁ w,z₁ w),(y₂ w,u w))
  let o₁ (w : Ω) := (w.1.1,y₂ w,u w)
  let o₂ (w : Ω) := (w.1.2,(y₁ w,z₁ w),u w)
  let B := L₁.prod L₂
  have hbase {A : Type} [Fintype A] (f : (X₁ × Y₁ × Z₁) × (X₂ × Y₂ × Z₂) → A) :
      J.map (fun a => f a.1) = B.map f :=
    test_map_base B Q (fun a => (a.1.2.2,a.2.2.2)) f
  have h₁ : J.map o₁ = primitiveTestJoint W₁ P₁ Q₁ :=
    leftBlockTest_joint L₁ L₂ Q (fun a => a.2.2) (fun a => a.2.2) (fun a => a.2.1)
  have h₂ : J.map o₂ = primitiveTestJoint W₂ P₂ Q₂ :=
    rightBlockTest_joint L₁ L₂ Q (fun a => a.2.2) (fun a => a.2.2) (fun a => a.2)
  have hX : J.map x = P₁.prod P₂ := by
    change J.map (fun a => (a.1.1.1,a.1.2.1)) = _
    rw [hbase (fun a => (a.1.1,a.2.1))]
    unfold B
    rw [prod_map_pair, map_fst_eq_fst, map_fst_eq_fst, dmc_joint_fst, dmc_joint_fst]
  have hX₁ : J.map x₁ = P₁ := by
    rw [← show (J.map x).map Prod.fst = J.map x₁ by rw [map_comp_eq]; rfl,hX]
    rw [map_fst_eq_fst]
    apply probDist_ext
    intro a
    change (∑ b, P₁.pmf a * P₂.pmf b) = _
    rw [← Finset.mul_sum,P₂.sum_one,mul_one]
  have hX₂ : J.map x₂ = P₂ := by
    rw [← show (J.map x).map Prod.snd = J.map x₂ by rw [map_comp_eq]; rfl,hX]
    rw [map_snd_eq_snd]
    apply probDist_ext
    intro b
    change (∑ a, P₁.pmf a * P₂.pmf b) = _
    rw [← Finset.sum_mul,P₁.sum_one,one_mul]
  let eS : ((Y₁ × Y₂) × U) ≃ Y₁ × Y₂ × U := Equiv.prodAssoc _ _ _
  let eUS : U × (Y₁ × Y₂) ≃ Y₁ × Y₂ × U :=
    (Equiv.prodComm _ _).trans eS
  let eT : Z₁ × (Y₁ × Y₂ × U) ≃ (Y₁ × Z₁) × (Y₂ × U) :=
    { toFun := fun a => ((a.2.1,a.1),a.2.2)
      invFun := fun a => (a.1.2,a.1.1,a.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : ((Y₁ × Z₁) × (Y₂ × U)) ≃ Y₂ × (Y₁ × Z₁) × U :=
    { toFun := fun a => (a.2.1,a.1,a.2.2)
      invFun := fun a => (a.2.1,a.1,a.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eH : Z₁ × X₁ × (Y₁ × Y₂ × U) ≃ X₁ × (Y₁ × Z₁) × (Y₂ × U) :=
    { toFun := fun a => (a.2.1,(a.2.2.1,a.1),a.2.2.2)
      invFun := fun a => (a.2.1.2,a.1,a.2.1.1,a.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs {A : Type} [Fintype A] (f : Ω → A) : conditionalMap J f s =
      conditionalMap J f (fun w => (y w,u w)) :=
    conditionalMap_equiv J f (fun w => (y w,u w)) eS
  have hus {A : Type} [Fintype A] (f : Ω → A) : conditionalMap J f s =
      conditionalMap J f (fun w => (u w,y w)) :=
    conditionalMap_equiv J f (fun w => (u w,y w)) eUS
  have ht {A : Type} [Fintype A] (f : Ω → A) : conditionalMap J f t =
      conditionalMap J f (fun w => (z₁ w,s w)) :=
    conditionalMap_equiv J f (fun w => (z₁ w,s w)) eT
  have hr {A : Type} [Fintype A] (f : Ω → A) :
      conditionalMap J f (fun w => (y₂ w,(y₁ w,z₁ w),u w)) = conditionalMap J f t :=
    conditionalMap_equiv J f t eR
  have hh : conditionalMap J x₂ (fun w => (x₁ w,t w)) =
      conditionalMap J x₂ (fun w => (z₁ w,x₁ w,s w)) :=
    conditionalMap_equiv J x₂ (fun w => (z₁ w,x₁ w,s w)) eH
  have hci := conditionalMap_sub J x₂ x₁ t
  rw [show condMutualInfo (J.map (fun w => (x₂ w,x₁ w,t w))) = 0 from
    split_right_conditional_indep L₁ L₂ Q] at hci
  have hmono := condMutualInfo_nonneg (J.map (fun w => (x₂ w,z₁ w,x₁ w,s w)))
  rw [← conditionalMap_sub J x₂ z₁ (fun w => (x₁ w,s w)), ← hh] at hmono
  have hrate₀ : conditionalMap J x₁ s + conditionalMap J x₂ t ≤ conditionalMap J x s := by
    rw [conditionalMap_chain J x₁ x₂ s]
    linarith only [hci,hmono]
  have hC {A B : Type} [Fintype A] [Fintype B] (f : Ω → A) (g : Ω → B) :
      mutualInfo (J.map (fun a => (f a,g a))) =
        shannonEntropy (J.map f) - conditionalMap J f g := by
    unfold mutualInfo conditionalMap
    simp only [map_fst_eq,map_snd_eq]
    ring
  have hrate₁ : primitiveTestRate W₁ P₁ Q₁ =
      mutualInfo (J.map (fun a => (x₁ a,s a))) := by
    unfold primitiveTestRate
    rw [← h₁,map_comp_eq]
    rfl
  have hrate₂ : primitiveTestRate W₂ P₂ Q₂ =
      mutualInfo (J.map (fun a => (x₂ a,(y₂ a,(y₁ a,z₁ a),u a)))) := by
    unfold primitiveTestRate
    rw [← h₂,map_comp_eq]
    rfl
  constructor
  · change mutualInfo (J.map (fun a => (x a,y a,u a))) ≤ _
    rw [hrate₁,hrate₂,hC,hC,hC,hX,hX₁,hX₂,shannonEntropy_prod,hr,← hs]
    linarith only [hrate₀]
  · change condMutualInfo (J.map (fun a => (z a,u a,y a))) = _
    have hb : conditionalMap J z y = conditionalMap J z₁ y₁ + conditionalMap J z₂ y₂ := by
      let e : (Z₁ × Y₁) × (Z₂ × Y₂) ≃ (Z₁ × Z₂) × (Y₁ × Y₂) :=
        { toFun := fun a => ((a.1.1,a.2.1),(a.1.2,a.2.2))
          invFun := fun a => ((a.1.1,a.2.1),(a.1.2,a.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have he := H_map_relabel J (fun a => ((z₁ a,y₁ a),(z₂ a,y₂ a))) e
      change shannonEntropy (J.map (fun a => (z a,y a))) = _ at he
      unfold conditionalMap
      rw [he, hbase (fun a => ((a.1.2.2,a.1.2.1),(a.2.2.2,a.2.2.1))),
        hbase (fun a => (a.1.2.1,a.2.2.1))]
      have hleft {A : Type} [Fintype A] (f : X₁ × Y₁ × Z₁ → A) :
          B.map (fun a => f a.1) = L₁.map f := by
        rw [← show (B.map Prod.fst).map f = B.map (fun a => f a.1) by rw [map_comp_eq]; rfl,
          map_fst_eq_fst]
        congr 1
        apply probDist_ext
        intro a
        change (∑ b, L₁.pmf a * L₂.pmf b) = _
        rw [← Finset.mul_sum,L₂.sum_one,mul_one]
      have hright {A : Type} [Fintype A] (f : X₂ × Y₂ × Z₂ → A) :
          B.map (fun a => f a.2) = L₂.map f := by
        rw [← show (B.map Prod.snd).map f = B.map (fun a => f a.2) by rw [map_comp_eq]; rfl,
          map_snd_eq_snd]
        congr 1
        apply probDist_ext
        intro b
        change (∑ a, L₁.pmf a * L₂.pmf b) = _
        rw [← Finset.sum_mul,L₁.sum_one,one_mul]
      rw [hbase (fun a => (a.1.2.2,a.1.2.1)),hbase (fun a => a.1.2.1),
        hbase (fun a => (a.2.2.2,a.2.2.1)),hbase (fun a => a.2.2.1),
        hleft (fun a => (a.2.2,a.2.1)),hleft (fun a => a.2.1),
        hright (fun a => (a.2.2,a.2.1)),hright (fun a => a.2.1)]
      unfold B
      rw [prod_map_pair L₁ L₂ (fun a => (a.2.2,a.2.1)) (fun a => (a.2.2,a.2.1)),
        prod_map_pair L₁ L₂ (fun a => a.2.1) (fun a => a.2.1),
        shannonEntropy_prod,shannonEntropy_prod]
      ring
    have ha : conditionalMap J z s =
        conditionalMap J z₁ s + conditionalMap J z₂ t := by
      rw [conditionalMap_chain J z₁ z₂ s, ← ht]
    have hcost₁ : primitiveTestCost W₁ P₁ Q₁ =
        conditionalMap J z₁ y₁ - conditionalMap J z₁ s := by
      unfold primitiveTestCost
      rw [← h₁,map_comp_eq, ← conditionalMap_sub]
      have h := conditionalMap_equiv J z₁ s
        ({ toFun := fun a => ((a.2.1,a.2.2),a.1)
           invFun := fun a => (a.2,a.1)
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl } : Y₁ × Y₂ × U ≃ (Y₂ × U) × Y₁)
      exact congrArg (conditionalMap J z₁ y₁ - ·) h
    have hcost₂ : primitiveTestCost W₂ P₂ Q₂ =
        conditionalMap J z₂ y₂ - conditionalMap J z₂ t := by
      unfold primitiveTestCost
      rw [← h₂,map_comp_eq, ← conditionalMap_sub]
      have h := conditionalMap_equiv J z₂ t
        ({ toFun := fun a => ((a.1,a.2.2),a.2.1)
           invFun := fun a => (a.1.1,a.2,a.1.2)
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl } :
           (Y₁ × Z₁) × (Y₂ × U) ≃ ((Y₁ × Z₁) × U) × Y₂)
      exact congrArg (conditionalMap J z₂ y₂ - ·) h
    rw [← conditionalMap_sub, ← hus, hcost₁,hcost₂,hb,ha]
    ring

end CoordinateInformation

section ProductBlock

open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (map_fst_eq map_snd_eq)
variable {Ω A B C A' B' C' : Type}
  [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

private theorem mutualInfo_relabel (J : ProbDist Ω) (f : Ω → A) (g : Ω → B)
    (e : A ≃ A') (d : B ≃ B') :
    mutualInfo (J.map (fun a => (e (f a),d (g a)))) =
      mutualInfo (J.map (fun a => (f a,g a))) := by
  have hf : shannonEntropy (J.map (fun a => e (f a))) = _ := H_map_relabel J f e
  have hg : shannonEntropy (J.map (fun a => d (g a))) = _ := H_map_relabel J g d
  have hfg : shannonEntropy (J.map (fun a => (e (f a),d (g a)))) = _ :=
    H_map_relabel J (fun a => (f a,g a)) (e.prodCongr d)
  unfold mutualInfo
  simp only [map_fst_eq,map_snd_eq,hf,hg,hfg]

private theorem condMutualInfo_relabel (J : ProbDist Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C)
    (e : A ≃ A') (d : B ≃ B') (k : C ≃ C') :
    condMutualInfo (J.map (fun a => (e (f a),d (g a),k (h a)))) =
      condMutualInfo (J.map (fun a => (f a,g a,h a))) := by
  have hfh : shannonEntropy (J.map (fun a => (e (f a),k (h a)))) = _ :=
    H_map_relabel J (fun a => (f a,h a)) (e.prodCongr k)
  have hgh : shannonEntropy (J.map (fun a => (d (g a),k (h a)))) = _ :=
    H_map_relabel J (fun a => (g a,h a)) (d.prodCongr k)
  have hfgh : shannonEntropy (J.map (fun a => (e (f a),d (g a),k (h a)))) = _ :=
    H_map_relabel J (fun a => (f a,g a,h a)) (e.prodCongr (d.prodCongr k))
  have hh : shannonEntropy (J.map (fun a => k (h a))) = _ := H_map_relabel J h k
  unfold condMutualInfo
  simp only [map_comp_eq,Function.comp_def,hfh,hgh,hfgh,hh]

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]

private def splitBlockEquiv (n : ℕ) :
    (((Fin (n + 1) → X) × (Fin (n + 1) → Y) × (Fin (n + 1) → Z)) × U) ≃
      SplitSpace X Y Z (Fin n → X) (Fin n → Y) (Fin n → Z) U :=
  (((piSuccEquiv X n).prodCongr ((piSuccEquiv Y n).prodCongr (piSuccEquiv Z n))).trans
    { toFun := fun a => ((a.1.1,a.2.1.1,a.2.2.1),(a.1.2,a.2.1.2,a.2.2.2))
      invFun := fun a => ((a.1.1,a.2.1),(a.1.2.1,a.2.2.1),(a.1.2.2,a.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).prodCongr (Equiv.refl U)

private theorem splitBlock_map_joint (W : DMC X (Y × Z)) (n : ℕ) (P : Fin (n + 1) → ProbDist X)
    (Q : DMC (Fin (n + 1) → Z) U) :
    ((primitiveTestJoint (primitiveBlockChannel W (n+1)) (piProdDist P) Q).map
      (splitBlockEquiv n)) =
      splitJoint (W.joint (P 0))
        ((primitiveBlockChannel W n).joint (piProdDist (fun i => P i.succ)))
        (testAt Q (piSuccEquiv Z n).symm) := by
  apply probDist_ext
  rintro ⟨⟨⟨x,y,z⟩,x',y',z'⟩,u⟩
  rw [equiv_map_pmf]
  change ((∏ i : Fin (n+1), (P i).pmf ((Fin.cons x x' : Fin (n+1) → X) i)) *
     (∏ i : Fin (n+1), W.trans ((Fin.cons x x' : Fin (n+1) → X) i)
       ((Fin.cons y y' : Fin (n+1) → Y) i,(Fin.cons z z' : Fin (n+1) → Z) i))) *
       Q.trans (Fin.cons z z') u =
     ((P 0).pmf x * W.trans x (y,z)) *
       ((∏ i : Fin n, (P i.succ).pmf (x' i)) *
         (∏ i : Fin n, W.trans (x' i) (y' i,z' i))) * Q.trans (Fin.cons z z') u
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

private theorem primitiveTest_emptyBlock (W : DMC X (Y × Z)) (P : ProbDist (Fin 0 → X))
    (Q : DMC (Fin 0 → Z) U) :
    primitiveTestRate (primitiveBlockChannel W 0) P Q = 0 ∧
      primitiveTestCost (primitiveBlockChannel W 0) P Q = 0 := by
  let J := primitiveTestJoint (primitiveBlockChannel W 0) P Q
  have hH : ∀ R : ProbDist (Fin 0 → X), shannonEntropy R = 0 := by
    intro R
    have h₁ := shannonEntropy_le_log2_card R
    have h₂ := shannonEntropy_nonneg R
    rw [Fintype.card_unique] at h₁
    simp [log2] at h₁
    exact le_antisymm h₁ h₂
  have hproj {A B : Type} [Fintype A] [Fintype B] [Unique A]
      (f : ((Fin 0 → X) × (Fin 0 → Y) × (Fin 0 → Z)) × U → A)
      (g : ((Fin 0 → X) × (Fin 0 → Y) × (Fin 0 → Z)) × U → B) :
      shannonEntropy (J.map (fun a => (f a,g a))) = shannonEntropy (J.map g) := by
    rw [← H_map_relabel J (fun a => (f a,g a)) (Equiv.uniqueProd B A)]
    rfl
  unfold primitiveTestRate primitiveTestCost mutualInfo condMutualInfo
  simp only [map_fst_eq,map_snd_eq,map_comp_eq,Function.comp_def]
  change (shannonEntropy (J.map _) + shannonEntropy (J.map _) -
      shannonEntropy (J.map _) = 0) ∧ _
  constructor
  · rw [hH,hproj (fun a => a.1.1) (fun a => (a.1.2.1,a.2))]
    ring
  · rw [hproj (fun a => a.1.2.2) (fun a => a.1.2.1),
      hproj (fun a => a.1.2.2) (fun a => (a.2,a.1.2.1))]
    ring

private structure CoordinateTest (Z : Type) [Fintype Z] where
  alphabet : Type
  finite : Fintype alphabet
  test : @DMC Z alphabet _ finite

set_option maxHeartbeats 1000000 in
/-- Any memoryless product input and finite relay test can be split into a family
of single-letter tests, with additive pipe cost and no decrease in total rate. -/
theorem primitive_product_test_decomposition (W : DMC X (Y × Z)) (n : ℕ)
    (P : Fin n → ProbDist X) (Q : DMC (Fin n → Z) U) :
    ∃ (V : Fin n → Type) (_ : ∀ i, Fintype (V i)) (T : ∀ i, DMC Z (V i)),
      primitiveTestRate (primitiveBlockChannel W n) (piProdDist P) Q ≤
        ∑ i, primitiveTestRate W (P i) (T i) ∧
      primitiveTestCost (primitiveBlockChannel W n) (piProdDist P) Q =
        ∑ i, primitiveTestCost W (P i) (T i) := by
  induction n generalizing U with
  | zero =>
    obtain ⟨hr,hc⟩ := primitiveTest_emptyBlock W (piProdDist P) Q
    exact ⟨fun _ => Unit,fun _ => inferInstance,fun i => Fin.elim0 i,by simp [hr,hc]⟩
  | succ n ih =>
    let W' := primitiveBlockChannel W n
    let P' (i : Fin n) := P i.succ
    let Q' := testAt Q (piSuccEquiv Z n).symm
    let Q₁ := splitLeftTest (W'.joint (piProdDist P')) Q'
    let Q₂ := splitRightTest (W.joint (P 0)) Q'
    let J := primitiveTestJoint (primitiveBlockChannel W (n+1)) (piProdDist P) Q
    have h := independent_relay_test_split W W' (P 0) (piProdDist P') Q'
    dsimp only at h
    rw [← splitBlock_map_joint W n P Q] at h
    simp only [map_comp_eq] at h
    obtain ⟨hr,hc⟩ := h
    have hr' : primitiveTestRate (primitiveBlockChannel W (n+1)) (piProdDist P) Q ≤
        primitiveTestRate W (P 0) Q₁ + primitiveTestRate W' (piProdDist P') Q₂ := by
      rw [show primitiveTestRate (primitiveBlockChannel W (n+1)) (piProdDist P) Q = _ from
        (mutualInfo_relabel J (fun a => a.1.1) (fun a => (a.1.2.1,a.2))
          (piSuccEquiv X n) ((piSuccEquiv Y n).prodCongr (Equiv.refl U))).symm]
      exact hr
    have hc' : primitiveTestCost (primitiveBlockChannel W (n+1)) (piProdDist P) Q =
        primitiveTestCost W (P 0) Q₁ + primitiveTestCost W' (piProdDist P') Q₂ := by
      rw [show primitiveTestCost (primitiveBlockChannel W (n+1)) (piProdDist P) Q = _ from
        (condMutualInfo_relabel J (fun a => a.1.2.2) (fun a => a.2) (fun a => a.1.2.1)
          (piSuccEquiv Z n) (Equiv.refl U) (piSuccEquiv Y n)).symm]
      exact hc
    obtain ⟨V,hV,T,hr₀,hc₀⟩ := ih P' Q₂
    let family (i : Fin (n+1)) : CoordinateTest Z :=
      Fin.cases (motive := fun _ => CoordinateTest Z) ⟨_,inferInstance,Q₁⟩
        (fun j => ⟨V j,hV j,T j⟩) i
    refine ⟨fun i => (family i).alphabet,fun i => (family i).finite,fun i => (family i).test,?_⟩
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [family,Fin.cases_zero,Fin.cases_succ]
    exact ⟨hr'.trans (add_le_add le_rfl hr₀), hc'.trans (congrArg (_ + ·) hc₀)⟩

/-- Theorem 5. The normalized information rate of an arbitrary finite block
test with product inputs is bounded by the time-shared single-letter CF rate
evaluated at its normalized pipe cost. The component inputs may differ. -/
theorem primitive_product_input_tensorization (W : DMC X (Y × Z)) {n : ℕ} (hn : 0 < n)
    (P : Fin n → ProbDist X) (Q : DMC (Fin n → Z) U) :
    primitiveTestRate (primitiveBlockChannel W n) (piProdDist P) Q / n ≤
      primitiveTimeSharedCf W (primitiveTestCost (primitiveBlockChannel W n) (piProdDist P) Q / n) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨V,hV,T,hr,hc⟩ := primitive_product_test_decomposition W n P Q
  let α : ProbDist (Fin n) := ProbDist.uniform
  have hsum (f : Fin n → ℝ) : (∑ i, α.pmf i * f i) = (∑ i, f i) / n := by
    simp only [α,ProbDist.uniform,Fintype.card_fin,mul_one,← Finset.mul_sum,div_eq_inv_mul]
  have hw := primitiveTimeSharedCf_ge_tests W P T α (by rw [hsum, ← hc])
  rw [hsum] at hw
  exact (div_le_div_of_nonneg_right hr (Nat.cast_nonneg n)).trans hw

end ProductBlock

end InfoTheory.PaperProofs.PrimitiveBscRelay
