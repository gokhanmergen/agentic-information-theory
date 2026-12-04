import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.CascadedEntropy

/-! The exact dither representation of a cascaded BSC test. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (probDist_ext)

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Translation by a binary word, applied independently at each coordinate. -/
def binaryWordShift {n : ℕ} (s a : Fin n → Bool) : Fin n → Bool :=
  fun i => if s i then !a i else a i

private theorem binaryWordShift_involutive {n : ℕ} (s : Fin n → Bool) :
    Function.Involutive (binaryWordShift s) := by
  intro a
  funext i
  simp only [binaryWordShift]
  cases s i <;> simp

private theorem binaryWordShift_comm {n : ℕ} (s a : Fin n → Bool) :
    binaryWordShift s a = binaryWordShift a s := by
  funext i
  simp only [binaryWordShift]
  cases s i <;> cases a i <;> rfl

private def binaryWordShiftEquiv {n : ℕ} (s : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  (binaryWordShift_involutive s).toPerm _

/-- At relay observation `z`, test letter `u` is drawn with the
probability of the undithered input `z xor u`. -/
noncomputable def cascadedDitherTest {n : ℕ} (P : ProbDist (Fin n → Bool)) :
    DMC (Fin n → Bool) (Fin n → Bool) where
  trans z u := P.pmf (binaryWordShift z u)
  nonneg _ _ := P.nonneg _
  sum_one z := (binaryWordShiftEquiv z).sum_comp P.pmf |>.trans P.sum_one

private theorem binaryBsc_power_trans_shift {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    {n : ℕ} (s x y : Fin n → Bool) :
    ((bsc p h₀ h₁).power n).trans (binaryWordShift s x) (binaryWordShift s y) =
      ((bsc p h₀ h₁).power n).trans x y := by
  change (∏ i : Fin n, (if binaryWordShift s x i = binaryWordShift s y i then 1-p else p)) =
    ∏ i : Fin n, if x i = y i then 1-p else p
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [binaryWordShift]
  by_cases h : s i = true <;> simp [h]

private theorem binaryBsc_power_trans_symm {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    {n : ℕ} (x y : Fin n → Bool) :
    ((bsc p h₀ h₁).power n).trans x y = ((bsc p h₀ h₁).power n).trans y x := by
  change (∏ i : Fin n, (if x i = y i then 1-p else p)) =
    ∏ i : Fin n, if y i = x i then 1-p else p
  exact Finset.prod_congr rfl fun i _ => by simp only [eq_comm]

private theorem uniformWords_eq_piProd (n : ℕ) :
    (ProbDist.uniform : ProbDist (Fin n → Bool)) = piProdDist (fun _ => ProbDist.uniform) := by
  apply probDist_ext
  intro x
  change (1:ℝ)/Fintype.card (Fin n → Bool) =
    ∏ _ : Fin n, (1:ℝ)/Fintype.card Bool
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Finset.prod_const,
    Finset.card_univ,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]

private theorem map_equiv_pmf' {A B : Type} [Fintype A] [Fintype B]
    (R : ProbDist A) (e : A ≃ B) (b : B) :
    (R.map e).pmf b = R.pmf (e.symm b) := by
  classical
  change (∑ a, if e a = b then R.pmf a else 0) = _
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    exact ite_eq_right (fun he => ha (e.eq_symm_apply.mpr he))
  · simp

private def cascadeDitherEquiv (n : ℕ) :
    ((Fin n → Bool) × ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool)) ≃
      (((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool)) where
  toFun u := ((binaryWordShift u.1 u.2.1.2,binaryWordShift u.1 u.2.2,binaryWordShift u.1 u.2.1.1),u.1)
  invFun u := (u.2,(binaryWordShift u.2 u.1.2.2,binaryWordShift u.2 u.1.1),binaryWordShift u.2 u.1.2.1)
  left_inv := by
    rintro ⟨s,⟨z,x⟩,y⟩
    simp only [binaryWordShift_involutive s z,binaryWordShift_involutive s x,binaryWordShift_involutive s y]
  right_inv := by
    rintro ⟨⟨x,y,z⟩,s⟩
    simp only [binaryWordShift_involutive s z,binaryWordShift_involutive s x,binaryWordShift_involutive s y]

/-- The original law of `(Zⁿ,Xⁿ,Yⁿ)` in the cascaded BSC model. -/
noncomputable def cascadedBscJoint {n : ℕ} (P : ProbDist (Fin n → Bool))
    {p₁ p₂ : ℝ} (h₁ : p₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0:ℝ) 1) :
    ProbDist (((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool)) :=
  (testAt ((bsc p₁ h₁.1 h₁.2).power n) Prod.snd).joint (((bsc p₂ h₂.1 h₂.2).power n).joint P)

/-- Independent uniform dithering gives the exact finite relay test joint
law with a product-uniform input. The dither is its finite auxiliary. -/
theorem cascadedDither_eq_product_test {n : ℕ} (P : ProbDist (Fin n → Bool))
    {p₁ p₂ : ℝ} (h₁ : p₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0:ℝ) 1) :
    (ProbDist.uniform.prod (cascadedBscJoint P h₁ h₂)).map (cascadeDitherEquiv n) =
      primitiveTestJoint (primitiveBlockChannel (bscRelayBroadcast p₁ p₂ h₁.1 h₁.2 h₂.1 h₂.2) n)
        (piProdDist (fun _ => ProbDist.uniform)) (cascadedDitherTest P) := by
  rw [← uniformWords_eq_piProd]
  apply probDist_ext
  rintro ⟨⟨x,y,z⟩,u⟩
  rw [map_equiv_pmf']
  let B₁ := (bsc p₁ h₁.1 h₁.2).power n
  let B₂ := (bsc p₂ h₂.1 h₂.2).power n
  let s := binaryWordShift u
  change (1:ℝ)/Fintype.card (Fin n → Bool) *
    (P.pmf (s z)*B₂.trans (s z) (s x)*B₁.trans (s x) (s y)) =
    ((1:ℝ)/Fintype.card (Fin n → Bool)*
      (∏ i : Fin n, (bsc p₁ h₁.1 h₁.2).trans (x i) (y i) *
        (bsc p₂ h₂.1 h₂.2).trans (x i) (z i))) * P.pmf (binaryWordShift z u)
  rw [binaryWordShift_comm z u, Finset.prod_mul_distrib]
  dsimp only [s]
  rw [show B₁.trans (binaryWordShift u x) (binaryWordShift u y) = B₁.trans x y from
    binaryBsc_power_trans_shift h₁.1 h₁.2 u x y]
  rw [show B₂.trans (binaryWordShift u z) (binaryWordShift u x) = B₂.trans x z from
    (binaryBsc_power_trans_shift h₂.1 h₂.2 u z x).trans (binaryBsc_power_trans_symm h₂.1 h₂.2 z x)]
  change _ = ((1:ℝ)/Fintype.card (Fin n → Bool)*(B₁.trans x y*B₂.trans x z)) * _
  ring

private theorem dither_product_projection {Ω A : Type} [Fintype Ω] [Fintype A]
    {n : ℕ} (P : ProbDist Ω) (f : Ω → A) :
    ((ProbDist.uniform : ProbDist (Fin n → Bool)).prod P).map (fun t => (t.1,f t.2)) =
      (ProbDist.uniform : ProbDist (Fin n → Bool)).prod (P.map f) := by
  classical
  apply probDist_ext
  intro ⟨s,b⟩
  simp only [ProbDist.map,ProbDist.prod,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : f o = b <;> simp [h]
  · intro s' _ hs'
    simp [hs']
  · simp

/-- A uniform independent binary shift makes each shifted word uniform,
for every law of the original word. -/
theorem binaryWordShift_marginal_uniform {Ω : Type} [Fintype Ω] {n : ℕ}
    (P : ProbDist Ω) (f : Ω → Fin n → Bool) :
    (ProbDist.uniform.prod P).map (fun t => binaryWordShift t.1 (f t.2)) =
      (ProbDist.uniform : ProbDist (Fin n → Bool)) := by
  classical
  apply probDist_ext
  intro w
  simp only [ProbDist.map,ProbDist.prod,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    _ = ∑ o, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf w * P.pmf o := by
      apply Finset.sum_congr rfl
      intro o _
      simp only [binaryWordShift_comm _ (f o)]
      rw [Finset.sum_eq_single (binaryWordShift (f o) w)]
      · simp only [binaryWordShift_involutive (f o) w,ite_true]
        rfl
      · intro s _ hs
        have he : binaryWordShift (f o) s ≠ w := by
          intro h
          apply hs
          exact (binaryWordShift_involutive (f o) s).symm.trans (congrArg _ h)
        simp [he]
      · simp
    _ = _ := by rw [← Finset.mul_sum,P.sum_one,mul_one]

/-- Revealing the dither gives the same entropy as the undithered projected
variable. The claim applies to tuples translated by any family of equivalences. -/
theorem dither_conditional_entropy {Ω A : Type} [Fintype Ω] [Fintype A]
    {n : ℕ} (P : ProbDist Ω) (f : Ω → A) (e : (Fin n → Bool) → A ≃ A) :
    condEntropy ((ProbDist.uniform.prod P).map (fun t => (e t.1 (f t.2),t.1))) =
      shannonEntropy (P.map f) := by
  let T : ProbDist (Fin n → Bool) := ProbDist.uniform
  let J := T.prod P
  let g : ((Fin n → Bool) × A) ≃ (A × (Fin n → Bool)) :=
    { toFun := fun t => (e t.1 t.2,t.1)
      invFun := fun t => (t.2,(e t.2).symm t.1)
      left_inv := by rintro ⟨s,a⟩; simp
      right_inv := by rintro ⟨a,s⟩; simp }
  let R := J.map (fun t => (e t.1 (f t.2),t.1))
  have hR : R = (T.prod (P.map f)).map g := by
    rw [← dither_product_projection P f,map_comp_eq]
    rfl
  have hS : R.snd = T := by
    rw [← map_snd_eq_snd,map_comp_eq]
    change J.map Prod.fst = T
    rw [map_fst_eq_fst]
    apply probDist_ext
    intro s
    change (∑ a, T.pmf s * P.pmf a) = _
    rw [← Finset.mul_sum,P.sum_one,mul_one]
  change shannonEntropy R-shannonEntropy R.snd = _
  rw [hS,hR,shannonEntropy_map_equiv,shannonEntropy_prod,add_sub_cancel_left]

/-- From the product-input relay test obtained by uniform dithering, the
three conditional word entropies reproduce the original cascade entropies. -/
theorem cascadedDither_conditional_entropies {n : ℕ} (P : ProbDist (Fin n → Bool))
    {p₁ p₂ : ℝ} (h₁ : p₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0:ℝ) 1) :
    let J := primitiveTestJoint (primitiveBlockChannel (bscRelayBroadcast p₁ p₂ h₁.1 h₁.2 h₂.1 h₂.2) n)
      (piProdDist (fun _ => ProbDist.uniform)) (cascadedDitherTest P)
    let Pₓ := (((bsc p₂ h₂.1 h₂.2).power n).joint P).snd
    let Pᵧ := (((bsc p₁ h₁.1 h₁.2).power n).joint Pₓ).snd
    condEntropy (J.map (fun t => (t.1.1,t.2))) = shannonEntropy Pₓ ∧
      condEntropy (J.map (fun t => (t.1.2.1,t.2))) = shannonEntropy Pᵧ ∧
      condEntropy (J.map (fun t => (t.1.2.2,t.2))) = shannonEntropy P := by
  dsimp only
  rw [← cascadedDither_eq_product_test, map_comp_eq,map_comp_eq,map_comp_eq]
  let A := Fin n → Bool
  let B₁ := (bsc p₁ h₁.1 h₁.2).power n
  let B₂ := (bsc p₂ h₂.1 h₂.2).power n
  let R := cascadedBscJoint P h₁ h₂
  have hx : R.map (fun t => t.1.2) = (B₂.joint P).snd := by
    change ((testAt B₁ (Prod.snd : A × A → A)).joint (B₂.joint P)).map (fun t => t.1.2) = _
    rw [show ((testAt B₁ (Prod.snd : A × A → A)).joint (B₂.joint P)).map
        (fun t => t.1.2) =
        (((testAt B₁ (Prod.snd : A × A → A)).joint (B₂.joint P)).map Prod.fst).map Prod.snd
      by rw [map_comp_eq]; rfl, map_fst_eq_fst,dmc_joint_fst,map_snd_eq_snd]
  have hy : R.map Prod.snd = (B₁.joint (B₂.joint P).snd).snd := by
    rw [← map_snd_eq_snd]
    have h := test_joint_map (B₂.joint P) B₁ Prod.snd id
    change R.map (fun t => (t.1.2,t.2)) = (testAt B₁ id).joint ((B₂.joint P).map Prod.snd) at h
    rw [map_snd_eq_snd] at h
    change R.map (fun t => (t.1.2,t.2)) = B₁.joint (B₂.joint P).snd at h
    rw [← h,map_comp_eq]
    rfl
  have hz : R.map (fun t => t.1.1) = P := by
    change ((testAt B₁ (Prod.snd : A × A → A)).joint (B₂.joint P)).map (fun t => t.1.1) = _
    rw [show ((testAt B₁ (Prod.snd : A × A → A)).joint (B₂.joint P)).map
        (fun t => t.1.1) =
        (((testAt B₁ (Prod.snd : A × A → A)).joint (B₂.joint P)).map Prod.fst).map Prod.fst
      by rw [map_comp_eq]; rfl, map_fst_eq_fst,map_fst_eq_fst,dmc_joint_fst,dmc_joint_fst]
  constructor
  · exact (dither_conditional_entropy R (fun t => t.1.2) binaryWordShiftEquiv).trans
      (congrArg shannonEntropy hx)
  constructor
  · exact (dither_conditional_entropy R Prod.snd binaryWordShiftEquiv).trans
      (congrArg shannonEntropy hy)
  · exact (dither_conditional_entropy R (fun t => t.1.1) binaryWordShiftEquiv).trans
      (congrArg shannonEntropy hz)

/-- Extend a joint law of the relay observation and test letter through the
backward relay channel and the forward destination channel. -/
noncomputable def extendRelayCascade {A U : Type} [Fintype A] [Fintype U]
    (R : ProbDist (A × U)) (B₂ B₁ : DMC A A) : ProbDist (((A × U) × A) × A) :=
  (testAt B₁ Prod.snd).joint ((testAt B₂ Prod.fst).joint R)

private def relayCascadeEquiv (A U : Type) :
    (((A × U) × A) × A) ≃ ((A × A × A) × U) where
  toFun := fun v => ((v.1.2,v.2,v.1.1.1),v.1.1.2)
  invFun := fun v => (((v.1.2.2,v.2),v.1.1),v.1.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- For every finite test and uniform product input, the tested joint law
also factors as the relay observation, test letter, backward BSC, and
forward BSC. The two BSC outputs need not have equal crossover rates. -/
theorem uniform_bsc_test_reverse_cascade {n : ℕ} {U : Type} [Fintype U]
    {p₁ p₂ : ℝ} (h₁ : p₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : p₂ ∈ Set.Icc (0:ℝ) 1)
    (Q : DMC (Fin n → Bool) U) :
    (extendRelayCascade (Q.joint ProbDist.uniform) ((bsc p₂ h₂.1 h₂.2).power n)
      ((bsc p₁ h₁.1 h₁.2).power n)).map (relayCascadeEquiv (Fin n → Bool) U) =
      primitiveTestJoint (primitiveBlockChannel (bscRelayBroadcast p₁ p₂ h₁.1 h₁.2 h₂.1 h₂.2) n)
        (piProdDist (fun _ => ProbDist.uniform)) Q := by
  rw [← uniformWords_eq_piProd]
  apply probDist_ext
  rintro ⟨⟨x,y,z⟩,u⟩
  rw [map_equiv_pmf']
  let B₁ := (bsc p₁ h₁.1 h₁.2).power n
  let B₂ := (bsc p₂ h₂.1 h₂.2).power n
  let t : ℝ := (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x
  change t*Q.trans z u*B₂.trans z x*B₁.trans x y =
    (t*(∏ i : Fin n, (bsc p₁ h₁.1 h₁.2).trans (x i) (y i) *
        (bsc p₂ h₂.1 h₂.2).trans (x i) (z i))) * Q.trans z u
  rw [Finset.prod_mul_distrib, show B₂.trans z x = B₂.trans x z from
    binaryBsc_power_trans_symm h₂.1 h₂.2 z x]
  change _ = (t*(B₁.trans x y*B₂.trans x z))*Q.trans z u
  ring

end InfoTheory.PaperProofs.PrimitiveBscRelay
