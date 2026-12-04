import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TensorizationSplit

/-! The single-letter entropy functional in the cascaded BSC corollary. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (probDist_ext)
open Set

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- The scalar objective in the cascaded BSC entropy corollary. -/
noncomputable def cascadedBscObjective (p₁ p₂ lam x : ℝ) : ℝ :=
  (1-lam)*binaryEntropy (binaryConv (binaryConv x p₂) p₁) +
    lam*binaryEntropy x - binaryEntropy (binaryConv x p₂)

private theorem binaryConv_mem_unit {x p : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    binaryConv x p ∈ Icc (0:ℝ) 1 := by
  change 0 ≤ binaryConv x p ∧ binaryConv x p ≤ 1
  unfold binaryConv
  have hp₀ := hp.1
  have hp₁ := sub_nonneg.mpr hp.2
  have hx₀ := hx.1
  have hx₁ := sub_nonneg.mpr hx.2
  constructor
  · positivity
  · nlinarith only [mul_nonneg hx₀ hp₀,mul_nonneg hx₁ hp₁]

private theorem cascadedBscObjective_continuousOn {p₁ p₂ : ℝ} (lam : ℝ)
    (h₁ : p₁ ∈ Icc (0:ℝ) 1) (h₂ : p₂ ∈ Icc (0:ℝ) 1) :
    ContinuousOn (cascadedBscObjective p₁ p₂ lam) (Icc (0:ℝ) 1) := by
  have hf : Continuous (fun x : ℝ => binaryConv x p₂) := by unfold binaryConv; fun_prop
  have hg : Continuous (fun x : ℝ => binaryConv (binaryConv x p₂) p₁) := by unfold binaryConv; fun_prop
  have hH₂ := binaryEntropy_continuousOn.comp hf.continuousOn (fun _ hx => binaryConv_mem_unit hx h₂)
  have hH₁ := binaryEntropy_continuousOn.comp hg.continuousOn
    (fun _ hx => binaryConv_mem_unit (binaryConv_mem_unit hx h₂) h₁)
  exact ((hH₁.const_mul (1-lam)).add (binaryEntropy_continuousOn.const_mul lam)).sub hH₂

/-- The stated maximum over the half interval is attained and dominates the
whole unit interval by reflection of the input bias. -/
theorem cascadedBscObjective_max_exists {p₁ p₂ : ℝ} (lam : ℝ)
    (h₁ : p₁ ∈ Icc (0:ℝ) 1) (h₂ : p₂ ∈ Icc (0:ℝ) 1) :
    ∃ m ∈ Icc (0:ℝ) (1/2), ∀ x ∈ Icc (0:ℝ) 1,
      cascadedBscObjective p₁ p₂ lam x ≤ cascadedBscObjective p₁ p₂ lam m := by
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) (1/2)).Nonempty from ⟨0,le_rfl,by norm_num⟩)
    ((cascadedBscObjective_continuousOn lam h₁ h₂).mono (Icc_subset_Icc_right (by norm_num)))
  refine ⟨m,hm,?_⟩
  intro x hx
  by_cases hx' : x ≤ 1/2
  · exact hmax ⟨hx.1,hx'⟩
  · have hs : cascadedBscObjective p₁ p₂ lam (1-x) = cascadedBscObjective p₁ p₂ lam x := by
      unfold cascadedBscObjective
      rw [binaryConv_one_sub_left,binaryConv_one_sub_left,← binaryEntropy_symm (binaryConv (binaryConv x p₂) p₁),
        ← binaryEntropy_symm x,← binaryEntropy_symm (binaryConv x p₂)]
    rw [← hs]
    exact hmax ⟨sub_nonneg.mpr hx.2,by linarith⟩

private theorem bool_mass_true_mem (P : ProbDist Bool) : P.pmf true ∈ Icc (0:ℝ) 1 := by
  refine ⟨P.nonneg true,?_⟩
  have h := P.sum_one
  rw [Fintype.sum_bool] at h
  linarith only [h,P.nonneg false]

private theorem bool_entropy_true (P : ProbDist Bool) : shannonEntropy P = binaryEntropy (P.pmf true) := by
  have h := P.sum_one
  rw [Fintype.sum_bool] at h
  have hf : P.pmf false = 1-P.pmf true := by linarith only [h]
  unfold binaryEntropy shannonEntropy
  rw [Fintype.sum_bool,hf]

private theorem bsc_output_true (P : ProbDist Bool) {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    ((bsc p h₀ h₁).joint P).snd.pmf true = binaryConv (P.pmf true) p := by
  have h := P.sum_one
  rw [Fintype.sum_bool] at h
  have hf : P.pmf false = 1-P.pmf true := by linarith only [h]
  unfold ProbDist.snd DMC.joint
  simp [bsc,binaryConv,hf]

/-- The exact entropy bound for a single coordinate of the cascaded channel,
with arbitrary binary input and the attained maximum printed in the corollary. -/
theorem cascadedBsc_oneLetter_bound {p₁ p₂ : ℝ} (lam : ℝ)
    (h₁ : p₁ ∈ Icc (0:ℝ) 1) (h₂ : p₂ ∈ Icc (0:ℝ) 1) :
    ∃ m ∈ Icc (0:ℝ) (1/2), (∀ x ∈ Icc (0:ℝ) (1/2),
        cascadedBscObjective p₁ p₂ lam x ≤ cascadedBscObjective p₁ p₂ lam m) ∧
      ∀ P : ProbDist Bool,
        let Pₓ := ((bsc p₂ h₂.1 h₂.2).joint P).snd
        let Pᵧ := ((bsc p₁ h₁.1 h₁.2).joint Pₓ).snd
        (1-lam)*shannonEntropy Pᵧ + lam*shannonEntropy P - shannonEntropy Pₓ ≤
          cascadedBscObjective p₁ p₂ lam m := by
  obtain ⟨m,hm,hmax⟩ := cascadedBscObjective_max_exists lam h₁ h₂
  refine ⟨m,hm,fun x hx => hmax x ⟨hx.1,hx.2.trans (by norm_num)⟩,?_⟩
  intro P
  dsimp only
  simp only [bool_entropy_true,bsc_output_true]
  exact hmax _ (bool_mass_true_mem P)

/-- The coordinate reduction transfers single-letter Lagrangian bounds to any
product input, using the same coefficient on the pipe cost in every mode. -/
theorem primitive_product_test_lagrangian
    {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (W : DMC X (Y × Z)) {n : ℕ} (P : Fin n → ProbDist X) (Q : DMC (Fin n → Z) U)
    (lam : ℝ) (g : Fin n → ℝ)
    (h : ∀ (i : Fin n) (V : Type) [Fintype V] (T : DMC Z V),
      primitiveTestRate W (P i) T - lam*primitiveTestCost W (P i) T ≤ g i) :
    primitiveTestRate (primitiveBlockChannel W n) (piProdDist P) Q -
      lam*primitiveTestCost (primitiveBlockChannel W n) (piProdDist P) Q ≤
        ∑ i, g i := by
  obtain ⟨V,hV,T,hr,hc⟩ := primitive_product_test_decomposition W n P Q
  rw [hc,Finset.mul_sum]
  refine (sub_le_sub_right hr _).trans ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => h i (V i) (T i)

section FiniteConditionals

variable {A B U : Type} [Fintype A] [Fintype B] [Fintype U] [Nonempty A]

private noncomputable def firstPosterior (R : ProbDist (A × U)) (u : U) : ProbDist A :=
  if h : R.snd.pmf u = 0 then ProbDist.uniform else
    { pmf := fun a => R.pmf (a,u)/R.snd.pmf u
      nonneg := fun a => div_nonneg (R.nonneg _) (R.snd.nonneg _)
      sum_one := by rw [← Finset.sum_div]; exact div_self h }

private theorem mass_mul_firstPosterior (R : ProbDist (A × U)) (a : A) (u : U) :
    R.snd.pmf u*(firstPosterior R u).pmf a = R.pmf (a,u) := by
  unfold firstPosterior
  split_ifs with h
  · rw [h,zero_mul]
    have hle : R.pmf (a,u) ≤ R.snd.pmf u :=
      Finset.single_le_sum (fun a' _ => R.nonneg (a',u)) (Finset.mem_univ a)
    exact (le_antisymm (hle.trans_eq h) (R.nonneg _)).symm
  · simp [mul_div_cancel₀, h]

/-- Pass the first coordinate through a finite channel while retaining the second. -/
noncomputable def posteriorExtension (R : ProbDist (A × U)) (W : DMC A B) :
    ProbDist (B × U) :=
  ((testAt W Prod.fst).joint R).map (fun t => (t.2,t.1.2))

private theorem condEntropy_posteriorExtension (R : ProbDist (A × U)) (W : DMC A B) :
    condEntropy (posteriorExtension R W) =
      ∑ u, R.snd.pmf u * shannonEntropy ((W.joint (firstPosterior R u)).snd) := by
  let S : DMC U B :=
    { trans := fun u b => ((W.joint (firstPosterior R u)).snd).pmf b
      nonneg := fun u b => ((W.joint (firstPosterior R u)).snd).nonneg b
      sum_one := fun u => ((W.joint (firstPosterior R u)).snd).sum_one }
  have hJ : posteriorExtension R W = (S.joint R.snd).map (Equiv.prodComm U B) := by
    classical
    apply probDist_ext
    rintro ⟨b,u⟩
    have hR : ((S.joint R.snd).map (Equiv.prodComm U B)).pmf (b,u) =
        R.snd.pmf u * ∑ a, (firstPosterior R u).pmf a * W.trans a b := by
      simp only [ProbDist.map,DMC.joint,S,ProbDist.snd,Fintype.sum_prod_type,Equiv.prodComm_apply,
        Prod.mk.injEq]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu
        simp [hu]
      · simp
    rw [hR,Finset.mul_sum]
    simp only [posteriorExtension,ProbDist.map,DMC.joint,testAt,Fintype.sum_prod_type,Prod.mk.injEq]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single u]
    · simp only [and_true]
      rw [Finset.sum_eq_single b]
      · simp [← mul_assoc,mass_mul_firstPosterior]
      · intro b' _ h
        simp [h]
      · simp
    · intro u' _ h
      simp [h]
    · simp
  have hS : ((S.joint R.snd).map (Equiv.prodComm U B)).snd = R.snd := by
    rw [← map_snd_eq_snd, map_comp_eq]
    change (S.joint R.snd).map Prod.fst = R.snd
    rw [map_fst_eq_fst,dmc_joint_fst]
  unfold condEntropy
  rw [hJ,hS,shannonEntropy_map_equiv,dmc_joint_shannonEntropy,add_sub_cancel_left]
  rfl

private theorem condEntropy_eq_firstPosterior (R : ProbDist (A × U)) :
    condEntropy R = ∑ u, R.snd.pmf u * shannonEntropy (firstPosterior R u) := by
  classical
  let W : DMC A A :=
    ⟨fun a b => if a = b then 1 else 0,fun a b => by split_ifs <;> norm_num, fun a => by simp⟩
  have hR : posteriorExtension R W = R := by
    apply probDist_ext
    rintro ⟨a,u⟩
    simp only [posteriorExtension,ProbDist.map,DMC.joint,testAt,Fintype.sum_prod_type,W,Prod.mk.injEq]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu
        simp [hu]
      · simp
    · intro a' _ ha
      apply Finset.sum_eq_zero
      intro u' _
      apply Finset.sum_eq_zero
      intro a'' _
      by_cases h : a'' = a <;> simp [h,ha]
    · simp
  have hW (P : ProbDist A) : (W.joint P).snd = P := by
    apply probDist_ext
    intro a
    simp [DMC.joint,ProbDist.snd,W]
  simpa only [hR,hW] using condEntropy_posteriorExtension R W

end FiniteConditionals

/-- The weighted conditional entropy objective is bounded by the same scalar
maximum after one use of each BSC and for every finite conditioning law. -/
theorem cascadedBsc_conditional_oneLetter_bound {U : Type} [Fintype U]
    {p₁ p₂ : ℝ} (lam : ℝ) (h₁ : p₁ ∈ Icc (0:ℝ) 1) (h₂ : p₂ ∈ Icc (0:ℝ) 1) :
    ∃ m ∈ Icc (0:ℝ) (1/2), (∀ x ∈ Icc (0:ℝ) (1/2),
        cascadedBscObjective p₁ p₂ lam x ≤ cascadedBscObjective p₁ p₂ lam m) ∧
      ∀ R : ProbDist (Bool × U),
        let X := posteriorExtension R (bsc p₂ h₂.1 h₂.2)
        let Y := posteriorExtension R (dmcComp (bsc p₂ h₂.1 h₂.2) (bsc p₁ h₁.1 h₁.2))
        (1-lam)*condEntropy Y + lam*condEntropy R-condEntropy X ≤
          cascadedBscObjective p₁ p₂ lam m := by
  obtain ⟨m,hm,hm',hscalar⟩ := cascadedBsc_oneLetter_bound lam h₁ h₂
  refine ⟨m,hm,hm',?_⟩
  intro R
  dsimp only
  rw [condEntropy_posteriorExtension,condEntropy_posteriorExtension,condEntropy_eq_firstPosterior]
  have houtput (P : ProbDist Bool) :
      ((dmcComp (bsc p₂ h₂.1 h₂.2) (bsc p₁ h₁.1 h₁.2)).joint P).snd =
        ((bsc p₁ h₁.1 h₁.2).joint ((bsc p₂ h₂.1 h₂.2).joint P).snd).snd := by
    apply probDist_ext
    intro b
    simp only [DMC.joint,ProbDist.snd,dmcComp,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp_rw [houtput,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  have hs (u : U) := mul_le_mul_of_nonneg_left (hscalar (firstPosterior R u)) (R.snd.nonneg u)
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset U)) (fun u _ => hs u)
  rw [← Finset.sum_mul,R.snd.sum_one,one_mul] at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro u _
  ring

end InfoTheory.PaperProofs.PrimitiveBscRelay
