import InfoTheory.PaperProofs.EntropicDoublingExchangeableSupport.Projection
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.ProductLaw
import InfoTheory.Bridge.ChannelCoding
import Mathlib.LinearAlgebra.Dual.Basis

/-! Entropy comparison for a finite mixture with independent copies of the label. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.EntropicDoublingExchangeable

open InfoTheory.Bridge InfoTheory.Known.Operational InfoTheory.Known.MapEntropy
open InfoTheory.PaperProofs.ShearerGibbsStability
open InfoTheory.Problems.EntropicDoublingConstant

variable {n : ℕ} {T A B C F : Type*}
  [Fintype T] [Fintype A] [Fintype B] [Fintype C] [Fintype F]

private theorem map_independent (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → F) :
    (P.prod Q).map (Prod.map f g) = (P.map f).prod (Q.map g) := by
  classical
  refine probDist_eq_of_pmf fun ⟨c, d⟩ => ?_
  simp only [ProbDist.map, ProbDist.prod]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : f a = c <;> by_cases hb : g b = d <;> simp [ha, hb]

private theorem productLaw_map {D E : Fin n → Type*} [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (q : ∀ i, ProbDist (D i)) (f : ∀ i, D i → E i) :
    (productLaw q).map (fun x i => f i (x i)) = productLaw (fun i => (q i).map (f i)) := by
  classical
  refine probDist_eq_of_pmf fun y => ?_
  simp only [ProbDist.map, productLaw]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (fun i => f i (x i)) = y
  · simp [congrFun hx]
  · obtain ⟨i, hi⟩ : ∃ i, f i (x i) ≠ y i := by
      by_contra! h
      exact hx (funext h)
    rw [ite_eq_right hx]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem totalCorrelation_map_le {D E : Fin n → Type*} [∀ i, Fintype (D i)]
    [∀ i, Fintype (E i)] (P : ProbDist (∀ i, D i)) (f : ∀ i, D i → E i) :
    totalCorrelation (P.map (fun x i => f i (x i))) ≤ totalCorrelation P := by
  rw [totalCorrelation_eq_kl, totalCorrelation_eq_kl]
  have h : (marginalProduct P).map (fun x i => f i (x i)) =
      marginalProduct (P.map (fun x i => f i (x i))) := by
    unfold marginalProduct
    rw [productLaw_map]
    simp_rw [map_comp_eq]
    rfl
  rw [← h]
  exact klDivergence_map_le _ P _ (absCont_marginalProduct P)

noncomputable def xorLaw {G : Type*} [Fintype G] [Add G]
    (P Q : ProbDist G) : ProbDist G :=
  (P.prod Q).map (fun xy => xy.1 + xy.2)

theorem xorLaw_coord (P Q : ProbDist (Word n)) (i : Fin n) :
    (xorLaw P Q).map (fun x => x i) =
      xorLaw (P.map fun x => x i) (Q.map fun x => x i) := by
  unfold xorLaw
  rw [← map_independent, map_comp_eq, map_comp_eq]
  rfl

theorem totalCorrelation_xorLaw_le (P Q : ProbDist (Word n)) :
    totalCorrelation (xorLaw P Q) ≤ totalCorrelation P + totalCorrelation Q := by
  let e : Word n × Word n ≃ (Fin n → ZMod 2 × ZMod 2) := {
    toFun := fun xy i => (xy.1 i, xy.2 i)
    invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc (i : Fin n) : ((P.prod Q).map e).map (fun x => x i) =
      (P.map (fun x => x i)).prod (Q.map (fun x => x i)) := by
    rw [map_comp_eq, ← map_independent]
    rfl
  have hs : ((P.prod Q).map e).map (fun x i => (x i).1 + (x i).2) = xorLaw P Q := by
    rw [map_comp_eq]
    rfl
  have h := totalCorrelation_map_le ((P.prod Q).map e) (fun _ (x : ZMod 2 × ZMod 2) => x.1 + x.2)
  rw [hs] at h
  unfold totalCorrelation at h ⊢
  simp_rw [hc, shannonEntropy_prod, Finset.sum_add_distrib] at h
  rw [shannonEntropy_map_equiv e, shannonEntropy_prod] at h
  linarith

noncomputable def mean (w : ProbDist T) (f : T → ℝ) : ℝ := ∑ t, w.pmf t * f t

noncomputable def mixture (w : ProbDist T) (K : T → ProbDist A) : ProbDist A :=
  (taggedLaw w K).fst

private theorem taggedLaw_snd_eq (w : ProbDist T) (K : T → ProbDist A) :
    (taggedLaw w K).snd = w := by
  refine probDist_eq_of_pmf fun t => ?_
  change (∑ a, w.pmf t * (K t).pmf a) = _
  rw [← Finset.mul_sum, (K t).sum_one, mul_one]

private theorem taggedLaw_condEntropy (w : ProbDist T) (K : T → ProbDist A) :
    condEntropy (taggedLaw w K) = mean w (fun t => shannonEntropy (K t)) := by
  rw [condEntropy_as_mean, taggedLaw_snd_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : w.pmf t = 0
  · simp [ht]
  · congr 2
    refine probDist_eq_of_pmf fun a => mul_left_cancel₀ ht ?_
    have h := conditionalRow_mul (taggedLaw w K) t a
    rwa [taggedLaw_snd_eq] at h

private theorem taggedLaw_map_left (w : ProbDist T) (K : T → ProbDist A) (f : A → B) :
    (taggedLaw w K).map (Prod.map f id) = taggedLaw w (fun t => (K t).map f) := by
  classical
  refine probDist_eq_of_pmf fun ⟨b, t⟩ => ?_
  simp only [taggedLaw, ProbDist.map, Prod.map, id_eq]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

private theorem mixture_map (w : ProbDist T) (K : T → ProbDist A) (f : A → B) :
    (mixture w K).map f = mixture w (fun t => (K t).map f) := by
  unfold mixture
  rw [← taggedLaw_map_left, ← map_fst_eq_fst, ← map_fst_eq_fst, map_comp_eq, map_comp_eq]
  rfl

noncomputable def labelInformation (w : ProbDist T) (K : T → ProbDist A) : ℝ :=
  shannonEntropy (mixture w K) - mean w (fun t => shannonEntropy (K t))

theorem labelInformation_eq (w : ProbDist T) (K : T → ProbDist A) :
    labelInformation w K = mutualInfo (taggedLaw w K) := by
  unfold labelInformation mixture mutualInfo
  rw [← taggedLaw_condEntropy]
  unfold condEntropy
  ring

private theorem labelInformation_nonneg (w : ProbDist T) (K : T → ProbDist A) :
    0 ≤ labelInformation w K := by
  rw [labelInformation_eq]
  exact mutualInfo_nonneg _

private theorem labelInformation_map_le (w : ProbDist T) (K : T → ProbDist A) (f : A → B) :
    labelInformation w (fun t => (K t).map f) ≤ labelInformation w K := by
  simp_rw [labelInformation_eq, ← taggedLaw_map_left]
  rw [← mutualInfo_swap (taggedLaw w K)]
  have hswap : ((taggedLaw w K).map (Prod.map f id)).map Prod.swap =
      ((taggedLaw w K).map Prod.swap).map (Prod.map id f) := by
    simp only [map_comp_eq]
    rfl
  rw [← mutualInfo_swap ((taggedLaw w K).map (Prod.map f id)), hswap]
  exact mutualInfo_map_right_le _ _

private theorem mixture_prod (w : ProbDist T) (K : T → ProbDist A) :
    mixture (w.prod w) (fun ts => (K ts.1).prod (K ts.2)) =
      (mixture w K).prod (mixture w K) := by
  refine probDist_eq_of_pmf fun ⟨a, b⟩ => ?_
  change (∑ ts : T × T, (w.pmf ts.1 * w.pmf ts.2) * ((K ts.1).pmf a * (K ts.2).pmf b)) =
    (∑ t, w.pmf t * (K t).pmf a) * ∑ s, w.pmf s * (K s).pmf b
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem mean_prod_add (w : ProbDist T) (f : T → ℝ) :
    mean (w.prod w) (fun ts => f ts.1 + f ts.2) = 2 * mean w f := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp only [ProbDist.prod, mul_add, Finset.sum_add_distrib]
  have h₁ (t : T) : (∑ s, w.pmf t * w.pmf s * f t) = w.pmf t * f t := by
    rw [show (∑ s, w.pmf t * w.pmf s * f t) = w.pmf t * f t * ∑ s, w.pmf s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring, w.sum_one, mul_one]
  have h₂ (t : T) : (∑ s, w.pmf t * w.pmf s * f s) = w.pmf t * ∑ s, w.pmf s * f s := by
    simp_rw [mul_assoc, Finset.mul_sum]
  simp_rw [h₁, h₂, ← Finset.sum_mul, w.sum_one, one_mul]
  ring

private theorem labelInformation_prod (w : ProbDist T) (K : T → ProbDist A) :
    labelInformation (w.prod w) (fun ts => (K ts.1).prod (K ts.2)) =
      2 * labelInformation w K := by
  unfold labelInformation
  rw [mixture_prod, shannonEntropy_prod]
  simp only [shannonEntropy_prod]
  rw [mean_prod_add w (fun t => shannonEntropy (K t))]
  ring

noncomputable def conditionalMarginalEntropy (w : ProbDist T) (K : T → ProbDist (Word n))
    (i : Fin n) : ℝ :=
  mean w (fun t => shannonEntropy ((K t).map (fun x => x i)))

noncomputable def latentCorrelation (w : ProbDist T) (K : T → ProbDist (Word n)) : ℝ :=
  mean w (fun t => totalCorrelation (K t))

noncomputable def latentError (w : ProbDist T) (K : T → ProbDist (Word n)) : ℝ :=
  latentCorrelation w K + labelInformation w K

noncomputable def marginalDistance (w : ProbDist T) (K : T → ProbDist (Word n)) : ℝ :=
  (∑ i, min (conditionalMarginalEntropy w K i) (1 - conditionalMarginalEntropy w K i)) / 2

noncomputable def marginalDoubling (w : ProbDist T) (K : T → ProbDist (Word n)) : ℝ :=
  (∑ i, mean (w.prod w) (fun ts => shannonEntropy (((xorLaw (K ts.1) (K ts.2))).map
      (fun x => x i)))) - ∑ i, conditionalMarginalEntropy w K i

noncomputable def doubling (P : ProbDist (Word n)) : ℝ := ruzsaDist n P P

private theorem totalCorrelation_nonneg (P : ProbDist (Word n)) : 0 ≤ totalCorrelation P := by
  rw [totalCorrelation_eq_kl]
  exact klDivergence_nonneg _ _ (absCont_marginalProduct _)

theorem latentError_nonneg (w : ProbDist T) (K : T → ProbDist (Word n)) :
    0 ≤ latentError w K := by
  exact add_nonneg (Finset.sum_nonneg fun t _ =>
    mul_nonneg (w.nonneg _) (totalCorrelation_nonneg _)) (labelInformation_nonneg _ _)

theorem latentCorrelation_eq (w : ProbDist T) (K : T → ProbDist (Word n)) :
    latentCorrelation w K =
      (∑ i, conditionalMarginalEntropy w K i) - mean w (fun t => shannonEntropy (K t)) := by
  unfold latentCorrelation totalCorrelation conditionalMarginalEntropy mean
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The sum's entropy differs from the conditional coordinate prediction by at most
the input total-correlation and label-information budget. -/
theorem doubling_latent_bound (w : ProbDist T) (K : T → ProbDist (Word n)) :
    |doubling (mixture w K) - marginalDoubling w K| ≤ latentError w K := by
  let Ksum := fun ts : T × T => xorLaw (K ts.1) (K ts.2)
  have hS : mixture (w.prod w) Ksum = xorLaw (mixture w K) (mixture w K) := by
    unfold Ksum xorLaw
    rw [← mixture_map, mixture_prod]
  have hL := labelInformation_map_le (w.prod w) (fun ts => (K ts.1).prod (K ts.2))
    (fun xy => xy.1 + xy.2)
  rw [labelInformation_prod] at hL
  change labelInformation (w.prod w) Ksum ≤ 2 * labelInformation w K at hL
  have hδ : latentCorrelation (w.prod w) Ksum ≤ 2 * latentCorrelation w K := by
    unfold latentCorrelation
    rw [← mean_prod_add]
    exact Finset.sum_le_sum fun ts _ =>
      mul_le_mul_of_nonneg_left (totalCorrelation_xorLaw_le _ _) ((w.prod w).nonneg _)
  have hδ₀ : 0 ≤ latentCorrelation (w.prod w) Ksum :=
    Finset.sum_nonneg fun ts _ => mul_nonneg ((w.prod w).nonneg _) (totalCorrelation_nonneg _)
  have hL₀ := labelInformation_nonneg (w.prod w) Ksum
  have hidentity : doubling (mixture w K) - marginalDoubling w K =
      latentCorrelation w K - latentCorrelation (w.prod w) Ksum +
      labelInformation (w.prod w) Ksum - labelInformation w K := by
    unfold doubling ruzsaDist marginalDoubling
    change shannonEntropy (xorLaw (mixture w K) (mixture w K)) - _ - _ = _
    rw [← hS, latentCorrelation_eq, latentCorrelation_eq]
    unfold labelInformation conditionalMarginalEntropy
    dsimp only [Ksum]
    ring
  rw [hidentity, abs_le]
  unfold latentError
  constructor <;> linarith

/-- A subspace of dimension d admits d coordinates that distinguish its elements. -/
theorem exists_informationSet (W : Space n) :
    ∃ J : Finset (Fin n), J.card = Module.finrank (ZMod 2) W ∧
      Function.Injective (fun (x : W) (i : J) => (x : Word n) i) := by
  let a : Fin n → Module.Dual (ZMod 2) W := fun i => W.subtype.dualMap (LinearMap.proj i)
  have ha : Submodule.span (ZMod 2) (Set.range a) = ⊤ := by
    have hd : ∀ i, (Pi.basisFun (ZMod 2) (Fin n)).dualBasis i =
        (LinearMap.proj i : Module.Dual (ZMod 2) (Word n)) := by
      intro i
      ext x
      simp
    change Submodule.span (ZMod 2) (Set.range (W.subtype.dualMap ∘
      fun i => (LinearMap.proj i : Module.Dual (ZMod 2) (Word n)))) = ⊤
    rw [Set.range_comp, Submodule.span_image]
    simp_rw [← hd]
    rw [Module.Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective Subtype.val_injective)]
  obtain ⟨ι, j, hj, hs, hi⟩ := exists_linearIndependent' (ZMod 2) a
  let := Fintype.ofInjective j hj
  let B : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) W) :=
    Module.Basis.mk hi (by rw [hs, ha])
  let J := Finset.univ.image j
  refine ⟨J, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hj, Finset.card_univ,
      ← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq]
  · intro x y hxy
    apply (Module.evalEquiv (ZMod 2) W).injective
    apply B.ext
    intro i
    have he := congrFun hxy (⟨j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : J)
    change (B i) x = (B i) y
    simpa [B, a] using he

private theorem masked_entropy_le (P : ProbDist (Word n)) (J : Finset (Fin n)) :
    shannonEntropy (P.map (fun x (i : J) => x i)) ≤
      ∑ i ∈ J, shannonEntropy (P.map (fun x => x i)) := by
  let e := (Fintype.equivFin J).symm
  let E : (J → ZMod 2) ≃ (Fin (Fintype.card J) → ZMod 2) :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toEquiv
  have h := shannonEntropy_pi_le_sum (Fintype.card J) ((P.map (fun x (i : J) => x i)).map E)
  rw [shannonEntropy_map_equiv E] at h
  simp_rw [map_comp_eq] at h
  convert h using 1
  rw [← Finset.sum_attach J]
  refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
  change shannonEntropy (P.map (fun x => x i)) =
    shannonEntropy (P.map (fun x => x (e (e.symm i))))
  rw [e.apply_symm_apply]

private theorem mean_masked_entropy_le (w : ProbDist T) (K : T → ProbDist (Word n))
    (J : Finset (Fin n)) :
    mean w (fun t => shannonEntropy ((K t).map (fun x (i : J) => x i))) ≤
      ∑ i ∈ J, conditionalMarginalEntropy w K i := by
  unfold conditionalMarginalEntropy mean
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (masked_entropy_le _ _) (w.nonneg _)

theorem entropy_mixture_eq (w : ProbDist T) (K : T → ProbDist (Word n)) :
    shannonEntropy (mixture w K) = (∑ i, conditionalMarginalEntropy w K i) -
      latentCorrelation w K + labelInformation w K := by
  rw [latentCorrelation_eq]
  unfold labelInformation
  ring

private theorem sum_marginal_split (w : ProbDist T) (K : T → ProbDist (Word n))
    (J : Finset (Fin n)) :
    (∑ i, conditionalMarginalEntropy w K i) =
      (∑ i ∈ J, conditionalMarginalEntropy w K i) +
        ∑ i ∈ Jᶜ, conditionalMarginalEntropy w K i := by
  rw [Finset.sum_add_sum_compl]

private theorem marginalDistance_le_subspaceCost (w : ProbDist T) (K : T → ProbDist (Word n))
    (W : Space n) : marginalDistance w K - latentError w K / 2 ≤ subspaceCost (mixture w K) W := by
  obtain ⟨J, hJ, hj⟩ := exists_informationSet W
  let f := fun x : Word n => (W.mkQ x, fun i : J => x i)
  have hf : Function.Injective f := by
    intro x y hxy
    obtain ⟨hq, hc⟩ := Prod.mk.inj hxy
    have hz : x - y ∈ W := (mkQ_eq_iff W x y).1 hq
    have he : (⟨x - y, hz⟩ : W) = 0 := hj (by
      funext i
      change x i - y i = 0
      exact sub_eq_zero.mpr (congrFun hc i))
    exact sub_eq_zero.mp (congrArg Subtype.val he)
  have h (t : T) : shannonEntropy (K t) ≤ quotientEntropy (K t) W +
      shannonEntropy ((K t).map (fun x (i : J) => x i)) := by
    rw [← shannonEntropy_map_of_injective f hf (K t)]
    have he := shannonEntropy_subadd ((K t).map f)
    simpa only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, f, Function.comp_def,
      quotientEntropy] using he
  have hmean : mean w (fun t => shannonEntropy (K t)) ≤
      mean w (fun t => quotientEntropy (K t) W) +
        mean w (fun t => shannonEntropy ((K t).map (fun x (i : J) => x i))) := by
    unfold mean
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (w.nonneg t)
  have hlabel : mean w (fun t => quotientEntropy (K t) W) ≤ quotientEntropy (mixture w K) W := by
    have h := labelInformation_nonneg w (fun t => (K t).map W.mkQ)
    simpa only [labelInformation, ← mixture_map, quotientEntropy, sub_nonneg] using h
  have hpoint : 2 * marginalDistance w K ≤
      (J.card : ℝ) - (∑ i ∈ J, conditionalMarginalEntropy w K i) +
        ∑ i ∈ Jᶜ, conditionalMarginalEntropy w K i := by
    have h₀ := Finset.sum_le_sum (s := J) (fun i _ =>
      min_le_right (conditionalMarginalEntropy w K i) (1 - conditionalMarginalEntropy w K i))
    have h₁ := Finset.sum_le_sum (s := Jᶜ) (fun i _ =>
      min_le_left (conditionalMarginalEntropy w K i) (1 - conditionalMarginalEntropy w K i))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h₀
    unfold marginalDistance
    rw [← Finset.sum_add_sum_compl J]
    linarith
  unfold subspaceCost latentError
  rw [entropy_mixture_eq, ← hJ]
  linarith [latentCorrelation_eq w K, mean_masked_entropy_le w K J, sum_marginal_split w K J]

private theorem exists_subspaceCost_le_marginalDistance (w : ProbDist T)
    (K : T → ProbDist (Word n)) :
    ∃ W, subspaceCost (mixture w K) W ≤ marginalDistance w K + latentError w K / 2 := by
  let s := conditionalMarginalEntropy w K
  let J := Finset.univ.filter (fun i => s i ≤ 1 / 2)
  let f : Word n →ₗ[ZMod 2] (J → ZMod 2) :=
    LinearMap.pi (fun i : J => LinearMap.proj (i : Fin n))
  let W := LinearMap.ker f
  refine ⟨W, ?_⟩
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun i => if h : i ∈ J then y ⟨i, h⟩ else 0, ?_⟩
    funext i
    change (if h : (i : Fin n) ∈ J then y ⟨i, h⟩ else 0) = y i
    rw [dite_eq_left i.property]
  have hQ : quotientEntropy (mixture w K) W = shannonEntropy ((mixture w K).map f) := by
    refine (entropy_map_eq_of_ker (mixture w K) fun x y => ?_).symm
    rw [mkQ_eq_iff, LinearMap.mem_ker, map_sub, sub_eq_zero]
  have hdim : Module.finrank (ZMod 2) W + J.card = n := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    simpa [W, Module.finrank_pi_fintype, Nat.add_comm] using h
  have hdim' : (Module.finrank (ZMod 2) W : ℝ) = (Jᶜ.card : ℝ) := by
    exact_mod_cast (show Module.finrank (ZMod 2) W = Jᶜ.card by
      rw [Finset.card_compl, Fintype.card_fin]
      omega)
  have hlabel := labelInformation_map_le w K f
  rw [show labelInformation w (fun t => (K t).map f) =
    shannonEntropy ((mixture w K).map f) - mean w (fun t => shannonEntropy ((K t).map f)) by
    rw [labelInformation, mixture_map]] at hlabel
  have hpoint : 2 * marginalDistance w K =
      (∑ i ∈ J, s i) + (Jᶜ.card : ℝ) - ∑ i ∈ Jᶜ, s i := by
    unfold marginalDistance
    rw [← Finset.sum_add_sum_compl J]
    have h₀ : ∀ i ∈ J, min (s i) (1 - s i) = s i := fun i hi =>
      min_eq_left (by have : s i ≤ 1 / 2 := (Finset.mem_filter.mp hi).2; linarith)
    have h₁ : ∀ i ∈ Jᶜ, min (s i) (1 - s i) = 1 - s i := fun i hi =>
      min_eq_right (by
        have h : ¬ s i ≤ 1 / 2 := by simpa [J] using hi
        linarith [lt_of_not_ge h])
    change 2 * (((∑ i ∈ J, min (s i) (1 - s i)) +
        ∑ i ∈ Jᶜ, min (s i) (1 - s i)) / 2) = _
    rw [Finset.sum_congr rfl h₀, Finset.sum_congr rfl h₁, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hmean := mean_masked_entropy_le w K J
  change mean w (fun t => shannonEntropy ((K t).map f)) ≤ _ at hmean
  unfold subspaceCost latentError
  rw [hQ, hdim', entropy_mixture_eq]
  change 2 * marginalDistance w K = _ at hpoint
  dsimp only [s] at hpoint
  linarith [sum_marginal_split w K J]

/-- The latent coordinate model approximates the actual minimum Ruzsa distance. -/
theorem nearestDistance_latent_bound (w : ProbDist T) (K : T → ProbDist (Word n)) :
    |nearestDistance (mixture w K) - marginalDistance w K| ≤ latentError w K / 2 := by
  obtain ⟨U, hU⟩ := minimizers_nonempty (mixture w K)
  obtain ⟨V, hV⟩ := exists_subspaceCost_le_marginalDistance w K
  have hlo := marginalDistance_le_subspaceCost w K U
  rw [hU.cost_eq] at hlo
  rw [abs_le]
  constructor <;> linarith [nearestDistance_le (mixture w K) V]

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``totalCorrelation_map_le,
      ``xorLaw,
      ``xorLaw_coord,
      ``totalCorrelation_xorLaw_le,
      ``mean,
      ``mixture,
      ``labelInformation,
      ``labelInformation_eq,
      ``conditionalMarginalEntropy,
      ``latentCorrelation,
      ``latentError,
      ``marginalDistance,
      ``marginalDoubling,
      ``doubling,
      ``latentError_nonneg,
      ``latentCorrelation_eq,
      ``doubling_latent_bound,
      ``exists_informationSet,
      ``entropy_mixture_eq,
      ``nearestDistance_latent_bound] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingExchangeable
