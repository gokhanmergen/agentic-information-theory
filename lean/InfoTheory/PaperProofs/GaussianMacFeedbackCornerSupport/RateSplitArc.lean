import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import InfoTheory.Solutions.GaussianErasureChannelDispersionSupport.GaussianMoments
import InfoTheory.Bridge.GaussianConverse
import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.FourModeAchievability
import InfoTheory.Problems.GaussianMacFeedbackLinearOptimality
import Mathlib.MeasureTheory.Integral.Prod

/-! Simultaneous concentration of the empirical encoder energies of a split codebook. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

noncomputable section

variable {α : Type*} [MeasurableSpace α]
variable {ν : Measure α} [IsProbabilityMeasure ν]

abbrev bookMeasure (ν : Measure α) (m : ℕ) : Measure (Fin m → α) :=
  Measure.pi (fun _ => ν)

def empiricalEnergy {m : ℕ} (cost : α → ℝ) (book : Fin m → α) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, cost (book i)

set_option maxHeartbeats 1000000 in
private theorem empiricalEnergy_memLp {m : ℕ} {cost : α → ℝ} (hcost : MemLp cost 2 ν) :
    MemLp (empiricalEnergy (m := m) cost) 2 (bookMeasure ν m) := by
  unfold empiricalEnergy
  let μ := bookMeasure ν m
  let F (i : Fin m) (book : Fin m → α) := cost (book i)
  have hF (i : Fin m) : MemLp (F i) 2 μ :=
    hcost.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => ν) i)
  have hs : MemLp (fun book => ∑ i, F i book) (2 : ℝ≥0∞) μ := by
    exact memLp_finsetSum (μ := μ) (p := 2) Finset.univ (f := F) (fun i _ => hF i)
  change MemLp (fun book => (m : ℝ)⁻¹ * ∑ i, F i book) (2 : ℝ≥0∞) μ
  exact MemLp.const_mul hs (m : ℝ)⁻¹

theorem empiricalEnergy_variance {m : ℕ} (hm : 0 < m) {cost : α → ℝ}
    (hcost : MemLp cost 2 ν) :
    variance (empiricalEnergy (m := m) cost) (bookMeasure ν m) = variance cost ν / m := by
  unfold empiricalEnergy
  rw [variance_const_mul]
  have hv := variance_sum_pi (μ := fun _ : Fin m => ν) (X := fun _ => cost) (fun _ => hcost)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  have e : (fun book : Fin m → α => ∑ i, cost (book i)) =
      ∑ i : Fin m, (fun book : Fin m → α => cost (book i)) := by
    funext book
    rw [Finset.sum_apply]
  rw [e, hv]
  have h : (m : ℝ) ≠ 0 := by positivity
  field_simp

private theorem empiricalEnergy_mean {m : ℕ} (hm : 0 < m) {cost : α → ℝ}
    (hcost : MemLp cost 2 ν) :
    ∫ book, empiricalEnergy (m := m) cost book ∂bookMeasure ν m = ∫ x, cost x ∂ν := by
  have hcost₁ : Integrable cost ν := hcost.integrable (by norm_num)
  have hi (i : Fin m) : Integrable (fun book : Fin m → α => cost (book i)) (bookMeasure ν m) :=
    (hcost.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => ν) i)).integrable (by norm_num)
  unfold empiricalEnergy
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hi i)]
  have e (i : Fin m) : (∫ book : Fin m → α, cost (book i) ∂bookMeasure ν m) =
      ∫ x, cost x ∂ν := by
    have h := measurePreserving_eval (fun _ : Fin m => ν) i
    have hmap : Integrable cost ((bookMeasure ν m).map (fun book => book i)) :=
      h.map_eq.symm ▸ hcost₁
    exact (integral_map h.measurable.aemeasurable hmap.aestronglyMeasurable).symm.trans
      (by rw [h.map_eq])
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : (m : ℝ) ≠ 0 := by positivity
  field_simp

/-- An energy budget with positive slack fails with probability at most variance divided
by the number of independent codewords and the square of the slack. -/
theorem empiricalEnergy_excess {m : ℕ} (hm : 0 < m) {cost : α → ℝ}
    (hcost : MemLp cost 2 ν) {P η : ℝ} (hη : 0 < η)
    (hmean : (∫ x, cost x ∂ν) + η ≤ P) :
    bookMeasure ν m {book | P < empiricalEnergy cost book} ≤
      ENNReal.ofReal (variance cost ν / ((m : ℝ)*η^2)) := by
  have h := meas_ge_le_variance_div_sq (empiricalEnergy_memLp (m := m) hcost) hη
  rw [empiricalEnergy_variance hm hcost, empiricalEnergy_mean hm hcost, div_div] at h
  apply le_trans (measure_mono ?_) h
  intro book hb
  change P < empiricalEnergy cost book at hb
  change η ≤ |empiricalEnergy cost book - ∫ x, cost x ∂ν|
  exact (by linarith : η ≤ empiricalEnergy cost book - ∫ x, cost x ∂ν).trans (le_abs_self _)

/-- A low-error book can be selected simultaneously with all per-encoder empirical power
constraints. Error may be any bad event from the decoding analysis. -/
theorem select_split_codebook {m : ℕ} (hm : 0 < m) (cost : Fin 3 → α → ℝ)
    (hcost : ∀ j, MemLp (cost j) 2 ν) (P η : Fin 3 → ℝ)
    (hη : ∀ j, 0 < η j) (hmean : ∀ j, (∫ x, cost j x ∂ν) + η j ≤ P j)
    (badError : Set (Fin m → α))
    (hsmall : bookMeasure ν m badError +
      ∑ j, ENNReal.ofReal (variance (cost j) ν / ((m : ℝ)*(η j)^2)) < 1) :
    ∃ book, book ∉ badError ∧ ∀ j, empiricalEnergy (cost j) book ≤ P j := by
  let badEnergy (j : Fin 3) : Set (Fin m → α) :=
    {book | P j < empiricalEnergy (cost j) book}
  have h : bookMeasure ν m (badError ∪ ⋃ j, badEnergy j) < 1 := by
    refine (measure_union_le _ _).trans_lt ?_
    refine lt_of_le_of_lt (add_le_add_right ?_ _) hsmall
    refine (measure_iUnion_le badEnergy).trans ?_
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun j _ => empiricalEnergy_excess hm (hcost j) (hη j) (hmean j)
  by_contra! he
  have hall : badError ∪ ⋃ j, badEnergy j = Set.univ := Set.eq_univ_of_forall fun book => by
    by_cases hb : book ∈ badError
    · exact Or.inl hb
    · obtain ⟨j, hj⟩ := he book hb
      exact Or.inr (Set.mem_iUnion.mpr ⟨j,hj⟩)
  rw [hall, measure_univ] at h
  exact lt_irrefl _ h

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.GaussianMacFeedbackLinearOptimality

section DeterministicSplit

variable {n A : ℕ} {M : Fin 3 → ℕ}

def splitSizes (M : Fin 3 → ℕ) (A : ℕ) (j : Fin 3) : ℕ :=
  M j * (if j = 0 then A else 1)

def splitIndex {j : Fin 3} (m : Fin (splitSizes M A j)) :
    Fin (M j) × Fin (if j = 0 then A else 1) :=
  finProdFinEquiv.symm m

def splitOld (m : (j : Fin 3) → Fin (splitSizes M A j)) (j : Fin 3) : Fin (M j) :=
  (splitIndex (M := M) (A := A) (m j)).1

def splitAux (m : (j : Fin 3) → Fin (splitSizes M A j)) : Fin A :=
  Fin.cast (by simp) (splitIndex (M := M) (A := A) (m 0)).2

def decodedResidual (C : MacFeedbackCode 3 n M) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => y i - ∑ j, C.enc j i (C.dec j y) y

theorem measurable_decodedResidual (C : MacFeedbackCode 3 n M) :
    Measurable (decodedResidual C) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun y : Fin n → ℝ => y i - ∑ j, C.enc j i (C.dec j y) y)
  refine (measurable_pi_apply i).sub (Finset.measurable_sum Finset.univ
    (f := fun j y => C.enc j i (C.dec j y) y) (fun j _ => ?_))
  have h : Measurable (fun p : Fin (M j) × (Fin n → ℝ) => C.enc j i p.1 p.2) :=
    measurable_from_prod_countable_right (C.measurable_enc j i)
  exact h.comp ((C.measurable_dec j).prodMk measurable_id)

def splitWordAt (V : Fin A → Fin n → ℝ) (j : Fin 3) (m : Fin (splitSizes M A j))
    (i : Fin n) : ℝ :=
  if h : j = 0 then V (Fin.cast (ite_eq_left h) (splitIndex (M := M) (A := A) m).2) i else 0

/-- Superpose a deterministic auxiliary codebook at sender one. The receiver removes
the feedback signal reconstructed from the first-stage decoded messages. -/
def splitCode (C : MacFeedbackCode 3 n M) (V : Fin A → Fin n → ℝ)
    (auxDec : (Fin n → ℝ) → Fin A) (haux : Measurable auxDec) :
    MacFeedbackCode 3 n (splitSizes M A) where
  enc j i m y := C.enc j i (splitIndex (M := M) (A := A) m).1 y + splitWordAt V j m i
  causal j i m y y' hy := by
    rw [C.causal j i _ _ _ hy]
  measurable_enc j i m := (C.measurable_enc j i _).add_const _
  dec j y := finProdFinEquiv
    (C.dec j y, if h : j = 0 then Fin.cast (ite_eq_left h).symm (auxDec (decodedResidual C y))
      else Fin.cast (ite_eq_right h).symm (0 : Fin 1))
  measurable_dec j := by
    by_cases h : j = 0
    · simp only [dif_pos h]
      exact (measurable_of_finite _).comp ((C.measurable_dec j).prodMk
        ((measurable_of_finite (Fin.cast (ite_eq_left h).symm)).comp
          (haux.comp (measurable_decodedResidual C))))
    · simp only [dif_neg h]
      exact (measurable_of_finite _).comp ((C.measurable_dec j).prodMk
        (measurable_const (a := Fin.cast (ite_eq_right h).symm (0 : Fin 1))))

theorem splitCode_linear (C : MacFeedbackCode 3 n M) (hc : C.IsLinear)
    (V : Fin A → Fin n → ℝ) (auxDec : (Fin n → ℝ) → Fin A) (haux : Measurable auxDec) :
    (splitCode C V auxDec haux).IsLinear := by
  obtain ⟨w,b,hb,hw⟩ := hc
  refine ⟨fun j m i => w j (splitIndex (M := M) (A := A) m).1 i + splitWordAt V j m i,
    b, hb, ?_⟩
  intro j i m y
  simp only [splitCode, hw]
  ring

theorem splitCode_output (C : MacFeedbackCode 3 n M)
    (V : Fin A → Fin n → ℝ) (auxDec : (Fin n → ℝ) → Fin A) (haux : Measurable auxDec)
    (m : (j : Fin 3) → Fin (splitSizes M A j)) (z : Fin n → ℝ) :
    (splitCode C V auxDec haux).output m z =
      C.output (splitOld m) (fun i => V (splitAux m) i + z i) := by
  let Cf := splitCode C V auxDec haux
  let received := C.output (splitOld m) (fun i => V (splitAux m) i+z i)
  have hCa : IsStrictlyCausal (fun i y => ∑ j, Cf.enc j i (m j) y) :=
    fun i y y' h => Finset.sum_congr rfl fun j _ => Cf.causal j i (m j) y y' h
  have hCb : IsStrictlyCausal (fun i y => ∑ j, C.enc j i (splitOld m j) y) :=
    fun i y y' h => Finset.sum_congr rfl fun j _ => C.causal j i (splitOld m j) y y' h
  change _ = received
  symm
  apply causalOutput_unique hCa z received
  intro i
  have hr : received i = (∑ j, C.enc j i (splitOld m j) received) + (V (splitAux m) i+z i) :=
    causalOutput_eq hCb _ _
  simp only [Cf, splitCode, Finset.sum_add_distrib, splitOld]
  have hsum : (∑ j, splitWordAt V j (m j) i) = V (splitAux m) i := by
    rw [Finset.sum_eq_single (0 : Fin 3)]
    · simp [splitWordAt, splitAux]
    · intro j _ hj
      simp [splitWordAt, hj]
    · simp
  rw [hsum]
  simpa only [splitOld, add_assoc] using hr


/-- Averaging over an independent Gaussian auxiliary word changes the base decoder's
effective noise law to the AWGN law with the sum of the two variances. -/
theorem split_effective_noise (n : ℕ) {q N : ℝ} (hq : 0 ≤ q) (hN : 0 ≤ N) :
    ((awgnNoise n q).prod (awgnNoise n N)).map
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) = awgnNoise n (q+N) := by
  let μ := gaussianReal 0 q.toNNReal
  let ν := gaussianReal 0 N.toNNReal
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => μ) (fun _ => ν)).map_eq
  change (Measure.map E (Measure.pi fun _ : Fin n => μ.prod ν)) = _ at he
  change ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν)).map _ = _
  rw [← he, Measure.map_map (by fun_prop) E.measurable]
  change (Measure.pi fun _ : Fin n => μ.prod ν).map (fun x i => (x i).1 + (x i).2) = _
  rw [Measure.pi_map_pi (f := fun _ => fun p : ℝ × ℝ => p.1+p.2) (fun _ => by fun_prop)]
  have hfst : HasLaw (fun p : ℝ × ℝ => p.1) μ (μ.prod ν) := ⟨by fun_prop, by simp⟩
  have hsnd : HasLaw (fun p : ℝ × ℝ => p.2) ν (μ.prod ν) := ⟨by fun_prop, by simp⟩
  have hindep := indepFun_prod (μ := μ) (ν := ν) measurable_id measurable_id
  have hadd := gaussianReal_add_gaussianReal_of_indepFun hindep hfst hsnd
  change (μ.prod ν).map (fun p => p.1 + p.2) = _ at hadd
  simp_rw [hadd, zero_add, ← Real.toNNReal_add hq hN]
  rfl

/-- Success of both decoding stages implies success of the superposed feedback code. -/
theorem splitCode_decode_of_stages (C : MacFeedbackCode 3 n M)
    (V : Fin A → Fin n → ℝ) (auxDec : (Fin n → ℝ) → Fin A) (haux : Measurable auxDec)
    (m : (j : Fin 3) → Fin (splitSizes M A j)) (z : Fin n → ℝ)
    (hbase : ∀ j, C.dec j (C.output (splitOld m) (fun i => V (splitAux m) i + z i)) = splitOld m j)
    (hstage : auxDec (fun i => V (splitAux m) i + z i) = splitAux m) :
    ∀ j, (splitCode C V auxDec haux).dec j ((splitCode C V auxDec haux).output m z) = m j := by
  let y := C.output (splitOld m) (fun i => V (splitAux m) i + z i)
  have hCa : IsStrictlyCausal (fun i y => ∑ j, C.enc j i (splitOld m j) y) :=
    fun i y y' h => Finset.sum_congr rfl fun j _ => C.causal j i (splitOld m j) y y' h
  have hres : decodedResidual C y = fun i => V (splitAux m) i+z i := by
    funext i
    have hi : y i = (∑ j, C.enc j i (splitOld m j) y) + (V (splitAux m) i+z i) :=
      causalOutput_eq hCa _ _
    unfold decodedResidual
    change ∀ j, C.dec j y = splitOld m j at hbase
    simp_rw [hbase]
    linarith only [hi]
  intro j
  rw [splitCode_output]
  change finProdFinEquiv (C.dec j y,
    if h : j = 0 then Fin.cast (ite_eq_left h).symm (auxDec (decodedResidual C y))
      else Fin.cast (ite_eq_right h).symm (0 : Fin 1)) = _
  apply finProdFinEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change (C.dec j y, _) = splitIndex (m j)
  rw [hbase j]
  refine Prod.ext (by rfl) ?_
  by_cases hj : j = 0
  · subst j
    simpa [hres, hstage, splitAux]
  · haveI : Subsingleton (Fin (if j = 0 then A else 1)) := by
      rw [ite_eq_right hj]
      infer_instance
    exact Subsingleton.elim _ _


/-- Conditional split input given an auxiliary word and a channel-noise block. -/
def splitInput (C : MacFeedbackCode 3 n M) (j : Fin 3) (i : Fin n)
    (m : (j : Fin 3) → Fin (M j)) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  C.input j m (p.1+p.2) i + if j = 0 then p.1 i else 0

theorem splitCode_input (C : MacFeedbackCode 3 n M)
    (V : Fin A → Fin n → ℝ) (auxDec : (Fin n → ℝ) → Fin A) (haux : Measurable auxDec)
    (m : (j : Fin 3) → Fin (splitSizes M A j)) (z : Fin n → ℝ) (j : Fin 3) (i : Fin n) :
    (splitCode C V auxDec haux).input j m z i = splitInput C j i (splitOld m) (V (splitAux m),z) := by
  unfold MacFeedbackCode.input
  rw [splitCode_output]
  change C.enc j i _ _ + splitWordAt V j (m j) i = _
  unfold splitInput MacFeedbackCode.input
  congr 1
  by_cases h : j = 0
  · subst j
    simp [splitWordAt, splitAux]
  · simp [splitWordAt, h]

/-- The independent overlay adds its variance only to the first sender's
ensemble power. Causality makes the cross term vanish exactly. -/
theorem splitInput_secondMoment (C : MacFeedbackCode 3 n M)
    (m : (j : Fin 3) → Fin (M j)) (j : Fin 3) (i : Fin n)
    {q N : ℝ} (hq : 0 ≤ q) (hN : 0 ≤ N)
    (hh : Integrable (fun z => (C.input j m z i)^2) (awgnNoise n (q+N))) :
    let law := (awgnNoise n q).prod (awgnNoise n N)
    Integrable (fun p => (splitInput C j i m p)^2) law ∧
      (∫ p, (splitInput C j i m p)^2 ∂law) =
        (∫ z, (C.input j m z i)^2 ∂awgnNoise n (q+N)) + if j = 0 then q else 0 := by
  dsimp only
  let μ := (awgnNoise n q).prod (awgnNoise n N)
  let s (p : (Fin n → ℝ) × (Fin n → ℝ)) := p.1+p.2
  let f (p : (Fin n → ℝ) × (Fin n → ℝ)) := C.input j m (s p) i
  have hs : MeasurePreserving s μ (awgnNoise n (q+N)) :=
    ⟨by fun_prop, split_effective_noise n hq hN⟩
  have hC : IsStrictlyCausal (fun i y => ∑ j, C.enc j i (m j) y) :=
    fun i y y' h => Finset.sum_congr rfl fun j _ => C.causal j i (m j) y y' h
  have hmeas : Measurable fun z => C.input j m z i :=
    (C.measurable_enc j i (m j)).comp (measurable_causalOutput
      (fun i => Finset.measurable_sum Finset.univ (fun j _ => C.measurable_enc j i (m j))))
  have hfs : Integrable (fun p => (f p)^2) μ := hs.integrable_comp_of_integrable hh
  have hfi : (∫ p, (f p)^2 ∂μ) = ∫ z, (C.input j m z i)^2 ∂awgnNoise n (q+N) := by
    rw [← hs.map_eq]
    have hh' : Integrable (fun z => (C.input j m z i)^2) (μ.map s) := hs.map_eq.symm ▸ hh
    exact (integral_map hs.measurable.aemeasurable hh'.aestronglyMeasurable).symm
  by_cases hj : j = 0
  · have hf (p p' : (Fin n → ℝ) × (Fin n → ℝ)) (he : p.2 = p'.2)
        (hv : ∀ t ≠ i, p.1 t = p'.1 t) : f p = f p' := by
      apply C.causal j i (m j)
      intro t ht
      apply causalOutput_congr_lt hC (k := i.val) _ t ht
      intro u hu
      change p.1 u+p.2 u = p'.1 u+p'.2 u
      rw [he, hv u (ne_of_lt hu)]
    have hx := integral_mul_fst_coord_eq_zero_of_indep_coord i f (hmeas.comp hs.measurable) hf hfs
    have hg := (integrable_sq_coord_awgnNoise q i).comp_fst (awgnNoise n N)
    have hgi : (∫ p : (Fin n → ℝ) × (Fin n → ℝ), (p.1 i)^2 ∂μ) = q := by
      dsimp only [μ]
      rw [integral_fun_fst (f := fun z : Fin n → ℝ => (z i)^2)]
      simp [integral_sq_coord_awgnNoise hq]
    have htwo := hx.1.const_mul 2
    have hsum : Integrable (fun p => (f p)^2+2*(f p*p.1 i)) μ := hfs.add htwo
    have e (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        (splitInput C j i m p)^2 = (f p)^2+2*(f p*p.1 i)+(p.1 i)^2 := by
      unfold splitInput f
      rw [ite_eq_left hj]
      change (f p+p.1 i)^2 = _
      ring
    simp_rw [e, ite_eq_left hj]
    refine ⟨hsum.add hg, ?_⟩
    rw [integral_add hsum hg, integral_add hfs htwo, integral_const_mul, hx.2, hfi, hgi]
    ring
  · simpa only [splitInput, ite_eq_right hj, add_zero] using And.intro hfs hfi


private def splitMessageEquiv (M : Fin 3 → ℕ) (A : ℕ) :
    ((j : Fin 3) → Fin (splitSizes M A j)) ≃ (((j : Fin 3) → Fin (M j)) × Fin A) where
  toFun m := (splitOld m, splitAux m)
  invFun x j := finProdFinEquiv (x.1 j,
    if h : j = 0 then Fin.cast (ite_eq_left h).symm x.2 else Fin.cast (ite_eq_right h).symm (0 : Fin 1))
  left_inv m := by
    funext j
    apply finProdFinEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change (splitOld m j, _) = splitIndex (m j)
    refine Prod.ext (by rfl) ?_
    by_cases hj : j = 0
    · subst j
      simp [splitAux]
    · haveI : Subsingleton (Fin (if j = 0 then A else 1)) := by
        rw [ite_eq_right hj]
        infer_instance
      exact Subsingleton.elim _ _
  right_inv p := by
    apply Prod.ext
    · funext j
      simp [splitOld,splitIndex]
    · simp [splitAux,splitIndex]

/-- Conditional block cost of one auxiliary word, averaged over base messages and
channel noise. This is the random variable to which codebook concentration applies. -/
def splitConditionalEnergy (C : MacFeedbackCode 3 n M) (N : ℝ)
    (j : Fin 3) (v : Fin n → ℝ) : ℝ :=
  ((∏ j, M j : ℕ) : ℝ)⁻¹ * ∑ m : (j : Fin 3) → Fin (M j),
    ∫ z, ∑ i, (splitInput C j i m (v,z))^2 ∂awgnNoise n N

theorem splitConditionalEnergy_nonneg (C : MacFeedbackCode 3 n M) (N : ℝ)
    (j : Fin 3) (v : Fin n → ℝ) : 0 ≤ splitConditionalEnergy C N j v := by
  unfold splitConditionalEnergy
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => ?_)
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The empirical conditional cost is exactly the deterministic split code's
operational expected energy. The identity uses a bijection on message indices. -/
theorem splitCode_expectedEnergy (C : MacFeedbackCode 3 n M)
    (V : Fin A → Fin n → ℝ) (auxDec : (Fin n → ℝ) → Fin A) (haux : Measurable auxDec)
    (hM : ∀ j, 0 < M j) (hA : 0 < A) (N : ℝ)
    (hint : ∀ j v (m : (j : Fin 3) → Fin (M j)),
      Integrable (fun z => ∑ i, (splitInput C j i m (v,z))^2) (awgnNoise n N)) (j : Fin 3) :
    (splitCode C V auxDec haux).expectedEnergy N j =
      ENNReal.ofReal (empiricalEnergy (splitConditionalEnergy C N j) V) := by
  let e := splitMessageEquiv M A
  let F (m : (j : Fin 3) → Fin (M j)) (v : Fin n → ℝ) : ℝ :=
    ∫ z, ∑ i, (splitInput C j i m (v,z))^2 ∂awgnNoise n N
  have hf (m : (j : Fin 3) → Fin (M j)) (v : Fin n → ℝ) : 0 ≤ F m v :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := Fintype.card_congr e
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_prod] at he
  unfold MacFeedbackCode.expectedEnergy
  rw [he]
  simp_rw [splitCode_input]
  have hi (m : (j : Fin 3) → Fin (splitSizes M A j)) :
      (∫⁻ z, ENNReal.ofReal (∑ i, splitInput C j i (splitOld m) (V (splitAux m),z)^2)
        ∂awgnNoise n N) = ENNReal.ofReal (F (splitOld m) (V (splitAux m))) :=
    (ofReal_integral_eq_lintegral_ofReal (hint j _ _) (ae_of_all _ fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  simp_rw [hi]
  have hsum := Fintype.sum_equiv e (fun m => ENNReal.ofReal (F (splitOld m) (V (splitAux m))))
    (fun w => ENNReal.ofReal (F w.1 (V w.2))) (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  have ha : (0 : ℝ) < A := by positivity
  have hp : (0 : ℝ) < (∏ j, M j : ℕ) := by exact_mod_cast Finset.prod_pos (fun j _ => hM j)
  have hc : (0 : ℝ) < ((∏ j, M j : ℕ) : ℝ)*(A : ℝ) := mul_pos hp ha
  unfold empiricalEnergy splitConditionalEnergy
  simp only [← ENNReal.ofReal_sum_of_nonneg (fun m _ => hf m _)]
  have eq (i : Fin A) : (∑ m, ∫ z, ∑ i₁, splitInput C j i₁ m (V i,z)^2 ∂awgnNoise n N) =
      ∑ m, F m (V i) := rfl
  simp_rw [eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _)]
  have hm : ENNReal.ofReal ((((∏ j, M j : ℕ) : ℝ)*(A : ℝ))⁻¹) =
      (↑((∏ j, M j) * A) : ℝ≥0∞)⁻¹ := by
    rw [← one_div, ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_one, one_div, ← Nat.cast_mul,
      ENNReal.ofReal_natCast]
  rw [← hm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  congr 1
  simp only [← Finset.mul_sum]
  ring

/-- Select one deterministic Gaussian-overlay codebook with all three power constraints
and the required decoding error, given the ensemble error and energy moments. -/
theorem select_gaussian_split_code (C : MacFeedbackCode 3 n M) (hC : C.IsLinear)
    (hM : ∀ j, 0 < M j) (hA : 0 < A) (N q P : ℝ) (δ : ℝ≥0∞)
    (auxDec : (Fin A → Fin n → ℝ) → (Fin n → ℝ) → Fin A)
    (haux : ∀ V, Measurable (auxDec V))
    (hint : ∀ j v (m : (j : Fin 3) → Fin (M j)),
      Integrable (fun z => ∑ i, (splitInput C j i m (v,z))^2) (awgnNoise n N))
    (hcost : ∀ j, MemLp (splitConditionalEnergy C N j) 2 (awgnNoise n q))
    (η : Fin 3 → ℝ) (hη : ∀ j, 0 < η j)
    (hmean : ∀ j, (∫ v, splitConditionalEnergy C N j v ∂awgnNoise n q) + η j ≤ n*P)
    (hsmall : bookMeasure (awgnNoise n q) A
        {V | δ < (splitCode C V (auxDec V) (haux V)).avgErrorProb N} +
      ∑ j, ENNReal.ofReal (variance (splitConditionalEnergy C N j) (awgnNoise n q) /
        ((A : ℝ)*(η j)^2)) < 1) :
    ∃ D : MacFeedbackCode 3 n (splitSizes M A),
      D.IsLinear ∧ D.SatisfiesPower N P ∧ D.avgErrorProb N ≤ δ := by
  obtain ⟨V, herr, hpower⟩ := select_split_codebook hA
    (splitConditionalEnergy C N) hcost (fun _ => n*P) η hη hmean _ hsmall
  refine ⟨splitCode C V (auxDec V) (haux V), splitCode_linear C hC _ _ _, ?_, le_of_not_gt herr⟩
  intro j
  rw [splitCode_expectedEnergy C V (auxDec V) (haux V) hM hA N hint j]
  exact ENNReal.ofReal_le_ofReal (hpower j)


/-- The conditional cost has the correct deterministic budget as its ensemble mean.
The auxiliary budget appears only in sender one's cost. -/
theorem splitConditionalEnergy_mean (C : MacFeedbackCode 3 n M) (hM : ∀ j, 0 < M j)
    (j : Fin 3) {q N : ℝ} (hq : 0 ≤ q) (hN : 0 ≤ N)
    (hint : ∀ (m : (j : Fin 3) → Fin (M j)) (i : Fin n),
      Integrable (fun z => (C.input j m z i)^2) (awgnNoise n (q+N))) :
    (∫ v, splitConditionalEnergy C N j v ∂awgnNoise n q) =
      (C.expectedEnergy (q+N) j).toReal + if j = 0 then n*q else 0 := by
  let d : ℝ := if j = 0 then q else 0
  let μ := (awgnNoise n q).prod (awgnNoise n N)
  let E (m : (j : Fin 3) → Fin (M j)) (z : Fin n → ℝ) := ∑ i, (C.input j m z i)^2
  let F (m : (j : Fin 3) → Fin (M j)) (p : (Fin n → ℝ) × (Fin n → ℝ)) :=
    ∑ i, (splitInput C j i m p)^2
  have hf (m : (j : Fin 3) → Fin (M j)) : Integrable (F m) μ :=
    integrable_finsetSum Finset.univ fun i _ => (splitInput_secondMoment C m j i hq hN (hint m i)).1
  have hm (m : (j : Fin 3) → Fin (M j)) : (∫ p, F m p ∂μ) =
      (∫ z, E m z ∂awgnNoise n (q+N)) + (n : ℝ)*d := by
    unfold F E
    rw [integral_finsetSum Finset.univ (fun i _ => (splitInput_secondMoment C m j i hq hN (hint m i)).1),
      integral_finsetSum Finset.univ (fun i _ => hint m i)]
    have he (i : Fin n) := (splitInput_secondMoment C m j i hq hN (hint m i)).2
    simp only [he, d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hw (m : (j : Fin 3) → Fin (M j)) :
      (∫⁻ z, ENNReal.ofReal (E m z) ∂awgnNoise n (q+N)) =
        ENNReal.ofReal (∫ z, E m z ∂awgnNoise n (q+N)) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => hint m i)
      (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hpos : (0 : ℝ) < (∏ j, M j : ℕ) := by exact_mod_cast Finset.prod_pos (fun j _ => hM j)
  have hrewrite : (C.expectedEnergy (q+N) j).toReal =
      ((∏ j, M j : ℕ) : ℝ)⁻¹ * ∑ m, ∫ z, E m z ∂awgnNoise n (q+N) := by
    unfold MacFeedbackCode.expectedEnergy
    change (((↑(∏ j, M j) : ℝ≥0∞)⁻¹)*
        ∑ m, ∫⁻ z, ENNReal.ofReal (E m z) ∂awgnNoise n (q+N)).toReal = _
    simp_rw [hw]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ =>
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
        (Finset.sum_nonneg (fun _ _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  unfold splitConditionalEnergy
  rw [integral_const_mul]
  change ((∏ j, M j : ℕ) : ℝ)⁻¹ *
    (∫ v, ∑ m, ∫ z, F m (v,z) ∂awgnNoise n N ∂awgnNoise n q) = _
  rw [integral_finsetSum Finset.univ (fun m _ => (hf m).integral_prod_left)]
  have e (m : (j : Fin 3) → Fin (M j)) :
      (∫ v, ∫ z, F m (v,z) ∂awgnNoise n N ∂awgnNoise n q) =
        (∫ z, E m z ∂awgnNoise n (q+N))+(n : ℝ)*d :=
    (integral_prod (F m) (hf m)).symm.trans (hm m)
  simp_rw [e]
  rw [hrewrite, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul]
  have hd : (if j = 0 then (n : ℝ)*q else 0) = (n : ℝ)*d := by
    unfold d
    split_ifs <;> ring
  rw [hd]
  field_simp [hpos.ne']


/-- For a fixed split message and codebook, the joint error is contained in
the union of the two first-error events. -/
theorem splitCode_error_le (C : MacFeedbackCode 3 n M)
    (V : Fin A → Fin n → ℝ) (auxDec : (Fin n → ℝ) → Fin A) (haux : Measurable auxDec)
    (m : (j : Fin 3) → Fin (splitSizes M A j)) (N : ℝ) :
    (splitCode C V auxDec haux).errorProb N m ≤
      awgnNoise n N {z | ∃ j,
        C.dec j (C.output (splitOld m) (fun i => V (splitAux m) i+z i)) ≠ splitOld m j} +
      awgnNoise n N {z | auxDec (fun i => V (splitAux m) i+z i) ≠ splitAux m} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro z hz
  by_contra h
  have hbase (j : Fin 3) :
      C.dec j (C.output (splitOld m) (fun i => V (splitAux m) i+z i)) = splitOld m j :=
    by_contra fun e => h (Or.inl ⟨j,e⟩)
  have hstage : auxDec (fun i => V (splitAux m) i+z i) = splitAux m :=
    by_contra fun e => h (Or.inr e)
  obtain ⟨j,hj⟩ := (show ∃ j,
    (splitCode C V auxDec haux).dec j ((splitCode C V auxDec haux).output m z) ≠ m j from hz)
  exact hj (splitCode_decode_of_stages C V auxDec haux m z hbase hstage j)

/-- The expected base-stage error with the Gaussian overlay is exactly the
base-code error at the inflated noise variance. -/
theorem gaussian_overlay_base_error (C : MacFeedbackCode 3 n M)
    (m : (j : Fin 3) → Fin (M j)) {N q : ℝ} (hN : 0 ≤ N) (hq : 0 ≤ q) :
    (∫⁻ v, awgnNoise n N {z | ∃ j, C.dec j (C.output m (fun i => v i+z i)) ≠ m j}
      ∂awgnNoise n q) = C.errorProb (q+N) m := by
  have hmeas : Measurable (C.output m) :=
    measurable_causalOutput (fun i => Finset.measurable_sum Finset.univ
      (fun j _ => C.measurable_enc j i (m j)))
  let s : Set (Fin n → ℝ) := {z | ∃ j, C.dec j (C.output m z) ≠ m j}
  have hs : MeasurableSet s := by
    have e : s = ⋃ j, {z | C.dec j (C.output m z) ≠ m j} := by ext z; simp [s]
    rw [e]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun ((C.measurable_dec j).comp hmeas) measurable_const).compl
  let f (p : (Fin n → ℝ) × (Fin n → ℝ)) := p.1+p.2
  have hf : MeasurePreserving f ((awgnNoise n q).prod (awgnNoise n N)) (awgnNoise n (q+N)) :=
    ⟨by fun_prop, split_effective_noise n hq hN⟩
  change _ = awgnNoise n (q+N) s
  rw [← hf.measure_preimage hs.nullMeasurableSet, Measure.prod_apply (hs.preimage hf.measurable)]
  rfl


section ConditionalMoment

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ₁ : Measure X} {μ₂ : Measure Y}
variable [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Conditional integration is an `L²` contraction, in the product-measure
form used by the codebook energy estimate. -/
theorem conditional_integral_memLp {f : X × Y → ℝ} (hf : MemLp f 2 (μ₁.prod μ₂)) :
    MemLp (fun x => ∫ y, f (x,y) ∂μ₂) 2 μ₁ ∧
      (∫ x, (∫ y, f (x,y) ∂μ₂)^2 ∂μ₁) ≤ ∫ p, (f p)^2 ∂μ₁.prod μ₂ := by
  have hfi : Integrable f (μ₁.prod μ₂) := hf.integrable (by norm_num)
  have hfm := hf.aestronglyMeasurable.integral_prod_right'
  have he : ∀ᵐ x ∂μ₁, (∫ y, f (x,y) ∂μ₂)^2 ≤ ∫ y, (f (x,y))^2 ∂μ₂ := by
    filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae] with x hx hx'
    have hm := (memLp_two_iff_integrable_sq hx).2 hx'
    have hv := variance_nonneg (X := fun y => f (x,y)) (μ := μ₂)
    rw [variance_eq_sub hm] at hv
    exact sub_nonneg.mp hv
  have hdom := hf.integrable_sq.integral_prod_left
  have hp : Integrable (fun x => (∫ y, f (x,y) ∂μ₂)^2) μ₁ := by
    refine hdom.mono' (hfm.pow 2) ?_
    filter_upwards [he] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (∫ y, f (x,y) ∂μ₂))]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq hfm).2 hp,?_⟩
  exact (integral_mono_ae hp hdom he).trans_eq (integral_prod _ hf.integrable_sq).symm

end ConditionalMoment

/-- A uniform fourth-moment bound on the transmitted letters bounds the
variance of the cost of one auxiliary word by `n² U`. This bound is
independent of the base message counts. -/
theorem splitConditionalEnergy_variance (C : MacFeedbackCode 3 n M) (hM : ∀ j, 0 < M j)
    (j : Fin 3) (q N U : ℝ) (hU : 0 ≤ U)
    (hf : ∀ (m : (j : Fin 3) → Fin (M j)) i, MemLp
      (fun p => (splitInput C j i m p)^2) 2 ((awgnNoise n q).prod (awgnNoise n N)))
    (h4 : ∀ (m : (j : Fin 3) → Fin (M j)) i,
      (∫ p, (splitInput C j i m p)^4 ∂((awgnNoise n q).prod (awgnNoise n N))) ≤ U) :
    MemLp (splitConditionalEnergy C N j) 2 (awgnNoise n q) ∧
      variance (splitConditionalEnergy C N j) (awgnNoise n q) ≤ (n : ℝ)^2*U := by
  let ν := awgnNoise n q
  let μ := (awgnNoise n q).prod (awgnNoise n N)
  let F (m : (j : Fin 3) → Fin (M j)) (p : (Fin n → ℝ) × (Fin n → ℝ)) :=
    ∑ i, (splitInput C j i m p)^2
  let G (m : (j : Fin 3) → Fin (M j)) (v : Fin n → ℝ) :=
    ∫ z, F m (v,z) ∂awgnNoise n N
  have hF (m : (j : Fin 3) → Fin (M j)) : MemLp (F m) 2 μ :=
    memLp_finsetSum Finset.univ (fun i _ => hf m i)
  have hF4 (m : (j : Fin 3) → Fin (M j)) : (∫ p, (F m p)^2 ∂μ) ≤ (n : ℝ)^2*U := by
    have hi (i : Fin n) : Integrable (fun p => (splitInput C j i m p)^4) μ := by
      simpa only [← pow_mul] using (hf m i).integrable_sq
    calc
      _ ≤ ∫ p, (n : ℝ)*∑ i, (splitInput C j i m p)^4 ∂μ := by
        apply integral_mono (hF m).integrable_sq ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
        intro p
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin n => (splitInput C j i m p)^2)
        simp only [← pow_mul] at h
        norm_num at h
        simpa [F] using h
      _ ≤ _ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hi i), pow_two, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc
          _ ≤ ∑ _ : Fin n, U := Finset.sum_le_sum fun i _ => h4 m i
          _ = _ := by simp
  have hG (m : (j : Fin 3) → Fin (M j)) :
      MemLp (G m) 2 ν ∧ (∫ v, (G m v)^2 ∂ν) ≤ (n : ℝ)^2*U :=
    let h := conditional_integral_memLp (hF m)
    ⟨h.1,h.2.trans (hF4 m)⟩
  let T : ℕ := ∏ j, M j
  have ht : (0 : ℝ) < T := by exact_mod_cast Finset.prod_pos (fun j _ => hM j)
  have hc : splitConditionalEnergy C N j = fun v => (T : ℝ)⁻¹*(∑ m, G m v) := rfl
  have hsum : MemLp (fun v => ∑ m, G m v) 2 ν :=
    memLp_finsetSum Finset.univ (fun m _ => (hG m).1)
  have hcost : MemLp (splitConditionalEnergy C N j) 2 ν := by
    rw [hc]
    exact hsum.const_mul _
  refine ⟨hcost,?_⟩
  rw [variance_eq_sub hcost]
  apply (sub_le_self _ (sq_nonneg _)).trans
  have hnorm (v : Fin n → ℝ) :
      (splitConditionalEnergy C N j v)^2 ≤ (T : ℝ)⁻¹*(∑ m, (G m v)^2) := by
    rw [hc, mul_pow]
    have e := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun m => G m v)
    have e' : (∑ m, G m v)^2 ≤ (T : ℝ)*(∑ m, (G m v)^2) := by
      simpa [T, Fintype.card_pi] using e
    refine (mul_le_mul_of_nonneg_left e' (sq_nonneg _)).trans_eq ?_
    field_simp [ht.ne']
  refine (integral_mono hcost.integrable_sq
    ((integrable_finsetSum Finset.univ (fun m _ => (hG m).1.integrable_sq)).const_mul _) hnorm).trans ?_
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun m _ => (hG m).1.integrable_sq)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (n : ℝ)^2*U)
    (fun m _ => (hG m).2)) (inv_nonneg.mpr ht.le)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul]
  change (T : ℝ)⁻¹ * ((T : ℝ)*((n : ℝ)^2*U)) = _
  rw [← mul_assoc]
  rw [inv_mul_cancel₀ ht.ne', one_mul]


/-- A shifted Gaussian's fourth moment is controlled by its second moment.
The coarse constant is sufficient for concentration over an exponential codebook. -/
theorem gaussian_fourthMoment_le (c : ℝ) (v : ℝ≥0) :
    (∫ x, x^4 ∂gaussianReal c v) ≤ 24*(∫ x, x^2 ∂gaussianReal c v)^2 := by
  have h2 := InfoTheory.Solutions.GaussianErasureChannelDispersion.centeredGaussian_secondMoment v
  have h4 := InfoTheory.Solutions.GaussianErasureChannelDispersion.centeredGaussian_fourthMoment v
  let μ := gaussianReal 0 v
  have hmap : μ.map (fun x : ℝ => c+x) = gaussianReal c v := by
    simpa [μ] using gaussianReal_map_const_add (μ := 0) (v := v) c
  have he (k : ℕ) :
      (∫ x, x^k ∂gaussianReal c v) = ∫ x : ℝ, (c+x)^k ∂μ := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [he 4, he 2]
  have hp : Integrable (fun x : ℝ => x^2) μ := (memLp_id_gaussianReal 2).integrable_sq
  have h1 : Integrable (fun x : ℝ => x) μ := (memLp_id_gaussianReal 1).integrable (by norm_num)
  have h2m : (∫ x : ℝ, (c+x)^2 ∂μ) = c^2+(v : ℝ) := by
    have e (x : ℝ) : (c+x)^2 = c^2+(2*c)*x+x^2 := by ring
    simp_rw [e]
    have hs : Integrable (fun x : ℝ => c^2+(2*c)*x) μ :=
      (integrable_const (c^2)).add (h1.const_mul (2*c))
    rw [integral_add hs hp,
      integral_add (integrable_const (c^2)) (h1.const_mul (2*c)), integral_const_mul]
    simp [μ, integral_id_gaussianReal, h2]
  rw [h2m]
  have h4p : Integrable (fun x : ℝ => x^4) μ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow'
    simpa [μ, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using h
  have hf : Integrable (fun x : ℝ => (c+x)^4) μ := by
    have ht := (memLp_id_gaussianReal (μ := c) (v := v) 4).integrable_norm_pow'
    have hI : Integrable (fun x : ℝ => x^4) (gaussianReal c v) := by
      simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using ht
    exact (⟨(by fun_prop), hmap⟩ :
      MeasurePreserving (fun x : ℝ => c+x) μ (gaussianReal c v)).integrable_comp_of_integrable hI
  calc
    _ ≤ ∫ x : ℝ, 8*(c^4+x^4) ∂μ := by
      refine integral_mono hf (((integrable_const (c^4)).add h4p).const_mul 8) fun x => ?_
      have h := sq_nonneg (c-x)
      have h' := pow_le_pow_left₀ (sq_nonneg (c+x)) (show (c+x)^2 ≤ 2*(c^2+x^2) by nlinarith only [h]) 2
      nlinarith only [h',sq_nonneg (c^2-x^2)]
    _ = 8*(c^4+3*(v : ℝ)^2) := by
      rw [integral_const_mul, integral_add (integrable_const (c^4)) h4p]
      simp [μ,h4]
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg c) (show (0 : ℝ) ≤ v from v.2)]

set_option maxHeartbeats 1000000 in
theorem hasGaussianLaw_sq_memLp_and_fourthMoment {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f : X → ℝ} (hf : HasGaussianLaw f ν) :
    MemLp (fun x => (f x)^2) 2 ν ∧
      (∫ x, (f x)^4 ∂ν) ≤ 24*(∫ x, (f x)^2 ∂ν)^2 := by
  letI : IsProbabilityMeasure ν := hf.isProbabilityMeasure
  have hmem : MemLp f (4 : ℕ) ν := hf.memLp (by norm_num)
  have h4 := hmem.integrable_norm_pow'
  have hsq : Integrable (fun x => ((f x)^2)^2) ν := by
    simpa [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4), ← pow_mul] using h4
  refine ⟨(memLp_two_iff_integrable_sq ((hf.aemeasurable.pow_const 2).aestronglyMeasurable)).mpr hsq,?_⟩
  have e (k : ℕ) : (∫ x, (f x)^k ∂ν) = ∫ z : ℝ, z^k ∂ν.map f :=
    (integral_map hf.aemeasurable (measurable_id.pow_const k).aestronglyMeasurable).symm
  rw [e 2, e 4, hf.map_eq_gaussianReal]
  exact gaussian_fourthMoment_le _ _


/-- A finite-block Gaussian split code can be derandomized with a variance term
depending only on an upper bound on its per-use second moments. -/
theorem select_gaussian_split_code_of_gaussian (C : MacFeedbackCode 3 n M) (hC : C.IsLinear)
    (hM : ∀ j, 0 < M j) (hA : 0 < A) (N q P U : ℝ) (δ : ℝ≥0∞)
    (auxDec : (Fin A → Fin n → ℝ) → (Fin n → ℝ) → Fin A)
    (haux : ∀ V, Measurable (auxDec V))
    (hint : ∀ j v (m : (j : Fin 3) → Fin (M j)),
      Integrable (fun z => ∑ i, (splitInput C j i m (v,z))^2) (awgnNoise n N))
    (hg : ∀ j (m : (j : Fin 3) → Fin (M j)) i,
      HasGaussianLaw (splitInput C j i m) ((awgnNoise n q).prod (awgnNoise n N)))
    (hU : ∀ j (m : (j : Fin 3) → Fin (M j)) i,
      (∫ p, (splitInput C j i m p)^2 ∂((awgnNoise n q).prod (awgnNoise n N))) ≤ U)
    (hU₀ : 0 ≤ U)
    (η : Fin 3 → ℝ) (hη : ∀ j, 0 < η j)
    (hmean : ∀ j, (∫ v, splitConditionalEnergy C N j v ∂awgnNoise n q) + η j ≤ n*P)
    (hsmall : bookMeasure (awgnNoise n q) A
        {V | δ < (splitCode C V (auxDec V) (haux V)).avgErrorProb N} +
      ∑ j, ENNReal.ofReal ((n : ℝ)^2*(24*U^2)/((A : ℝ)*(η j)^2)) < 1) :
    ∃ D : MacFeedbackCode 3 n (splitSizes M A),
      D.IsLinear ∧ D.SatisfiesPower N P ∧ D.avgErrorProb N ≤ δ := by
  have hv (j : Fin 3) := splitConditionalEnergy_variance C hM j q N (24*U^2) (by positivity)
    (fun m i => (hasGaussianLaw_sq_memLp_and_fourthMoment (hg j m i)).1) (fun m i => by
      refine (hasGaussianLaw_sq_memLp_and_fourthMoment (hg j m i)).2.trans ?_
      have hi : 0 ≤ ∫ p, (splitInput C j i m p)^2 ∂((awgnNoise n q).prod (awgnNoise n N)) :=
        integral_nonneg fun p => sq_nonneg (splitInput C j i m p)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi (hU j m i) 2) (by norm_num))
  apply select_gaussian_split_code C hC hM hA N q P δ auxDec haux hint
    (fun j => (hv j).1) η hη hmean
  refine (add_le_add_right (Finset.sum_le_sum (fun j _ => ?_)) _).trans_lt hsmall
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_right (hv j).2 (by positivity)


private theorem output_affine (C : MacFeedbackCode 3 n M)
    (w : (j : Fin 3) → Fin (M j) → Fin n → ℝ) (B : Fin 3 → Fin n → Fin n → ℝ)
    (hB : ∀ j i t, i ≤ t → B j i t = 0)
    (hw : ∀ j i m y, C.enc j i m y = w j m i + ∑ t, B j i t*y t)
    (m : (j : Fin 3) → Fin (M j)) (i : Fin n) :
    ∃ a : ℝ × (Fin n → ℝ), ∀ z, C.output m z i = a.1+∑ u, a.2 u*z u := by
  classical
  induction hi : i.val using Nat.strongRecOn generalizing i with
  | ind k ih =>
    let a (t : Fin n) : ℝ × (Fin n → ℝ) :=
      if h : t < i then Classical.choose (ih t.val (hi ▸ h) t rfl) else (0,0)
    have ha (t : Fin n) (h : t < i) (z : Fin n → ℝ) :
        C.output m z t = (a t).1+∑ u, (a t).2 u*z u := by
      simp only [a, dite_eq_left h]
      exact Classical.choose_spec (ih t.val (hi ▸ h) t rfl) z
    refine ⟨(∑ j, (w j (m j) i+∑ t, B j i t*(a t).1),
      fun u => (∑ j, ∑ t, B j i t*(a t).2 u)+if u = i then 1 else 0),?_⟩
    intro z
    have hc : IsStrictlyCausal (fun i y => ∑ j, C.enc j i (m j) y) :=
      fun i y y' h => Finset.sum_congr rfl fun j _ => C.causal j i (m j) y y' h
    have hstep : C.output m z i = (∑ j, C.enc j i (m j) (C.output m z))+z i :=
      causalOutput_eq hc z i
    have e (j : Fin 3) (t : Fin n) :
        B j i t * C.output m z t = B j i t*((a t).1+∑ u, (a t).2 u*z u) := by
      by_cases ht : t < i
      · rw [ha t ht z]
      · rw [hB j i t (le_of_not_gt ht), zero_mul, zero_mul]
    rw [hstep]
    simp only [hw, e, mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
    have hswap : (∑ j, ∑ t, ∑ u, B j i t*((a t).2 u*z u)) =
        ∑ u, ∑ j, ∑ t, B j i t*(a t).2 u*z u := by
      conv_lhs => arg 2; intro j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hswap]
    have hf : (∑ u, (if u = i then 1 else 0)*z u) = z i := by
      simp [ite_mul]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, hf]
    ring

private theorem linear_input_affine (C : MacFeedbackCode 3 n M) (hC : C.IsLinear)
    (m : (j : Fin 3) → Fin (M j)) (j : Fin 3) (i : Fin n) :
    ∃ c : ℝ, ∃ b : Fin n → ℝ, ∀ z, C.input j m z i = c+∑ u, b u*z u := by
  obtain ⟨w,B,hB,hw⟩ := hC
  choose a ha using fun t => output_affine C w B hB hw m t
  refine ⟨w j (m j) i+∑ t, B j i t*(a t).1, fun u => ∑ t, B j i t*(a t).2 u,?_⟩
  intro z
  unfold MacFeedbackCode.input
  simp_rw [hw, ha, mul_add, Finset.mul_sum, Finset.sum_add_distrib, ← mul_assoc, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun t u => B j i t*(a t).2 u*z u)]
  ring

private theorem gaussian_affine_pairLaw (N q c : ℝ) (b d : Fin n → ℝ) :
    HasGaussianLaw (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      c+∑ u, (b u*p.1 u+d u*p.2 u)) ((awgnNoise n q).prod (awgnNoise n N)) := by
  let ν := (gaussianReal 0 q.toNNReal).prod (gaussianReal 0 N.toNNReal)
  let π := Measure.pi fun _ : Fin n => ν
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he : MeasurePreserving E π ((awgnNoise n q).prod (awgnNoise n N)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) _ _
  let ℓ (u : Fin n) : ℝ × ℝ →L[ℝ] ℝ :=
    b u • ContinuousLinearMap.fst ℝ ℝ ℝ + d u • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hl (u : Fin n) : HasGaussianLaw (ℓ u) ν :=
    (IsGaussian.hasGaussianLaw_id (μ := ν)).map (ℓ u)
  have hp (u : Fin n) : HasGaussianLaw (fun v : Fin n → ℝ × ℝ => ℓ u (v u)) π := by
    haveI : IsGaussian (ν.map (ℓ u)) := (hl u).isGaussian_map
    exact (show HasLaw (fun v : Fin n → ℝ × ℝ => ℓ u (v u)) (ν.map (ℓ u)) π from by
      refine ⟨((ℓ u).continuous.measurable.comp (measurable_pi_apply u)).aemeasurable,?_⟩
      exact (Measure.map_map (ℓ u).continuous.measurable (measurable_pi_apply u)).symm.trans
        (congrArg (Measure.map (ℓ u)) (measurePreserving_eval (fun _ : Fin n => ν) u).map_eq)
    ).hasGaussianLaw
  have hind : iIndepFun (fun u (v : Fin n → ℝ × ℝ) => ℓ u (v u)) π :=
    iIndepFun_pi (fun i => (ℓ i).continuous.measurable.aemeasurable)
  have hsum := hind.hasGaussianLaw_fun_sum hp
  let F (v : Fin n → ℝ × ℝ) := ∑ u, ℓ u (v u)
  have hF : HasLaw F (gaussianReal (∫ v, F v ∂π) (variance F π).toNNReal) π :=
    ⟨hsum.aemeasurable, hsum.map_eq_gaussianReal⟩
  have hc := (gaussianReal_const_add hF c).hasGaussianLaw
  let H (p : (Fin n → ℝ) × (Fin n → ℝ)) := c+∑ u, (b u*p.1 u+d u*p.2 u)
  have hm : Measurable H := by fun_prop
  refine ⟨hm.aemeasurable,?_⟩
  rw [← he.map_eq, Measure.map_map hm he.measurable]
  exact hc.isGaussian_map

/-- The transmitted symbol of any deterministic linear-feedback base code
with an independent Gaussian overlay has a Gaussian law at fixed base messages. -/
theorem splitInput_hasGaussianLaw (C : MacFeedbackCode 3 n M) (hC : C.IsLinear)
    (m : (j : Fin 3) → Fin (M j)) (j : Fin 3) (i : Fin n) (N q : ℝ) :
    HasGaussianLaw (splitInput C j i m) ((awgnNoise n q).prod (awgnNoise n N)) := by
  obtain ⟨c,b,h⟩ := linear_input_affine C hC m j i
  let d (u : Fin n) := b u+if j = 0 ∧ u = i then 1 else 0
  apply (gaussian_affine_pairLaw (n := n) N q c d b).congr
  filter_upwards with p
  unfold splitInput
  rw [h]
  simp only [d, add_mul, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  by_cases hj : j = 0
  · simp [hj, ite_mul]
    ring
  · simp [hj]


private theorem splitInput_integrable_sq (C : MacFeedbackCode 3 n M)
    (hC : C.IsLinear) (N : ℝ) (hN : 0 ≤ N)
    (m : (j : Fin 3) → Fin (M j)) (j : Fin 3) (i : Fin n) (v : Fin n → ℝ) :
    Integrable (fun z => (splitInput C j i m (v,z))^2) (awgnNoise n N) := by
  obtain ⟨c,b,h⟩ := linear_input_affine C hC m j i
  let c' := c+(∑ u, b u*v u)+(if j = 0 then v i else 0)
  have he (z : Fin n → ℝ) : splitInput C j i m (v,z) = c'+∑ u, b u*z u := by
    unfold splitInput c'
    rw [h]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  simp_rw [he]
  exact (awgn_affine_sq hN c' b Finset.univ).1

/-- Operational finite-block derandomization of the Gaussian overlay for a linear
feedback code. It requires a bound on the ensemble error and second moments, and
uses no independent energy assumptions on the realized codebook. -/
theorem derandomize_gaussian_overlay (C : MacFeedbackCode 3 n M) (hC : C.IsLinear)
    (hM : ∀ j, 0 < M j) (hA : 0 < A) {N q : ℝ} (hN : 0 ≤ N) (hq : 0 ≤ q)
    (P U : ℝ) (hU₀ : 0 ≤ U) (δ : ℝ≥0∞)
    (auxDec : (Fin A → Fin n → ℝ) → (Fin n → ℝ) → Fin A)
    (haux : ∀ V, Measurable (auxDec V))
    (hU : ∀ j (m : (j : Fin 3) → Fin (M j)) i,
      (∫ z, (C.input j m z i)^2 ∂awgnNoise n (q+N)) +
        (if j = 0 then q else 0) ≤ U)
    (η : Fin 3 → ℝ) (hη : ∀ j, 0 < η j)
    (hbase : ∀ j, (C.expectedEnergy (q+N) j).toReal + (if j = 0 then n*q else 0) + η j ≤ n*P)
    (hsmall : bookMeasure (awgnNoise n q) A
        {V | δ < (splitCode C V (auxDec V) (haux V)).avgErrorProb N} +
      ∑ j, ENNReal.ofReal ((n : ℝ)^2*(24*U^2)/((A : ℝ)*(η j)^2)) < 1) :
    ∃ D : MacFeedbackCode 3 n (splitSizes M A),
      D.IsLinear ∧ D.SatisfiesPower N P ∧ D.avgErrorProb N ≤ δ := by
  have hf (m : (j : Fin 3) → Fin (M j)) (j : Fin 3) (i : Fin n) :
      Integrable (fun z => (C.input j m z i)^2) (awgnNoise n (q+N)) := by
    obtain ⟨c,b,h⟩ := linear_input_affine C hC m j i
    simp_rw [h]
    exact (awgn_affine_sq (add_nonneg hq hN) c b Finset.univ).1
  apply select_gaussian_split_code_of_gaussian C hC hM hA N q P U δ auxDec haux
    (fun j v m => integrable_finsetSum Finset.univ
      (fun i _ => splitInput_integrable_sq C hC N hN m j i v))
    (fun j m i => splitInput_hasGaussianLaw C hC m j i N q) _ hU₀ η hη _ hsmall
  · intro j m i
    rw [(splitInput_secondMoment C m j i hq hN (hf m j i)).2]
    exact hU j m i
  · intro j
    rw [splitConditionalEnergy_mean C hM j hq hN (fun m i => hf m j i)]
    exact hbase j

end DeterministicSplit

end

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
