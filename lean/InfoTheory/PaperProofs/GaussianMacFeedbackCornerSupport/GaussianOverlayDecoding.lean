import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.RateSplitArc
import InfoTheory.Known.GaussianAchievability
import Mathlib.Probability.Independence.Integration

/-! Threshold decoding for the independent Gaussian layer in the split code. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

open InfoTheory InfoTheory.Bridge InfoTheory.Known.GaussianAchievability
open InfoTheory.Problems.GaussianMacFeedbackLinearOptimality

noncomputable section

set_option maxHeartbeats 800000

private abbrev Block (n : ℕ) := Fin n → ℝ

private def blockLLR {n : ℕ} (N q : ℝ) (x y : Block n) : ℝ :=
  ∑ i, gLLR N (q+N) (x i) (y i)

private theorem measurable_blockLLR_comp {X : Type*} [MeasurableSpace X]
    {n : ℕ} (N q : ℝ) {x y : X → Block n} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p => blockLLR N q (x p) (y p)) := by
  unfold blockLLR gLLR
  apply Finset.measurable_sum
  intro i _
  have hxi : Measurable (fun p => x p i) := (measurable_pi_apply i).comp hx
  have hyi : Measurable (fun p => y p i) := (measurable_pi_apply i).comp hy
  have h₁ : Measurable (fun p => (y p i-x p i)^2/(2*N)) :=
    ((hyi.sub hxi).pow_const 2).div_const _
  have h₂ : Measurable (fun p => (y p i)^2/(2*(q+N))) :=
    (hyi.pow_const 2).div_const _
  exact (measurable_const.sub h₁).add h₂

private def letterLaw (q N : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 q.toNNReal).prod (gaussianReal 0 N.toNNReal)

private instance (q N : ℝ) : IsProbabilityMeasure (letterLaw q N) := by
  unfold letterLaw
  infer_instance

private def letterScore (N q : ℝ) (p : ℝ × ℝ) : ℝ :=
  gLLR N (q+N) p.1 (p.1+p.2)

private theorem letterScore_moments {q N : ℝ} (hq : 0 < q) (hN : 0 < N) :
    MemLp (letterScore N q) 2 (letterLaw q N) ∧
      ∫ p, letterScore N q p ∂letterLaw q N = 1/2 * Real.log ((q+N)/N) := by
  let μ := gaussianReal 0 q.toNNReal
  let ν := gaussianReal 0 N.toNNReal
  have hZ : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (letterLaw q N) ν :=
    ⟨measurable_snd, by simp [letterLaw, ν]⟩
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (letterLaw q N) :=
    ⟨measurable_fst.aemeasurable, by simp [letterLaw, μ]⟩
  have hY : MeasurePreserving (fun p : ℝ × ℝ => p.1+p.2) (letterLaw q N)
      (gaussianReal 0 (q+N).toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    have h := gaussianReal_add_gaussianReal_of_indepFun
      (indepFun_prod (μ := μ) (ν := ν) measurable_id measurable_id) hX
      (show HasLaw Prod.snd ν (letterLaw q N) from ⟨hZ.measurable.aemeasurable, hZ.map_eq⟩)
    change (μ.prod ν).map (fun p : ℝ × ℝ => p.1+p.2) = _
    change (μ.prod ν).map (fun p : ℝ × ℝ => p.1+p.2) = _ at h
    simpa only [Real.toNNReal_add hq.le hN.le, zero_add] using h
  have sqLp (v : ℝ≥0) : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 v) :=
    (hasGaussianLaw_sq_memLp_and_fourthMoment
      (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 v))).1
  have hz := (sqLp N.toNNReal).comp_measurePreserving hZ
  have hy := (sqLp (q+N).toNNReal).comp_measurePreserving hY
  have e (p : ℝ × ℝ) : letterScore N q p =
      1/2 * Real.log ((q+N)/N) - p.2^2/(2*N) + (p.1+p.2)^2/(2*(q+N)) := by
    unfold letterScore gLLR
    rw [add_sub_cancel_left]
  have hz' : MemLp (fun p : ℝ × ℝ => p.2^2/(2*N)) 2 (letterLaw q N) := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hz.const_mul (2*N)⁻¹
  have hy' : MemLp (fun p : ℝ × ℝ => (p.1+p.2)^2/(2*(q+N))) 2 (letterLaw q N) := by
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hy.const_mul (2*(q+N))⁻¹
  rw [show letterScore N q = _ from funext e]
  have hc : MemLp (fun _ : ℝ × ℝ => 1/2 * Real.log ((q+N)/N)) 2 (letterLaw q N) :=
    memLp_const _
  refine ⟨(hc.sub hz').add hy', ?_⟩
  have hs (f : ℝ × ℝ → ℝ) (v : ℝ≥0)
      (hf : MeasurePreserving f (letterLaw q N) (gaussianReal 0 v)) :
      (∫ p, (f p)^2 ∂letterLaw q N) = (v : ℝ) := by
    rw [← integral_map hf.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x^2) _ from by fun_prop),
      hf.map_eq, integral_sq_gaussianReal_zero]
  have hzi : ∫ p : ℝ × ℝ, p.2^2 ∂letterLaw q N = N := by
    rw [hs _ _ hZ, Real.coe_toNNReal N hN.le]
  have hyi : ∫ p : ℝ × ℝ, (p.1+p.2)^2 ∂letterLaw q N = q+N := by
    rw [hs _ _ hY, Real.coe_toNNReal _ (by linarith : 0 ≤ q+N)]
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hadd := integral_add ((hc.sub hz').integrable h2) (hy'.integrable h2)
  have hsub := integral_sub (hc.integrable h2) (hz'.integrable h2)
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd,hsub, integral_const, integral_div, integral_div, hzi, hyi]
  simp only [probReal_univ, one_smul]
  field_simp
  ring

private theorem letter_exp_integral {q N : ℝ} (hq : 0 < q) (hN : 0 < N) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (gLLR N (q+N) x y))
        ∂gaussianReal 0 (q+N).toNNReal = 1 := by
  have hS : 0 < q+N := by positivity
  have hV : (q+N).toNNReal ≠ 0 := by
    exact InfoTheory.Known.GaussianChannel.toNNReal_ne_zero_of_pos hS
  have hf : Measurable (fun y => ENNReal.ofReal (Real.exp (gLLR N (q+N) x y))) :=
    ((continuous_gLLR N (q+N)).comp (continuous_const.prodMk continuous_id)).measurable.exp.ennreal_ofReal
  rw [gaussianReal_of_var_ne_zero _ hV,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  have e (y : ℝ) : gaussianPDF 0 (q+N).toNNReal y *
        ENNReal.ofReal (Real.exp (gLLR N (q+N) x y)) = gaussianPDF x N.toNNReal y := by
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), pdf_mul_exp_gLLR hN hS]
  simp only [Pi.mul_apply, e]
  exact lintegral_gaussianPDF_eq_one _
    (InfoTheory.Known.GaussianChannel.toNNReal_ne_zero_of_pos hN)

private theorem block_exp_integral {n : ℕ} {q N : ℝ} (hq : 0 < q) (hN : 0 < N)
    (x : Block n) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (blockLLR N q x y)) ∂awgnNoise n (q+N) = 1 := by
  let μ := gaussianReal 0 (q+N).toNNReal
  let f (i : Fin n) (y : ℝ) := ENNReal.ofReal (Real.exp (gLLR N (q+N) (x i) y))
  have hf (i : Fin n) : Measurable (f i) :=
    ((continuous_gLLR N (q+N)).comp (continuous_const.prodMk continuous_id)).measurable.exp.ennreal_ofReal
  have e (y : Block n) : ENNReal.ofReal (Real.exp (blockLLR N q x y)) = ∏ i, f i (y i) := by
    rw [blockLLR, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  simp_rw [e]
  change (∫⁻ y : Block n, ∏ i, f i (y i) ∂(Measure.pi fun _ : Fin n => μ)) = 1
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (y : Block n) => f i (y i)) (iIndepFun_pi (μ := fun _ => μ) fun i => (hf i).aemeasurable)
    (fun i => (hf i).comp (measurable_pi_apply i))]
  have ei (i : Fin n) :
      (∫⁻ y : Block n, f i (y i) ∂awgnNoise n (q+N)) = 1 :=
    ((measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp (hf i)).trans
      (letter_exp_integral hq hN (x i))
  change (∏ i : Fin n, ∫⁻ y : Block n, f i (y i) ∂awgnNoise n (q+N)) = 1
  simp only [ei, Finset.prod_const_one]

private theorem block_true_miss {n : ℕ} {q N τ : ℝ} (hq : 0 < q) (hN : 0 < N)
    (hn : 0 < n) (hτ : τ < 1/2 * Real.log ((q+N)/N)) :
    ((awgnNoise n q).prod (awgnNoise n N))
        {p : Block n × Block n | blockLLR N q p.1 (p.1+p.2) ≤ n*τ} ≤
      ENNReal.ofReal (variance (letterScore N q) (letterLaw q N) /
        ((n : ℝ)*(1/2*Real.log ((q+N)/N)-τ)^2)) := by
  let μ := letterLaw q N
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hE : MeasurePreserving E (bookMeasure μ n) ((awgnNoise n q).prod (awgnNoise n N)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => gaussianReal 0 q.toNNReal) (fun _ => gaussianReal 0 N.toNNReal)
  let miss : Set (Block n × Block n) := {p | blockLLR N q p.1 (p.1+p.2) ≤ (n : ℝ)*τ}
  have hscore : Measurable (fun p : Block n × Block n => blockLLR N q p.1 (p.1+p.2)) :=
    measurable_blockLLR_comp N q (x := Prod.fst) (y := fun p => p.1+p.2)
      measurable_fst (measurable_fst.add measurable_snd)
  have hmeas : MeasurableSet miss := measurableSet_le hscore measurable_const
  change ((awgnNoise n q).prod (awgnNoise n N)) miss ≤ _
  refine (hE.measure_preimage hmeas.nullMeasurableSet).symm.le.trans ?_
  let c := 1/2 * Real.log ((q+N)/N)
  let f := letterScore N q
  have hf : MemLp f 2 μ := (letterScore_moments hq hN).1
  have hmean : ∫ p, f p ∂μ = c := (letterScore_moments hq hN).2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hLp : MemLp (empiricalEnergy (m := n) f) 2 (bookMeasure μ n) :=
    empiricalEnergy_memLp hf
  have hh := meas_ge_le_variance_div_sq hLp (sub_pos.mpr hτ)
  rw [empiricalEnergy_variance hn hf, empiricalEnergy_mean hn hf, hmean, div_div] at hh
  refine (measure_mono ?_).trans hh
  intro w hw
  change (∑ i, f (w i)) ≤ (n : ℝ)*τ at hw
  change c-τ ≤ |empiricalEnergy f w-c|
  have hle : empiricalEnergy f w ≤ τ := by
    change (n : ℝ)⁻¹ * (∑ i, f (w i)) ≤ τ
    rw [← div_eq_inv_mul, div_le_iff₀ hn']
    simpa [mul_comm] using hw
  exact (show c-τ ≤ -(empiricalEnergy f w-c) by linarith).trans (neg_le_abs _)

private theorem block_false_hit {n : ℕ} {q N t : ℝ} (hq : 0 < q) (hN : 0 < N) :
    ((awgnNoise n q).prod (awgnNoise n (q+N)))
        {p : Block n × Block n | t < blockLLR N q p.1 p.2} ≤
      (ENNReal.ofReal (Real.exp t))⁻¹ := by
  let F (p : Block n × Block n) := ENNReal.ofReal (Real.exp (blockLLR N q p.1 p.2))
  have hf : Measurable (fun p : Block n × Block n => blockLLR N q p.1 p.2) :=
    measurable_blockLLR_comp N q (x := Prod.fst) (y := Prod.snd) measurable_fst measurable_snd
  have hF : Measurable F := hf.exp.ennreal_ofReal
  have he : (∫⁻ p, F p ∂(awgnNoise n q).prod (awgnNoise n (q+N))) = 1 := by
    rw [lintegral_prod F hF.aemeasurable]
    simp_rw [F, block_exp_integral hq hN]
    simp
  let a := ENNReal.ofReal (Real.exp t)
  apply ENNReal.le_inv_iff_mul_le.mpr
  rw [mul_comm, ← he]
  refine (mul_le_mul_right (measure_mono ?_) a).trans (mul_meas_ge_le_lintegral hF a)
  intro p hp
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hp.le)

private def overlayCapture {A n : ℕ} (N q t : ℝ)
    (a : Fin A) : Set ((Fin A → Block n) × Block n) :=
  {p | t < blockLLR N q (p.1 a) p.2 ∧
    ∀ b : Fin A, b ≠ a → blockLLR N q (p.1 b) p.2 ≤ t}

private theorem measurableSet_overlayCapture {A n : ℕ} (N q t : ℝ) (a : Fin A) :
    MeasurableSet (overlayCapture (n := n) N q t a) := by
  have hm (b : Fin A) : Measurable (fun p : (Fin A → Block n) × Block n =>
      blockLLR N q (p.1 b) p.2) := by
    let x (p : (Fin A → Block n) × Block n) : Block n := p.1 b
    let y (p : (Fin A → Block n) × Block n) : Block n := p.2
    have hx : Measurable x := (measurable_pi_apply b).comp measurable_fst
    have hy : Measurable y := measurable_snd
    change Measurable (fun p => blockLLR N q (x p) (y p))
    exact measurable_blockLLR_comp (X := (Fin A → Block n) × Block n) (n := n)
      N q (x := x) (y := y) hx hy
  have hEq : overlayCapture (n := n) N q t a =
      {p | t < blockLLR N q (p.1 a) p.2} ∩
      ⋂ b : Fin A, ⋂ _ : b ≠ a, {p | blockLLR N q (p.1 b) p.2 ≤ t} := by
    ext p
    simp only [overlayCapture, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hEq]
  exact (measurableSet_lt measurable_const (hm a)).inter
    (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_le (hm b) measurable_const)

private theorem overlayCapture_unique {A n : ℕ} (N q t : ℝ)
    (a b : Fin A) (p : (Fin A → Block n) × Block n)
    (ha : p ∈ overlayCapture N q t a) (hb : p ∈ overlayCapture N q t b) : a = b := by
  by_contra h
  exact (not_lt_of_ge (ha.2 b (Ne.symm h))) hb.1

private def overlayDecoder {A n : ℕ} (hA : 0 < A) (N q t : ℝ)
    (V : Fin A → Block n) (y : Block n) : Fin A :=
  capturedMessage ⟨0,hA⟩ (overlayCapture N q t) (V,y)

private theorem measurable_overlayDecoder_joint {A n : ℕ} (hA : 0 < A) (N q t : ℝ) :
    Measurable (fun p : (Fin A → Block n) × Block n => overlayDecoder hA N q t p.1 p.2) :=
  measurable_capturedMessage (⟨0,hA⟩ : Fin A) (overlayCapture (n := n) N q t)
    (measurableSet_overlayCapture N q t) (overlayCapture_unique N q t)

private theorem measurable_overlayDecoder {A n : ℕ} (hA : 0 < A) (N q t : ℝ)
    (V : Fin A → Block n) : Measurable (overlayDecoder hA N q t V) := by
  let d (p : (Fin A → Block n) × Block n) := overlayDecoder hA N q t p.1 p.2
  have hd : Measurable d := measurable_overlayDecoder_joint (n := n) hA N q t
  change Measurable (d ∘ Prod.mk V)
  exact hd.comp measurable_prodMk_left

private def auxiliaryEvent {A n : ℕ} (hA : 0 < A) (N q t : ℝ) (a : Fin A) :
    Set ((Fin A → Block n) × Block n) :=
  {p | overlayDecoder hA N q t p.1 (p.1 a+p.2) ≠ a}

private theorem measurableSet_auxiliaryEvent {A n : ℕ} (hA : 0 < A) (N q t : ℝ) (a : Fin A) :
    MeasurableSet (auxiliaryEvent (n := n) hA N q t a) := by
  let f (p : (Fin A → Block n) × Block n) := (p.1,p.1 a+p.2)
  let d (p : (Fin A → Block n) × Block n) := overlayDecoder hA N q t p.1 p.2
  have hd : Measurable d := measurable_overlayDecoder_joint (n := n) hA N q t
  have he : Measurable (fun p : (Fin A → Block n) × Block n => p.1 a) :=
    (measurable_pi_apply a).comp measurable_fst
  have hf : Measurable f := measurable_fst.prodMk (he.add measurable_snd)
  change MeasurableSet (f ⁻¹' {p | d p ≠ a})
  exact ((measurableSet_eq_fun hd measurable_const).compl).preimage hf

private theorem auxiliary_error_le {A n : ℕ} {q N τ : ℝ} (hA : 0 < A) (hn : 0 < n)
    (hq : 0 < q) (hN : 0 < N) (hτ : τ < 1/2 * Real.log ((q+N)/N)) (a : Fin A) :
    ((bookMeasure (awgnNoise n q) A).prod (awgnNoise n N))
        (auxiliaryEvent hA N q (n*τ) a) ≤
      ENNReal.ofReal (variance (letterScore N q) (letterLaw q N) /
        ((n : ℝ)*(1/2*Real.log ((q+N)/N)-τ)^2)) +
      (A : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (n*τ)))⁻¹ := by
  let μ := awgnNoise n q
  let ν := awgnNoise n N
  let κ := bookMeasure μ A
  let t := (n : ℝ)*τ
  let miss : Set (Block n × Block n) :=
    {p | blockLLR N q p.1 (p.1+p.2) ≤ t}
  let hit : Set (Block n × Block n) := {p | t < blockLLR N q p.1 p.2}
  let eval (a : Fin A) (V : Fin A → Block n) := V a
  let f := Prod.map (eval a) (id : Block n → Block n)
  let g (b : Fin A) (p : (Fin A → Block n) × Block n) := (p.1 b, p.1 a+p.2)
  have hscore : Measurable (fun p : Block n × Block n => blockLLR N q p.1 (p.1+p.2)) :=
    measurable_blockLLR_comp N q (x := Prod.fst) (y := fun p => p.1+p.2)
      measurable_fst (measurable_fst.add measurable_snd)
  have hmiss : MeasurableSet miss := measurableSet_le hscore measurable_const
  have hsignal : Measurable (fun p : Block n × Block n => blockLLR N q p.1 p.2) :=
    measurable_blockLLR_comp N q (x := Prod.fst) (y := Prod.snd) measurable_fst measurable_snd
  have hhit : MeasurableSet hit := measurableSet_lt measurable_const hsignal
  have hEval (b : Fin A) : MeasurePreserving (eval b) κ μ :=
    measurePreserving_eval (fun _ : Fin A => μ) b
  have hf : MeasurePreserving f (κ.prod ν) (μ.prod ν) := by
    refine ⟨(hEval a).measurable.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ (hEval a).measurable measurable_id, (hEval a).map_eq, Measure.map_id]
  have hg (b : Fin A) (hb : b ≠ a) : MeasurePreserving (g b) (κ.prod ν) (μ.prod (awgnNoise n (q+N))) := by
    have hpair : MeasurePreserving (fun V => (eval b V, eval a V)) κ (μ.prod μ) := by
      refine ⟨(hEval b).measurable.prodMk (hEval a).measurable, ?_⟩
      have hi := iIndepFun_pi (μ := fun _ : Fin A => μ) (X := fun _ => id)
        (fun _ => measurable_id.aemeasurable)
      rw [(hi.indepFun hb).map_prod_eq_prod_map_map (hEval b).measurable.aemeasurable
        (hEval a).measurable.aemeasurable, (hEval b).map_eq, (hEval a).map_eq]
    have hstep : MeasurePreserving (Prod.map (fun V => (eval b V, eval a V)) (id : Block n → Block n))
        (κ.prod ν) ((μ.prod μ).prod ν) := by
      refine ⟨hpair.measurable.prodMap measurable_id, ?_⟩
      rw [← Measure.map_prod_map _ _ hpair.measurable measurable_id, hpair.map_eq, Measure.map_id]
    have hadd : MeasurePreserving (fun p : Block n × Block n => p.1+p.2)
        (μ.prod ν) (awgnNoise n (q+N)) :=
      ⟨measurable_fst.add measurable_snd, split_effective_noise n hq.le hN.le⟩
    have hlast : MeasurePreserving (Prod.map (id : Block n → Block n) (fun p : Block n × Block n => p.1+p.2))
        (μ.prod (μ.prod ν)) (μ.prod (awgnNoise n (q+N))) := by
      refine ⟨measurable_id.prodMap hadd.measurable, ?_⟩
      rw [← Measure.map_prod_map _ _ measurable_id hadd.measurable, Measure.map_id, hadd.map_eq]
    exact hlast.comp ((measurePreserving_prodAssoc μ μ ν).comp hstep)
  let s (b : Fin A) := if b = a then ∅ else g b ⁻¹' hit
  have hsub : auxiliaryEvent hA N q t a ⊆ f ⁻¹' miss ∪ ⋃ b, s b := by
    intro p hp
    by_contra h
    apply hp
    apply capturedMessage_eq _ _ (overlayCapture_unique N q t)
    constructor
    · exact lt_of_not_ge (fun he => h (Or.inl he))
    · intro b hb
      apply le_of_not_gt
      intro he
      have he' : p ∈ g b ⁻¹' hit := he
      exact h (Or.inr (Set.mem_iUnion.mpr ⟨b, by simpa only [s,hb,ite_false] using he'⟩))
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  rw [hf.measure_preimage hmiss.nullMeasurableSet]
  apply add_le_add (block_true_miss hq hN hn hτ)
  refine (measure_iUnion_le s).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin A, (ENNReal.ofReal (Real.exp t))⁻¹ := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : b = a
      · simp [s,hb]
      · simp only [s, hb, ite_false]
        change (κ.prod ν) (g b ⁻¹' hit) ≤ _
        rw [(hg b hb).measure_preimage hhit.nullMeasurableSet]
        exact block_false_hit (n := n) (t := t) hq hN
    _ = _ := by simp [t, nsmul_eq_mul]

private theorem split_average_base {M : Fin 3 → ℕ} {A : ℕ}
    (hA : 0 < A) (f : ((j : Fin 3) → Fin (M j)) → ℝ≥0∞) :
    (↑(∏ j, splitSizes M A j) : ℝ≥0∞)⁻¹ *
        (∑ m : (j : Fin 3) → Fin (splitSizes M A j), f (splitOld m)) =
      (↑(∏ j, M j) : ℝ≥0∞)⁻¹ * ∑ m, f m := by
  let e := splitMessageEquiv M A
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] at hcard
  have ha : (A : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.ne'
  have hsum := Fintype.sum_equiv e (fun m => f (splitOld m)) (fun w => f w.1) (fun _ => rfl)
  rw [hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr ha), hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    mul_assoc]
  rw [← mul_assoc (A : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel ha (ENNReal.natCast_ne_top _), one_mul]

private theorem split_average_const {M : Fin 3 → ℕ} {A : ℕ} (hM : ∀ j, 0 < M j)
    (hA : 0 < A) (c : ℝ≥0∞) :
    (↑(∏ j, splitSizes M A j) : ℝ≥0∞)⁻¹ *
        (∑ _ : (j : Fin 3) → Fin (splitSizes M A j), c) = c := by
  rw [split_average_base hA (fun _ => c)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by
    exact_mod_cast (Finset.prod_pos (fun j _ => hM j)).ne') (ENNReal.natCast_ne_top _), one_mul]

private theorem overlay_bad_error {M : Fin 3 → ℕ} {A n : ℕ} {q N τ : ℝ}
    (hM : ∀ j, 0 < M j) (hA : 0 < A) (hn : 0 < n) (hq : 0 < q) (hN : 0 < N)
    (hτ : τ < 1/2 * Real.log ((q+N)/N)) (C : MacFeedbackCode 3 n M)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) (hδ' : δ ≠ ∞) :
    bookMeasure (awgnNoise n q) A {V | δ < (splitCode C V
        (overlayDecoder hA N q (n*τ) V) (measurable_overlayDecoder hA N q (n*τ) V)).avgErrorProb N}
      ≤ (C.avgErrorProb (q+N) +
        ENNReal.ofReal (variance (letterScore N q) (letterLaw q N) /
          ((n : ℝ)*(1/2*Real.log ((q+N)/N)-τ)^2)) +
        (A : ℝ≥0∞)*(ENNReal.ofReal (Real.exp (n*τ)))⁻¹) / δ := by
  let μ := awgnNoise n q
  let ν := awgnNoise n N
  let κ := bookMeasure μ A
  let mprod : ℕ := ∏ j, splitSizes M A j
  let T := (mprod : ℝ≥0∞)⁻¹
  let e (a : Fin A) (V : Fin A → Block n) := ν {z | (V,z) ∈ auxiliaryEvent hA N q (n*τ) a}
  let b (a : Fin A) (m : (j : Fin 3) → Fin (M j)) (V : Fin A → Block n) :=
    ν {z | ∃ j, C.dec j (C.output m (V a+z)) ≠ m j}
  let c := ENNReal.ofReal (variance (letterScore N q) (letterLaw q N) /
        ((n : ℝ)*(1/2*Real.log ((q+N)/N)-τ)^2)) +
      (A : ℝ≥0∞)*(ENNReal.ofReal (Real.exp (n*τ)))⁻¹
  let F (V : Fin A → Block n) := T * ∑ m : (j : Fin 3) → Fin (splitSizes M A j),
    (b (splitAux m) (splitOld m) V + e (splitAux m) V)
  have he (a : Fin A) : Measurable (e a) :=
    measurable_measure_prodMk_left (measurableSet_auxiliaryEvent hA N q (n*τ) a)
  let s (m : (j : Fin 3) → Fin (M j)) : Set (Block n) :=
    {z | ∃ j, C.dec j (C.output m z) ≠ m j}
  have hs (m : (j : Fin 3) → Fin (M j)) : MeasurableSet (s m) := by
    have hout : Measurable (C.output m) :=
      measurable_causalOutput (fun i => Finset.measurable_sum Finset.univ
        (fun j _ => C.measurable_enc j i (m j)))
    have he' : s m = ⋃ j, {z | C.dec j (C.output m z) ≠ m j} := by ext z; simp [s]
    rw [he']
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun ((C.measurable_dec j).comp hout) measurable_const).compl
  have hb (a : Fin A) (m : (j : Fin 3) → Fin (M j)) : Measurable (b a m) := by
    let f (p : (Fin A → Block n) × Block n) := p.1 a+p.2
    have he' : Measurable (fun p : (Fin A → Block n) × Block n => p.1 a) :=
      (measurable_pi_apply a).comp measurable_fst
    have hf : Measurable f := he'.add measurable_snd
    change Measurable (fun V => ν (Prod.mk V ⁻¹' (f ⁻¹' s m)))
    exact measurable_measure_prodMk_left ((hs m).preimage hf)
  have hbi (a : Fin A) (m : (j : Fin 3) → Fin (M j)) : ∫⁻ V, b a m V ∂κ =
      C.errorProb (q+N) m := by
    have hfun : Measurable (fun v : Block n => ν {z | v+z ∈ s m}) :=
      measurable_measure_prodMk_left ((hs m).preimage (measurable_fst.add measurable_snd))
    exact ((measurePreserving_eval (fun _ : Fin A => μ) a).lintegral_comp hfun).trans
      (gaussian_overlay_base_error C m hN.le hq.le)
  have hei (a : Fin A) : ∫⁻ V, e a V ∂κ ≤ c := by
    let S := auxiliaryEvent (n := n) hA N q (n*τ) a
    change (∫⁻ V, ν (Prod.mk V ⁻¹' S) ∂κ) ≤ c
    rw [← Measure.prod_apply (measurableSet_auxiliaryEvent (n := n) hA N q (n*τ) a)]
    exact auxiliary_error_le hA hn hq hN hτ a
  have hm (m : (j : Fin 3) → Fin (splitSizes M A j)) :
      Measurable (fun V => b (splitAux m) (splitOld m) V + e (splitAux m) V) :=
    (hb _ _).add (he _)
  have hF : Measurable F := measurable_const.mul (Finset.measurable_sum _ (fun m _ => hm m))
  have hi : (∫⁻ V, F V ∂κ) ≤ C.avgErrorProb (q+N) + c := by
    unfold F
    rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun m _ => hm m)),
      lintegral_finsetSum _ (fun m _ => hm m)]
    calc
      _ ≤ T * ∑ m : (j : Fin 3) → Fin (splitSizes M A j),
          (C.errorProb (q+N) (splitOld m) + c) := by
        apply mul_le_mul_right
        apply Finset.sum_le_sum
        intro m _
        rw [lintegral_add_left (hb _ _) _, hbi]
        exact add_le_add_right (hei _) _
      _ = _ := by
        rw [Finset.sum_add_distrib, mul_add]
        unfold T mprod
        rw [split_average_base hA, split_average_const hM hA]
        rfl
  have hd (V : Fin A → Block n) : (splitCode C V (overlayDecoder hA N q (n*τ) V)
        (measurable_overlayDecoder hA N q (n*τ) V)).avgErrorProb N ≤ F V := by
    unfold MacFeedbackCode.avgErrorProb F
    exact mul_le_mul_right (Finset.sum_le_sum fun m _ => splitCode_error_le C V _ _ m N) _
  apply (ENNReal.le_div_iff_mul_le (Or.inl hδ) (Or.inl hδ')).mpr
  rw [mul_comm]
  apply le_trans (b := δ * κ {V | δ ≤ F V})
  · apply mul_le_mul_right
    exact measure_mono (fun V hV => le_of_lt (lt_of_lt_of_le hV (hd V)))
  · exact (mul_meas_ge_le_lintegral hF δ).trans (by simpa only [c, ← add_assoc] using hi)

/-- For a threshold below the auxiliary Gaussian capacity, the ensemble probability
that the split code exceeds a given error budget is controlled by the base error,
the Chebyshev miss term and the union of all competing threshold crossings. -/
theorem gaussian_overlay_error_bound {q N τ : ℝ} (hq : 0 < q) (hN : 0 < N)
    (hτ : τ < 1/2 * Real.log ((q+N)/N)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n A : ℕ} {M : Fin 3 → ℕ} (_ : 0 < n) (_ : 0 < A)
      (_ : ∀ j, 0 < M j) (C : MacFeedbackCode 3 n M) {δ : ℝ≥0∞}, δ ≠ 0 → δ ≠ ∞ →
      ∃ (dec : (Fin A → Fin n → ℝ) → (Fin n → ℝ) → Fin A) (hm : ∀ V, Measurable (dec V)),
        bookMeasure (awgnNoise n q) A {V | δ < (splitCode C V (dec V) (hm V)).avgErrorProb N} ≤
          (C.avgErrorProb (q+N) + ENNReal.ofReal (K/n) +
            (A : ℝ≥0∞)*(ENNReal.ofReal (Real.exp (n*τ)))⁻¹) / δ := by
  let K := variance (letterScore N q) (letterLaw q N) / (1/2*Real.log ((q+N)/N)-τ)^2
  refine ⟨K, div_nonneg (variance_nonneg _ _) (sq_nonneg _), ?_⟩
  intro n A M hn hA hM C δ hδ hδ'
  refine ⟨overlayDecoder hA N q (n*τ), measurable_overlayDecoder hA N q (n*τ), ?_⟩
  simpa only [K, div_div, mul_comm ((1/2*Real.log ((q+N)/N)-τ)^2)] using
    overlay_bad_error hM hA hn hq hN hτ C hδ hδ'

end

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
