import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.Predictor
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.LogIntegration

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
variable {μ : Measure X} [IsProbabilityMeasure μ] {q : ι → X → ℝ}

/-- A jointly measurable density estimator, normalized at each sample. -/
structure IsEstimator (μ : Measure X) (n : ℕ) (e : Word X n → X → ℝ) : Prop where
  measurable : Measurable (Function.uncurry e)
  density : ∀ w, IsDensity μ (e w)

noncomputable def forwardRisk (μ : Measure X) (n : ℕ) (f : X → ℝ)
    (e : Word X n → X → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, forwardKL μ f (e w) ∂iid (densityMeasure μ f) n

noncomputable def minimaxForwardRisk (μ : Measure X) (F : Set (X → ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (e : Word X n → X → ℝ) (_ : IsEstimator μ n e), ⨆ (f : F), forwardRisk μ n f e

private theorem blockMixture_bounds {l u : ℝ} (hl : 0 < l)
    (hq : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) (w : Word X n) :
    l^n ≤ blockMixture q n w ∧ blockMixture q n w ≤ u^n := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hb (i : ι) : l^n ≤ likelihood (q i) n w ∧ likelihood (q i) n w ≤ u^n := by
    induction n with
    | zero => simp [likelihood]
    | succ n ih =>
      rcases w with ⟨x,y⟩
      have hold := ih x
      have hy := hq i y
      have hu := hl.le.trans (hy.1.trans hy.2)
      simpa only [pow_succ, likelihood] using
        And.intro (mul_le_mul hold.1 hy.1 hl.le (hold.1.trans' (pow_nonneg hl.le _)))
          (mul_le_mul hold.2 hy.2 (hl.le.trans hy.1) (pow_nonneg hu _))
  unfold blockMixture
  constructor
  · rw [le_div_iff₀ hN]
    simpa [nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (f := fun _ => l^n) (fun i _ => (hb i).1)
  · rw [div_le_iff₀ hN]
    simpa [nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (g := fun _ => u^n) (fun i _ => (hb i).2)

private theorem log_blockMixture_integrable {Y : Measure X} [IsProbabilityMeasure Y]
    (hq : ∀ i, IsDensity μ (q i)) {l u : ℝ} (hl : 0 < l)
    (hqu : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) :
    Integrable (fun w => Real.log (blockMixture q n w)) (iid Y n) :=
  integrable_log_of_bounds (blockMixture_density hq n).measurable (pow_pos hl n)
    (blockMixture_bounds hl hqu n)

/-- The middle observation can be discarded from a triple product without
changing the law of the first and final coordinates. -/
private theorem dropMiddle_preserving {P : Measure X} [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (fun w : Word X (n+2) => (w.1.1,w.2)) (iid P (n+2)) ((iid P n).prod P) := by
  have hA := measurePreserving_prodAssoc (iid P n) P P
  have hS : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  exact (MeasurePreserving.prod (MeasurePreserving.id (iid P n)) hS).comp hA

private theorem logPrediction_comparison {P : Measure X} [IsProbabilityMeasure P]
    (hq : ∀ i, IsDensity μ (q i)) {l u : ℝ} (hl : 0 < l)
    (hqu : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) :
    (∫ w, Real.log (blockMixture q (n+1) w) ∂iid P (n+1)) ≤
      ((n : ℝ)+1) * ∫ w : Word X (n+1), Real.log (prefixAverage q n w.1 w.2) ∂iid P (n+1) := by
  have hp (i : ι) (x : X) := hl.trans_le (hqu i x).1
  induction n with
  | zero =>
    have h₀ (x : Word X 0) : blockMixture q 0 x = 1 := by
      simp [blockMixture, likelihood, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
    simp [prefixAverage, predict, h₀]
    exact le_rfl
  | succ n ih =>
    let A : Word X (n+1) → ℝ := fun w => Real.log (prefixAverage q n w.1 w.2)
    let Z : Word X (n+1) → ℝ := fun w => Real.log (blockMixture q (n+1) w)
    let G : Word X (n+2) → ℝ := fun w => Real.log (predict q (n+1) w.1 w.2)
    let C : Word X (n+2) → ℝ := fun w => Real.log (prefixAverage q (n+1) w.1 w.2)
    let cut : Word X (n+2) → Word X (n+1) := fun w => (w.1.1,w.2)
    have hd : MeasurePreserving cut (iid P (n+2)) (iid P (n+1)) := dropMiddle_preserving n
    have hf : MeasurePreserving Prod.fst (iid P (n+2)) (iid P (n+1)) :=
      measurePreserving_fst
    have hA : Integrable A (iid P (n+1)) :=
      integrable_log_of_bounds (measurable_prefixAverage hq n) hl
        (fun w => prefixAverage_bounds hl hqu n w.1 w.2)
    have hZ : Integrable Z (iid P (n+1)) := log_blockMixture_integrable hq hl hqu (n+1)
    have hG : Integrable G (iid P (n+2)) :=
      integrable_log_of_bounds (measurable_predict hq (n+1)) hl
        (fun w => predict_bounds hl hqu (n+1) w.1 w.2)
    have hC : Integrable C (iid P (n+2)) :=
      integrable_log_of_bounds (measurable_prefixAverage hq (n+1)) hl
        (fun w => prefixAverage_bounds hl hqu (n+1) w.1 w.2)
    have hcut : Integrable (fun w => A (cut w)) (iid P (n+2)) :=
      (hd.map_eq.symm ▸ hA).comp_measurable hd.measurable
    have hfst : Integrable (fun w : Word X (n+2) => Z w.1) (iid P (n+2)) :=
      (hf.map_eq.symm ▸ hZ).comp_measurable hf.measurable
    have hstep : (∫ w : Word X (n+2), ((n : ℝ)+1) * A (cut w) + G w ∂iid P (n+2)) ≤
        ∫ w : Word X (n+2), ((n : ℝ)+2) * C w ∂iid P (n+2) :=
      integral_mono ((hcut.const_mul _).add hG) (hC.const_mul _)
        (fun w => prefixAverage_log_step hl hqu n w.1 w.2)
    rw [integral_add (hcut.const_mul _) hG, integral_const_mul, integral_const_mul,
      integral_preserving_map hd hA.1] at hstep
    have hsum : (∫ w, Real.log (blockMixture q (n+2) w) ∂iid P (n+2)) =
        (∫ x, Z x ∂iid P (n+1)) + ∫ w, G w ∂iid P (n+2) := by
      have he (w : Word X (n+2)) : Real.log (blockMixture q (n+2) w) = Z w.1 + G w := by
        rcases w with ⟨x,y⟩
        unfold Z G predict
        rw [Real.log_div (blockMixture_pos q hp (n+2) (x,y)).ne'
          (blockMixture_pos q hp (n+1) x).ne']
        ring
      simp_rw [he]
      rw [integral_add hfst hG]
      congr 1
      exact integral_preserving_map hf hZ.1
    rw [hsum]
    push_cast
    linarith only [ih, hstep]

private theorem risk_eq_score_gap {n : ℕ} {f : X → ℝ} (hf : IsDensity μ f)
    (hfLog : Integrable (fun y => Real.log (f y)) (densityMeasure μ f))
    {e : Word X n → X → ℝ} (he : IsEstimator μ n e) {l u : ℝ} (hl : 0 < l)
    (hb : ∀ w y, l ≤ e w y ∧ e w y ≤ u) :
    forwardRisk μ n f e = ENNReal.ofReal
      ((∫ y, Real.log (f y) ∂densityMeasure μ f) -
        ∫ w : Word X (n+1), Real.log (e w.1 w.2) ∂iid (densityMeasure μ f) (n+1)) := by
  let P := densityMeasure μ f
  letI : IsProbabilityMeasure P := densityMeasure_isProbability hf
  let score := fun w : Word X n × X => Real.log (e w.1 w.2)
  have hprod : Integrable score ((iid P n).prod P) :=
    integrable_log_of_bounds he.measurable hl fun x => hb x.1 x.2
  have hsec (w : Word X n) : Integrable (fun y => Real.log (e w y)) P :=
    integrable_log_of_bounds (he.density w).measurable hl (hb w)
  let gap := fun w : Word X n => (∫ y, Real.log (f y) ∂P) - ∫ y, score (w,y) ∂P
  have hi : Integrable gap (iid P n) := (integrable_const _).sub hprod.integral_prod_left
  have hpos (w : Word X n) : ∀ y, 0 < e w y := fun y => hl.trans_le (hb w y).1
  have hnn (w : Word X n) : 0 ≤ gap w :=
    log_gap_nonneg hf (he.density w) (hpos w) hfLog (hsec w)
  have heq (w : Word X n) : forwardKL μ f (e w) = ENNReal.ofReal (gap w) :=
    forwardKL_eq_gap hf (he.density w) (hpos w) hfLog (hsec w)
  unfold forwardRisk
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn)]
  congr 1
  unfold gap
  rw [integral_sub (integrable_const _) hprod.integral_prod_left,
    ← integral_prod score hprod, integral_const]
  simp [measureReal_def]
  rfl

/-- The deterministic Cesàro predictor converts a pointwise product domination
constant into one-step expected forward KL risk. -/
theorem risk_le_of_block_domination {f : X → ℝ} (hf : IsDensity μ f)
    {B : ℝ} (hB : ∀ x, f x ≤ B)
    (hq : ∀ i, IsDensity μ (q i)) {l u : ℝ} (hl : 0 < l)
    (hqu : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) {K : ℝ} (hK : 0 < K)
    (hDom : ∀ w, likelihood f (n+1) w ≤ K * blockMixture q (n+1) w) :
    forwardRisk μ n f (prefixAverage q n) ≤ ENNReal.ofReal (Real.log K / ((n : ℝ)+1)) := by
  let P := densityMeasure μ f
  letI : IsProbabilityMeasure P := densityMeasure_isProbability hf
  have hfLog := integrable_density_log hf hB
  have hpos (i : ι) (x : X) := hl.trans_le (hqu i x).1
  have he : IsEstimator μ n (prefixAverage q n) :=
    ⟨measurable_prefixAverage hq n, prefixAverage_density hq hpos n⟩
  have hN : (0 : ℝ) < n+1 := by positivity
  obtain ⟨hLP, hLI, hLE⟩ := iid_log_likelihood hf hfLog (n+1)
  have hLogBound : ∀ᵐ w ∂iid P (n+1),
      Real.log (likelihood f (n+1) w) - Real.log (blockMixture q (n+1) w) ≤ Real.log K := by
    filter_upwards [hLP] with w hw
    have hd := Real.log_le_log hw (hDom w)
    rw [Real.log_mul hK.ne' (blockMixture_pos q hpos (n+1) w).ne'] at hd
    linarith only [hd]
  have hQI : Integrable (fun w => Real.log (blockMixture q (n+1) w)) (iid P (n+1)) :=
    log_blockMixture_integrable hq hl hqu (n+1)
  have hE : (∫ w, Real.log (likelihood f (n+1) w) - Real.log (blockMixture q (n+1) w) ∂iid P (n+1)) ≤
      ∫ _ : Word X (n+1), Real.log K ∂iid P (n+1) :=
    integral_mono_ae (hLI.sub hQI) (integrable_const _) hLogBound
  change (∫ w, Real.log (likelihood f (n+1) w) - Real.log (blockMixture q (n+1) w)
    ∂iid (densityMeasure μ f) (n+1)) ≤ _ at hE
  rw [integral_sub hLI hQI, hLE, integral_const] at hE
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, Nat.cast_add,
    Nat.cast_one] at hE
  have hC := logPrediction_comparison (P := P) hq hl hqu n
  rw [risk_eq_score_gap hf hfLog he hl (prefixAverage_bounds hl hqu n)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hN).2
  dsimp only [P] at hC hE
  linarith only [hC, hE]

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
