import InfoTheory.PaperProofs.HolderKlLogFreeRisk

/-! # Expected-redundancy risk bound for the Cesàro mixture predictor

For a finite family of densities `q i` bounded between two positive constants,
the Cesàro predictor `prefixAverage q n` of the uniform mixture has expected
forward KL risk at most

  `log (card ι) / (n+1) + D(f ‖ q i)`   for every index `i`,

where `D(f ‖ q) = ∫ f (log f - log q)`. This is the expectation-level form of
the cover-to-risk step; the accepted suite proves only the pointwise-domination
form `risk_le_of_block_domination`. The proof re-derives, in this module, the
suite's (private) log-prediction comparison and score-gap identity.

The module also proves the chi-square bound
`∫ f (log f - log (r / ∫ r)) ≤ ∫ (f - r)² / r` for a measurable `r` between two
positive constants.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
variable {μ : Measure X} [IsProbabilityMeasure μ] {q : ι → X → ℝ}

theorem likelihood_bounds {g : X → ℝ} {l u : ℝ} (hl : 0 < l)
    (hg : ∀ x, l ≤ g x ∧ g x ≤ u) (n : ℕ) (w : Word X n) :
    l^n ≤ likelihood g n w ∧ likelihood g n w ≤ u^n := by
  induction n with
  | zero => simp [likelihood]
  | succ n ih =>
    rcases w with ⟨x,y⟩
    have hold := ih x
    have hy := hg y
    have hu := hl.le.trans (hy.1.trans hy.2)
    simpa only [pow_succ, likelihood] using
      And.intro (mul_le_mul hold.1 hy.1 hl.le (hold.1.trans' (pow_nonneg hl.le _)))
        (mul_le_mul hold.2 hy.2 (hl.le.trans hy.1) (pow_nonneg hu _))

theorem blockMixture_bounds' {l u : ℝ} (hl : 0 < l)
    (hq : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) (w : Word X n) :
    l^n ≤ blockMixture q n w ∧ blockMixture q n w ≤ u^n := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hb (i : ι) := likelihood_bounds hl (hq i) n w
  unfold blockMixture
  constructor
  · rw [le_div_iff₀ hN]
    simpa [nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (f := fun _ => l^n) (fun i _ => (hb i).1)
  · rw [div_le_iff₀ hN]
    simpa [nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (g := fun _ => u^n) (fun i _ => (hb i).2)

theorem log_blockMixture_integrable' {Y : Measure X} [IsProbabilityMeasure Y]
    (hq : ∀ i, IsDensity μ (q i)) {l u : ℝ} (hl : 0 < l)
    (hqu : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) :
    Integrable (fun w => Real.log (blockMixture q n w)) (iid Y n) :=
  integrable_log_of_bounds (blockMixture_density hq n).measurable (pow_pos hl n)
    (blockMixture_bounds' hl hqu n)

theorem dropMiddle_preserving' {P : Measure X} [IsProbabilityMeasure P] (n : ℕ) :
    MeasurePreserving (fun w : Word X (n+2) => (w.1.1,w.2)) (iid P (n+2)) ((iid P n).prod P) := by
  have hA := measurePreserving_prodAssoc (iid P n) P P
  have hS : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  exact (MeasurePreserving.prod (MeasurePreserving.id (iid P n)) hS).comp hA

/-- The cumulative log-score of the Cesàro predictor dominates the mixture log-likelihood. -/
theorem logPrediction_comparison' {P : Measure X} [IsProbabilityMeasure P]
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
    have hd : MeasurePreserving cut (iid P (n+2)) (iid P (n+1)) := dropMiddle_preserving' n
    have hf : MeasurePreserving Prod.fst (iid P (n+2)) (iid P (n+1)) :=
      measurePreserving_fst
    have hA : Integrable A (iid P (n+1)) :=
      integrable_log_of_bounds (measurable_prefixAverage hq n) hl
        (fun w => prefixAverage_bounds hl hqu n w.1 w.2)
    have hZ : Integrable Z (iid P (n+1)) := log_blockMixture_integrable' hq hl hqu (n+1)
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

/-- The forward risk of a positive bounded estimator is its expected log-score gap. -/
theorem risk_eq_score_gap' {n : ℕ} {f : X → ℝ} (hf : IsDensity μ f)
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

/-- Expected log-likelihood of a bounded positive function under an i.i.d. law. -/
theorem iid_log_likelihood_of_bounds {P : Measure X} [IsProbabilityMeasure P]
    {g : X → ℝ} (hg : Measurable g) {l u : ℝ} (hl : 0 < l)
    (hgb : ∀ x, l ≤ g x ∧ g x ≤ u) (n : ℕ) :
    Integrable (fun w => Real.log (likelihood g n w)) (iid P n) ∧
      (∫ w, Real.log (likelihood g n w) ∂iid P n) = (n : ℝ) * ∫ x, Real.log (g x) ∂P := by
  have hgp (x : X) : 0 < g x := hl.trans_le (hgb x).1
  have hI : Integrable (fun x => Real.log (g x)) P := integrable_log_of_bounds hg hl hgb
  induction n with
  | zero => simp [likelihood]
  | succ n ih =>
    obtain ⟨hIn, hInt⟩ := ih
    have h₁ : MeasurePreserving Prod.fst ((iid P n).prod P) (iid P n) :=
      measurePreserving_fst
    have h₂ : MeasurePreserving Prod.snd ((iid P n).prod P) P :=
      measurePreserving_snd
    have he : (fun w : Word X (n+1) => Real.log (likelihood g (n+1) w)) =ᵐ[(iid P n).prod P]
        fun w => Real.log (likelihood g n w.1) + Real.log (g w.2) :=
      ae_of_all _ fun w => Real.log_mul (likelihood_pos hgp n w.1).ne' (hgp w.2).ne'
    have hi₁ : Integrable (fun w : Word X n × X => Real.log (likelihood g n w.1))
        ((iid P n).prod P) :=
      (h₁.map_eq.symm ▸ hIn).comp_measurable h₁.measurable
    have hi₂Map : Integrable (fun x => Real.log (g x)) (((iid P n).prod P).map Prod.snd) := by
      rw [h₂.map_eq]
      exact hI
    have hi₂ : Integrable (fun w : Word X n × X => Real.log (g w.2)) ((iid P n).prod P) :=
      hi₂Map.comp_measurable h₂.measurable
    refine ⟨?_, ?_⟩
    · exact (hi₁.add hi₂).congr he.symm
    · change (∫ w, Real.log (likelihood g (n+1) w) ∂(iid P n).prod P) = _
      rw [integral_congr_ae he, integral_add hi₁ hi₂, integral_preserving_map h₁ hIn.1,
        integral_preserving_map h₂ hI.1, hInt]
      push_cast
      ring

/-- **Expected-redundancy risk bound.** The Cesàro mixture predictor has forward
risk at most `log (card ι)/(n+1)` plus the KL divergence from `f` to any member
of the family. -/
theorem forwardRisk_le_log_card_add_kl {f : X → ℝ} (hf : IsDensity μ f)
    {B : ℝ} (hB : ∀ x, f x ≤ B)
    (hq : ∀ i, IsDensity μ (q i)) {l u : ℝ} (hl : 0 < l)
    (hqu : ∀ i x, l ≤ q i x ∧ q i x ≤ u) (n : ℕ) (i : ι) :
    forwardRisk μ n f (prefixAverage q n) ≤
      ENNReal.ofReal (Real.log (Fintype.card ι) / ((n : ℝ)+1) +
        ∫ x, f x * (Real.log (f x) - Real.log (q i x)) ∂μ) := by
  let P := densityMeasure μ f
  letI : IsProbabilityMeasure P := densityMeasure_isProbability hf
  have hfLog := integrable_density_log hf hB
  have hpos (i : ι) (x : X) := hl.trans_le (hqu i x).1
  have he : IsEstimator μ n (prefixAverage q n) :=
    ⟨measurable_prefixAverage hq n, prefixAverage_density hq hpos n⟩
  have hN : (0 : ℝ) < n+1 := by positivity
  have hT : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hLI, hLE⟩ := iid_log_likelihood_of_bounds (P := P) (hq i).measurable hl (hqu i) (n+1)
  have hQI : Integrable (fun w => Real.log (blockMixture q (n+1) w)) (iid P (n+1)) :=
    log_blockMixture_integrable' hq hl hqu (n+1)
  have hpt (w : Word X (n+1)) : Real.log (likelihood (q i) (n+1) w) - Real.log (Fintype.card ι) ≤
      Real.log (blockMixture q (n+1) w) := by
    have h := likelihood_le_mixture q (fun j x => (hpos j x).le) i (n+1) w
    have h' := Real.log_le_log (likelihood_pos (hpos i) (n+1) w) h
    rw [Real.log_mul hT.ne' (blockMixture_pos q hpos (n+1) w).ne'] at h'
    linarith only [h']
  have hE : (∫ w, (Real.log (likelihood (q i) (n+1) w) - Real.log (Fintype.card ι)) ∂iid P (n+1)) ≤
      ∫ w, Real.log (blockMixture q (n+1) w) ∂iid P (n+1) :=
    integral_mono (hLI.sub (integrable_const _)) hQI hpt
  rw [integral_sub hLI (integrable_const _), hLE, integral_const] at hE
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hE
  have hC := logPrediction_comparison' (P := P) hq hl hqu n
  rw [risk_eq_score_gap' hf hfLog he hl (prefixAverage_bounds hl hqu n)]
  apply ENNReal.ofReal_le_ofReal
  have hqLog : Integrable (fun x => Real.log (q i x)) P :=
    integrable_log_of_bounds (hq i).measurable hl (hqu i)
  have hKL : (∫ x, f x * (Real.log (f x) - Real.log (q i x)) ∂μ) =
      (∫ x, Real.log (f x) ∂P) - ∫ x, Real.log (q i x) ∂P := by
    rw [← integral_sub hfLog hqLog]
    exact (densityMeasure_integral hf (fun x => Real.log (f x) - Real.log (q i x))).symm
  rw [hKL]
  have hC' : (∫ w, Real.log (blockMixture q (n+1) w) ∂iid P (n+1)) / ((n : ℝ)+1) ≤
      ∫ w : Word X (n+1), Real.log (prefixAverage q n w.1 w.2) ∂iid P (n+1) := by
    rw [div_le_iff₀ hN, mul_comm]
    exact hC
  have hE' : ((((n+1 : ℕ) : ℝ)) * ∫ x, Real.log (q i x) ∂P - Real.log (Fintype.card ι)) /
      ((n : ℝ)+1) ≤ (∫ w, Real.log (blockMixture q (n+1) w) ∂iid P (n+1)) / ((n : ℝ)+1) :=
    div_le_div_of_nonneg_right hE hN.le
  have hsplit : ((((n+1 : ℕ) : ℝ)) * ∫ x, Real.log (q i x) ∂P - Real.log (Fintype.card ι)) /
      ((n : ℝ)+1) = (∫ x, Real.log (q i x) ∂P) - Real.log (Fintype.card ι) / ((n : ℝ)+1) := by
    push_cast
    field_simp
  rw [hsplit] at hE'
  change (∫ y, Real.log (f y) ∂P) -
      ∫ w : Word X (n+1), Real.log (prefixAverage q n w.1 w.2) ∂iid P (n+1) ≤ _
  linarith only [hC', hE']

/-- Pointwise chi-square bound: `a (log a - log b) ≤ (a-b)²/b + a - b`. -/
theorem mul_log_sub_le_chiSq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * (Real.log a - Real.log b) ≤ (a - b)^2 / b + a - b := by
  rcases ha.eq_or_lt with h | h
  · subst h
    have : (0 - b)^2 / b = b := by
      rw [zero_sub, neg_sq, pow_two, mul_div_assoc, div_self hb.ne', mul_one]
    rw [this]
    simp
  have hlog := Real.log_le_sub_one_of_pos (div_pos h hb)
  rw [Real.log_div h.ne' hb.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha
  have he : (a - b)^2 / b + a - b = a * (a / b - 1) := by field_simp; ring
  rw [he]
  exact hmul

/-- **Chi-square bound** for a normalized positive bounded bracket `r / ∫ r`. -/
theorem kl_normalized_le_chiSq {f r : X → ℝ} (hf : IsDensity μ f) {B : ℝ}
    (hB : ∀ x, f x ≤ B) (hr : Measurable r) {l u : ℝ} (hl : 0 < l)
    (hru : ∀ x, l ≤ r x ∧ r x ≤ u) :
    (∫ x, f x * (Real.log (f x) - Real.log (r x / ∫ y, r y ∂μ)) ∂μ) ≤
      ∫ x, (f x - r x)^2 / r x ∂μ := by
  have hrp (x : X) : 0 < r x := hl.trans_le (hru x).1
  have hrI : Integrable r μ :=
    Integrable.of_bound hr.aestronglyMeasurable u (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (hrp x)]; exact (hru x).2)
  set Z := ∫ y, r y ∂μ with hZdef
  have hZ : l ≤ Z := by
    have h := integral_mono (integrable_const l) hrI (fun x => (hru x).1)
    simpa [measureReal_def] using h
  have hZp : 0 < Z := hl.trans_le hZ
  have hfL : Integrable (fun x => f x * Real.log (f x)) μ :=
    (densityMeasure_integrable_iff hf).1 (integrable_density_log hf hB)
  have hlogr : Integrable (fun x => Real.log (r x)) μ := integrable_log_of_bounds hr hl hru
  have hfB : ∀ x, |f x| ≤ max B 0 := fun x => by
    rw [abs_of_nonneg (hf.nonneg x)]; exact (hB x).trans (le_max_left _ _)
  have hfr : Integrable (fun x => f x * Real.log (r x)) μ := by
    refine hlogr.bdd_mul hf.measurable.aestronglyMeasurable (c := max B 0)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hfB x)
  have hchi : Integrable (fun x => (f x - r x)^2 / r x) μ := by
    refine Integrable.of_bound ((hf.measurable.sub hr).pow_const 2 |>.div hr).aestronglyMeasurable
      ((max B 0 + u)^2 / l) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hrp x).le)]
    have h1 : (f x - r x)^2 ≤ (max B 0 + u)^2 := by
      have := hfB x
      have := hf.nonneg x
      have := (hru x).2
      nlinarith [abs_le.mp (hfB x), hrp x, le_max_right B 0]
    calc (f x - r x)^2 / r x ≤ (max B 0 + u)^2 / r x :=
          div_le_div_of_nonneg_right h1 (hrp x).le
      _ ≤ (max B 0 + u)^2 / l := div_le_div_of_nonneg_left (sq_nonneg _) hl (hru x).1
  have hpt (x : X) : f x * (Real.log (f x) - Real.log (r x / Z)) ≤
      ((f x - r x)^2 / r x + f x - r x) + f x * Real.log Z := by
    rw [Real.log_div (hrp x).ne' hZp.ne']
    have h := mul_log_sub_le_chiSq (hf.nonneg x) (hrp x)
    nlinarith only [h]
  have hLI : Integrable (fun x => f x * (Real.log (f x) - Real.log (r x / Z))) μ := by
    have he : (fun x => f x * (Real.log (f x) - Real.log (r x / Z))) =
        fun x => f x * Real.log (f x) - f x * Real.log (r x) + f x * Real.log Z := by
      funext x
      rw [Real.log_div (hrp x).ne' hZp.ne']
      ring
    rw [he]
    exact (hfL.sub hfr).add (hf.integrable.mul_const _)
  have hRI : Integrable (fun x => ((f x - r x)^2 / r x + f x - r x) + f x * Real.log Z) μ :=
    ((hchi.add hf.integrable).sub hrI).add (hf.integrable.mul_const _)
  have hmono : (∫ x, f x * (Real.log (f x) - Real.log (r x / Z)) ∂μ) ≤
      ∫ x, (((f x - r x)^2 / r x + f x - r x) + f x * Real.log Z) ∂μ := integral_mono hLI hRI hpt
  have hRint : (∫ x, (((f x - r x)^2 / r x + f x - r x) + f x * Real.log Z) ∂μ) =
      (∫ x, (f x - r x)^2 / r x ∂μ) + 1 - Z + Real.log Z := by
    rw [integral_add (f := fun x => (f x - r x)^2 / r x + f x - r x)
        (g := fun x => f x * Real.log Z) ((hchi.add hf.integrable).sub hrI)
        (hf.integrable.mul_const _),
      integral_sub (f := fun x => (f x - r x)^2 / r x + f x) (g := r) (hchi.add hf.integrable) hrI,
      integral_add (f := fun x => (f x - r x)^2 / r x) (g := f) hchi hf.integrable,
      integral_mul_const, hf.integral, ← hZdef]
    ring
  rw [hRint] at hmono
  have hlogZ := Real.log_le_sub_one_of_pos hZp
  linarith only [hmono, hlogZ]

/-- Chi-square bound against a density bounded between two positive constants. -/
theorem kl_le_chiSq {f g : X → ℝ} (hf : IsDensity μ f) {B : ℝ}
    (hB : ∀ x, f x ≤ B) (hg : IsDensity μ g) {l u : ℝ} (hl : 0 < l)
    (hgu : ∀ x, l ≤ g x ∧ g x ≤ u) :
    (∫ x, f x * (Real.log (f x) - Real.log (g x)) ∂μ) ≤ ∫ x, (f x - g x)^2 / g x ∂μ := by
  have h := kl_normalized_le_chiSq hf hB hg.measurable hl hgu
  simpa only [hg.integral, div_one] using h

run_cmd do
  for result in #[``logPrediction_comparison', ``risk_eq_score_gap',
      ``iid_log_likelihood_of_bounds, ``forwardRisk_le_log_card_add_kl,
      ``mul_log_sub_le_chiSq, ``kl_normalized_le_chiSq, ``kl_le_chiSq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
