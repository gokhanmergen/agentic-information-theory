module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.StoppedMean
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseA
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The finite-horizon crossing bound for a nonnegative supermartingale.
The process is stopped at its first crossing, with the horizon as default. -/
theorem bounded_supermartingale_crossing {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M G μ) (hnonneg : ∀ n ω, 0 ≤ M n ω)
    {c : ℝ} (hc : 0 < c) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, c ≤ M n ω} ≤ (∫ ω, M 0 ω ∂μ) / c := by
  let E : Set Ω := {ω | ∃ n ≤ N, c ≤ M n ω}
  let T : Ω → ℕ := hittingBtwn M (Ici c) 0 N
  have hT : IsStoppingTime G (fun ω => (T ω : WithTop ℕ)) :=
    hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hcap (ω : Ω) : (T ω : WithTop ℕ) ≤ (N : WithTop ℕ) :=
    WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hi := hM.neg.integrable_stoppedValue hT hcap
  have hstopped :
      Integrable (stoppedValue M (fun ω => (T ω : WithTop ℕ))) μ := by
    have heq : -(stoppedValue (-M) (fun ω => (T ω : WithTop ℕ))) =
        stoppedValue M (fun ω => (T ω : WithTop ℕ)) := by
      funext ω
      change -(-M (T ω) ω) = M (T ω) ω
      simp
    exact heq ▸ hi.neg
  have hstop := hM.neg.expected_stoppedValue_mono
    (isStoppingTime_const G 0) hT (fun ω => WithTop.coe_le_coe.mpr (Nat.zero_le (T ω))) hcap
  have hmean : (∫ ω, stoppedValue M (fun ω => (T ω : WithTop ℕ)) ω ∂μ) ≤
      (∫ ω, M 0 ω ∂μ) := by
    change (∫ ω, -M 0 ω ∂μ) ≤ ∫ ω, -stoppedValue M (fun ω => (T ω : WithTop ℕ)) ω ∂μ at hstop
    simpa only [integral_neg, neg_le_neg_iff] using hstop
  have hE : MeasurableSet E := by
    have heq : E = ⋃ n : Fin (N + 1), {ω | c ≤ M (n : ℕ) ω} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hn, hc'⟩
        exact ⟨⟨n, Nat.lt_succ_of_le hn⟩, hc'⟩
      · rintro ⟨n, hc'⟩
        exact ⟨n, Nat.le_of_lt_succ n.isLt, hc'⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_le measurable_const ((hM.stronglyMeasurable n).measurable.le (G.le n))
  have hcross (ω : Ω) (hω : ω ∈ E) :
      c ≤ stoppedValue M (fun ω => (T ω : WithTop ℕ)) ω := by
    obtain ⟨n, hn, hcn⟩ := hω
    have hcn' : M n ω ∈ Ici c := hcn
    exact stoppedValue_hittingBtwn_mem (u := M) ⟨n, ⟨Nat.zero_le n, hn⟩, hcn'⟩
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  calc
    c * μ.real E = ∫ _ in E, c ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in E, stoppedValue M (fun ω => (T ω : WithTop ℕ)) ω ∂μ :=
      setIntegral_mono_on (integrable_const c).integrableOn hstopped.integrableOn hE hcross
    _ ≤ ∫ ω, stoppedValue M (fun ω => (T ω : WithTop ℕ)) ω ∂μ :=
      setIntegral_le_integral hstopped (Filter.Eventually.of_forall fun ω => hnonneg (T ω) ω)
    _ ≤ _ := hmean

/-- The exponential of a process with the per-step exponential bound
removed. The correction in the paper is `k = K * t^2`. -/
noncomputable def correctedExponential (W : ℕ → Ω → ℝ) (t k : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (t * W n ω - k * (n : ℝ))

/-- The two-sided maximal estimate used for both the global cap and an epoch
in Phase A. The horizon counts observations, and crossing is strict. -/
theorem corrected_exponential_absolute_crossing {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Filtration ℕ mΩ} (W : ℕ → Ω → ℝ) {t k y : ℝ}
    (ht : 0 < t) (hk : 0 ≤ k) (hzero : ∀ ω, W 0 ω = 0)
    (hpos : Supermartingale (correctedExponential W t k) G μ)
    (hneg : Supermartingale (correctedExponential W (-t) k) G μ) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, y < |W n ω|} ≤ 2 * Real.exp (-t * y + k * (N : ℝ)) := by
  let c := Real.exp (t * y - k * (N : ℝ))
  let E (s : ℝ) : Set Ω := {ω | ∃ n ≤ N, c ≤ correctedExponential W s k n ω}
  have hsub : {ω | ∃ n ≤ N, y < |W n ω|} ⊆ E t ∪ E (-t) := by
    rintro ω ⟨n, hn, hω⟩
    rw [lt_abs] at hω
    have hkn := mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (n : ℝ) ≤ N) hk
    rcases hω with hp | hm
    · exact Or.inl ⟨n, hn, Real.exp_le_exp.mpr <| by
        linarith [mul_le_mul_of_nonneg_left hp.le ht.le]⟩
    · exact Or.inr ⟨n, hn, Real.exp_le_exp.mpr <| by
        linarith [mul_le_mul_of_nonneg_left hm.le ht.le]⟩
  have hbound (s : ℝ) (hs : Supermartingale (correctedExponential W s k) G μ) :
      μ.real (E s) ≤ Real.exp (-t * y + k * (N : ℝ)) := by
    have h := bounded_supermartingale_crossing hs
      (fun n ω => (Real.exp_pos _).le) (Real.exp_pos (t * y - k * N)) N
    have he : (∫ ω, correctedExponential W s k 0 ω ∂μ) = 1 := by
      simp [correctedExponential, hzero]
    have hex : -(t * y - k * (N : ℝ)) = -t * y + k * (N : ℝ) := by ring
    rw [he, one_div, ← Real.exp_neg, hex] at h
    exact h
  calc
    _ ≤ μ.real (E t ∪ E (-t)) := measureReal_mono (μ := μ) hsub
    _ ≤ μ.real (E t) + μ.real (E (-t)) := measureReal_union_le _ _
    _ ≤ _ := by linarith [hbound t hpos, hbound (-t) hneg]

namespace CausalTrace

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A]

/-- The increasing filtration of observable histories. -/
def historyFiltration (trace : CausalTrace Ω R Y) : Filtration ℕ mΩ :=
  ⟨trace.historySigma, monotone_nat_of_le_succ trace.historySigma_succ, trace.historySigma_le⟩

/-- The sum of the rewards on a finite history. -/
noncomputable def historyReward (policy : CausalPolicy R Y A) (Z : A → Y → ℝ) :
    (n : ℕ) → CausalHistory R Y n → ℝ
  | 0, _ => 0
  | n + 1, h => historyReward policy Z n h.1 + Z (policy.next n h.1) h.2

private theorem measurable_historyReward (policy : CausalPolicy R Y A) {Z : A → Y → ℝ}
    (hZ : Measurable (Function.uncurry Z)) (n : ℕ) :
    Measurable (historyReward policy Z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.comp measurable_fst).add
      (hZ.comp (((policy.next_measurable n).comp measurable_fst).prodMk measurable_snd))

/-- The centered accumulated reward after `n` causal observations. The
reward is supplied already centered under each action law. -/
noncomputable def cumulativeReward (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (Z : A → Y → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  historyReward policy Z n (trace.atTime n ω)

theorem cumulativeReward_eq_sum (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (Z : A → Y → ℝ) (n : ℕ) (ω : Ω) :
    trace.cumulativeReward policy Z n ω =
      ∑ j ∈ Finset.range n, trace.sampledReward policy Z j ω := by
  induction n with
  | zero => simp [cumulativeReward, historyReward]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    change historyReward policy Z n (trace.atTime (n + 1) ω).1 +
      trace.sampledReward policy Z n ω = _
    rw [trace.coherent]
    rfl

/-- A uniform single-action moment-generating bound produces the corrected
exponential supermartingale for adaptive causal sampling. Integrability
at every time follows by iterating the one-step kernel estimate. -/
theorem causal_corrected_exponential_supermartingale (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : trace.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) (t k : ℝ)
    (hmoment : ∀ a, (∫⁻ y, ENNReal.ofReal (Real.exp (t * Z a y)) ∂(P a)) ≤
      ENNReal.ofReal (Real.exp k)) :
    Supermartingale (correctedExponential (trace.cumulativeReward policy Z) t k)
      trace.historyFiltration μ := by
  let F (n : ℕ) (h : CausalHistory R Y n) := Real.exp (t * historyReward policy Z n h - k * (n : ℝ))
  let M := correctedExponential (trace.cumulativeReward policy Z) t k
  have hF n : Measurable (F n) :=
    ((measurable_const.mul (measurable_historyReward policy hZ n)).sub measurable_const).exp
  have hM n : Measurable[trace.historyFiltration n] (M n) := by
    change Measurable[trace.historySigma n] (F n ∘ trace.atTime n)
    exact (hF n).comp (comap_measurable (trace.atTime n))
  have hstep (n : ℕ) (E : Set Ω) (hE : MeasurableSet[trace.historyFiltration n] E) :
      (∫⁻ ω in E, ENNReal.ofReal (M (n + 1) ω) ∂μ) ≤
        ∫⁻ ω in E, ENNReal.ofReal (M n ω) ∂μ := by
    obtain ⟨S, hS, hSE⟩ := MeasurableSpace.measurableSet_comap.mp hE
    let η := μ.map (trace.atTime n)
    let κ := P.comap (policy.next n) (policy.next_measurable n)
    let g : Ω → CausalHistory R Y n × Y := trace.atTime (n + 1)
    have hgm : Measurable g := trace.measurable_atTime _
    have hprod : MeasurableSet (S ×ˢ (Set.univ : Set Y)) := hS.prod MeasurableSet.univ
    have hpre : g ⁻¹' (S ×ˢ (Set.univ : Set Y)) = E := by
      ext ω
      change (g ω).1 ∈ S ∧ (g ω).2 ∈ (Set.univ : Set Y) ↔ ω ∈ E
      rw [show (g ω).1 = trace.atTime n ω from trace.coherent n ω]
      simp only [← hSE, Set.mem_preimage, Set.mem_univ, and_true]
    have hprodEq : μ.map g = η ⊗ₘ κ := hμ.step_law n
    have hFsucc : Measurable (fun h : CausalHistory R Y n × Y =>
        ENNReal.ofReal (F (n + 1) h)) := (hF (n + 1)).ennreal_ofReal
    calc
      _ = ∫⁻ h in S ×ˢ (Set.univ : Set Y), ENNReal.ofReal (F (n + 1) h) ∂(η ⊗ₘ κ) := by
        rw [← hprodEq, setLIntegral_map hprod hFsucc hgm, hpre]
        rfl
      _ = ∫⁻ h in S, ∫⁻ y, ENNReal.ofReal (F (n + 1) (h, y)) ∂(κ h) ∂η := by
        rw [Measure.setLIntegral_compProd hFsucc hS MeasurableSet.univ]
        simp only [Measure.restrict_univ]
      _ ≤ ∫⁻ h in S, ENNReal.ofReal (F n h) ∂η := by
        apply lintegral_mono
        intro h
        let a := policy.next n h
        have hfactor (y : Y) :
            ENNReal.ofReal (F (n + 1) (h, y)) =
              ENNReal.ofReal (F n h * Real.exp (-k)) *
                ENNReal.ofReal (Real.exp (t * Z a y)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
          congr 1
          simp only [F, historyReward, Nat.cast_succ, ← Real.exp_add]
          congr 1
          ring
        have hprodMoment : Measurable (fun y => ENNReal.ofReal (Real.exp (t * Z a y))) :=
          ((measurable_const.mul (hZ.comp (measurable_const.prodMk measurable_id))).exp).ennreal_ofReal
        simp_rw [hfactor]
        change (∫⁻ y, ENNReal.ofReal (F n h * Real.exp (-k)) *
          ENNReal.ofReal (Real.exp (t * Z a y)) ∂(P a)) ≤ _
        rw [lintegral_const_mul _ hprodMoment]
        calc
          _ ≤ ENNReal.ofReal (F n h * Real.exp (-k)) * ENNReal.ofReal (Real.exp k) :=
            by gcongr; exact hmoment a
          _ = _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
              mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = _ := by
        rw [setLIntegral_map hS (hF n).ennreal_ofReal (trace.measurable_atTime n), hSE]
        rfl
  have hmass (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (M n ω) ∂μ) ≤ 1 := by
    induction n with
    | zero => simp [M, correctedExponential, cumulativeReward, historyReward]
    | succ n ih =>
      have h := hstep n Set.univ MeasurableSet.univ
      rw [Measure.restrict_univ] at h
      exact h.trans ih
  have hi (n : ℕ) : Integrable (M n) μ := by
    have h := integrable_toReal_of_lintegral_ne_top
      (((hM n).le (trace.historySigma_le n)).ennreal_ofReal.aemeasurable)
      ((hmass n).trans_lt ENNReal.one_lt_top).ne
    change Integrable (fun ω => Real.exp (t * trace.cumulativeReward policy Z n ω -
      k * (n : ℝ))) μ
    simpa only [M, correctedExponential, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  refine supermartingale_of_setIntegral_succ_le (fun n => (hM n).stronglyMeasurable) hi ?_
  intro n E hE
  have hn (i : ℕ) : 0 ≤ᵐ[μ.restrict E] M i :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hn n))).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hi (n + 1)).integrableOn (hn _),
    ofReal_integral_eq_lintegral_ofReal (hi n).integrableOn (hn _)]
  exact hstep n E hE

/-- The manuscript's two-sided exponential maximal inequality for the
actual sum of causal rewards under the two uniform exponential moments. -/
theorem causal_reward_absolute_crossing (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : trace.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {t k y : ℝ}
    (ht : 0 < t) (hk : 0 ≤ k)
    (hpos : ∀ a, (∫⁻ v, ENNReal.ofReal (Real.exp (t * Z a v)) ∂(P a)) ≤
      ENNReal.ofReal (Real.exp k))
    (hneg : ∀ a, (∫⁻ v, ENNReal.ofReal (Real.exp (-t * Z a v)) ∂(P a)) ≤
      ENNReal.ofReal (Real.exp k)) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, y < |∑ j ∈ Finset.range n, trace.sampledReward policy Z j ω|} ≤
      2 * Real.exp (-t * y + k * (N : ℝ)) := by
  have h := corrected_exponential_absolute_crossing (y := y) (trace.cumulativeReward policy Z)
    ht hk (fun _ => rfl)
    (trace.causal_corrected_exponential_supermartingale policy P hμ hZ t k hpos)
    (trace.causal_corrected_exponential_supermartingale policy P hμ hZ (-t) k hneg) N
  simpa only [cumulativeReward_eq_sum] using h

end CausalTrace

/-- Optimizing the maximal bound at `t = d / (2 * K * N)` gives the
twelfth-power estimate at the paper's epoch threshold
`d = C * sqrt (u * log u) / (16 * r)`. The local cap
`N = ceil (2 * u)` is bounded by `3 * u` when `u > 1`. -/
theorem phaseA_optimized_exponential {u C K : ℝ} {r N : ℕ}
    (hu : 1 < u) (hK : 0 < K) (hr : 0 < r) (hN : 0 < N)
    (hcap : (N : ℝ) ≤ 3 * u)
    (hC : 144 * K * (16 * (r : ℝ)) ^ 2 ≤ C ^ 2) :
    let d := C * Real.sqrt (u * Real.log u) / (16 * (r : ℝ))
    let t := d / (2 * K * (N : ℝ))
    Real.exp (-t * d + (K * t ^ 2) * (N : ℝ)) ≤ u ^ (-12 : ℤ) := by
  let d := C * Real.sqrt (u * Real.log u) / (16 * (r : ℝ))
  let t := d / (2 * K * (N : ℝ))
  change Real.exp (-t * d + (K * t ^ 2) * (N : ℝ)) ≤ _
  have hr' : (0 : ℝ) < 16 * (r : ℝ) := by positivity
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu.le
  have hu' : 0 < u := zero_lt_one.trans hu
  have hlogu : 0 ≤ u * Real.log u := mul_nonneg hu'.le hlog
  have hsq : d ^ 2 = C ^ 2 / (16 * (r : ℝ)) ^ 2 * (u * Real.log u) := by
    dsimp only [d]
    rw [div_pow, mul_pow, Real.sq_sqrt hlogu]
    ring
  have hC' : 144 * K ≤ C ^ 2 / (16 * (r : ℝ)) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr')).mpr hC
  have hbound : 12 * Real.log u ≤ d ^ 2 / (4 * K * (N : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * K * (N : ℝ))).mpr
    calc
      _ = (N : ℝ) * (48 * K * Real.log u) := by ring
      _ ≤ (3 * u) * (48 * K * Real.log u) :=
        mul_le_mul_of_nonneg_right hcap (by positivity)
      _ = (144 * K) * (u * Real.log u) := by ring
      _ ≤ _ := hsq ▸ mul_le_mul_of_nonneg_right hC' hlogu
  have heq : -t * d + (K * t ^ 2) * (N : ℝ) = -(d ^ 2 / (4 * K * (N : ℝ))) := by
    dsimp only [t]
    field_simp [hK.ne', hN'.ne']
    ring
  rw [heq, ← Real.rpow_neg_ofNat, Real.rpow_def_of_pos hu']
  exact Real.exp_le_exp.mpr (by linarith)

/-- The probability that any centered coordinate of an epoch in a stage
exceeds its threshold under the finite family of causal epoch laws.
The epoch laws may be supplied on the same probability space without
an independence assumption between the epochs. -/
theorem phaseA_stage_deviation_probability
    {R Y : Type _} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r N : ℕ}
    (trace : Fin r → CausalTrace Ω R Y) (policy : Fin r → CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P]
    (hlaw : ∀ e, (trace e).HasCausalLaw μ (policy e) P)
    (Z : Fin r → Fin r → A → Y → ℝ)
    (hZ : ∀ e a, Measurable (Function.uncurry (Z e a))) {t k d : ℝ}
    (ht : 0 < t) (hk : 0 ≤ k)
    (hpos : ∀ e a j, (∫⁻ v, ENNReal.ofReal (Real.exp (t * Z e a j v)) ∂(P j)) ≤
      ENNReal.ofReal (Real.exp k))
    (hneg : ∀ e a j, (∫⁻ v, ENNReal.ofReal (Real.exp (-t * Z e a j v)) ∂(P j)) ≤
      ENNReal.ofReal (Real.exp k)) :
    μ.real {ω | ∃ e a n, n ≤ N ∧
      d < |(trace e).cumulativeReward (policy e) (Z e a) n ω|} ≤
      2 * (r : ℝ) ^ 2 * Real.exp (-t * d + k * (N : ℝ)) := by
  let E (ea : Fin r × Fin r) :=
    {ω | ∃ n ≤ N, d < |(trace ea.1).cumulativeReward (policy ea.1) (Z ea.1 ea.2) n ω|}
  have heq : {ω | ∃ e a n, n ≤ N ∧
      d < |(trace e).cumulativeReward (policy e) (Z e a) n ω|} = ⋃ ea, E ea := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨e, a, n, hn, h⟩
      exact ⟨(e,a), n, hn, h⟩
    · rintro ⟨⟨e,a⟩, n, hn, h⟩
      exact ⟨e, a, n, hn, h⟩
  rw [heq]
  calc
    _ ≤ ∑ ea, μ.real (E ea) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ea : Fin r × Fin r, 2 * Real.exp (-t * d + k * (N : ℝ)) := by
      apply Finset.sum_le_sum
      intro ea _
      simpa only [E, CausalTrace.cumulativeReward_eq_sum] using
        (trace ea.1).causal_reward_absolute_crossing (policy ea.1) P (hlaw ea.1)
          (hZ ea.1 ea.2) (y := d) ht hk (hpos ea.1 ea.2) (hneg ea.1 ea.2) N
    _ = _ := by simp [Fintype.card_prod, Nat.cast_mul, pow_two]; ring

/-- The quantitative probability of missing the next entry interval in
Phase A. The causal laws describe the epoch comparison tapes. On histories
with no global-cap interruption and no tape deviation, the update ends at
a first crossing or the local cap. -/
theorem phaseA_stage_bad_landing_probability
    {R Y : Type _} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ} (hr : 2 ≤ r)
    (trace : Fin r → CausalTrace Ω R Y) (policy : Fin r → CausalPolicy R Y A)
    (P : Kernel A Y) [IsMarkovKernel P]
    (hlaw : ∀ e, (trace e).HasCausalLaw μ (policy e) P)
    (Z : Fin r → Fin r → A → Y → ℝ)
    (hZ : ∀ e a, Measurable (Function.uncurry (Z e a)))
    (order : Equiv.Perm (Fin r)) (θ : Ω → ℕ → Fin r → ℝ)
    (dur : Ω → Fin r → ℕ) (noCap : Set Ω) {u C K l : ℝ}
    (hu : 1 < u) (hK : 0 < K)
    (hC : 144 * K * (16 * (r : ℝ)) ^ 2 ≤ C ^ 2) :
    let N := ⌈2 * u⌉₊
    let g := C * Real.sqrt (u * Real.log u)
    let d := g / (16 * (r : ℝ))
    let t := d / (2 * K * (N : ℝ))
    let W (ω : Ω) (e a : Fin r) (n : ℕ) := (trace e).cumulativeReward (policy e) (Z e a) n ω
    4 ≤ g → g ≤ l / 4 →
    (∀ e a j, (∫⁻ v, ENNReal.ofReal (Real.exp (t * Z e a j v)) ∂(P j)) ≤
      ENNReal.ofReal (Real.exp (K * t ^ 2))) →
    (∀ e a j, (∫⁻ v, ENNReal.ofReal (Real.exp (-t * Z e a j v)) ∂(P j)) ≤
      ENNReal.ofReal (Real.exp (K * t ^ 2))) →
    (∀ ω ∈ noCap, (∀ e a n, n ≤ N → |W ω e a n| ≤ d) →
      (∀ a, l ≤ θ ω 0 a ∧ θ ω 0 a ≤ u) ∧
      (∀ e, dur ω e ≤ N) ∧
      (∀ e, dur ω e = N ∨ θ ω (e : ℕ) (order e) - (dur ω e : ℝ) +
        W ω e (order e) (dur ω e) ≤ g) ∧
      (∀ e s, 0 < s → s < dur ω e →
        g < θ ω (e : ℕ) (order e) - (s : ℝ) + W ω e (order e) s) ∧
      (∀ e a : Fin r, θ ω ((e : ℕ) + 1) a = θ ω (e : ℕ) a -
        (if a = order e then (dur ω e : ℝ) else 0) + W ω e a (dur ω e))) →
    μ.real (noCap ∩ {ω | ¬ ∀ a, g / 2 ≤ θ ω r a ∧ θ ω r a ≤ 2 * g}) ≤
      2 * (r : ℝ) ^ 2 * u ^ (-12 : ℤ) := by
  dsimp only
  let N := ⌈2 * u⌉₊
  let g := C * Real.sqrt (u * Real.log u)
  let d := g / (16 * (r : ℝ))
  let t := d / (2 * K * (N : ℝ))
  let W (ω : Ω) (e a : Fin r) (n : ℕ) := (trace e).cumulativeReward (policy e) (Z e a) n ω
  intro hg hmargin hpos hneg hpath
  have hu' : 0 < u := zero_lt_one.trans hu
  have hcap : 2 * u ≤ (N : ℝ) := Nat.le_ceil _
  have hcap' : (N : ℝ) ≤ 3 * u :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * u)).le.trans (by linarith)
  have hN' : (0 : ℝ) < (N : ℝ) := by linarith
  have hN : 0 < N := by exact_mod_cast hN'
  have hgin : 0 < g := by linarith
  have htd : 0 < t := by
    dsimp only [t, d]
    positivity
  have hexp := phaseA_optimized_exponential hu hK (by omega : 0 < r) hN hcap' hC
  change Real.exp (-t * d + (K * t ^ 2) * (N : ℝ)) ≤ _ at hexp
  let Bad : Set Ω := {ω | ∃ e a n, n ≤ N ∧ d < |W ω e a n|}
  have hbad : μ.real Bad ≤ _ :=
    phaseA_stage_deviation_probability trace policy P hlaw Z hZ htd (by positivity) hpos hneg
  have hincl : noCap ∩ {ω | ¬ ∀ a, g / 2 ≤ θ ω r a ∧ θ ω r a ≤ 2 * g} ⊆ Bad := by
    rintro ω ⟨hω, hfail⟩
    by_contra hnot
    have hgood (e a : Fin r) (n : ℕ) (hn : n ≤ N) : |W ω e a n| ≤ d :=
      le_of_not_gt fun h => hnot ⟨e, a, n, hn, h⟩
    obtain ⟨hinit, hdur, hhalt, hfirst, hupdate⟩ := hpath ω hω hgood
    apply hfail
    exact (phaseA_stage_landing hr order (θ ω) (W ω) (dur ω) hg hmargin hcap hinit
      (fun e a => rfl) hgood hdur hhalt hfirst hupdate).2
  exact (measureReal_mono hincl).trans
    (hbad.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
