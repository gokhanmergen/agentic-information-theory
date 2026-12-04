module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallbackAllocation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y Ω : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
  [MeasurableSpace H] [MeasurableSingletonClass H] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace Ω]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)
  (q : ℝ≥0∞) (initial : H) (label : H → ℕ) (tr : CausalTrace Ω R Y)
  (seed : Measure R) [IsProbabilityMeasure seed]

def fixedFallbackPlan (L : ℝ) : TreeControllerPlan H A :=
  t.deploy (t.tourCount q (fixedFallbackInflation L) L) (AdaptiveTree.tourFallback q L) initial
    (AdaptiveTree.tourThreshold (H := H) L)

local notation "T" => M.fixedFallbackPlan t q initial
local notation "p" => fun L => FiniteController.policy (TreeControllerPlan.controller (T L) M.law initial label) seed
local notation "d" => fun L => FiniteController.stopped (TreeControllerPlan.controller (T L) M.law initial label) tr

/-- The finite correction batch has a fresh score initialized at zero.
For each true hypothesis and any realization of the fresh causal law,
both the accepted-leaf and the correction charges fit in the error budget. -/
theorem eventually_fixedFallback_reliable (hq : 0 < q) (hql : q < 1)
    (hAff : ∀ i j a, M.law i a ≠ M.law j a →
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q) :
    ∀ᶠ L : ℝ in atTop, ∀ (R Ω : Type u) [MeasurableSpace R] [MeasurableSpace Ω]
      (tr : CausalTrace Ω R Y) (seed : Measure R) [IsProbabilityMeasure seed]
      (μ : H → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)],
      let controller := (T L).controller (R := R) M.law initial label
      (∀ i, tr.HasCausalLaw (μ i) (controller.policy seed) (M.law i)) →
      ∀ i, (μ i).real {ω | (controller.stopped tr).report ω ≠ label i} ≤ Real.exp (-L) := by
  classical
  obtain ⟨B,hB,hCap⟩ := M.exists_fixedFallback_duration t hq hql initial
  let m := (Fintype.card H:ℝ)
  have hm : 0 < m := by
    have : Nonempty H := ⟨initial⟩
    change (0:ℝ) < (Fintype.card H:ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
  have h₁ : Tendsto (fun L : ℝ => L*Real.exp (-L)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h₀ : Tendsto (fun L : ℝ => Real.exp (-L)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hSmall : ∀ᶠ L : ℝ in atTop, (B*L+1)*Real.exp (-L) < 1/(2*m) := by
    have hlim : Tendsto (fun L : ℝ => (B*L+1)*Real.exp (-L)) atTop (𝓝 0) := by
      convert (h₁.const_mul B).add h₀ using 1
      · funext L
        ring
      · simp
    exact hlim.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop (1:ℝ), hSmall] with L hL hTail
  intro R Ω _ _ tr seed _ μ _
  dsimp only
  intro hLaw i
  let N := tourFallbackBudget q L
  let F := AdaptiveTree.tourFallback (A := A) q L
  let c := t.tourCount q (fixedFallbackInflation L) L
  let th := AdaptiveTree.tourThreshold (H := H) L
  have hb : ((T L).durationBound initial:ℝ) ≤ B*L := (hCap L hL).1
  have hSep j (hij : j ≠ i) : ∃ a, N ≤ F.count a ∧
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q := by
    obtain ⟨a,ha⟩ := M.distinguishable i j hij.symm
    exact ⟨a,AdaptiveTree.tourFallback_occurs q L a,hAff i j a ha⟩
  have hErr := M.deployed_error_le t c F initial th label tr (μ := μ)
    seed hLaw i N hql.le hSep
  have hfin : (Fintype.card H:ℝ≥0∞) *
      (ENNReal.ofReal (Real.exp (-th)) + (((T L).durationBound initial+1:ℕ):ℝ≥0∞)*q^N) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top (hql.trans ENNReal.one_lt_top).ne)⟩)
  refine (ENNReal.toReal_mono hfin hErr).trans ?_
  have hCeil : Real.exp (-th) = Real.exp (-L)/(2*m) := by
    change Real.exp (-(L+Real.log (2*m))) = _
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (2*m)), Real.exp_log (by positivity)]
    ring
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (hql.trans ENNReal.one_lt_top).ne)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), hCeil]
  change m*(Real.exp (-L)/(2*m)+(((T L).durationBound initial + 1:ℕ):ℝ)*(q^N).toReal) ≤ _
  have hB' : ((T L).durationBound initial:ℝ)+1 ≤ B*L+1 := by linarith
  have he : Real.exp (-2*L) = Real.exp (-L)*Real.exp (-L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hCapTail := mul_le_mul hB' (tourFallback_error_le hq hql L)
    (show 0 ≤ (q^N).toReal by positivity) (show 0 ≤ B*L+1 by positivity)
  rw [he] at hCapTail
  have hHalf : (((T L).durationBound initial + 1:ℕ):ℝ)*(q^N).toReal ≤ Real.exp (-L)/(2*m) := by
    push_cast
    calc
      _ ≤ (B*L+1)*(Real.exp (-L)*Real.exp (-L)) := hCapTail
      _ ≤ (1/(2*m))*Real.exp (-L) := by
        simpa only [mul_assoc] using (mul_lt_mul_of_pos_right hTail (Real.exp_pos (-L))).le
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hHalf) hm.le).trans_eq ?_
  field_simp [hm.ne']
  ring

omit [DecidableEq A] in
/-- A uniform bound on route deviations from the common all-action probe
and its intended verification route. -/
theorem fixedFallback_badBranch_le (hq : 0 < q) (hql : q < 1)
    (hAff : ∀ i j a, M.law i a ≠ M.law j a →
      CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q^2)
    {L : ℝ} (hL : 0 ≤ L) (i : H) {μ : Measure Ω}
    (hLaw : tr.HasCausalLaw μ (p L) (M.law i)) :
    μ.real (M.badBranch t (t.tourCount q (fixedFallbackInflation L) L)
      (AdaptiveTree.tourFallback q L) initial (AdaptiveTree.tourThreshold (H := H) L)
      label tr seed i) ≤ ((t.topology.path i).length:ℝ)*(Fintype.card H:ℝ)*((L+1)^4)⁻¹ := by
  have hb := M.badBranch_measure_le t (t.tourCount q (fixedFallbackInflation L) L)
    (AdaptiveTree.tourFallback q L) initial (AdaptiveTree.tourThreshold (H := H) L)
    label tr seed i hLaw (tourProbeBudget q L) (fun _ => Nat.le_add_right _ _) (pow_le_one₀ zero_le hql.le) hAff
  have hfinite : ((t.topology.path i).length:ℝ≥0∞)*(Fintype.card H:ℝ≥0∞)*
      (q^2)^tourProbeBudget q L ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top (hql.trans ENNReal.one_lt_top).ne))
  have hr := ENNReal.toReal_mono hfinite hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  rw [← pow_mul, Nat.mul_comm 2, pow_mul, ENNReal.toReal_pow] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg (tourProbe_error_le hq hql hL) 2).trans ?_
  rw [inv_pow, ← pow_mul]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by linarith) (by decide)

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
