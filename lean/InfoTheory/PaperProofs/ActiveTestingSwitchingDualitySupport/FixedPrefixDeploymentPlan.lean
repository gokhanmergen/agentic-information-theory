module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedChernoffCoordinates
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixRivalProbe
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourBudgets
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourAllocation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

/-- The numerical schedule for the rotation and cleanup stages. Probe
parameters, likelihood tests and the global cap are fixed by deployment. -/
structure FixedPrefixDeploymentStages (A : Type*) where
  core : List A
  noncore : List A
  stages : ℕ
  target : ℕ → ℝ
  radius : ℕ → ℝ
  localCap : ℕ → ℕ
  largeStage : ℕ → Bool
  entryLower : ℝ
  entryUpper : ℝ

def fixedPrefixThreshold (H : Type*) [Fintype H] (L : ℝ) : ℝ :=
  L + Real.log (2*(Fintype.card H:ℝ))

def fixedFallbackConfidence (L : ℝ) : ℝ := L+Real.log 2

/-- Each support action is probed for the manuscript's logarithmic
number of samples with a coefficient set by the affinity contraction. -/
def fixedPrefixProbeBudget (q : ℝ≥0∞) (L : ℝ) : ℕ :=
  ⌈4*Real.log (L+Real.exp 1)/(-Real.log q.toReal)⌉₊

theorem fixedPrefixProbe_error_le {q : ℝ≥0∞} (hq : 0 < q) (hq₁ : q < 1)
    {L : ℝ} (hL : 0 ≤ L) :
    (q^fixedPrefixProbeBudget q L).toReal ≤ ((L+1)^4)⁻¹ := by
  have he : (1:ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hp : 0 < L+Real.exp 1 := by linarith
  have h := affinity_pow_toReal_le_exp hq hq₁
    (n := fixedPrefixProbeBudget q L) (b := 4*Real.log (L+Real.exp 1)) (Nat.le_ceil _)
  rw [show -(4*Real.log (L+Real.exp 1)) = -((4:ℕ):ℝ)*Real.log (L+Real.exp 1) by norm_num,
    neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp] at h
  refine h.trans (inv_anti₀ (by positivity) ?_)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 4

theorem fixedPrefixProbe_ratio_tendsto_zero {q : ℝ≥0∞} (hq : 0 < q) (hq₁ : q < 1) :
    Tendsto (fun L : ℝ => (fixedPrefixProbeBudget q L:ℝ)/L) atTop (𝓝 0) := by
  let e := Real.exp 1
  let c := -Real.log q.toReal
  have he : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have hc : 0 < c := affinity_log_pos hq hq₁
  have hshift : Tendsto (fun L : ℝ => L+e) atTop atTop :=
    tendsto_atTop_add_const_right _ e tendsto_id
  have h₁ : Tendsto (fun L : ℝ => Real.log (L+e)/(L+e)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hshift
  have hInv : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₂ : Tendsto (fun L : ℝ => 1+e*L⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using (hInv.const_mul e).const_add 1
  have hLog : Tendsto (fun L : ℝ => Real.log (L+e)/L) atTop (𝓝 0) := by
    refine (by simpa only [mul_one] using h₁.mul h₂ :
      Tendsto (fun L : ℝ => Real.log (L+e)/(L+e)*(1+e*L⁻¹)) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    field_simp [show L ≠ 0 by linarith,show L+e ≠ 0 by linarith]
  have hBound : Tendsto (fun L : ℝ => (4/c)*(Real.log (L+e)/L)+L⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hLog.const_mul (4/c)).add hInv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    exact div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hL)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hL₀ : 0 < L := zero_lt_one.trans_le hL
    have hLog₀ : 0 ≤ Real.log (L+e) := Real.log_nonneg (by linarith)
    have hCeil := Nat.ceil_lt_add_one
      (show 0 ≤ 4*Real.log (L+e)/c by positivity)
    have hEq : (4*Real.log (L+e)/c+1)/L = (4/c)*(Real.log (L+e)/L)+L⁻¹ := by
      field_simp [hc.ne',hL₀.ne']
    exact (div_le_div_of_nonneg_right hCeil.le hL₀.le).trans_eq hEq

namespace FixedChernoffBasis

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSpace Y] {M : MacroscopicExperiment H A Y} {i : H}
  (B : FixedChernoffBasis M i)

/-- Every competitor is distinguished by an action in the feasible
optimal support. Identifiability on the full action set alone would
not suffice for this assertion. -/
theorem support_distinguishes_rival (j : Rival i) : ∃ a ∈ B.support, M.law i a ≠ M.law j.val a := by
  classical
  by_contra! h
  have hz (a : A) : M.divergence a i j.val*B.count a = 0 := by
    by_cases ha : a ∈ B.support
    · have hD := M.divergence_nonneg a i j.val
      have h₀ : ¬ 0 < M.divergence a i j.val := fun hp =>
        ((M.divergence_pos_iff a i j.val).mp hp) (h a ha)
      rw [le_antisymm (le_of_not_gt h₀) hD,zero_mul]
    · rw [B.count_zero a ha,mul_zero]
  have he := B.primal_feasible.2 j
  simp only [dose,hz,Finset.sum_const_zero] at he
  norm_num at he

def deploymentGain (_basis : FixedChernoffBasis M i) (a : A) (j : Rival i) (y : Y) : ℝ :=
  CausalPolicy.actionLogRatio (M.law i) (M.law j.val) a y

theorem deploymentGain_measurable (a : A) (j : Rival i) :
    Measurable (B.deploymentGain a j) :=
  (CausalPolicy.measurable_actionLogRatio (M.law i) (M.law j.val)).comp
    (measurable_const.prodMk measurable_id)

def launchProbeActions (q : ℝ≥0∞) (L : ℝ) : List A :=
  routeSamples id (fun _ => fixedPrefixProbeBudget q L) B.support.toList

theorem launchProbeActions_length (q : ℝ≥0∞) (L : ℝ) :
    (B.launchProbeActions q L).length = B.support.card*fixedPrefixProbeBudget q L := by
  simp [launchProbeActions,routeSamples_length_eq_sum,List.sum_replicate,Nat.mul_comm]

theorem launchProbeActions_occurs (q : ℝ≥0∞) (L : ℝ) {a : A} (ha : a ∈ B.support) :
    fixedPrefixProbeBudget q L ≤ (B.launchProbeActions q L).count a :=
  by
    simpa [launchProbeActions] using
      (routeSamples_count_ge_of_mem (id : A → A) (fun _ => fixedPrefixProbeBudget q L)
        B.support.toList (Finset.mem_toList.mpr ha))

theorem launchProbeActions_mem (q : ℝ≥0∞) (L : ℝ) {a : A} (ha : a ∈ B.launchProbeActions q L) :
    a ∈ B.support := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
  have he : a = b := List.eq_of_mem_replicate h
  rwa [he,← Finset.mem_toList]

def launchCap (L : ℝ) : ℕ :=
  ⌈2*L*(∑ a : B.support, B.count a.val) + L^(3/4:ℝ)⌉₊

theorem launchCap_le_linear (L : ℝ) (hL : 1 ≤ L) :
    (B.launchCap L:ℝ) ≤ (2*(∑ a : B.support, B.count a.val)+2)*L := by
  let s := ∑ a : B.support, B.count a.val
  have hs : 0 ≤ s := Finset.sum_nonneg fun a _ => (B.count_positive a.val a.property).le
  have hP : L^(3/4:ℝ) ≤ L := calc
    _ ≤ L^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = _ := Real.rpow_one L
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*L*s+L^(3/4:ℝ) by positivity)
  change (B.launchCap L:ℝ) ≤ (2*s+2)*L
  change (B.launchCap L:ℝ) < 2*L*s+L^(3/4:ℝ)+1 at h
  nlinarith only [h,hP,hL]

/-- The concrete prefix used in fixed-cost deployment. Its observations
are the likelihoods against all rivals. The coordinate update only reads
the active rows of the certified Chernoff basis. -/
def fixedPrefixLaunch (start : B.support) (st : FixedPrefixDeploymentStages A)
    (q : ℝ≥0∞) (L : ℝ) : FixedPrefixPlan (Rival i) A := by
  let thr := fixedPrefixThreshold H L
  exact
    { initialAction := start.val
      probeActions := B.launchProbeActions q L
      core := st.core
      noncore := st.noncore
      stages := st.stages
      target := st.target
      radius := st.radius
      localCap := st.localCap
      largeStage := st.largeStage
      entryLower := st.entryLower
      entryUpper := st.entryUpper
      globalCap := B.launchCap L
      coordinate := fun score a => if ha : a ∈ B.support then
        B.coordinate thr (fun j => score j.val) ⟨a,ha⟩ else 0
      probePasses := fun score => ∀ j, 0 < score j
      terminalPasses := fun score => ∀ j, thr ≤ score j
      coordinate_measurable := fun a => by
        by_cases ha : a ∈ B.support
        · simp only [dite_eq_left ha,coordinate]
          apply Finset.measurable_fun_sum
          intro j _
          exact (measurable_const.sub (measurable_pi_apply j.val)).const_mul _
        · simp only [dite_eq_right ha]
          exact measurable_const
      probe_measurable := by
        rw [show {score : Rival i → ℝ | ∀ j, 0 < score j} =
          ⋂ j, {score | 0 < score j} by ext score; simp]
        exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
      terminal_measurable := by
        rw [show {score : Rival i → ℝ | ∀ j, thr ≤ score j} =
          ⋂ j, {score | thr ≤ score j} by ext score; simp]
        exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j) }

variable {R : Type u} [MeasurableSpace R] [MeasurableSingletonClass A]

def fixedPrefixLaunchController (start : B.support) (st : FixedPrefixDeploymentStages A)
    (q : ℝ≥0∞) (L : ℝ) : FiniteController R Y (FixedPrefixPlan.State (Rival i) A) A :=
  (B.fixedPrefixLaunch start st q L).controller
    (fun a j => B.deploymentGain a j) (fun a j => B.deploymentGain_measurable a j)

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
