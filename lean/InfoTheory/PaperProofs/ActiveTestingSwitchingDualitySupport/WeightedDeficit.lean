module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Deficit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.DwellLP
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [MeasurableSpace Ω]
variable {J K : Type*} [Fintype J] [Nonempty J] [Fintype K]

section ChernoffBenchmark

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The exact set of information-per-cost rates in the manuscript's
Chernoff maximin expression. -/
noncomputable def chernoffRateSet (D : A → J → ℝ) (s : A → ℝ) : Set ℝ :=
  {v | ∃ allocation : A → ℝ, (∀ a, 0 ≤ allocation a) ∧ (∑ a, allocation a) = 1 ∧
    v = Finset.univ.inf' Finset.univ_nonempty (dose D allocation) / sampleObjective s allocation}

/-- A primal and dual feasible pair with equal positive objective values
determines the manuscript's exact Chernoff maximin benchmark. -/
theorem chernoff_rate_of_equal_dual_value (D : A → J → ℝ) (s : A → ℝ)
    (hs : ∀ a, 0 < s a) {x : A → ℝ} {ν : J → ℝ} (hx : DwellFeasible D x)
    (hν : DwellDualFeasible D s ν) (heq : sampleObjective s x = ∑ j, ν j)
    (hv : 0 < ∑ j, ν j) :
    IsGreatest (chernoffRateSet D s) (1 / ∑ j, ν j) := by
  let obj := ∑ j, ν j
  let v (allocation : A → ℝ) := Finset.univ.inf' Finset.univ_nonempty (dose D allocation)
  let cost := sampleObjective s
  have costpos {allocation : A → ℝ} (hallocation : ∀ a, 0 ≤ allocation a) (hsum : ∑ a, allocation a = 1) : 0 < cost allocation := by
    let m := Finset.univ.inf' Finset.univ_nonempty s
    have hm : 0 < m := by
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
      rw [show m = s a from ha]
      exact hs a
    have hle : m ≤ cost allocation := by
      calc
        _ = m * (∑ a, allocation a) := by rw [hsum, mul_one]
        _ = ∑ a, m * allocation a := Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_right (Finset.inf'_le s ha) (hallocation a)
    exact hm.trans_le hle
  have hscale (allocation : A → ℝ) (c : ℝ) :
      dose D (fun a => allocation a / c) = fun j => dose D allocation j / c := by
    funext j
    simp only [dose, mul_div_assoc, Finset.sum_div]
  have hscaleCost (allocation : A → ℝ) (c : ℝ) :
      cost (fun a => allocation a / c) = cost allocation / c := by
    simp only [cost, sampleObjective, mul_div_assoc, Finset.sum_div]
  have hub (allocation : A → ℝ) (hallocation : ∀ a, 0 ≤ allocation a) (hsum : ∑ a, allocation a = 1) :
      v allocation / cost allocation ≤ 1 / obj := by
    have hcost := costpos hallocation hsum
    by_cases hpos : 0 < v allocation
    · let q a := allocation a / v allocation
      have hq : DwellFeasible D q := by
        refine ⟨fun a => div_nonneg (hallocation a) hpos.le, ?_⟩
        intro j
        rw [hscale allocation (v allocation)]
        apply (le_div_iff₀ hpos).mpr
        rw [one_mul]
        exact Finset.inf'_le _ (Finset.mem_univ j)
      have h := dwell_weak_duality D s hq hν
      change obj ≤ cost q at h
      rw [hscaleCost allocation (v allocation)] at h
      rw [div_le_div_iff₀ hcost hv, one_mul]
      simpa only [mul_comm] using (le_div_iff₀ hpos).mp h
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) hcost.le).trans
        (div_nonneg zero_le_one hv.le)
  have hz : 0 < ∑ a, x a := by
    by_contra h
    have hx0 : ∀ a, x a = 0 := by
      intro a
      have hle : x a ≤ ∑ b, x b :=
        Finset.single_le_sum (f := x) (fun b _ => hx.1 b) (Finset.mem_univ a)
      exact le_antisymm (hle.trans (le_of_not_gt h)) (hx.1 a)
    have hzero : sampleObjective s x = 0 := by simp [sampleObjective, hx0]
    linarith
  let z := ∑ a, x a
  let allocation a := x a / z
  have hallocation a : 0 ≤ allocation a := div_nonneg (hx.1 a) hz.le
  have hsum : ∑ a, allocation a = 1 := by rw [show (∑ a, allocation a) = z / z from (Finset.sum_div _ _ _).symm]; exact div_self hz.ne'
  have hcost : cost allocation = obj / z := by
    rw [hscaleCost x z]
    exact congrArg (· / z) heq
  have hvallocation : 1 / z ≤ v allocation := by
    apply Finset.le_inf'
    intro j _
    rw [hscale x z]
    exact div_le_div_of_nonneg_right (hx.2 j) hz.le
  have hlower : 1 / obj ≤ v allocation / cost allocation := by
    rw [hcost]
    apply (le_div_iff₀ (div_pos hv hz)).mpr
    calc
      (1 / obj) * (obj / z) = 1 / z := by
        rw [div_mul_div_comm, one_mul, ← div_div, div_self hv.ne']
      _ ≤ _ := hvallocation
  refine ⟨⟨allocation, hallocation, hsum, (le_antisymm (hub allocation hallocation hsum) hlower).symm⟩, ?_⟩
  rintro _ ⟨allocation, hallocation, hsum, rfl⟩
  exact hub allocation hallocation hsum

/-- Primal and dual complementary slackness for the basic support,
with zero multipliers assigned to all inactive rivals. -/
theorem chernoff_rate_of_active_support {A H : Type*}
    [Fintype A] [Nonempty A] [Fintype H] [Nonempty H]
    (D : A → H → ℝ) (s : A → ℝ) (hs : ∀ a, 0 < s a)
    (support : Finset A) (active : Finset H) [Nonempty active]
    (x : A → ℝ) (ν : active → ℝ) (hν : ∀ j, 0 < ν j)
    (hx : DwellFeasible D x) (hxzero : ∀ a ∉ support, x a = 0)
    (htight : ∀ j : active, dose D x j = 1)
    (hdual : ∀ a, (∑ j : active, D a j * ν j) ≤ s a)
    (hslack : ∀ a ∈ support, (∑ j : active, D a j * ν j) = s a) :
    IsGreatest (chernoffRateSet D s) (1 / ∑ j, ν j) := by
  classical
  let extended (j : H) := if h : j ∈ active then ν ⟨j, h⟩ else 0
  have hsum (f : H → ℝ) :
      (∑ j, f j * extended j) = ∑ j : active, f j * ν j := by
    calc
      _ = ∑ j ∈ active, f j * extended j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ active)
        intro j _ hj
        simp [extended, hj]
      _ = ∑ j : active, f j * extended j := Finset.sum_subtype _ (by simp) _
      _ = _ := Finset.sum_congr rfl fun j _ => by simp [extended, j.property]
  have hext : DwellDualFeasible D s extended := by
    refine ⟨fun j => ?_, fun a => (hsum (D a)).trans_le (hdual a)⟩
    by_cases hj : j ∈ active
    · simpa only [extended, dite_eq_left hj] using (hν ⟨j, hj⟩).le
    · simp [extended, hj]
  have hcost : sampleObjective s x = ∑ j : active, ν j := by
    calc
      _ = ∑ a, (∑ j : active, D a j * ν j) * x a := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a ∈ support
        · rw [hslack a ha]
        · rw [hxzero a ha, mul_zero, mul_zero]
      _ = ∑ j : active, (∑ a, D a j * x a) * ν j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        change (∑ j : active, dose D x j * ν j) = _
        simp_rw [htight, one_mul]
  have hsum' : (∑ j, extended j) = ∑ j : active, ν j := by
    simpa only [one_mul] using hsum (fun _ => 1)
  have hpos : 0 < ∑ j : active, ν j :=
    Finset.sum_pos (fun j _ => hν j) Finset.univ_nonempty
  simpa only [hsum'] using
    chernoff_rate_of_equal_dual_value D s hs hx hext (hcost.trans hsum'.symm)
      (hsum'.symm ▸ hpos)

end ChernoffBenchmark

/-- The induced one-to-one norm of a finite matrix is its largest absolute
column sum. The rows index actions and the columns index active rivals. -/
noncomputable def actionTimeOperatorNorm (B : K → J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => ∑ a, |B a j|)

/-- A change to canonical action-time coordinates amplifies the one-norm
by at most the absolute column-sum norm. -/
theorem action_time_sum_abs_le (B : K → J → ℝ) (x : J → ℝ) :
    (∑ a, |∑ j, B a j * x j|) ≤ actionTimeOperatorNorm B * ∑ j, |x j| := by
  calc
    _ ≤ ∑ a, ∑ j, |B a j * x j| := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ a, |B a j|) * |x j| := by
      simp_rw [abs_mul]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, actionTimeOperatorNorm B * |x j| := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j => ∑ a, |B a j|) hj)
        (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- A finite matrix with a nonzero entry has strictly positive induced
one-to-one norm. In particular this holds for the inverse transpose on a
nonempty basic support. -/
theorem actionTimeOperatorNorm_pos_of_nonzero (B : K → J → ℝ) (hB : ∃ a j, B a j ≠ 0) :
    0 < actionTimeOperatorNorm B := by
  obtain ⟨a, j, hne⟩ := hB
  have hsingle : |B a j| ≤ ∑ k, |B k j| :=
    Finset.single_le_sum (f := fun k => |B k j|) (fun k _ => abs_nonneg _) (Finset.mem_univ a)
  exact (abs_pos.mpr hne).trans_le (hsingle.trans
    (Finset.le_sup' (fun j => ∑ a, |B a j|) (Finset.mem_univ j)))

/-- The minimum dual multiplier divided by the canonical coordinate
matrix's induced one-to-one norm, as in the deficit lemma. -/
noncomputable def canonicalDeficitCoeff (B : K → J → ℝ) (ν : J → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty ν / actionTimeOperatorNorm B

/-- The paper's weighted terminal penalty follows from the per-rival
stopped likelihood bounds with their exact constants. -/
theorem weighted_terminal_deficit (μ : Measure Ω) (E : Set Ω)
    (B : K → J → ℝ) (hB : 0 < actionTimeOperatorNorm B)
    (ν : J → ℝ) (hν : ∀ j, 0 < ν j)
    (L a : ℝ) (S : J → Ω → ℝ)
    (hR : ∀ j, Integrable (fun ω => L - S j ω) μ)
    (hdef : ∀ j, (∫ ω in E, |L - S j ω| ∂μ) - (1 + 3 * a * L) ≤
      ∫ ω, S j ω - L ∂μ) :
    canonicalDeficitCoeff B ν * (∫ ω in E, ∑ i, |∑ j, B i j * (L - S j ω)| ∂μ) -
      (∑ j, ν j) * (1 + 3 * a * L) ≤ ∑ j, ν j * (∫ ω, S j ω - L ∂μ) := by
  let c := canonicalDeficitCoeff B ν
  let m := Finset.univ.inf' Finset.univ_nonempty ν
  have hm : 0 < m := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ν
    rw [show m = ν j from hj]
    exact hν j
  have hcn : 0 ≤ c := div_nonneg hm.le hB.le
  have hc : c * actionTimeOperatorNorm B = m := div_mul_cancel₀ _ hB.ne'
  let θ (i : K) (ω : Ω) := ∑ j, B i j * (L - S j ω)
  have hθ (i : K) : Integrable (θ i) μ := by
    apply integrable_finsetSum
    intro j _
    exact (hR j).const_mul (B i j)
  have hleft : Integrable (fun ω => c * ∑ i, |θ i ω|) μ := by
    apply Integrable.const_mul
    exact integrable_finsetSum _ (fun i _ => (hθ i).abs)
  have hright : Integrable (fun ω => ∑ j, ν j * |L - S j ω|) μ :=
    integrable_finsetSum _ (fun j _ => (hR j).abs.const_mul (ν j))
  have hp (ω : Ω) : c * (∑ i, |θ i ω|) ≤ ∑ j, ν j * |L - S j ω| := by
    calc
      _ ≤ c * (actionTimeOperatorNorm B * ∑ j, |L - S j ω|) :=
        mul_le_mul_of_nonneg_left (action_time_sum_abs_le B (fun j => L - S j ω)) hcn
      _ = ∑ j, m * |L - S j ω| := by rw [← mul_assoc, hc, Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (Finset.inf'_le ν hj) (abs_nonneg _)
  have hpint : (∫ ω in E, c * ∑ i, |θ i ω| ∂μ) ≤
      ∫ ω in E, ∑ j, ν j * |L - S j ω| ∂μ :=
    integral_mono hleft.integrableOn hright.integrableOn hp
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => ((hR j).abs.const_mul (ν j)).integrableOn)] at hpint
  simp_rw [integral_const_mul] at hpint
  have hsum : (∑ j, ν j * ((∫ ω in E, |L - S j ω| ∂μ) - (1 + 3 * a * L))) ≤
      ∑ j, ν j * (∫ ω, S j ω - L ∂μ) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdef j) (hν j).le
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  exact (sub_le_sub_right hpint _).trans hsum

namespace CausalTrace

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]

/-- The action used for sample `n+1`. -/
def sampleAction (trace : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (n : ℕ) (ω : Ω) : A := policy.next n (trace.atTime n ω)

omit [Fintype A] [MeasurableSingletonClass A] in
private theorem measurable_sampleAction (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (n : ℕ) : Measurable (trace.sampleAction policy n) :=
  (policy.next_measurable n).comp (trace.measurable_atTime n)

omit [MeasurableSingletonClass A] in
private theorem stopped_reward_of_integrable_kernel (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} (hμ : trace.HasCausalLaw μ policy P)
    {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hpredict : ∀ n, MeasurableSet[trace.historySigma n] {ω | n < τ ω})
    (Z : A → Y → ℝ) (hZ : Measurable (Function.uncurry Z))
    (hZi : ∀ a, Integrable (Z a) (P a)) :
    Integrable (stoppedSum τ (trace.sampledReward policy Z)) μ ∧
    Integrable (stoppedSum τ (trace.meanReward policy P Z)) μ ∧
    ∫ ω, stoppedSum τ (trace.sampledReward policy Z) ω ∂μ =
      ∫ ω, stoppedSum τ (trace.meanReward policy P Z) ω ∂μ := by
  let B a := ∫⁻ y, ‖Z a y‖ₑ ∂(P a)
  exact trace.stopped_causal_reward_mean policy P hμ hτ hτfinite hpredict Z hZ
    (B := ∑ a, B a) (ENNReal.sum_lt_top.mpr (fun a _ => (hZi a).2)).ne
    (fun a => Finset.single_le_sum (f := B) (fun _ _ => bot_le) (Finset.mem_univ a))

/-- Finite expected duration gives integrability of a finite-action running cost. -/
theorem integrable_stopped_action_cost (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} (hμ : trace.HasCausalLaw μ policy P)
    {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hpredict : ∀ n, MeasurableSet[trace.historySigma n] {ω | n < τ ω}) (s : A → ℝ) :
    Integrable (stoppedSum τ (fun n ω => s (trace.sampleAction policy n ω))) μ := by
  have hm : Measurable (Function.uncurry (fun a : A => fun _ : Y => s a)) :=
    (measurable_of_countable s).comp measurable_fst
  have hi := stopped_reward_of_integrable_kernel trace policy P hμ hτ hτfinite hpredict
    _ hm (fun _ => integrable_const _)
  convert hi.1 using 2
  ext ω
  simp only [sampledReward, sampleAction, trace.coherent]

/-- The single-action divergence for the likelihood reward used in the
martingale identity. -/
noncomputable def actionExpectedLogRatio (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (a : A) : ℝ := ∫ y, CausalPolicy.actionLogRatio P Q a y ∂(P a)

omit [MeasurableSingletonClass A] in
theorem actionExpectedLogRatio_eq_klDiv (P Q : Kernel A Y) [IsMarkovKernel P]
    [IsMarkovKernel Q] (a : A) (h : P a ≪ Q a) :
    actionExpectedLogRatio P Q a = (klDiv (P a) (Q a)).toReal := by
  rw [toReal_klDiv_of_measure_eq h (by simp)]
  exact integral_congr_ae (CausalPolicy.actionLogRatio_eq_llr P Q a h)

/-- The exact dual slack of a sampled action. On the active support the
slack vanishes by complementary slackness. -/
noncomputable def actionDualSlack (P : Kernel A Y) (Q : J → Kernel A Y)
    [IsMarkovKernel P] [∀ j, IsMarkovKernel (Q j)] (s : A → ℝ) (ν : J → ℝ) (a : A) : ℝ :=
  s a - ∑ j, ν j * actionExpectedLogRatio P (Q j) a

omit [Nonempty J] in
/-- The weighted stopped identity from the deficit lemma. This theorem
keeps the actual causal samples, action-dependent slack, and stopped
likelihoods under a common true law. -/
theorem stopped_causal_weighted_cost_identity (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) (Q : J → Kernel A Y)
    [IsMarkovKernel P] [∀ j, IsMarkovKernel (Q j)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : trace.HasCausalLaw μ policy P)
    {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hpredict : ∀ n, MeasurableSet[trace.historySigma n] {ω | n < τ ω})
    (s : A → ℝ) (ν : J → ℝ) (L : ℝ)
    (hmoment : ∀ j a, Integrable (CausalPolicy.actionLogRatio P (Q j) a) (P a)) :
    let S j ω := policy.logLikelihood P (Q j) (τ ω) (trace.atTime (τ ω) ω)
    let C := stoppedSum τ (fun n ω => s (trace.sampleAction policy n ω))
    let Δ := stoppedSum τ (fun n ω => actionDualSlack P Q s ν (trace.sampleAction policy n ω))
    (∀ j, Integrable (S j) μ) ∧ Integrable C μ ∧ Integrable Δ μ ∧
      (∫ ω, C ω ∂μ) - L * (∑ j, ν j) =
        (∫ ω, Δ ω ∂μ) + ∑ j, ν j * (∫ ω, S j ω - L ∂μ) := by
  dsimp only
  let S (j : J) (ω : Ω) := policy.logLikelihood P (Q j) (τ ω) (trace.atTime (τ ω) ω)
  let C := stoppedSum τ (fun n ω => s (trace.sampleAction policy n ω))
  let Δ := stoppedSum τ (fun n ω => actionDualSlack P Q s ν (trace.sampleAction policy n ω))
  let M j := stoppedSum τ (fun n ω =>
    actionExpectedLogRatio P (Q j) (trace.sampleAction policy n ω))
  have hC : Integrable C μ := integrable_stopped_action_cost trace policy P hμ hτ hτfinite hpredict s
  have hΔ : Integrable Δ μ :=
    integrable_stopped_action_cost trace policy P hμ hτ hτfinite hpredict (actionDualSlack P Q s ν)
  have hwald (j : J) : Integrable (S j) μ ∧ Integrable (M j) μ ∧
      (∫ ω, S j ω ∂μ) = ∫ ω, M j ω ∂μ := by
    have h := stopped_reward_of_integrable_kernel trace policy P hμ hτ hτfinite hpredict
      (CausalPolicy.actionLogRatio P (Q j)) (CausalPolicy.measurable_actionLogRatio P (Q j))
      (hmoment j)
    have heq : S j = stoppedSum τ (trace.sampledReward policy (CausalPolicy.actionLogRatio P (Q j))) :=
      funext fun ω => trace.logLikelihood_eq_sum policy P (Q j) (τ ω) ω
    rw [heq]
    exact h
  refine ⟨fun j => (hwald j).1, hC, hΔ, ?_⟩
  have hp (ω : Ω) : C ω = Δ ω + ∑ j, ν j * M j ω := by
    dsimp only [C, Δ, M, stoppedSum, actionDualSlack]
    rw [Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (τ ω))]
    ring
  have hM : Integrable (fun ω => ∑ j, ν j * M j ω) μ :=
    integrable_finsetSum _ fun j _ => (hwald j).2.1.const_mul _
  have hint : (∫ ω, C ω ∂μ) = (∫ ω, Δ ω ∂μ) +
      ∑ j, ν j * (∫ ω, S j ω ∂μ) := by
    simp_rw [hp]
    rw [integral_add hΔ hM, integral_finsetSum _ (fun j _ => (hwald j).2.1.const_mul _)]
    simp_rw [integral_const_mul, ← (hwald _).2.2]
  change (∫ ω, C ω ∂μ) - L * (∑ j, ν j) =
    (∫ ω, Δ ω ∂μ) + ∑ j, ν j * (∫ ω, S j ω - L ∂μ)
  rw [hint]
  simp_rw [integral_sub (hwald _).1 (integrable_const L)]
  simp only [integral_const, probReal_univ, one_smul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Switching cost from the initial action through all actions selected
before the stop. -/
noncomputable def stoppedSwitchCost (trace : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (a₀ : A) (w : A → A → ℝ) (τ : Ω → ℕ) : Ω → ℝ :=
  stoppedSum τ (fun n ω => w (if n = 0 then a₀ else trace.sampleAction policy (n - 1) ω)
    (trace.sampleAction policy n ω))

/-- Finite expected duration gives integrability of the total switching charge. -/
theorem integrable_stoppedSwitchCost (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (a₀ : A) (w : A → A → ℝ)
    {μ : Measure Ω} {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞) :
    Integrable (trace.stoppedSwitchCost policy a₀ w τ) μ := by
  let pair (n : ℕ) (ω : Ω) : A × A :=
    (if n = 0 then a₀ else trace.sampleAction policy (n - 1) ω, trace.sampleAction policy n ω)
  let c (p : A × A) := ‖w p.1 p.2‖ₑ
  let B := ∑ p, c p
  have hB : B ≠ ∞ := (ENNReal.sum_lt_top.mpr (fun p _ => by simp [c])).ne
  have hmeas (n : ℕ) : Measurable (pair n) := by
    dsimp only [pair]
    apply Measurable.prodMk _ (trace.measurable_sampleAction policy n)
    by_cases h : n = 0
    · simpa only [ite_eq_left h] using (measurable_const : Measurable (fun _ : Ω => a₀))
    · simpa only [ite_eq_right h] using (trace.measurable_sampleAction policy (n - 1))
  have hval (n : ℕ) : Measurable (fun ω => w (pair n ω).1 (pair n ω).2) :=
    (measurable_of_countable (Function.uncurry w)).comp (hmeas n)
  have hbound (n : ℕ) :
      (∫⁻ ω in {ω | n < τ ω}, ‖w (pair n ω).1 (pair n ω).2‖ₑ ∂μ) ≤ B * μ {ω | n < τ ω} := by
    calc
      _ ≤ ∫⁻ _ in {ω | n < τ ω}, B ∂μ := by
        apply lintegral_mono
        intro ω
        exact Finset.single_le_sum (f := c) (fun _ _ => bot_le) (Finset.mem_univ (pair n ω))
      _ = _ := by simp
  exact (integral_stoppedSum μ hτ hτfinite _ hval hB hbound).1

variable [DecidableEq A]

/-- The smallest slack outside the basic support. If the support includes
all actions, the outside-action contribution is zero. -/
noncomputable def outsideSlackFloor (δ : A → ℝ) (support : Finset A) : ℝ :=
  if h : (Finset.univ \ support).Nonempty then (Finset.univ \ support).inf' h δ else 0

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem outsideSlackFloor_le {δ : A → ℝ} {support : Finset A} {a : A}
    (ha : a ∉ support) : outsideSlackFloor δ support ≤ δ a := by
  have hm : a ∈ Finset.univ \ support := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
  have hn : (Finset.univ \ support).Nonempty := ⟨a, hm⟩
  simp only [outsideSlackFloor, dite_eq_left hn]
  exact Finset.inf'_le δ hm

/-- The outside-support sample count, with a real codomain for taking
the product with the dual slack. -/
noncomputable def stoppedOutsideCount (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (support : Finset A) (τ : Ω → ℕ) : Ω → ℝ :=
  stoppedSum τ (fun n ω => if trace.sampleAction policy n ω ∈ support then 0 else 1)

/-- The terminal lower bound for every reliable causal policy, including
its exact dual-weighted cost, its actual stopped outside count, and its
terminal canonical one-norm. The input `hD` is the value identity for the
optimal dual solution from the Chernoff program. The matrix `B` can be
the inverse transpose on the basic support, and the statement also holds
for any nonzero coordinate matrix with the same norm convention. -/
theorem stopped_causal_weighted_deficit (trace : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) (Q : J → Kernel A Y)
    [IsMarkovKernel P] [∀ j, IsMarkovKernel (Q j)]
    (hPQ : ∀ j a, P a ≪ Q j a) (hQP : ∀ j a, Q j a ≪ P a)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μQ : J → Measure Ω}
    (hμ : trace.HasCausalLaw μ policy P)
    (hμQ : ∀ j, trace.HasCausalLaw (μQ j) policy (Q j))
    {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hpredict : ∀ n, MeasurableSet[trace.historySigma n] {ω | n < τ ω})
    {E : Set Ω} (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n}))
    {α : ℝ} (hα : 0 < α) (hα' : α < Real.exp (-1))
    (herror : μ.real Eᶜ ≤ α) (hrival : ∀ j, (μQ j).real E ≤ α)
    (hmoment : ∀ j a, Integrable (CausalPolicy.actionLogRatio P (Q j) a) (P a))
    (s : A → ℝ) (support : Finset A) (ν : J → ℝ) (hν : ∀ j, 0 < ν j)
    {Dstar : ℝ} (hD : (∑ j, ν j) = 1 / Dstar)
    (hslack : ∀ a ∈ support, actionDualSlack P Q s ν a = 0)
    (B : support → J → ℝ) (hB : 0 < actionTimeOperatorNorm B)
    (a₀ : A) (w : A → A → ℝ) :
    let L := -Real.log α
    let S j ω := policy.logLikelihood P (Q j) (τ ω) (trace.atTime (τ ω) ω)
    let C := stoppedSum τ (fun n ω => s (trace.sampleAction policy n ω))
    let W := trace.stoppedSwitchCost policy a₀ w τ
    let Δ₀ := trace.stoppedOutsideCount policy support τ
    let δ := outsideSlackFloor (actionDualSlack P Q s ν) support
    let Θ ω := ∑ a, |∑ j, B a j * (L - S j ω)|
    (∫ ω, C ω + W ω ∂μ) - L / Dstar ≥
      (∫ ω, W ω + δ * Δ₀ ω + E.indicator
        (fun v => canonicalDeficitCoeff B ν * Θ v) ω ∂μ) - (1 + 3 * α * L) / Dstar := by
  dsimp only
  let L := -Real.log α
  let S (j : J) (ω : Ω) := policy.logLikelihood P (Q j) (τ ω) (trace.atTime (τ ω) ω)
  let C := stoppedSum τ (fun n ω => s (trace.sampleAction policy n ω))
  let W := trace.stoppedSwitchCost policy a₀ w τ
  let Δ₀ := trace.stoppedOutsideCount policy support τ
  let δ := outsideSlackFloor (actionDualSlack P Q s ν) support
  let Δ := stoppedSum τ (fun n ω => actionDualSlack P Q s ν (trace.sampleAction policy n ω))
  let Θ (ω : Ω) := ∑ a, |∑ j, B a j * (L - S j ω)|
  let c := canonicalDeficitCoeff B ν
  change (∫ ω, W ω + δ * Δ₀ ω + E.indicator (fun v => c * Θ v) ω ∂μ) -
    (1 + 3 * α * L) / Dstar ≤ (∫ ω, C ω + W ω ∂μ) - L / Dstar
  obtain ⟨hS, hC, hΔ, hexact⟩ := trace.stopped_causal_weighted_cost_identity policy P Q hμ
    hτ hτfinite hpredict s ν L hmoment
  have hR (j : J) : Integrable (fun ω => L - S j ω) μ := (integrable_const L).sub (hS j)
  have hW : Integrable W μ := integrable_stoppedSwitchCost trace policy a₀ w hτ hτfinite
  have hcount : Integrable Δ₀ μ :=
    integrable_stopped_action_cost trace policy P hμ hτ hτfinite hpredict
      (fun a => if a ∈ support then 0 else 1)
  have hcost (ω : Ω) : δ * Δ₀ ω ≤ Δ ω := by
    dsimp only [Δ₀, stoppedOutsideCount, stoppedSum, Δ]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    let j := trace.sampleAction policy n ω
    change δ * (if j ∈ support then 0 else 1) ≤ actionDualSlack P Q s ν j
    by_cases hj : j ∈ support
    · simp [hj, hslack j hj]
    · simpa only [ite_eq_right hj, mul_one] using
        outsideSlackFloor_le (δ := actionDualSlack P Q s ν) hj
  have hΔ0 := integral_mono (hcount.const_mul δ) hΔ hcost
  have hRival (j : J) : (∫ ω in E, |L - S j ω| ∂μ) - (1 + 3 * α * L) ≤
      ∫ ω, S j ω - L ∂μ :=
    trace.stopped_causal_llr_deficit policy P (Q j) (hPQ j) (hQP j) hμ (hμQ j)
      hτ hτfinite hpredict hE hα hα' herror (hrival j) (hmoment j)
  have hw := weighted_terminal_deficit μ E B hB ν hν L α S hR hRival
  have hEi : MeasurableSet E := by
    have h : E = ⋃ n, E ∩ {ω | τ ω = n} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨τ ω, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [h]
    exact MeasurableSet.iUnion fun n => trace.historySigma_le n _ (hE n)
  have hΘ : Integrable Θ μ := by
    apply integrable_finsetSum
    intro k _
    apply Integrable.abs
    exact integrable_finsetSum _ fun j _ => (hR j).const_mul _
  have hI : (∫ ω, W ω + δ * Δ₀ ω + E.indicator (fun v => c * Θ v) ω ∂μ) =
      (∫ ω, W ω ∂μ) + (∫ ω, δ * Δ₀ ω ∂μ) + c * (∫ ω in E, Θ ω ∂μ) := by
    rw [integral_add (f := fun ω => W ω + δ * Δ₀ ω)
      (hW.add (hcount.const_mul δ)) ((hΘ.const_mul c).indicator hEi)]
    rw [integral_add hW (hcount.const_mul δ), integral_indicator hEi]
    simp only [integral_const_mul]
  rw [hI, integral_add hC hW]
  have hnorm : canonicalDeficitCoeff B ν = c := rfl
  rw [hnorm, hD] at hw
  change (∫ ω, C ω ∂μ) - L * (∑ j, ν j) =
    (∫ ω, Δ ω ∂μ) + ∑ j, ν j * (∫ ω, S j ω - L ∂μ) at hexact
  rw [hD, mul_one_div] at hexact
  have he : (1 / Dstar) * (1 + 3 * α * L) = (1 + 3 * α * L) / Dstar := by
    rw [mul_comm, mul_one_div]
  rw [he] at hw
  change c * (∫ ω in E, Θ ω ∂μ) - (1 + 3 * α * L) / Dstar ≤
    ∑ j, ν j * (∫ ω, S j ω - L ∂μ) at hw
  change (∫ ω, δ * Δ₀ ω ∂μ) ≤ ∫ ω, Δ ω ∂μ at hΔ0
  change (∫ ω, W ω ∂μ) + (∫ ω, δ * Δ₀ ω ∂μ) + c * (∫ ω in E, Θ ω ∂μ) -
    (1 + 3 * α * L) / Dstar ≤ (∫ ω, C ω ∂μ) + (∫ ω, W ω ∂μ) - L / Dstar
  linarith only [hw, hexact, hΔ0]

/-- Lemma 2 in the strictly non-degenerate case, with the Chernoff benchmark
defined by its maximin expression over all rivals and the canonical matrix
given by (B D_{S,J}^{\mathsf T}=I). The primal and dual assumptions
are the complementary-slackness consequences of the basic support. -/
theorem stopped_causal_basic_support_deficit {H : Type*} [Fintype H] [Nonempty H] [Nonempty A]
    (trace : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (P : Kernel A Y) (Q : H → Kernel A Y) [IsMarkovKernel P]
    [∀ j, IsMarkovKernel (Q j)]
    (hPQ : ∀ j a, P a ≪ Q j a) (hQP : ∀ j a, Q j a ≪ P a)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μQ : H → Measure Ω}
    (hμ : trace.HasCausalLaw μ policy P)
    (hμQ : ∀ j, trace.HasCausalLaw (μQ j) policy (Q j))
    {τ : Ω → ℕ} (hτ : Measurable τ)
    (hτfinite : (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) ≠ ∞)
    (hpredict : ∀ n, MeasurableSet[trace.historySigma n] {ω | n < τ ω})
    {E : Set Ω} (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n}))
    {α : ℝ} (hα : 0 < α) (hα' : α < Real.exp (-1))
    (herror : μ.real Eᶜ ≤ α) (hrival : ∀ j, (μQ j).real E ≤ α)
    (hmoment : ∀ j a, Integrable (CausalPolicy.actionLogRatio P (Q j) a) (P a))
    (s : A → ℝ) (hs : ∀ a, 0 < s a) (support : Finset A) [Nonempty support]
    (active : Finset H) [Nonempty active] (x : A → ℝ)
    (ν : active → ℝ) (hν : ∀ j, 0 < ν j)
    (hx : DwellFeasible (fun a j => (klDiv (P a) (Q j a)).toReal) x)
    (hxzero : ∀ a ∉ support, x a = 0)
    (htight : ∀ j : active, ∑ a, (klDiv (P a) (Q j a)).toReal * x a = 1)
    (hdual : ∀ a, (∑ j : active, (klDiv (P a) (Q j a)).toReal * ν j) ≤ s a)
    (hslack : ∀ a ∈ support, ∑ j : active, (klDiv (P a) (Q j a)).toReal * ν j = s a)
    (B : support → active → ℝ)
    (hInv : ∀ a b : support, ∑ j : active, B a j * (klDiv (P b.val) (Q j b.val)).toReal =
      if a = b then 1 else 0)
    (a₀ : A) (w : A → A → ℝ) :
    let Dstar := sSup (chernoffRateSet (fun a j => (klDiv (P a) (Q j a)).toReal) s)
    let L := -Real.log α
    let S (j : active) ω := policy.logLikelihood P (Q j) (τ ω) (trace.atTime (τ ω) ω)
    let C := stoppedSum τ (fun n ω => s (trace.sampleAction policy n ω))
    let W := trace.stoppedSwitchCost policy a₀ w τ
    let Δ₀ := trace.stoppedOutsideCount policy support τ
    let δ := outsideSlackFloor (actionDualSlack P (fun j : active => Q j) s ν) support
    let Θ ω := ∑ a, |∑ j : active, B a j * (L - S j ω)|
    0 < canonicalDeficitCoeff B ν ∧
      (∫ ω, C ω + W ω ∂μ) - L / Dstar ≥
        (∫ ω, W ω + δ * Δ₀ ω + E.indicator
          (fun v => canonicalDeficitCoeff B ν * Θ v) ω ∂μ) - (1 + 3 * α * L) / Dstar := by
  dsimp only
  have hmax := chernoff_rate_of_active_support (fun a j => (klDiv (P a) (Q j a)).toReal)
    s hs support active x ν hν hx hxzero htight hdual hslack
  have hrate := hmax.csSup_eq
  have hrecip : (∑ j, ν j) =
      1 / sSup (chernoffRateSet (fun a j => (klDiv (P a) (Q j a)).toReal) s) := by
    rw [hrate, one_div_one_div]
  have hzero : ∀ a ∈ support, actionDualSlack P (fun j : active => Q j) s ν a = 0 := by
    intro a ha
    unfold actionDualSlack
    simp_rw [actionExpectedLogRatio_eq_klDiv P (Q _) a (hPQ _ a), mul_comm (ν _)]
    rw [hslack a ha, sub_self]
  have hB : 0 < actionTimeOperatorNorm B := by
    apply actionTimeOperatorNorm_pos_of_nonzero
    obtain ⟨a⟩ := (inferInstance : Nonempty support)
    by_contra! hz
    simpa [hz] using hInv a a
  have hcoef : 0 < canonicalDeficitCoeff B ν := by
    unfold canonicalDeficitCoeff
    apply div_pos _ hB
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ν
    rw [hj]
    exact hν j
  exact ⟨hcoef, trace.stopped_causal_weighted_deficit policy P (fun j : active => Q j)
    (fun j => hPQ j) (fun j => hQP j) hμ (fun j => hμQ j) hτ hτfinite hpredict hE hα hα'
    herror (fun j => hrival j) (fun j => hmoment j) s support ν hν hrecip hzero B hB a₀ w⟩

end CausalTrace

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
