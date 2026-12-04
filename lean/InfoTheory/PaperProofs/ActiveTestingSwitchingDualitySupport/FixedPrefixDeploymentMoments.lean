module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeployment
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroStoppedMoments
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace CausalTrace

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A] [Fintype A]

/-- A deterministic observation cap gives a quadratic second-moment
bound on a stopped likelihood shortfall. Only the per-action second
moments and the actual causal law are used. -/
theorem capped_logLikelihood_shortfall_second
    (tr : CausalTrace Ω R Y) (p : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hLaw : tr.HasCausalLaw μ p P)
    (hZ : ∀ a, MemLp (CausalPolicy.actionLogRatio P Q a) 2 (P a))
    {v : ℝ} (hVar : ∀ a, (∫ y, (CausalPolicy.actionLogRatio P Q a y)^2 ∂P a) ≤ v)
    (τ : Ω → ℕ) (hτ : Measurable τ) (N : ℕ) (hN : ∀ ω, τ ω ≤ N) (ℓ : ℝ) :
    let r := fun ω => ℓ-p.logLikelihood P Q (τ ω) (tr.atTime (τ ω) ω)
    MemLp r 2 μ ∧ (∫ ω, (r ω)^2 ∂μ) ≤ 2*(ℓ^2+(N:ℝ)^2*v) := by
  let Z := CausalPolicy.actionLogRatio P Q
  let X := tr.sampledReward p Z
  let W (a : A) (y : Y) := (Z a y)^2
  let r := fun ω => ℓ-p.logLikelihood P Q (τ ω) (tr.atTime (τ ω) ω)
  have hZm : Measurable (Function.uncurry Z) := CausalPolicy.measurable_actionLogRatio P Q
  have hWm : Measurable (Function.uncurry W) := hZm.pow_const (2:ℕ)
  have hW (n : ℕ) : Integrable (fun ω => (X n ω)^2) μ ∧
      (∫ ω, (X n ω)^2 ∂μ) ≤ v := by
    obtain ⟨hInt,hCond⟩ := tr.condExp_sampledReward p P hLaw hWm (fun a => (hZ a).integrable_sq) n
    change Integrable (fun ω => (X n ω)^2) μ at hInt
    refine ⟨hInt,?_⟩
    let mean := tr.meanReward p P W n
    have hi : Integrable mean μ := (integrable_condExp : Integrable
      (μ[tr.sampledReward p W n | tr.historySigma n]) μ).congr hCond
    have he : (∫ ω, (X n ω)^2 ∂μ) = ∫ ω, mean ω ∂μ := by
      change (∫ ω, tr.sampledReward p W n ω ∂μ) = _
      rw [← integral_condExp (tr.historySigma_le n), integral_congr_ae hCond]
    rw [he]
    refine (integral_mono hi (integrable_const v) (fun ω => ?_)).trans_eq ?_
    · exact hVar (p.next n (tr.atTime n ω))
    · simp
  have hXm (n : ℕ) : Measurable (X n) :=
    hZm.comp ((((p.next_measurable n).comp measurable_fst).prodMk
      measurable_snd).comp (tr.measurable_atTime (n+1)))
  have hXLp (n : ℕ) : MemLp (X n) 2 μ :=
    (memLp_two_iff_integrable_sq (hXm n).aestronglyMeasurable).mpr (hW n).1
  let E (n : ℕ) := {ω | n < τ ω}
  let V (n : ℕ) := (E n).indicator (X n)
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const hτ
  have hLp (n : ℕ) : MemLp (V n) 2 μ := (hXLp n).indicator (hE n).nullMeasurableSet
  have hSum (ω : Ω) : r ω = ℓ-∑ n ∈ Finset.range N, V n ω := by
    dsimp only [r]
    rw [tr.logLikelihood_eq_sum p P Q]
    congr 1
    calc
      _ = ∑ n ∈ Finset.range (τ ω), V n ω := by
        apply Finset.sum_congr rfl
        intro n hn
        exact (Set.indicator_of_mem (show ω ∈ E n from Finset.mem_range.mp hn) _).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (hN ω))
        intro n _ hn
        exact Set.indicator_of_notMem (show ω ∉ E n from not_lt.mpr (Nat.le_of_not_gt
          (fun h => hn (Finset.mem_range.mpr h)))) _
  have hr : MemLp r 2 μ := ((memLp_const _).sub (memLp_finsetSum _ (fun n _ => hLp n))).ae_eq
    (ae_of_all _ fun ω => (hSum ω).symm)
  have hIntegral (n : ℕ) : Integrable (fun ω => (X n ω)^2) μ := (hW n).1
  let cap : ℝ := N
  have hPoint (ω : Ω) : (r ω)^2 ≤ 2*(ℓ^2 + cap*∑ n ∈ Finset.range N, (X n ω)^2) := by
    rw [hSum]
    have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun n => V n ω)
    have hSumSq : (∑ n ∈ Finset.range N, (V n ω)^2) ≤ ∑ n ∈ Finset.range N, (X n ω)^2 := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : ω ∈ E n
      · simp [V,hn]
      · simp [V,hn,sq_nonneg]
    rw [Finset.card_range] at hCS
    have hS := hCS.trans (mul_le_mul_of_nonneg_left hSumSq (Nat.cast_nonneg N))
    change (∑ n ∈ Finset.range N, V n ω)^2 ≤ cap*∑ n ∈ Finset.range N, (X n ω)^2 at hS
    nlinarith only [hS,sq_nonneg (ℓ+∑ n ∈ Finset.range N, V n ω)]
  have hi : Integrable (fun ω => ∑ n ∈ Finset.range N, (X n ω)^2) μ :=
    integrable_finsetSum _ (fun n _ => hIntegral n)
  refine ⟨hr, (integral_mono hr.integrable_sq
    (((integrable_const _).add (hi.const_mul cap)).const_mul 2) hPoint).trans ?_⟩
  rw [integral_const_mul]
  change 2*(∫ ω, ℓ^2+cap*∑ n ∈ Finset.range N, (X n ω)^2 ∂μ) ≤ _
  rw [integral_add (integrable_const _) (hi.const_mul cap),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_finsetSum _ (fun n _ => hIntegral n)]
  have hh : (∑ n ∈ Finset.range N, ∫ ω, (X n ω)^2 ∂μ) ≤ cap*v := by
    calc
      _ ≤ ∑ _ ∈ Finset.range N, v := Finset.sum_le_sum fun n _ => (hW n).2
      _ = _ := by simp [cap,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply add_le_add_right
  change cap * (∑ n ∈ Finset.range N, ∫ ω, (X n ω)^2 ∂μ) ≤ cap^2*v
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)

end CausalTrace

namespace FixedChernoffBasis

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

def launchResidual (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)
    (j : Rival i) (ω : LaunchOutcomes Y) : ℝ :=
  let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
  let tr := launchTrace (Y := Y)
  let τ := (p.stopped tr).time
  fixedPrefixThreshold H L -
    (p.policy (Measure.dirac PUnit.unit)).logLikelihood (M.law i) (M.law j.val) (τ ω) (tr.atTime (τ ω) ω)

/-- Uniform second moments of all actual capped terminal shortfalls
under the designated hypothesis. -/
theorem exists_launchResidual_second_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (start : B.support) (st : FixedPrefixDeploymentStages A)
      (q : ℝ≥0∞) (L : ℝ) (j : Rival i), 1 ≤ L →
      let μ := B.launchPrefixLaw start st q L i
      let r := B.launchResidual start st q L j
      MemLp r 2 μ ∧ (∫ ω, (r ω)^2 ∂μ) ≤ C^2*L^2 := by
  let v := ∑ b : A×Rival i, (∫ y, (B.deploymentGain b.1 b.2 y)^2 ∂M.law i b.1)
  let K := 2*(∑ a : B.support, B.count a.val)+2
  let c := 1+|Real.log (2*(Fintype.card H:ℝ))|
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => sq_nonneg _)
  have hK : 0 ≤ K := add_nonneg
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun a _ => (B.count_positive a.val a.property).le))
    zero_le_two
  have hc : 0 ≤ c := add_nonneg zero_le_one (abs_nonneg _)
  let C := Real.sqrt (2*(c^2+K^2*v))
  refine ⟨C,Real.sqrt_nonneg _,fun start st q L j hL => ?_⟩
  let p := B.fixedPrefixLaunchController (R := LaunchSeed) start st q L
  let tr := launchTrace (Y := Y)
  let d := p.stopped tr
  let μ := B.launchPrefixLaw start st q L i
  let seed : Measure LaunchSeed := Measure.dirac PUnit.unit
  have : IsProbabilityMeasure seed := by dsimp [seed]; infer_instance
  have hLp (a : A) : MemLp (CausalPolicy.actionLogRatio (M.law i) (M.law j.val) a) 2 (M.law i a) :=
    (memLp_congr_ae (CausalPolicy.actionLogRatio_eq_llr _ _ a (M.absolutelyContinuous i j.val a))).mpr
      (M.logRatioL2 i j.val a)
  have hVar (a : A) : (∫ y, (CausalPolicy.actionLogRatio (M.law i) (M.law j.val) a y)^2 ∂M.law i a) ≤ v :=
    Finset.single_le_sum
      (f := fun b : A×Rival i => ∫ y, (B.deploymentGain b.1 b.2 y)^2 ∂M.law i b.1)
      (fun b _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ (a,j))
  have hCap (ω : LaunchOutcomes Y) : d.time ω ≤ B.launchCap L :=
    (B.fixedPrefixLaunch start st q L).controller_stops_by_cap B.deploymentGain
      B.deploymentGain_measurable tr ω
  obtain ⟨hMem,hMoment⟩ := tr.capped_logLikelihood_shortfall_second (p.policy seed)
    (M.law i) (M.law j.val) (B.launchPrefixLaw_hasCausalLaw start st q L i) hLp hVar
    d.time d.measurable_time (B.launchCap L) hCap (fixedPrefixThreshold H L)
  refine ⟨hMem,hMoment.trans ?_⟩
  have hThr : |fixedPrefixThreshold H L| ≤ c*L := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (zero_le_one.trans hL)]
    change L+|Real.log (2*(Fintype.card H:ℝ))| ≤ (1+|Real.log (2*(Fintype.card H:ℝ))|)*L
    nlinarith only [mul_nonneg (abs_nonneg (Real.log (2*(Fintype.card H:ℝ)))) (sub_nonneg.mpr hL)]
  have hThrSq : fixedPrefixThreshold H L ^ 2 ≤ (c*L)^2 := by
    rw [← sq_abs (fixedPrefixThreshold H L)]
    exact pow_le_pow_left₀ (abs_nonneg _) hThr _
  have hCapSq : (B.launchCap L:ℝ)^2 ≤ (K*L)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (B.launchCap_le_linear L hL) _
  have hC : C^2 = 2*(c^2+K^2*v) := Real.sq_sqrt (by positivity)
  rw [hC]
  nlinarith only [hThrSq,mul_le_mul_of_nonneg_right hCapSq hv]

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
