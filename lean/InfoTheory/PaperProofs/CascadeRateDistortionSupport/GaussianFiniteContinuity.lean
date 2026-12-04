import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianFiniteChannelKL
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureInformation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Limits of measured finite probability laws

Almost-sure eventual equality implies convergence of every atom.
Entropy, mutual information, and distortion are continuous in these
atom masses.
-/

open MeasureTheory MeasureTheory.Measure Filter
open InfoTheory.Bridge
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- Convergence of each mass is preserved under a finite pushforward. -/
theorem cascade_pmf_map_tendsto {ι A B : Type*} [Fintype A] [Fintype B] {l : Filter ι}
    (P : ι → ProbDist A) (Q : ProbDist A) (f : A → B)
    (h : ∀ a, Tendsto (fun i => (P i).pmf a) l (𝓝 (Q.pmf a))) (b : B) :
    Tendsto (fun i => ((P i).map f).pmf b) l (𝓝 ((Q.map f).pmf b)) := by
  classical
  simp only [map_pmf_apply]
  refine tendsto_finsetSum _ fun a _ => ?_
  by_cases ha : f a = b
  · simp only [ha,if_true]
    exact h a
  · simp only [ha,if_false]
    exact tendsto_const_nhds

/-- Entropy is continuous on the finite probability simplex, including
its zero-mass faces. -/
theorem cascade_entropy_pmf_tendsto {ι A : Type*} [Fintype A] {l : Filter ι}
    (P : ι → ProbDist A) (Q : ProbDist A)
    (h : ∀ a, Tendsto (fun i => (P i).pmf a) l (𝓝 (Q.pmf a))) :
    Tendsto (fun i => shannonEntropy (P i)) l (𝓝 (shannonEntropy Q)) := by
  have hTerm (p : ℝ) (hp : 0 ≤ p) : negPLogP p = Real.negMulLog p/Real.log 2 := by
    rcases hp.eq_or_lt with h₀ | h₀
    · simp [← h₀,negPLogP,Real.negMulLog]
    · simp only [negPLogP,if_neg h₀.not_ge,log2,Real.negMulLog]
      ring
  simp only [shannonEntropy,hTerm _ (ProbDist.nonneg _ _)]
  refine tendsto_finsetSum _ fun a _ => ?_
  exact ((Real.continuous_negMulLog.continuousAt.tendsto).comp (h a)).div_const _

set_option maxHeartbeats 800000 in
/-- Finite mutual information is continuous in joint atom masses. -/
theorem cascade_mutualInfo_pmf_tendsto {ι A B : Type*} [Fintype A] [Fintype B] {l : Filter ι}
    (P : ι → ProbDist (A × B)) (Q : ProbDist (A × B))
    (h : ∀ z, Tendsto (fun i => (P i).pmf z) l (𝓝 (Q.pmf z))) :
    Tendsto (fun i => mutualInfo (P i)) l (𝓝 (mutualInfo Q)) := by
  simp only [mutualInfo,← project_fst,← project_snd]
  exact ((cascade_entropy_pmf_tendsto _ _ (cascade_pmf_map_tendsto P Q Prod.fst h)).add
    (cascade_entropy_pmf_tendsto _ _ (cascade_pmf_map_tendsto P Q Prod.snd h))).sub
    (cascade_entropy_pmf_tendsto P Q h)

/-- If finite-valued measurable functions eventually agree almost
surely, their pushforward masses converge. -/
theorem cascade_finite_law_tendsto_of_eventually_eq {ι Ω A : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : ι → Ω → A) (f : Ω → A) (hF : ∀ i, Measurable (F i)) (hf : Measurable f)
    (hae : ∀ᵐ z ∂μ, ∀ᶠ i in l, F i z = f z) (a : A) :
    Tendsto (fun i => ((μ.map (F i)) {a}).toReal) l (𝓝 (((μ.map f) {a}).toReal)) := by
  classical
  let I : A → ℝ := Set.indicator {a} (fun _ => 1)
  have hI : Measurable I := measurable_const.indicator (measurableSet_singleton _)
  have hInt (g : Ω → A) (hg : Measurable g) :
      ((μ.map g) {a}).toReal = ∫ z, I (g z) ∂μ := by
    rw [← integral_map hg.aemeasurable hI.aestronglyMeasurable,
      integral_indicator (measurableSet_singleton a),setIntegral_const,smul_eq_mul,mul_one]
    rfl
  simp_rw [hInt _ (hF _)]
  rw [hInt f hf]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Filter.Eventually.of_forall fun i => (hI.comp (hF i)).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · exact Filter.Eventually.of_forall fun i => Filter.Eventually.of_forall fun z => by
      by_cases hz : F i z = a <;> simp [I,hz]
  · filter_upwards [hae] with z hz
    refine tendsto_const_nhds.congr' ?_
    exact hz.mono fun i hi => congrArg I hi.symm

end InfoTheory.PaperProofs.CascadeRateDistortion
