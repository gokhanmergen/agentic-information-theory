import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianClippedGrid
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianFiniteChannelKL
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianQuantizedLimit
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.FiniteWitness

/-!
# The actual clipped Gaussian finite-alphabet witness

The source law is the coordinatewise pushforward of the scalar Gaussian
pair. The test channel quantizes independent shifted Gaussian noise,
and the decoder is the specified deterministic grid map.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open InfoTheory.Problems.CascadeRateDistortionSideInfo
open scoped NNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- The alphabet of the grid with (M) positive spacings on each side. -/
abbrev CascadeGridAlphabet (M : ℕ) := Fin (2*M+1)

/-- The finite source law used in the analytical Gaussian pullback. -/
noncomputable def cascadeGaussianGridSource (Δ : ℝ) (M : ℕ) :
    ProbDist (CascadeGridAlphabet M × CascadeGridAlphabet M) :=
  let q := cascadeClippedGrid Δ M
  let f := fun z : ℝ × ℝ => (q z.1,q z.2)
  let hq := cascade_clipped_grid_measurable Δ M
  let hf : Measurable f := (hq.comp measurable_fst).prodMk (hq.comp measurable_snd)
  letI : IsProbabilityMeasure ((cascadeGaussianScalarSource 1).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  cascadeFiniteLaw ((cascadeGaussianScalarSource 1).map f)

/-- The source PMF and the measured coordinatewise quantization agree. -/
theorem cascade_gaussian_grid_source_law (Δ : ℝ) (M : ℕ) :
    InfoTheory.Bridge.toMeasure (cascadeGaussianGridSource Δ M) =
      (cascadeGaussianScalarSource 1).map
        (fun z => (cascadeClippedGrid Δ M z.1,cascadeClippedGrid Δ M z.2)) :=
  cascade_toMeasure_finiteLaw _

/-- The actual auxiliary law conditioned on the quantized source, with
independent Gaussian noise of variance (1/2). -/
noncomputable def cascadeGaussianGridAuxiliary (Δ : ℝ) (M : ℕ) (δ : ℝ) (K : ℕ)
    (x : CascadeGridAlphabet M) : ProbDist (CascadeGridAlphabet K) :=
  cascadeGaussianQuantizedOutput (cascadeClippedGrid δ K) (cascade_clipped_grid_measurable δ K)
    (cascadeGridValue Δ M x) (1/2 : ℝ≥0)

/-- Real linear combining with coefficients (1/2) and (1/4), followed
by quantization on the original source grid. -/
noncomputable def cascadeGaussianGridReconstruction (Δ : ℝ) (M : ℕ) (δ : ℝ) (K : ℕ)
    (u : CascadeGridAlphabet K) (y : CascadeGridAlphabet M) : CascadeGridAlphabet M :=
  cascadeClippedGrid Δ M ((1/2 : ℝ)*cascadeGridValue δ K u + (1/4 : ℝ)*cascadeGridValue Δ M y)

/-- The joint PMF of the finite witness in source, observation, auxiliary,
reconstruction order. -/
noncomputable def cascadeGaussianGridTestLaw (Δ : ℝ) (M : ℕ) (δ : ℝ) (K : ℕ) :=
  witnessDist (cascadeGaussianGridSource Δ M) (cascadeGaussianGridAuxiliary Δ M δ K)
    (cascadeGaussianGridReconstruction Δ M δ K)

/-- Exact distortion level and mutual-information coordinates of the
finite test channel. -/
noncomputable def cascadeGaussianGridWitnessPoint (Δ : ℝ) (M : ℕ) (δ : ℝ) (K : ℕ) :
    (ℝ × ℝ) × ℝ :=
  let P := cascadeGaussianGridTestLaw Δ M δ K
  let val := cascadeGridValue Δ M
  ((condMutualInfo (P.map (fun t => (t.1,t.2.2.1,t.2.1))),
    mutualInfo (P.map (fun t => ((t.1,t.2.1),t.2.2.2)))),
    ∑ t, P.pmf t * (val t.1-val t.2.2.2)^2)

/-- The outer-region membership clause of manuscript Theorem 3 for its
actual Gaussian quantizers and deterministic grid reconstruction. -/
theorem cascade_gaussian_grid_witness_in_outer (Δ : ℝ) (M : ℕ) (δ : ℝ) (K : ℕ) :
    let W := cascadeGaussianGridWitnessPoint Δ M δ K
    W.1 ∈ cascadeOuterBound (cascadeGaussianGridSource Δ M)
      (cascadeRealSquaredDistortion (cascadeGridValue Δ M) (cascadeGridValue Δ M)) W.2 :=
  finite_witness_in_outer _ (by omega) _ _ _

end InfoTheory.PaperProofs.CascadeRateDistortion
