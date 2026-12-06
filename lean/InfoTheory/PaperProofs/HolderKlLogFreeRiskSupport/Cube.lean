import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.FromCover
import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.CellRate
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

abbrev Ambient (d : ℕ) := Fin d → ℝ

def cube (d : ℕ) : Set (Ambient d) := Icc 0 1

abbrev UnitCube (d : ℕ) := ↥(cube d)

theorem isCompact_cube (d : ℕ) : IsCompact (cube d) := isCompact_Icc

theorem measurableSet_cube (d : ℕ) : MeasurableSet (cube d) := isClosed_Icc.measurableSet

noncomputable def cubeMeasure (d : ℕ) : Measure (UnitCube d) :=
  Measure.comap Subtype.val volume

instance cubeMeasure_isProbability (d : ℕ) : IsProbabilityMeasure (cubeMeasure d) := by
  constructor
  rw [cubeMeasure, (MeasurableEmbedding.subtype_coe (measurableSet_cube d)).comap_apply,
    Set.image_univ, Subtype.range_coe]
  simp [cube, Real.volume_Icc_pi]

/-- Top-order coordinate derivative, indexed by ordered tuples of coordinate
directions. Repeated indices are allowed. -/
noncomputable def coordinateDerivative {d : ℕ} (l : ℕ) (f : Ambient d → ℝ)
    (u : Fin l → Fin d) (x : Ambient d) : ℝ :=
  iteratedFDerivWithin ℝ l f (cube d) x (fun j => Pi.single (u j) 1)

/-- The seminorm bound is only on increments of top-order derivatives.
The formulation includes integer smoothness via α = 1. -/
def IsHolderDensity {d : ℕ} (l : ℕ) (α L : ℝ) (f : UnitCube d → ℝ) : Prop :=
  IsDensity (cubeMeasure d) f ∧ ∃ g : Ambient d → ℝ,
    (∀ x : UnitCube d, g x = f x) ∧ ContDiffOn ℝ l g (cube d) ∧
    ∀ u (x y : UnitCube d), |coordinateDerivative l g u x - coordinateDerivative l g u y| ≤
      L * ‖(x : Ambient d) - y‖ ^ α

def holderDensities (d l : ℕ) (α L : ℝ) : Set (UnitCube d → ℝ) :=
  {f | IsHolderDensity l α L f}

theorem continuous_holderDensity {d l : ℕ} {α L : ℝ} {f : UnitCube d → ℝ}
    (hf : IsHolderDensity l α L f) : Continuous f := by
  rcases hf.2 with ⟨g, hg, hC, _⟩
  rw [show f = g ∘ Subtype.val from funext fun x => (hg x).symm]
  exact continuousOn_iff_continuous_restrict.mp hC.continuousOn

theorem holderDensity_bounded_of_uniformEntropy {d l : ℕ} {α L a C : ℝ}
    (h : UniformEntropy (holderDensities d l α L) a C) :
    ∃ B : ℝ, ∀ f ∈ holderDensities d l α L, ∀ x, f x ≤ B := by
  letI : CompactSpace (UnitCube d) := isCompact_iff_compactSpace.mp (isCompact_cube d)
  obtain ⟨T, _, g, hg, _, hnet⟩ := h (1/2) (by norm_num) le_rfl
  have hb (i : Fin T) : ∃ B, ∀ x, g i x ≤ B := by
    have hcompact := isCompact_univ.image (continuous_holderDensity (hg i))
    obtain ⟨B,hB⟩ := hcompact.bddAbove
    exact ⟨B,fun x => hB (mem_image_of_mem _ (mem_univ x))⟩
  choose B hB using hb
  refine ⟨1/2 + ∑ i, max (B i) 0, ?_⟩
  intro f hf x
  obtain ⟨i,hi⟩ := hnet f hf
  have hdom := (abs_le.mp (hi x)).2
  have hs := Finset.single_le_sum (fun j _ => le_max_right (B j) 0)
    (Finset.mem_univ i)
  linarith only [hdom, hB i x, le_max_left (B i) 0, hs]

/-- Hölder upper risk with the uniform entropy bound as its geometric premise. -/
theorem holderRisk_of_uniformEntropy {d l : ℕ} {α L C : ℝ} (hd : 0 < d)
    (hα : 0 < α) (hCover : UniformEntropy (holderDensities d l α L) ((d : ℝ)/(l+α)) C)
    (n : ℕ) :
    minimaxForwardRisk (cubeMeasure d) (holderDensities d l α L) n ≤
      ENNReal.ofReal ((C * 2^((d : ℝ)/(l+α)) + 1/2) *
        ((n+1 : ℕ) : ℝ) ^ (-((l+α)/(l+α+d)))) := by
  obtain ⟨B,hB⟩ := holderDensity_bounded_of_uniformEntropy hCover
  have hs : 0 < (l : ℝ)+α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα
  have ha : 0 < (d : ℝ)/(l+α) := div_pos (Nat.cast_pos.mpr hd) hs
  have he : 1/(1+(d : ℝ)/(l+α)) = (l+α)/(l+α+d) := by
    field_simp
  simpa only [he] using minimaxRisk_of_uniformEntropy ha hCover (fun _ hf => hf.1) hB n

/-- Hölder pointwise redundancy with the uniform entropy bound as its geometric premise. -/
theorem holderRedundancy_of_uniformEntropy {d l : ℕ} {α L C : ℝ} (hd : 0 < d)
    (hα : 0 < α) (hCover : UniformEntropy (holderDensities d l α L) ((d : ℝ)/(l+α)) C)
    {N : ℕ} (hN : 0 < N) :
    ∃ Q : Word (UnitCube d) N → ℝ, IsDensity (iid (cubeMeasure d) N) Q ∧
      ∀ f ∈ holderDensities d l α L, ∀ w, likelihood f N w ≤
        Real.exp ((C * 2^((d : ℝ)/(l+α)) + 1/2) *
          (N : ℝ) ^ ((d : ℝ)/(l+α+d))) * Q w := by
  have hs : 0 < (l : ℝ)+α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα
  have ha : 0 < (d : ℝ)/(l+α) := div_pos (Nat.cast_pos.mpr hd) hs
  have he : ((d : ℝ)/(l+α))/(1+(d : ℝ)/(l+α)) = (d : ℝ)/(l+α+d) := by
    field_simp
  simpa only [he] using blockRedundancy_of_uniformEntropy (μ := cubeMeasure d) ha hCover (fun _ hf => hf.1) hN

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
