import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.RdpLocalizationHilbert
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianTransportBias
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Joint coordinate and Hilbert-space representations of displacements
-/

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {ξ : Measure Ω}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

/-- The actual Euclidean displacement as an element of the common
source's real Hilbert space. -/
def coordinateDisplacementLp (f : Ω → Coordinates d)
    (hf : ∀ i, MemLp (fun x => f x i) 2 ξ) : Lp (EuclideanSpace ℝ (Fin d)) 2 ξ :=
  (MemLp.of_eval_piLp (f := fun x => WithLp.toLp 2 (f x)) hf).toLp _

private theorem coordinateDisplacementLp_ae (f : Ω → Coordinates d)
    (hf : ∀ i, MemLp (fun x => f x i) 2 ξ) :
    (fun x => coordinateDisplacementLp f hf x) =ᵐ[ξ] fun x => WithLp.toLp 2 (f x) :=
  MemLp.coeFn_toLp _

theorem coordinateDisplacementLp_inner (f g : Ω → Coordinates d)
    (hf : ∀ i, MemLp (fun x => f x i) 2 ξ)
    (hg : ∀ i, MemLp (fun x => g x i) 2 ξ) :
    ⟪coordinateDisplacementLp f hf, coordinateDisplacementLp g hg⟫_ℝ =
      ∫ x, ∑ i, f x i * g x i ∂ξ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coordinateDisplacementLp_ae f hf, coordinateDisplacementLp_ae g hg] with x h₁ h₂
  simp only [h₁,h₂,PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real]

theorem coordinateDisplacementLp_norm_sq (f : Ω → Coordinates d)
    (hf : ∀ i, MemLp (fun x => f x i) 2 ξ) :
    ‖coordinateDisplacementLp f hf‖^2 = ∫ x, squaredError (f x) 0 ∂ξ := by
  rw [← real_inner_self_eq_norm_sq, coordinateDisplacementLp_inner]
  simp only [squaredError, Pi.zero_apply, sub_zero, pow_two]

theorem coordinateDisplacementLp_sub (f g : Ω → Coordinates d)
    (hf : ∀ i, MemLp (fun x => f x i) 2 ξ) (hg : ∀ i, MemLp (fun x => g x i) 2 ξ) :
    coordinateDisplacementLp f hf - coordinateDisplacementLp g hg =
      coordinateDisplacementLp (fun x => f x-g x) (fun i => (hf i).sub (hg i)) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (coordinateDisplacementLp f hf) (coordinateDisplacementLp g hg),
    coordinateDisplacementLp_ae f hf, coordinateDisplacementLp_ae g hg,
    coordinateDisplacementLp_ae (fun x => f x-g x) (fun i => (hf i).sub (hg i))]
    with x h₁ h₂ h₃ h₄
  rw [h₁]
  change coordinateDisplacementLp f hf x - coordinateDisplacementLp g hg x = _
  rw [h₂,h₃,h₄]
  rfl

theorem coordinateDisplacementLp_smul (r : ℝ) (f : Ω → Coordinates d)
    (hf : ∀ i, MemLp (fun x => f x i) 2 ξ) :
    r • coordinateDisplacementLp f hf =
      coordinateDisplacementLp (fun x => r • f x) (fun i => (hf i).const_mul r) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul r (coordinateDisplacementLp f hf), coordinateDisplacementLp_ae f hf,
    coordinateDisplacementLp_ae (fun x => r • f x) (fun i => (hf i).const_mul r)]
    with x h₁ h₂ h₃
  rw [h₁]
  change r • coordinateDisplacementLp f hf x = _
  rw [h₂,h₃]
  rfl

/-- The Hilbert-space distance is the square root of the actual joint
quadratic cost of the two displacement fields. -/
theorem coordinateDisplacementLp_sub_norm_sq (f g : Ω → Coordinates d)
    (hf : ∀ i, MemLp (fun x => f x i) 2 ξ) (hg : ∀ i, MemLp (fun x => g x i) 2 ξ) :
    ‖coordinateDisplacementLp f hf - coordinateDisplacementLp g hg‖^2 =
      ∫ x, squaredError (f x) (g x) ∂ξ := by
  rw [coordinateDisplacementLp_sub, coordinateDisplacementLp_norm_sq]
  simp only [squaredError, Pi.zero_apply, sub_zero, Pi.sub_apply]

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
