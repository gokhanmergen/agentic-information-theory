import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The perpendicular part of a strongly differentiable Stinespring isometry. -/

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Strong differentiation of the isometry identity. The output Hilbert
space can be infinite-dimensional. -/
theorem stinespring_tangent_skew (V : ℝ → E →L[ℂ] F) (W : E →L[ℂ] F) (ω : ℝ)
    (hV : ∀ t, (V t)† ∘L V t = .id ℂ E)
    (hW : ∀ x, HasDerivAt (fun t => V t x) (W x) ω) :
    (V ω)† ∘L W + W† ∘L V ω = 0 := by
  ext y
  apply ext_inner_left ℂ
  intro x
  have hconst (t : ℝ) : ⟪V t x, V t y⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [← adjoint_inner_right]
    change ⟪x, ((V t)† ∘L V t) y⟫_ℂ = _
    rw [hV]
    rfl
  have hd := HasDerivAt.inner ℂ (hW x) (hW y)
  simp_rw [hconst] at hd
  have hz := hd.unique (hasDerivAt_const ω ⟪x, y⟫_ℂ)
  change ⟪x, (adjoint (V ω)) (W y) + (adjoint W) (V ω y)⟫_ℂ = ⟪x, 0⟫_ℂ
  rw [inner_add_right, adjoint_inner_right, adjoint_inner_right, inner_zero_right]
  exact hz

/-- The Hermitian connection and the perpendicular tangent have the Gram
identity used in the adaptive Stinespring bound. -/
theorem stinespring_tangent_split (V W : E →L[ℂ] F)
    (hV : V† ∘L V = .id ℂ E) (hW : V† ∘L W + W† ∘L V = 0) :
    let β := Complex.I • (W† ∘L V)
    let Wperp := W - V ∘L (Complex.I • β)
    IsSelfAdjoint β ∧
      W = V ∘L (Complex.I • β) + Wperp ∧
      V† ∘L Wperp = 0 ∧
      Wperp† ∘L Wperp = W† ∘L W - β ∘L β ∧
      (W† ∘L W - β ∘L β).IsPositive := by
  dsimp only
  let β := Complex.I • (W† ∘L V)
  let Wperp := W - V ∘L (Complex.I • β)
  change IsSelfAdjoint β ∧ W = V ∘L (Complex.I • β) + Wperp ∧
    V† ∘L Wperp = 0 ∧ Wperp† ∘L Wperp = W† ∘L W - β ∘L β ∧
    (W† ∘L W - β ∘L β).IsPositive
  have hskew : V† ∘L W = -(W† ∘L V) := eq_neg_of_add_eq_zero_left hW
  have hiβ : Complex.I • β = V† ∘L W := by
    dsimp [β]
    rw [smul_smul, ← pow_two, Complex.I_sq, neg_one_smul, hskew]
  have hβ : β† = β := by
    unfold β
    rw [map_smulₛₗ, adjoint_comp, adjoint_adjoint, Complex.conj_I, hskew,
      neg_smul, smul_neg, neg_neg]
  have hperp : V† ∘L Wperp = 0 := by
    dsimp [Wperp]
    rw [comp_sub, ← comp_assoc, hV, id_comp, hiβ, sub_self]
  have hw : W = V ∘L (Complex.I • β) + Wperp := by
    dsimp [Wperp]
    abel
  have ht : (Complex.I • β)† ∘L (Complex.I • β) = β ∘L β := by
    rw [map_smulₛₗ, Complex.conj_I, hβ, smul_comp, comp_smul, smul_smul,
      neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_smul]
  have hperp' : Wperp† ∘L V = 0 := by
    simpa only [adjoint_comp, adjoint_adjoint, map_zero]
      using congrArg (fun A : E →L[ℂ] E => A†) hperp
  let T := Complex.I • β
  have hPP : (V ∘L T)† ∘L (V ∘L T) = β ∘L β := by
    rw [adjoint_comp, comp_assoc, ← comp_assoc (V†) V T, hV, id_comp]
    exact ht
  have hPT : (V ∘L T)† ∘L Wperp = 0 := by
    rw [adjoint_comp, comp_assoc, hperp, comp_zero]
  have hTP : Wperp† ∘L (V ∘L T) = 0 := by
    rw [← comp_assoc, hperp', zero_comp]
  have hgram : W† ∘L W = β ∘L β + Wperp† ∘L Wperp := by
    calc
      _ = (V ∘L T + Wperp)† ∘L (V ∘L T + Wperp) :=
        congrArg (fun A : E →L[ℂ] F => A† ∘L A) hw
      _ = _ := by rw [map_add, add_comp, comp_add, comp_add, hPP, hPT, hTP, add_zero, zero_add]
  have hsub : Wperp† ∘L Wperp = W† ∘L W - β ∘L β := by
    rw [hgram, add_sub_cancel_left]
  exact ⟨isSelfAdjoint_iff'.mpr hβ, hw, hperp, hsub,
    hsub ▸ isPositive_adjoint_comp_self Wperp⟩

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
