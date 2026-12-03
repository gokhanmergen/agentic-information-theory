import InfoTheory.Solutions.LinearNetworkCodingGapSupport.MixedEncoder
import InfoTheory.Solutions.LinearNetworkCodingGapSupport.VectorLowerBound

/-! The network gap follows from fitting features over two selected fields and
complement-fitting features for at least one summand over each field. -/

namespace InfoTheory.Solutions.LinearNetworkCodingGapSupport

open InfoTheory.Problems.LinearNetworkCodingGap
open scoped BigOperators

/-- Dot-product features with diagonal one and zeros wherever the specified predicate holds. -/
def FitsWithZeros {I F : Type*} [CommRing F] (R : ℕ) (mustZero : I → I → Prop) : Prop :=
  ∃ (u : I → Fin R → F) (v : Fin R → I → F),
    (∀ i, ∑ l, u i l * v l i = 1) ∧
    (∀ i j, mustZero i j → ∑ l, u i l * v l j = 0)

private theorem component_rate_bound {I F : Type*} [Fintype I] [Field F] [Fintype F]
    {R N k t : ℕ} (hcard : Fintype.card I = N) (hN : 0 < N) (ht : 0 < t)
    (side : I → I → Bool) (fit : FitsWithZeros (F := F) R (fun i j => side i j = true))
    (e : (I → Fin k → F) →ₗ[F] (Fin t → F)) (he : DecodesOn side e) :
    (k : ℝ) / (t : ℝ) ≤ (R : ℝ) / (N : ℝ) := by
  obtain ⟨u, v, hdiag, hzero⟩ := fit
  have hcross := vector_lower_bound_on side e he u v hdiag hzero
  rw [hcard, Fintype.card_fin] at hcross
  apply (div_le_div_iff₀ (by exact_mod_cast ht) (by exact_mod_cast hN)).mpr
  rw [mul_comm (k : ℝ) (N : ℝ)]
  exact_mod_cast hcross

theorem mixed_capacity_gap {I J : Type} [Fintype I] [Fintype J] {n R N : ℕ}
    (index : Fin n ≃ I ⊕ J) (i : Fin n) (left : I → I → Bool) (right : J → J → Bool)
    (hI : Fintype.card I = N) (hJ : Fintype.card J = N) (hN : 0 < N) (hR : 0 < R)
    (fit₂ : FitsWithZeros (F := ZMod 2) R (fun a b => a ≠ b ∧ left a b = false))
    (fit₃ : FitsWithZeros (F := ZMod 3) R (fun a b => a ≠ b ∧ right a b = false))
    (wrong : ∀ (F : Type) [Field F] [Fintype F],
      FitsWithZeros (F := F) R (fun a b => left a b = true) ∨
      FitsWithZeros (F := F) R (fun a b => right a b = true)) :
    1 / ((3 * R : ℕ) : ℝ) ≤ dagNonlinearCapacity (bottleneck (mixedSide index left right)) ∧
      dagLinearCapacity (bottleneck (mixedSide index left right)) ≤ (R : ℝ) / (N : ℝ) := by
  constructor
  · obtain ⟨u₂, v₂, hd₂, hz₂⟩ := fit₂
    obtain ⟨u₃, v₃, hd₃, hz₃⟩ := fit₃
    have h := mixed_nonlinear_capacity_lower index i left right u₂ v₂ u₃ v₃ hd₂
      (fun a b hn hb => hz₂ a b ⟨hn, hb⟩) hd₃ (fun a b hn hb => hz₃ a b ⟨hn, hb⟩)
      (by omega)
    have heq : R + 2 * R = 3 * R := by omega
    simpa only [heq] using h
  · apply mixed_linear_capacity_upper
    intro F _ _ t k ht
    rcases wrong F with h | h
    · exact Or.inl (component_rate_bound hI hN ht left h)
    · exact Or.inr (component_rate_bound hJ hN ht right h)

#print axioms mixed_capacity_gap

end InfoTheory.Solutions.LinearNetworkCodingGapSupport
