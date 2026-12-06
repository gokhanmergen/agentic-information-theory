import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PotentialTree
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Conservation

/-!
# Operational reduction for the fixed-kernel question

A power bound for the mean potential of the exact tensor bit-channels is
sufficient. The reduction proves entropy conservation, the information-set
selection, and the plain successive-cancellation guarantee with fixed
zero-frozen bits.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

/-- A statement-level sufficient condition. The same witness kernel is
used in the moment bound at every depth, and the decoder in the conclusion
is precisely the frozen `scDecoder`. -/
theorem statement_of_fixed_tensor_potential
    (h : ∀ p ε : ℝ, (hp₀ : 0 < p) → (hp₁ : p < 1 / 2) → 0 < ε →
      ∃ (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (α : ℝ),
        IsInvertibleKernel ℓ G ∧ 0 ≤ α ∧ ∀ m : ℕ, 1 ≤ m →
          let H := polarBitEntropy (m := m) (show 0 < ℓ by omega) G p hp₀.le (by linarith)
          let N := ((ℓ ^ m : ℕ) : ℝ)
          (∑ t, entropyPotential α (H t)) / N ≤ N ^ (-(α + 1 / (2 + ε)))) :
    Statement := by
  intro p ε η hp₀ hp₁ hε hη hη₁
  obtain ⟨ℓ, hℓ, G, α, hG, hα, hmom⟩ := h p ε hp₀ hp₁ hε
  have hb : 0 < ℓ := by omega
  have hp : p ≤ 1 := by linarith
  have hProfile (m : ℕ) (hm : 1 ≤ m) :
      let H := polarBitEntropy (m := m) hb G p hp₀.le hp
      let N := ((ℓ ^ m : ℕ) : ℝ)
      1 - binaryEntropy p ≤ (∑ i, (1 - H i)) / N ∧
        (∑ i, entropyPotential α (H i)) / N ≤ N ^ (-(α + 1 / (2 + ε))) := by
    refine ⟨?_, hmom m hm⟩
    have hN : (0 : ℝ) < ((ℓ ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos hb m
    apply (le_div_iff₀ hN).2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, frozen_bitEntropy_conservation hb G hG p hp₀.le hp]
    ring_nf
    rfl
  obtain ⟨c, hc, hcode⟩ := frozen_polarScaling_of_entropyPotential p ε η hp₀ hp₁ hε hη hη₁
    ℓ hℓ G α hα hProfile
  exact ⟨ℓ, hℓ, G, c, 1, hG, hc, hcode⟩

/-- A uniform one-step contraction suffices once the child entropy tree
has been identified with the exact frozen likelihoods. The identification
uses the frozen lexicographic index at every depth. -/
theorem statement_of_one_step_contraction
    (h : ∀ p ε : ℝ, (hp₀ : 0 < p) → (hp₁ : p < 1 / 2) → 0 < ε →
      ∃ (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (α : ℝ)
        (S : Type*) (child : S → Fin ℓ → S) (H : S → ℝ) (root : S),
        IsInvertibleKernel ℓ G ∧ 0 ≤ α ∧ entropyPotential α (H root) ≤ 1 ∧
          (∀ s, ∑ i, entropyPotential α (H (child s i)) ≤
            (ℓ : ℝ) ^ (1 - (α + 1 / (2 + ε))) * entropyPotential α (H s)) ∧
          ∀ (m : ℕ), 1 ≤ m → ∀ t : Fin (ℓ ^ m),
            polarBitEntropy (show 0 < ℓ by omega) G p hp₀.le (by linarith) t =
              H (descend child m root (polarIdx ℓ m (show 0 < ℓ by omega) t))) :
    Statement := by
  apply statement_of_fixed_tensor_potential
  intro p ε hp₀ hp₁ hε
  obtain ⟨ℓ, hℓ, G, α, S, child, H, root, hG, hα, hroot, hchild, heq⟩ := h p ε hp₀ hp₁ hε
  refine ⟨ℓ, hℓ, G, α, hG, hα, fun m hm => ?_⟩
  letI : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  dsimp only
  simp_rw [heq m hm, ← polarIndexEquiv_apply]
  rw [(polarIndexEquiv ℓ m (by omega)).sum_comp
    (fun i => entropyPotential α (H (descend child m root i)))]
  have hstep : ∀ s, ∑ i, entropyPotential α (H (child s i)) ≤
      (Fintype.card (Fin ℓ) : ℝ) ^ (1 - (α + 1 / (2 + ε))) * entropyPotential α (H s) := by
    simpa only [Fintype.card_fin] using hchild
  simpa only [Fintype.card_fin, Nat.cast_pow] using
    descend_mean_le_of_child_contraction child (fun s => entropyPotential α (H s))
      (α + 1 / (2 + ε)) hstep m root hroot

run_cmd do
  for decl in [``statement_of_fixed_tensor_potential, ``statement_of_one_step_contraction] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
