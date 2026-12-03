import InfoTheory.Solutions.LinearNetworkCodingGapSupport.MixedGap
import InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection
import Mathlib.Algebra.CharP.Lemmas

/-! Shared fitting features for the mixed-characteristic modular-intersection construction. -/

namespace InfoTheory.Solutions.LinearNetworkCodingGapSupport

open ModularIntersection
open scoped BigOperators

noncomputable def modularSide {m k : ℕ} (P : ℕ) : Vertex m k → Vertex m k → Bool := by
  classical
  exact fun i j => decide (Adj P i j)

private theorem modularSide_true {m k P : ℕ} {i j : Vertex m k} :
    modularSide P i j = true ↔ Adj P i j := by
  classical
  simp [modularSide]

private theorem modularSide_false {m k P : ℕ} {i j : Vertex m k} :
    modularSide P i j = false ↔ ¬ Adj P i j := by
  classical
  simp [modularSide]

private theorem kernelFits {F : Type*} [Field F] {m k d : ℕ}
    (w : Fin (d + 1) → F) (mustZero : Vertex m k → Vertex m k → Prop)
    (hdiag : ∀ i : Vertex m k, binomialKernel w i i = 1)
    (hzero : ∀ i j : Vertex m k, mustZero i j → binomialKernel w i j = 0) :
    FitsWithZeros (F := F) (Fintype.card (Feature m d)) mustZero := by
  obtain ⟨u, v, huv⟩ := fin_factor (m := m) (k := k) w
  let e := vertexEquiv m k
  have hdot (i j : Vertex m k) : ∑ l, u (e i) l * v l (e j) = binomialKernel w i j := by
    simpa only [e, Equiv.symm_apply_apply] using (huv (e i) (e j)).symm
  exact ⟨fun i => u (e i), fun l j => v l (e j), fun i => (hdot i i).trans (hdiag i),
    fun i j hij => (hdot i j).trans (hzero i j hij)⟩

theorem modularSide_irrefl {m k P : ℕ} (i : Vertex m k) :
    modularSide P i i = false :=
  modularSide_false.mpr (fun h => h.1 rfl)

/-- The two selected fields give fitting features for their respective components.
Every finite field also gives complement-fitting features for at least one component. -/
theorem square_mixed_features {m a : ℕ} (ha : 0 < a) :
    let k := a ^ 2
    let R := Fintype.card (Feature m (3 * a))
    ∃ P₂ P₃ : ℕ,
      FitsWithZeros (F := ZMod 2) R
        (fun i j : Vertex m k => i ≠ j ∧ modularSide P₂ i j = false) ∧
      FitsWithZeros (F := ZMod 3) R
        (fun i j : Vertex m k => i ≠ j ∧ modularSide P₃ i j = false) ∧
      (∀ (F : Type) [Field F] [Fintype F],
        FitsWithZeros (F := F) R (fun i j : Vertex m k => modularSide P₂ i j = true) ∨
        FitsWithZeros (F := F) R (fun i j : Vertex m k => modularSide P₃ i j = true)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P₂, ⟨w₂, hd₂, hz₂⟩, other₂⟩ :=
    square_weights (m := m) (a := a) (p := 2) (by decide) ha
  obtain ⟨P₃, ⟨w₃, hd₃, hz₃⟩, other₃⟩ :=
    square_weights (m := m) (a := a) (p := 3) (by decide) ha
  refine ⟨P₂, P₃, kernelFits w₂ _ hd₂ (fun i j h => hz₂ i j h.1 (modularSide_false.mp h.2)),
    kernelFits w₃ _ hd₃ (fun i j h => hz₃ i j h.1 (modularSide_false.mp h.2)), ?_⟩
  intro F _ _
  let _ : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
  by_cases hp : 2 = ringChar F
  · right
    have hq : 3 ≠ ringChar F := by omega
    obtain ⟨w, hd, hz⟩ := other₃ F (ringChar F) hq
    exact kernelFits w _ hd (fun i j h => hz i j (modularSide_true.mp h))
  · left
    obtain ⟨w, hd, hz⟩ := other₂ F (ringChar F) hp
    exact kernelFits w _ hd (fun i j h => hz i j (modularSide_true.mp h))

end InfoTheory.Solutions.LinearNetworkCodingGapSupport
