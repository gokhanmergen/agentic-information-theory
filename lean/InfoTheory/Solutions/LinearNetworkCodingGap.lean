import InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection
import InfoTheory.Solutions.LinearNetworkCodingGapSupport.MixedGap
import InfoTheory.Solutions.LinearNetworkCodingGapSupport.Growth
import Mathlib.Algebra.CharP.Lemmas

open scoped BigOperators

namespace InfoTheory.Solutions.LinearNetworkCodingGap

open InfoTheory.Problems.LinearNetworkCodingGap
open InfoTheory.Solutions.LinearNetworkCodingGapSupport
open ModularIntersection

private noncomputable def modularSide {m k : ℕ} (P : ℕ) : Vertex m k → Vertex m k → Bool := by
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

/-- Simple unit-edge DAGs attain a nonlinear/vector-linear separation
    of exponent arbitrarily close to one, uniformly over all finite fields. -/
theorem proof : Statement := by
  classical
  intro ε hε V₀
  obtain ⟨a, ha, hgrow⟩ := InfoTheory.Solutions.LinearNetworkCodingGapSupport.growth ε hε V₀
  let k := a ^ 2
  let m := k ^ 2
  let D := 3 * a
  let N := m.choose k
  let R := Fintype.card (Feature m D)
  let n := 2 * N
  let V := 4 * N + 2
  change V₀ ≤ V ∧ 0 < V ∧ _ at hgrow
  obtain ⟨hV₀, hV, hgap⟩ := hgrow
  have ha' : 0 < a := by omega
  have hm : 0 < m := by dsimp [m, k]; positivity
  have hN : 0 < N := by
    apply Nat.choose_pos
    simpa only [m, pow_two] using Nat.le_mul_self k
  have hn : 0 < n := by dsimp [n]; omega
  have hR : 0 < R := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨⟨0, by omega⟩, ⟨∅, by simp⟩⟩⟩
  have hbudget : R ≤ (D + 1) * m ^ D := card_feature_le hm
  let e : Fin n ≃ Vertex m k ⊕ Vertex m k :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sum, card_vertex]
      dsimp [n, N]
      omega)).symm
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P₂, ⟨w₂, hd₂, hz₂⟩, other₂⟩ :=
    square_weights (m := m) (a := a) (p := 2) (by decide) ha'
  obtain ⟨P₃, ⟨w₃, hd₃, hz₃⟩, other₃⟩ :=
    square_weights (m := m) (a := a) (p := 3) (by decide) ha'
  let net := bottleneck (mixedSide e (modularSide P₂) (modularSide P₃))
  have hfit₂ : FitsWithZeros (F := ZMod 2) R
      (fun i j : Vertex m k => i ≠ j ∧ modularSide P₂ i j = false) :=
    kernelFits w₂ _ hd₂ (fun i j h => hz₂ i j h.1 (modularSide_false.mp h.2))
  have hfit₃ : FitsWithZeros (F := ZMod 3) R
      (fun i j : Vertex m k => i ≠ j ∧ modularSide P₃ i j = false) :=
    kernelFits w₃ _ hd₃ (fun i j h => hz₃ i j h.1 (modularSide_false.mp h.2))
  have hcard : Fintype.card (Vertex m k) = N := card_vertex m k
  obtain ⟨hnl, hlin⟩ := mixed_capacity_gap e ⟨0, hn⟩ (modularSide P₂)
    (modularSide P₃) hcard hcard hN hR hfit₂ hfit₃ (by
      intro F _ _
      let _ : Fact (ringChar F).Prime := ⟨CharP.prime_ringChar F⟩
      by_cases hp : 2 = ringChar F
      · right
        have hq : 3 ≠ ringChar F := by omega
        obtain ⟨w, hd, hz⟩ := other₃ F (ringChar F) hq
        exact kernelFits w _ hd (fun i j h => hz i j (modularSide_true.mp h))
      · left
        obtain ⟨w, hd, hz⟩ := other₂ F (ringChar F) hp
        exact kernelFits w _ hd (fun i j h => hz i j (modularSide_true.mp h)))
  have hnl' : 1 / (3 * (R : ℝ)) ≤ dagNonlinearCapacity net := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnl
  have hVeq : 2 * n + 2 = V := by dsimp [n, V]; omega
  have hRreal : 0 < (R : ℝ) := by exact_mod_cast hR
  refine ⟨2 * n + 2, net, ?_, ?_, (by positivity : 0 < 1 / (3 * (R : ℝ))).trans_le hnl', ?_⟩
  · simpa only [hVeq] using hV₀
  · simpa only [hVeq] using hV
  rw [congrArg (fun z : ℕ => (z : ℝ) ^ (1 - ε)) hVeq]
  exact (mul_le_mul_of_nonneg_left hlin (by positivity)).trans
    ((hgap R hR hbudget).trans hnl')

end InfoTheory.Solutions.LinearNetworkCodingGap
