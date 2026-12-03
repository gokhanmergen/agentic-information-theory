import InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularMixedFeatures
import InfoTheory.Solutions.LinearNetworkCodingGapSupport.Growth

namespace InfoTheory.Solutions.LinearNetworkCodingGap

open InfoTheory.Problems.LinearNetworkCodingGap
open InfoTheory.Solutions.LinearNetworkCodingGapSupport
open ModularIntersection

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
  obtain ⟨P₂, P₃, hfit₂, hfit₃, hwrong⟩ := square_mixed_features (m := m) ha'
  let net := bottleneck (mixedSide e (modularSide P₂) (modularSide P₃))
  have hcard : Fintype.card (Vertex m k) = N := card_vertex m k
  obtain ⟨hnl, hlin⟩ := mixed_capacity_gap e ⟨0, hn⟩ (modularSide P₂)
    (modularSide P₃) hcard hcard hN hR hfit₂ hfit₃ hwrong
  have hnl' : 1 / (3 * (R : ℝ)) ≤ dagNonlinearCapacity net := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnl
  have hVeq : 2 * n + 2 = V := by dsimp [n, V]; omega
  refine ⟨2 * n + 2, net, ?_, ?_, (by positivity : 0 < 1 / (3 * (R : ℝ))).trans_le hnl', ?_⟩
  · simpa only [hVeq] using hV₀
  · simpa only [hVeq] using hV
  rw [congrArg (fun z : ℕ => (z : ℝ) ^ (1 - ε)) hVeq]
  exact (mul_le_mul_of_nonneg_left hlin (by positivity)).trans
    ((hgap R hR hbudget).trans hnl')

end InfoTheory.Solutions.LinearNetworkCodingGap
