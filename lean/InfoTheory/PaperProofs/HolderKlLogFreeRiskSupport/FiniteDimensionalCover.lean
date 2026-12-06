import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.MetricSpace.CoveringNumbers

open MeasureTheory Set Metric Module
open scoped ENNReal BigOperators Function

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem packing_card_bound (s : Finset E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) :
    (s.card : ℝ) ≤ (1+2*R/r) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := r/2
  let ρ : ℝ := R+δ
  have hδ : 0 < δ := by positivity
  have hρ : 0 < ρ := add_pos_of_nonneg_of_pos hR hδ
  let U := ⋃ x ∈ s, ball x δ
  have hD : (↑s : Set E).Pairwise (Disjoint on fun x => ball x δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have H := hsep x hx y hy hxy
    dsimp [δ]
    linarith
  have hSub : U ⊆ ball 0 ρ := by
    apply iUnion₂_subset
    intro x hx
    apply ball_subset_ball'
    rw [dist_zero_right]
    dsimp [ρ]
    linarith only [hs x hx]
  have hμ : μ U ≤ μ (ball 0 ρ) := measure_mono hSub
  rw [show U = ⋃ x ∈ s, ball x δ by rfl,
    measure_biUnion_finset hD (fun _ _ => measurableSet_ball)] at hμ
  simp only [μ.addHaar_ball_of_pos _ hδ, μ.addHaar_ball_of_pos _ hρ, Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc] at hμ
  have hVol := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne).mp hμ
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hVol
  have hVolR := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hρ.le _)).mp hVol
  have hDpow : 0 < δ ^ finrank ℝ E := pow_pos hδ _
  have hB := (le_div_iff₀ hDpow).mpr hVolR
  rw [← div_pow] at hB
  convert hB using 2
  dsimp [ρ, δ]
  field_simp
  ring

/-- Every subset of a finite-dimensional ball has a proper finite net.
The volume bound is taken at half the separation radius. -/
theorem finiteDimensional_properNet (A : Set E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧ (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ r) ∧
      (s.card : ℝ) ≤ (1+2*R/r)^finrank ℝ E := by
  classical
  let K := ⌈(1+2*R/r)^finrank ℝ E⌉₊
  let Good (s : Finset E) : Prop := (↑s : Set E) ⊆ A ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y
  have hBound (s : Finset E) (hs : Good s) : (s.card : ℝ) ≤ (1+2*R/r)^finrank ℝ E :=
    packing_card_bound s hR hr (fun x hx => hA x (hs.1 hx)) hs.2
  have hK (s : Finset E) (hs : Good s) : s.card ≤ K :=
    Nat.cast_le.mp ((hBound s hs).trans (Nat.le_ceil _))
  let hasSize := fun k : ℕ => ∃ s : Finset E, Good s ∧ s.card = k
  have hZero : hasSize 0 := ⟨∅,by simp [Good]⟩
  have hMax := Nat.findGreatest_spec (P := hasSize) (show 0 ≤ K by omega) hZero
  obtain ⟨s, hs, hsCard⟩ := hMax
  refine ⟨s, hs.1, ?_, hBound s hs⟩
  intro x hx
  by_contra! h
  have hxNot : x ∉ s := fun hx' => (lt_irrefl r)
    ((h x hx').trans_le (by simpa using hr.le))
  have hIns : Good (insert x s) := by
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs.1 hy
    · intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with hyx | hyS
      · subst y
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact False.elim (hyz rfl)
        · exact (h z hz).le
      · rcases Finset.mem_insert.mp hz with hzx | hzS
        · subst z
          rw [dist_comm]
          exact (h y hyS).le
        · exact hs.2 y hyS z hzS hyz
  have hle := Nat.le_findGreatest (P := hasSize) (hK _ hIns) ⟨insert x s,hIns,rfl⟩
  rw [Finset.card_insert_of_notMem hxNot, hsCard] at hle
  omega

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
