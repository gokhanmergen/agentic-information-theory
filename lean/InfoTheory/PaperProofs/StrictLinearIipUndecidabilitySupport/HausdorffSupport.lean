import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Support margins are Lipschitz under Hausdorff approximation of the entropy slice. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-- The minimum of a linear functional on a nonempty compact set. -/
noncomputable def compactMinimum {n : ℕ} (c : Vector n) (K : Set (Vector n)) : ℝ :=
  sInf (pairing c '' K)

private theorem compactMinimum_spec {n : ℕ} (c : Vector n) {K : Set (Vector n)}
    (hK : IsCompact K) (hn : K.Nonempty) :
    ∃ x ∈ K, compactMinimum c K = pairing c x ∧
      ∀ y ∈ K, compactMinimum c K ≤ pairing c y := by
  obtain ⟨x, hx, hxmin⟩ := hK.exists_isMinOn hn (continuous_pairing_right c).continuousOn
  have hx' : IsLeast (pairing c '' K) (pairing c x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hxmin hy
  exact ⟨x, hx, hx'.csInf_eq, fun y hy => hx'.csInf_eq.trans_le (hxmin hy)⟩

private theorem minimum_sub_le {n : ℕ} (c : Vector n) {K F : Set (Vector n)}
    (hK : IsCompact K) (hF : IsCompact F) (hKn : K.Nonempty) (hFn : F.Nonempty) :
    compactMinimum c F - compactMinimum c K ≤ coeffL1 c * Metric.hausdorffDist K F := by
  obtain ⟨x, hx, hxe, _⟩ := compactMinimum_spec c hK hKn
  obtain ⟨y, hy, hye⟩ := hF.exists_infDist_eq_dist hFn x
  obtain ⟨_, _, _, hymin⟩ := compactMinimum_spec c hF hFn
  have hne := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hKn hFn hK.isBounded hF.isBounded
  have hd := Metric.infDist_le_hausdorffDist_of_mem hx hne
  rw [hye, dist_comm x y, dist_eq_norm] at hd
  have hL : 0 ≤ coeffL1 c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he := abs_pairing_le c (y - x)
  rw [pairing_sub_right] at he
  calc
    compactMinimum c F - compactMinimum c K ≤ pairing c y - pairing c x := by
      rw [hxe]
      exact sub_le_sub_right (hymin y hy) _
    _ ≤ _ := (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left hd hL))

/-- The minimum of a linear functional changes by at most its coefficient `ℓ₁`
norm times the Hausdorff distance between two nonempty compact sets. -/
theorem compactMinimum_hausdorff_bound {n : ℕ} (c : Vector n) {K F : Set (Vector n)}
    (hK : IsCompact K) (hF : IsCompact F) (hKn : K.Nonempty) (hFn : F.Nonempty) :
    |compactMinimum c F - compactMinimum c K| ≤ coeffL1 c * Metric.hausdorffDist K F := by
  rw [abs_le]
  refine ⟨?_, minimum_sub_le c hK hF hKn hFn⟩
  rw [neg_le_sub_iff_le_add]
  have h := minimum_sub_le c hF hK hFn hKn
  rw [Metric.hausdorffDist_comm (s := F) (t := K)] at h
  linarith only [h]

/-- A nonempty finite approximation to the normalized slice gives an explicit
error bound for computing its margin by a finite minimum. -/
theorem support_finite_approximation_bound {n : ℕ} (hn : 0 < n) (c : Vector n)
    {F : Set (Vector n)} (hF : F.Finite) (hFn : F.Nonempty) :
    |compactMinimum c F - support c| ≤ coeffL1 c * Metric.hausdorffDist (slice n) F :=
  compactMinimum_hausdorff_bound c (isCompact_slice n) hF.isCompact (slice_nonempty hn) hFn

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.compactMinimum_hausdorff_bound,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.support_finite_approximation_bound] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
