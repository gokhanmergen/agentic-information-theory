import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.RepairInequalities
import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Endpoints
import Mathlib.Data.Nat.Choose.Cast

/-!
# The MBR-adjacent Shannon facet for exact repair

Restrict to `d + 1` nodes and average the original-variable rank over node
permutations. The outgoing-overlap, ordered-repair, and lower-triangular repair
bounds admit a nonnegative dual certificate whose interior weights solve an
explicit contraction. Evaluating the certificate on two tight profiles determines
its coefficients. The normalized profiles are the MBR and mode-two Cascade points.
-/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

open InfoTheory.Problems.RegeneratingCodesExactRepair

private theorem facet_of_symmetric_rank {d k : ℕ} {α β : ℝ}
    {R : RepairRank d k α β} (hR : R.Symmetric) (hk : 3 ≤ k) (hkd : k ≤ d) :
    fileSlope k ((d : ℝ) - k) ≤
      storageSlope k ((d : ℝ) - k) * α + bandwidthSlope k ((d : ℝ) - k) * β := by
  let t : ℝ := (d : ℝ) - k
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have ht : 0 ≤ t := sub_nonneg.mpr hkdR
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  obtain ⟨W⟩ := exists_dualCertificate hk t ht
  have h := W.bound hk (d := d) (a := prefixRank R) (o := outgoingRank R)
    (e := overlapRank R) (prefixRank_zero R) ?_ ?_ ?_
  · rw [prefixRank_full R hkd, mul_one] at h
    have hd : (k : ℝ) + t = d := by dsimp [t]; ring
    obtain ⟨ha, hb⟩ := W.coefficients hk ht
    rw [hd] at hb
    have hc := W.fileCoeff_pos hk
    have hf : 0 ≤ fileSlope k t := by unfold fileSlope; positivity
    have hA : 0 ≤ storageSlope k t := by unfold storageSlope; positivity
    have hB : 0 ≤ bandwidthSlope k t := by unfold bandwidthSlope; positivity
    have hscaled := mul_le_mul_of_nonneg_left h hf
    rw [mul_add, ← mul_assoc, ha, ← mul_assoc, hb, mul_assoc, mul_assoc, ← mul_add,
      mul_comm (fileSlope k t)] at hscaled
    exact ((mul_le_mul_iff_right₀ hc).mp (by
      simpa only [mul_comm W.fileCoeff] using hscaled)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (prefixRank_store_le R) hA)
        (mul_le_mul_of_nonneg_left (outgoingRank_help_le R (by omega)) hB))
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    unfold outgoingResidual
    linarith [outgoing_increment hR hi₁ (hi₂.le.trans hkd)]
  · intro j hj
    unfold orderedResidual
    linarith [ordered_increment hR hkd (mem_Ico.mp hj).2]
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    unfold triangularResidual
    linarith [triangular_repair hR hkd hi₁ hi₂]

/-- Original-variable Shannon inequalities imply the universal MBR-adjacent facet.
    Storage and bandwidth are normalized by file size. -/
theorem universal_mbr_adjacent_facet {n k d : ℕ} {αBar βBar : ℝ}
    (hk : 3 ≤ k) (hkd : k ≤ d) (hdn : d < n)
    (h : InShannonRepairOuterBound n k d αBar βBar) :
    let t : ℝ := (d : ℝ) - k
    (k : ℝ) * (k + 1 + 3 * t) * αBar +
      (k : ℝ) * (((k + 1).choose 2 : ℕ) + 2 * (k + 1) * t + 3 * t ^ 2) * βBar ≥
        3 * ((k : ℝ) + 2 * t) := by
  obtain ⟨R, hR⟩ := exists_symmetric_repairRank hdn h
  have hf := facet_of_symmetric_rank hR hk hkd
  dsimp only
  rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
  unfold fileSlope storageSlope bandwidthSlope at hf
  convert hf using 1
  ring

/-- In the published Cascade indexing, mode one is the MBR point. -/
theorem cascade_mode_one_endpoint_equality {k t : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t) :
    storageSlope k t * (mbrPoint k t).1 + bandwidthSlope k t * (mbrPoint k t).2 =
      fileSlope k t := mbr_endpoint_equality hk ht

/-- Every point on the closed segment between the two published Cascade endpoint
    parameter pairs satisfies the facet equation. -/
theorem mbr_adjacent_segment_equality {k t : ℝ} (hk : 3 ≤ k) (ht : 0 ≤ t) (θ : ℝ) :
    storageSlope k t * ((1 - θ) * (mbrPoint k t).1 + θ * (cascadeModeTwoPoint k t).1) +
      bandwidthSlope k t * ((1 - θ) * (mbrPoint k t).2 + θ * (cascadeModeTwoPoint k t).2) =
      fileSlope k t := by
  linear_combination (1 - θ) * mbr_endpoint_equality hk ht +
    θ * cascade_mode_two_endpoint_equality hk ht

run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if info.isTheorem && (`InfoTheory.PaperProofs.RegeneratingCodesMbrFacet).isPrefixOf name then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "No public MBR facet theorem was checked"
  Lean.logInfo m!"MBR facet axiom guard: {checked} public theorems passed"

end InfoTheory.PaperProofs.RegeneratingCodesMbrFacet
