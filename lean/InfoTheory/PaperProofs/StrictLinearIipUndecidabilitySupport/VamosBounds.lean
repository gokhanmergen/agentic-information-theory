import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Cone
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Vamos
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Consequences of the exact Vamós certificate on the normalized entropy slice. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-- The Vamós face coefficients in the real dual space. -/
noncomputable def vamosCoefficients : Vector 8 := fun S => vamosCoefficientsInt S

@[simp] theorem pairing_vamosCoefficients (h : Vector 8) :
    pairing vamosCoefficients h = vamosPenalty h :=
  vamos_coefficients_eval h

/-- Twelve is a valid integer penalty. -/
theorem vamos_penalty_twelve :
    (12 : ℝ) • vamosCoefficients - topCoord 8 ∈ dual 8 := by
  intro h hh
  simpa only [pairing_sub_left, pairing_smul_left, pairing_vamosCoefficients,
    pairing_topCoord] using vamos_inequality hh

/-- The valid penalty is non-Shannon. -/
theorem vamos_penalty_twelve_not_shannon :
    (12 : ℝ) • vamosCoefficients - topCoord 8 ∉ shannonDual 8 := by
  intro h
  have hp := h vamosRank vamosRank_isPolymatroid
  simp only [pairing_sub_left, pairing_smul_left, pairing_vamosCoefficients,
    pairing_topCoord, vamos_inequality_rank] at hp
  norm_num at hp

/-- The minimum normalized Vamós penalty is at least one twelfth. -/
theorem vamos_support_lower : 1 / 12 ≤ support vamosCoefficients := by
  apply (le_support_iff (by decide : 0 < 8)).2
  intro h hh
  have hcert := vamos_inequality hh.1
  rw [hh.2] at hcert
  rw [pairing_vamosCoefficients]
  linarith only [hcert]

/-- The normalized rank vector is at distance at least `1/5580` from the entropy slice. -/
theorem vamos_distance_lower :
    (1 : ℝ) / 5580 ≤ Metric.infDist ((1 / 4 : ℝ) • vamosRank) (slice 8) := by
  apply (Metric.isGLB_infDist (slice_nonempty (by decide : 0 < 8))).2
  rintro _ ⟨h, hh, rfl⟩
  let v : Vector 8 := (1 / 4 : ℝ) • vamosRank
  have hv : vamosPenalty v = 0 := by
    rw [← pairing_vamosCoefficients, show v = (1 / 4 : ℝ) • vamosRank from rfl,
      pairing_smul_right, pairing_vamosCoefficients, vamos_penalty_rank, mul_zero]
  have habs := vamos_penalty_norm_le (h - v)
  rw [← pairing_vamosCoefficients, pairing_sub_right, pairing_vamosCoefficients,
    pairing_vamosCoefficients, hv, sub_zero] at habs
  have hL := (le_support_iff (by decide : 0 < 8)).1 vamos_support_lower h hh
  rw [pairing_vamosCoefficients] at hL
  have hdist : dist v h = ‖h - v‖ := by rw [dist_comm, dist_eq_norm]
  change 1 / 5580 ≤ dist v h
  rw [hdist]
  linarith only [hL, (le_abs_self _).trans habs]

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_penalty_twelve,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_penalty_twelve_not_shannon,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_support_lower,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_distance_lower] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
