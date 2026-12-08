import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Composition
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.DensityProfile
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.EntropyAffinity
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphChannel
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.GraphRelaxation
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.ProjectivePlane
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RateMatching
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RegionBounds
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.SpectralLimits
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.VirtualExtraction

/-!
# Gray–Wyner separation for correlated sources over broadcast channels

The operational constructions use the same memoryless codes and joint error event as
`CorrelatedSourcesOverBc`. The entropy optimization, graph channel counting converse,
density profile and projective-plane bounds are developed in the support modules.
-/

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open InfoTheory.Problems.CorrelatedSourcesOverBc

/-- The incidence graph of a projective plane has joint transmission ratio one. -/
theorem optimalBcTransmissionRatio_projectivePlane (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hq : 2 ≤ Fintype.card F) :
    ∃ hG : (ProjectivePlane.edges F).Nonempty,
      optimalBcTransmissionRatio (edgeSource (ProjectivePlane.edges F) hG)
        (graphChannel (ProjectivePlane.edges F)) = 1 := by
  have hG : 2 ≤ (ProjectivePlane.edges F).card := by
    rw [ProjectivePlane.card_edges]
    have hle : 2 ≤ Fintype.card F ^ 2 + Fintype.card F + 1 := by omega
    calc
      2 ≤ (Fintype.card F ^ 2 + Fintype.card F + 1) * 1 := by simpa using hle
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact ⟨Finset.card_pos.mp (by omega), optimalBcTransmissionRatio_graph _ hG⟩

/-- The minimizer condition expressed in terms of the marginal and joint entropies. -/
theorem factors_eq_constant_iff_marginal {i a b : ℝ}
    (hi : 0 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < i + a + b) :
    max (privateFactor i a b) (jointFactor i a b) = separationConstant ↔
      i + a = i + b ∧ i + a + b = (3 - Real.sqrt 2) * (i + a) := by
  rw [(separationConstant_le_max hi ha hb hh).2]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    linear_combination i * hs
  · rintro ⟨he, hrate⟩
    have hab : a = b := by linarith
    have hs₁ : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hz : (Real.sqrt 2 - 1) * (a - Real.sqrt 2 * i) = 0 := by
      rw [← hab] at hrate
      linear_combination hrate - i * hs
    have ha' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs₁.ne'))
    exact ⟨ha', hab.symm.trans ha'⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf (privateToUserName? name |>.getD name) && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The correlated-source broadcast separation axiom guard found no theorems."
  logInfo m!"Correlated-source broadcast separation axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
