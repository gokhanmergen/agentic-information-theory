import InfoTheory.Solutions.GaussianMultipleDescriptions3

/-! Exact theorem for the quantitative gap in symmetric three-description Gaussian coding. -/

namespace InfoTheory.PaperProofs.GaussianThreeDescriptionMdConverse

open InfoTheory.Problems.GaussianMultipleDescriptions3

/-- At the rational distortion triple, the Gaussian remote-source benchmark is one bit
    per description while the operational infimum is at least one plus 1/512 bits. -/
theorem strict_gap :
    tmdSymRateLowerBound (17 / 32) (1 / 16) (1 / 20) = 1 ∧
      ENNReal.ofReal (1 + 1 / 512 : ℝ) ≤ gaussMD3SymRate (17 / 32) (1 / 16) (1 / 20) := by
  refine ⟨InfoTheory.GaussianMD3Converse.tmd_endpoint, le_sInf ?_⟩
  rintro r ⟨R, hR, rfl⟩
  exact ENNReal.ofReal_le_ofReal
    (InfoTheory.Solutions.GaussianMultipleDescriptions3.separating_rate_lower_bound hR)

end InfoTheory.PaperProofs.GaussianThreeDescriptionMdConverse

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.GaussianThreeDescriptionMdConverse.strict_gap,
      ``InfoTheory.Solutions.GaussianMultipleDescriptions3.disproof] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
