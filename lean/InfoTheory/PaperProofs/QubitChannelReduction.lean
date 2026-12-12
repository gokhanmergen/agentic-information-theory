import InfoTheory.PaperProofs.QubitShortBlock
import InfoTheory.PaperProofs.QubitRepetition

/-! The long-block estimate below uses the concrete qubit channel.
Only the short-block posterior entropy comparison remains a hypothesis.
This file does not establish an unconditional disproof. -/
namespace InfoTheory.PaperProofs.QubitChannelReduction

open QubitUniformHorizon QubitRepetition QubitShortBlock

/-- Unresolved application of the entropy expansion to an arbitrary input
of the repetition channel, in the conjugate basis. -/
def PosteriorComparison : Prop :=
  ∀ (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (k : ℕ), 0 < k →
    4 * (k : ℝ) * δ^2 ≤ 1/2 →
    ∀ ρ : DensityMatrix (2^k), ∃ E : Ensemble k (δ^2/20),
      Real.log 2 * coherentInfoN (repetitionChannel δ hδ hδ') k ρ ≤
        comparison E (4 * (k : ℝ) * δ^2)

theorem familyBounds_of_comparison (h : PosteriorComparison) : FamilyBounds := by
  intro δ hδ hδ'
  refine ⟨repetitionChannel δ hδ hδ', repetitionChannel_capacity_ge hδ hδ', ?_⟩
  intro k hk hz
  apply QubitEdgePenalty.optimized_le_converseBound _ hk
  intro ρ
  obtain ⟨E, hE⟩ := h δ hδ hδ' k hk hz ρ
  exact hE.trans (comparison_le E hk (by ring) (by positivity) hz)

theorem disproof_of_comparison (h : PosteriorComparison) :
    ¬ InfoTheory.Problems.QuantumCapacitySingleLetter.Statement :=
  not_statement (familyBounds_of_comparison h)

theorem quantitative_of_comparison (h : PosteriorComparison) {k : ℕ} (hk : 0 < k)
    {η : ℝ} (hη : 0 < η)
    (happrox : ∀ N : QuantumChannel 2 2, quantumCapacity N - coherentInfoRegN N k < η) :
    Real.exp (-128) / (72 * η) < (k : ℝ) :=
  horizon_gt_inverse_error (familyBounds_of_comparison h) hk hη happrox

end InfoTheory.PaperProofs.QubitChannelReduction
run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitChannelReduction.familyBounds_of_comparison,
      ``InfoTheory.PaperProofs.QubitChannelReduction.quantitative_of_comparison,
      ``InfoTheory.PaperProofs.QubitChannelReduction.disproof_of_comparison] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
