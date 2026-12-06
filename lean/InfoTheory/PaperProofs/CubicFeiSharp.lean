import InfoTheory.PaperProofs.CubicFeiSharpSupport.Rigidity

/-!
# Sharp Fourier entropy–influence inequality for cubic Boolean phases

The phase degree is multilinear degree over the two-element field. The
Fourier entropy and total influence use the frozen Boolean cube definitions.
The deficit counts the quarter-influence coordinates outside cubic triple
components and charges the total influence of coordinates with influence at
least three eighths.
-/

open InfoTheory.Problems.LogSobolevHypercubeSharp
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

/-- The quantitative deficit at the exact sharp coefficient. -/
theorem quantitative_deficit {n : ℕ} {F : Cube (Fin n) → Bit} (hF : DegreeLE 3 F) :
    (badCount F : ℝ)/200 + (1/100) * (∑ j : High F, influence F j.val) ≤
      (16/3 - (3/4)*Real.logb 2 9)*totalInfluence n (boolPhase F) -
        fourierEntropy n (boolPhase F) := by
  have h := spectral_deficit hF
  have hSum : (∑ i : HighOutsideLow F, influence F i.val.val) = ∑ j : High F, influence F j.val :=
    (highOutsideLowEquiv F).sum_comp (fun i : High F => influence F i.val)
  rw [hSum] at h
  rw [totalInfluence_boolPhase,fourierEntropy_boolPhase]
  exact h

/-- The sharp universal coefficient for the class of signs of algebraic
Boolean polynomials of degree at most three. -/
theorem sharp_fourier_entropy_influence {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsCubic f) :
    fourierEntropy n f ≤ (16/3 - (3/4)*Real.logb 2 9)*totalInfluence n f := by
  obtain ⟨F,hF,rfl⟩ := hf
  have h := quantitative_deficit hF
  have hHigh : 0 ≤ ∑ j : High F, influence F j.val :=
    Finset.sum_nonneg fun j _ => by linarith only [j.property]
  have hBad : 0 ≤ (badCount F : ℝ) := Nat.cast_nonneg _
  linarith only [h,hHigh,hBad]

/-- Equality holds exactly for a sign times a product of point phases
supported on disjoint triples. The empty product accounts for constants. -/
theorem equality_iff_disjoint_triples {n : ℕ} {F : Cube (Fin n) → Bit}
    (hF : DegreeLE 3 F) :
    fourierEntropy n (boolPhase F) =
      (16/3 - (3/4)*Real.logb 2 9)*totalInfluence n (boolPhase F) ↔ IsTripleProduct F := by
  rw [fourierEntropy_boolPhase,totalInfluence_boolPhase]
  exact spectral_equality_iff hF

/-- AND₃ attains the sharp coefficient with influence three quarters. -/
theorem sharpness_witness :
    IsCubic (boolPhase andThree) ∧
    fourierEntropy 3 (boolPhase andThree) =
      (16/3 - (3/4)*Real.logb 2 9)*totalInfluence 3 (boolPhase andThree) ∧
    totalInfluence 3 (boolPhase andThree) = 3/4 :=
  andThree_sharpness

run_cmd do
  for result in #[``quantitative_deficit, ``sharp_fourier_entropy_influence,
      ``equality_iff_disjoint_triples, ``sharpness_witness] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CubicFeiSharp
