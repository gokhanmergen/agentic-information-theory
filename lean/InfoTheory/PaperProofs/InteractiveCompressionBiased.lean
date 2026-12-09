import InfoTheory.Known.Certificates.InteractiveInfoComplexityCompression

/-!
# Biased Boolean functions satisfy the linear-compression conclusion with zero communication

Attempt `interactive-info-complexity-compression`, 2026-12-08 (claude-opus-5-5).

If some constant guess `b` errs with `μ`-probability at most `1/3`, i.e.
`∑ μ(xy) [f xy ≠ b] ≤ 1/3`, then the conclusion of the frozen
`InteractiveInfoComplexityCompression.Statement` holds for every `C ≥ 0` with the
**zero-length** protocol (`L' = 0`, one public/private coin value, constant output `b`).
Hence the frozen Statement has content only for `1/3`-balanced pairs `(f, μ)`,
i.e. `min_b μ(f = b) > 1/3`.  (For those, Fano's inequality gives
`IC^ext ≥ h(1/3) - h(1/10) > 0.44`, so the `+1` in the Statement is immaterial;
that step is proved on paper in the attempt file, not here.)
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCompressionBiased

open InfoTheory InfoTheory.Problems.InteractiveInfoComplexityCompression
open InfoTheory.Known.Certificates.InteractiveInfoComplexityCompression

/-- The point mass on `Fin 1`. -/
def unitDist : ProbDist (Fin 1) where
  pmf := fun _ => 1
  nonneg := fun _ => zero_le_one
  sum_one := by simp

/-- Error of the zero-length protocol that always outputs `b`. -/
theorem protocolErr_const {kX kY : ℕ} (f : Fin kX × Fin kY → Bool)
    (μ : ProbDist (Fin kX × Fin kY)) (b : Bool) :
    protocolErr (L := 0) f μ unitDist unitDist unitDist
      (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ => b) =
      ∑ xy : Fin kX × Fin kY, μ.pmf xy * (if b ≠ f xy then 1 else 0) := by
  unfold protocolErr
  simp [unitDist]

/-- **Biased case.** If a constant guess `b` has `μ`-error at most `1/3`, then for every
`C ≥ 0` and every protocol, the conclusion of the frozen Statement holds (with `L' = 0`). -/
theorem conclusion_of_biased {kX kY L kPub kRA kRB : ℕ} (C : ℝ) (hC : 0 ≤ C)
    (f : Fin kX × Fin kY → Bool) (μ : ProbDist (Fin kX × Fin kY))
    (Ppub : ProbDist (Fin kPub)) (PA : ProbDist (Fin kRA)) (PB : ProbDist (Fin kRB))
    (alice : Fin kPub → (t : ℕ) → Fin kX → Fin kRA → (Fin t → Bool) → Bool)
    (bob : Fin kPub → (t : ℕ) → Fin kY → Fin kRB → (Fin t → Bool) → Bool)
    (b : Bool)
    (hbias : ∑ xy : Fin kX × Fin kY, μ.pmf xy * (if b ≠ f xy then 1 else 0) ≤ (1 : ℝ) / 3) :
    ∃ (L' kPub' kRA' kRB' : ℕ)
      (Ppub' : ProbDist (Fin kPub')) (PA' : ProbDist (Fin kRA')) (PB' : ProbDist (Fin kRB'))
      (alice' : Fin kPub' → (t : ℕ) → Fin kX → Fin kRA' → (Fin t → Bool) → Bool)
      (bob' : Fin kPub' → (t : ℕ) → Fin kY → Fin kRB' → (Fin t → Bool) → Bool)
      (out' : Fin kPub' → (Fin L' → Bool) → Bool),
      0 < kPub' ∧ 0 < kRA' ∧ 0 < kRB' ∧
      (L' : ℝ) ≤ C * (extInfoCost (L := L) μ Ppub PA PB alice bob + 1) ∧
      protocolErr f μ Ppub' PA' PB' alice' bob' out' ≤ (1 : ℝ) / 3 := by
  refine ⟨0, 1, 1, 1, unitDist, unitDist, unitDist, fun _ _ _ _ _ => false,
    fun _ _ _ _ _ => false, fun _ _ => b, Nat.one_pos, Nat.one_pos, Nat.one_pos, ?_, ?_⟩
  · have := extInfoCost_nonneg (L := L) μ Ppub PA PB alice bob
    push_cast
    positivity
  · rw [protocolErr_const]
    exact hbias

end InfoTheory.PaperProofs.InteractiveCompressionBiased

run_cmd do
  for result in #[``InfoTheory.PaperProofs.InteractiveCompressionBiased.conclusion_of_biased,
      ``InfoTheory.PaperProofs.InteractiveCompressionBiased.protocolErr_const] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
