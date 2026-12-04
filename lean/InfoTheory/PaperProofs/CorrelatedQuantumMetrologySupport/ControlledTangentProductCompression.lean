import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ControlledTangentProductExp

/-! Compression of a physical semigroup and its frequency tangent to a logical space. -/

open Filter ContinuousLinearMap
open scoped Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tangentLowerLeft_one : tangentLowerLeft (1 : (E × E) →L[ℝ] (E × E)) = 0 := by
  exact ContinuousLinearMap.ext fun x => by simp

private theorem tangentLowerLeft_tangentLift (G D : E →L[ℝ] E) :
    tangentLowerLeft (tangentLift G D) = D := by
  exact ContinuousLinearMap.ext fun x => by simp

variable [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- When a fixed linear compression preserves the identity, repeatedly compressing a short
physical exponential converges to the compressed generator's exponential. The actual
frequency derivatives converge in operator norm as well. -/
theorem tendsto_compressed_exp_pow_and_frequency_deriv
    (C : (E →L[ℝ] E) →L[ℝ] (F →L[ℝ] F)) (hC : C 1 = 1)
    (G D : E →L[ℝ] E) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ =>
        (C (NormedSpace.exp ((t / m) • (G + u • D))) ^ m,
          deriv (fun w : ℝ => C (NormedSpace.exp ((t / m) • (G + w • D))) ^ m) u))
      atTop (𝓝 (NormedSpace.exp (t • (C G + u • C D)),
        deriv (fun w : ℝ => NormedSpace.exp (t • (C G + w • C D))) u)) := by
  let step (δ w : ℝ) : F →L[ℝ] F := C (NormedSpace.exp (δ • (G + w • D)))
  let T : (E × E) →L[ℝ] (E × E) := tangentLift (G + u • D) D
  let dStep (δ : ℝ) : F →L[ℝ] F := C (tangentLowerLeft (NormedSpace.exp (δ • T)))
  have hstep₀ : step 0 u = 1 := by simp [step, hC]
  have hdStep₀ : dStep 0 = 0 := by simp [dStep, tangentLowerLeft_one]
  have hstep : HasDerivWithinAt (fun δ => step δ u) (C G + u • C D) (Set.Ici 0) 0 := by
    have h := hasDerivAt_exp_smul_const (G + u • D) (0 : ℝ)
    have h' := C.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    simpa [step, Function.comp_def, map_add, map_smul] using h'.hasDerivWithinAt
  have hdStep : HasDerivWithinAt dStep (C D) (Set.Ici 0) 0 := by
    have h := hasDerivAt_exp_smul_const T (0 : ℝ)
    have h' := (C.comp tangentLowerLeft).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    simpa [dStep, T, Function.comp_def, tangentLowerLeft_tangentLift] using h'.hasDerivWithinAt
  have hfreq (δ : ℝ) (_ : 0 ≤ δ) : HasDerivAt (step δ) (dStep δ) u := by
    have h := hasDerivAt_frequency_exp_tangentLowerLeft G D δ u
    exact C.hasFDerivAt.comp_hasDerivAt u h
  exact tendsto_step_pow_and_frequency_deriv_exp u hstep₀ hdStep₀ hstep hdStep hfreq ht

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tendsto_compressed_exp_pow_and_frequency_deriv] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
