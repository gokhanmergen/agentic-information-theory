import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.ControlledTangentProduct
import Mathlib.Analysis.Calculus.SmoothSeries

/-! The lower-left block of a tangent exponential is the frequency derivative. -/

open Filter ContinuousLinearMap
open scoped Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extract the operator sending a state to the second component with zero input tangent. -/
def tangentLowerLeft : ((E × E) →L[ℝ] (E × E)) →L[ℝ] (E →L[ℝ] E) :=
  (compL ℝ E (E × E) E (snd ℝ E E)).comp
    ((compL ℝ E (E × E) (E × E)).flip (inl ℝ E E))

/-- Extract the operator sending a state to the first component with zero input tangent. -/
def tangentUpperLeft : ((E × E) →L[ℝ] (E × E)) →L[ℝ] (E →L[ℝ] E) :=
  (compL ℝ E (E × E) E (fst ℝ E E)).comp
    ((compL ℝ E (E × E) (E × E)).flip (inl ℝ E E))

@[simp]
theorem tangentLowerLeft_apply (B : (E × E) →L[ℝ] (E × E)) (x : E) :
    tangentLowerLeft B x = (B (x, 0)).2 := rfl

@[simp]
theorem tangentUpperLeft_apply (B : (E × E) →L[ℝ] (E × E)) (x : E) :
    tangentUpperLeft B x = (B (x, 0)).1 := rfl

theorem norm_tangentLowerLeft_le (B : (E × E) →L[ℝ] (E × E)) :
    ‖tangentLowerLeft B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [tangentLowerLeft_apply]
  exact (le_max_right _ _).trans (B.le_opNorm_of_le (by simp [Prod.norm_def]))

theorem norm_tangentLift_le (L D : E →L[ℝ] E) : ‖tangentLift L D‖ ≤ ‖L‖ + ‖D‖ := by
  rw [tangentLift, opNorm_prod, Prod.norm_def]
  have hfst (T : E →L[ℝ] E) : ‖T.comp (fst ℝ E E)‖ ≤ ‖T‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_fst_le ..))
  have hsnd : ‖L.comp (snd ℝ E E)‖ ≤ ‖L‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_snd_le ..))
  exact max_le ((hfst L).trans (le_add_of_nonneg_right (norm_nonneg D)))
    ((norm_add_le _ _).trans (by linarith [hfst D]))

theorem tangentLift_smul (t : ℝ) (L D : E →L[ℝ] E) :
    tangentLift (t • L) (t • D) = t • tangentLift L D := by
  exact ContinuousLinearMap.ext fun x => by simp [smul_add]

private def powTangent (L D : E →L[ℝ] E) : ℕ → (E →L[ℝ] E)
  | 0 => 0
  | n + 1 => powTangent L D n * L + L ^ n * D

/-- Every power of the block map encodes the derivative of the corresponding operator power. -/
theorem hasDerivAt_pow_tangentLowerLeft {f : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E} {u : ℝ}
    (hf : HasDerivAt f D u) (n : ℕ) :
    HasDerivAt (fun w => f w ^ n) (tangentLowerLeft ((tangentLift (f u) D) ^ n)) u := by
  have hlift (L V : E →L[ℝ] E) (m : ℕ) :
      tangentLift L V ^ m = tangentLift (L ^ m) (powTangent L V m) := by
    induction m with
    | zero => simp [powTangent]
    | succ m hm =>
      simpa only [pow_succ, hm, tangentLift_mul, powTangent]
  rw [hlift, show tangentLowerLeft (tangentLift (f u ^ n) (powTangent (f u) D n)) =
      powTangent (f u) D n from by ext x; simp]
  induction n with
  | zero => simpa [powTangent] using (hasDerivAt_const u (1 : E →L[ℝ] E))
  | succ n hn =>
    have heq : ((fun w => f w ^ n) * f) = fun w => f w ^ (n + 1) := by
      funext w
      exact (pow_succ (f w) n).symm
    rw [← heq, powTangent]
    exact hn.mul hf

private theorem tangentUpperLeft_pow (L D : E →L[ℝ] E) (n : ℕ) :
    tangentUpperLeft (tangentLift L D ^ n) = L ^ n := by
  have h (x : E × E) : ((tangentLift L D ^ n) x).1 = (L ^ n) x.1 := by
    induction n generalizing x with
    | zero => rfl
    | succ n hn =>
      simpa only [pow_succ, mul_apply_eq_comp, tangentLift_apply] using
        hn (tangentLift L D x)
  exact ContinuousLinearMap.ext fun x => h (x, 0)

variable [CompleteSpace E]

/-- The upper-left block of a tangent exponential is the ordinary exponential. -/
theorem tangentUpperLeft_exp (L D : E →L[ℝ] E) :
    tangentUpperLeft (NormedSpace.exp (tangentLift L D)) = NormedSpace.exp L := by
  have h (B : (E × E) →L[ℝ] (E × E)) :
      Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • B ^ n :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) B).of_norm
  rw [NormedSpace.exp_eq_tsum ℝ, tangentUpperLeft.map_tsum (h _)]
  simp only [map_smul, tangentUpperLeft_pow]
  rw [NormedSpace.exp_eq_tsum ℝ]

/-- The lower-left block gives the derivative of the operator exponential along an affine path,
including when the generator and its frequency derivative do not commute. -/
theorem hasDerivAt_exp_add_smul_tangentLowerLeft (L D : E →L[ℝ] E) (u : ℝ) :
    HasDerivAt (fun w : ℝ => NormedSpace.exp (L + w • D))
      (tangentLowerLeft (NormedSpace.exp (tangentLift (L + u • D) D))) u := by
  let I : Set ℝ := Set.Ioo (u - 1) (u + 1)
  let C : ℝ := ‖L‖ + (‖u‖ + 2) * ‖D‖ + 1
  let U : ℕ → ℝ := fun n => C ^ n / n.factorial
  let F : ℕ → ℝ → E →L[ℝ] E := fun n w => ((n.factorial : ℝ)⁻¹) • (L + w • D) ^ n
  let DF : ℕ → ℝ → E →L[ℝ] E := fun n w =>
    ((n.factorial : ℝ)⁻¹) • tangentLowerLeft (tangentLift (L + w • D) D ^ n)
  have hu : u ∈ I := ⟨by linarith, by linarith⟩
  have hder (n : ℕ) (w : ℝ) (_ : w ∈ I) : HasDerivAt (F n) (DF n w) w := by
    have hAff : HasDerivAt (fun v : ℝ => L + v • D) D w := by
      simpa using (((hasDerivAt_id w).smul_const D).const_add L)
    have heq : F n = ((n.factorial : ℝ)⁻¹) • (fun v : ℝ => (L + v • D) ^ n) := rfl
    rw [heq]
    exact (hasDerivAt_pow_tangentLowerLeft hAff n).const_smul ((n.factorial : ℝ)⁻¹)
  have hbound (n : ℕ) (w : ℝ) (hw : w ∈ I) : ‖DF n w‖ ≤ U n := by
    have hwu : ‖w‖ ≤ ‖u‖ + 1 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hw.1, neg_abs_le u], by linarith [hw.2, le_abs_self u]⟩
    have hnorm : ‖tangentLift (L + w • D) D‖ ≤ C := calc
      _ ≤ ‖L + w • D‖ + ‖D‖ := norm_tangentLift_le _ _
      _ ≤ ‖L‖ + ‖w‖ * ‖D‖ + ‖D‖ := by
        simpa only [norm_smul] using add_le_add (norm_add_le L (w • D)) (le_refl ‖D‖)
      _ ≤ ‖L‖ + (‖u‖ + 1) * ‖D‖ + ‖D‖ :=
        add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hwu (norm_nonneg D)))
          (le_refl _)
      _ ≤ C := by
        dsimp [C]
        rw [show ‖L‖ + (|u| + 1) * ‖D‖ + ‖D‖ = ‖L‖ + (|u| + 2) * ‖D‖ by ring]
        exact le_add_of_nonneg_right zero_le_one
    have hp (B : (E × E) →L[ℝ] (E × E)) (hB : ‖B‖ ≤ C) : ‖B ^ n‖ ≤ C ^ n := by
      cases n with
      | zero =>
        simp only [pow_zero]
        exact ContinuousLinearMap.norm_id_le
      | succ n =>
        exact (norm_pow_le' _ n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hB _)
    dsimp only [DF, U]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_tangentLowerLeft_le _).trans (hp _ hnorm))
      (by positivity)
  have hF : Summable fun n => F n u :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (L + u • D)).of_norm
  have hsum := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial C)
    (t := I) isOpen_Ioo (convex_Ioo _ _).isPreconnected hder hbound hu hF hu
  have hB : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • tangentLift (L + u • D) D ^ n :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) _).of_norm
  have hLower :
      tangentLowerLeft (NormedSpace.exp (tangentLift (L + u • D) D)) = ∑' n, DF n u := by
    rw [NormedSpace.exp_eq_tsum ℝ, tangentLowerLeft.map_tsum hB]
    simp only [map_smul, DF]
  rw [hLower, NormedSpace.exp_eq_tsum ℝ]
  exact hsum

/-- The frequency derivative in the time-scaled continuous evolution. -/
theorem hasDerivAt_frequency_exp_tangentLowerLeft (L D : E →L[ℝ] E) (t u : ℝ) :
    HasDerivAt (fun w : ℝ => NormedSpace.exp (t • (L + w • D)))
      (tangentLowerLeft (NormedSpace.exp (t • tangentLift (L + u • D) D))) u := by
  have hscale (w : ℝ) : t • L + w • t • D = t • (L + w • D) := by
    rw [smul_add, smul_comm w t D]
  simpa only [hscale, tangentLift_smul] using
    hasDerivAt_exp_add_smul_tangentLowerLeft (t • L) (t • D) u

/-- Equal-step evolution and its actual frequency derivative converge jointly in operator norm
to the continuous exponential evolution and its frequency derivative. -/
theorem tendsto_step_pow_and_frequency_deriv_exp
    {step : ℝ → ℝ → E →L[ℝ] E} {dStep : ℝ → E →L[ℝ] E}
    {L D : E →L[ℝ] E} (u : ℝ) (hstep₀ : step 0 u = 1) (hdStep₀ : dStep 0 = 0)
    (hstep : HasDerivWithinAt (fun δ => step δ u) (L + u • D) (Set.Ici 0) 0)
    (hdStep : HasDerivWithinAt dStep D (Set.Ici 0) 0)
    (hfreq : ∀ δ, 0 ≤ δ → HasDerivAt (step δ) (dStep δ) u) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => (step (t / m) u ^ m, deriv (fun w => step (t / m) w ^ m) u))
      atTop (𝓝 (NormedSpace.exp (t • (L + u • D)),
        deriv (fun w : ℝ => NormedSpace.exp (t • (L + w • D))) u)) := by
  have h := tendsto_tangentLift_step_pow_exp hstep₀ hdStep₀ hstep hdStep ht
  have hUpper := tangentUpperLeft.continuous.continuousAt.tendsto.comp h
  have hLower := tangentLowerLeft.continuous.continuousAt.tendsto.comp h
  have hUpper' :
      Tendsto (fun m : ℕ => step (t / m) u ^ m) atTop
        (𝓝 (NormedSpace.exp (t • (L + u • D)))) := by
    simpa only [Function.comp_def, tangentUpperLeft_pow, ← tangentLift_smul, tangentUpperLeft_exp]
      using hUpper
  have hLower' :
      Tendsto (fun m : ℕ => deriv (fun w => step (t / m) w ^ m) u) atTop
        (𝓝 (deriv (fun w : ℝ => NormedSpace.exp (t • (L + w • D))) u)) := by
    rw [(hasDerivAt_frequency_exp_tangentLowerLeft L D t u).deriv]
    apply hLower.congr
    intro m
    exact (hasDerivAt_pow_tangentLowerLeft (hfreq (t / m) (div_nonneg ht (Nat.cast_nonneg m))) m).deriv.symm
  exact hUpper'.prodMk_nhds hLower'

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tangentLowerLeft_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tangentUpperLeft_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_tangentLowerLeft_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_tangentLift_le,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tangentLift_smul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.hasDerivAt_pow_tangentLowerLeft,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tangentUpperLeft_exp,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.hasDerivAt_exp_add_smul_tangentLowerLeft,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.hasDerivAt_frequency_exp_tangentLowerLeft,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tendsto_step_pow_and_frequency_deriv_exp] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
