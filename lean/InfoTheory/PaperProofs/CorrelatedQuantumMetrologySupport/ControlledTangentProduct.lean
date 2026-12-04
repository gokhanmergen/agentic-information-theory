import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Elab.Command

/-! Equal-step products and their frequency tangents in operator norm. -/

open Filter Asymptotics
open scoped Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

section ProductLimit

variable {A : Type*} [NormedRing A]

private theorem norm_pow_le_of_bound (h₁ : ‖(1 : A)‖ ≤ 1)
    {a : A} {c : ℝ} (ha : ‖a‖ ≤ c) (n : ℕ) : ‖a ^ n‖ ≤ c ^ n := by
  induction n with
  | zero => simpa using h₁
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul ih ha (norm_nonneg _) (pow_nonneg ((norm_nonneg a).trans ha) n))

/-- Telescoping with a common norm bound at least one. The factors can fail to commute. -/
theorem norm_pow_sub_pow_le_of_bound (h₁ : ‖(1 : A)‖ ≤ 1)
    {a b : A} {c : ℝ} (hc : 1 ≤ c) (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have telescope : a ^ (n + 1) - b ^ (n + 1) =
        (a ^ n - b ^ n) * a + b ^ n * (a - b) := by
      simp only [pow_succ, sub_mul, mul_sub]
      abel
    rw [telescope]
    calc
      _ ≤ ‖a ^ n - b ^ n‖ * ‖a‖ + ‖b ^ n‖ * ‖a - b‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ((n : ℝ) * ‖a - b‖ * c ^ n) * c + c ^ n * ‖a - b‖ :=
        add_le_add
          (mul_le_mul ih ha (norm_nonneg _) (le_trans (norm_nonneg _) ih))
          (mul_le_mul_of_nonneg_right (norm_pow_le_of_bound h₁ hb n) (norm_nonneg _))
      _ ≤ ((n : ℝ) * ‖a - b‖ * c ^ n) * c + c ^ n * ‖a - b‖ * c :=
        add_le_add (le_refl _) (le_mul_of_one_le_right
          (mul_nonneg (pow_nonneg (zero_le_one.trans hc) n) (norm_nonneg _)) hc)
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ * c ^ (n + 1) := by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        ring

variable [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A positive-time equal-step product tends in norm to the exponential of the one-sided
generator. The assumption on the unit also allows the trivial algebra. -/
theorem tendsto_step_pow_exp (h₁ : ‖(1 : A)‖ ≤ 1) {K : ℝ → A} {G : A}
    (hK₀ : K 0 = 1) (hK : HasDerivWithinAt K G (Set.Ici 0) 0) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => K (t / m) ^ m) atTop (𝓝 (NormedSpace.exp (t • G))) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [hK₀]
  let step : ℕ → ℝ := fun n => t / n
  have hstep : Tendsto step atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t,
      Eventually.of_forall fun n => div_nonneg ht.le (Nat.cast_nonneg n)⟩
  have hderivExp : HasDerivWithinAt (fun h : ℝ => NormedSpace.exp (h • G)) G
      (Set.Ici 0) 0 := by
    simpa using (hasDerivAt_exp_smul_const G (0 : ℝ)).hasDerivWithinAt
  have hremK : (fun h : ℝ => K h - 1 - h • G) =o[𝓝[Set.Ici 0] 0] fun h => h := by
    simpa only [hK₀, sub_zero] using hK.isLittleO
  have hremExp : (fun h : ℝ => NormedSpace.exp (h • G) - 1 - h • G)
      =o[𝓝[Set.Ici 0] 0] fun h => h := by
    simpa only [sub_zero, zero_smul, NormedSpace.exp_zero] using hderivExp.isLittleO
  have hdiff : (fun h : ℝ => K h - NormedSpace.exp (h • G))
      =o[𝓝[Set.Ici 0] 0] fun h => h :=
    (hremK.sub hremExp).congr_left (fun _ => by abel)
  let C : ℝ := ‖G‖ + 1
  have le_bound {a : A} {h : ℝ} (hh : 0 ≤ h) (ha : ‖a - 1 - h • G‖ ≤ ‖h‖) :
      ‖a‖ ≤ Real.exp (C * h) := calc
    ‖a‖ = ‖(a - 1 - h • G) + (1 + h • G)‖ := by congr 1; abel
    _ ≤ ‖a - 1 - h • G‖ + (‖(1 : A)‖ + ‖h • G‖) :=
      (norm_add_le _ _).trans (add_le_add (le_refl _) (norm_add_le _ _))
    _ ≤ C * h + 1 := by
      rw [norm_smul, Real.norm_of_nonneg hh] at *
      dsimp [C]
      linarith
    _ ≤ _ := Real.add_one_le_exp _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d : ℝ := ε / (2 * (t * Real.exp (C * t)))
  have hden : 0 < t * Real.exp (C * t) := mul_pos ht (Real.exp_pos _)
  have hd : 0 < d := div_pos hε (mul_pos (by norm_num) hden)
  have hdsmall : d * (t * Real.exp (C * t)) < ε := by
    have hhalf : d * (t * Real.exp (C * t)) = ε / 2 := by
      dsimp [d]
      field_simp
    rw [hhalf]
    linarith
  filter_upwards [hstep.eventually (hremK.bound zero_lt_one),
    hstep.eventually (hremExp.bound zero_lt_one), hstep.eventually (hdiff.bound hd),
    eventually_gt_atTop (0 : ℕ)] with m hmK hmExp hmDiff hm
  have hhr : 0 ≤ step m := div_nonneg ht.le (Nat.cast_nonneg m)
  have hmulStep : (m : ℝ) * step m = t := by
    dsimp [step]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  have hpowE : (NormedSpace.exp (step m • G)) ^ m = NormedSpace.exp (t • G) := by
    letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hmulStep]
  have hpowR : (Real.exp (C * step m)) ^ m = Real.exp (C * t) := by
    rw [← Real.exp_nat_mul, mul_left_comm, hmulStep]
  have hKbound := le_bound hhr (by simpa only [one_mul] using hmK)
  have hEbound := le_bound hhr (by simpa only [one_mul] using hmExp)
  rw [dist_eq_norm, ← hpowE]
  calc
    _ ≤ (m : ℝ) * ‖K (step m) - NormedSpace.exp (step m • G)‖ *
        (Real.exp (C * step m)) ^ m :=
      norm_pow_sub_pow_le_of_bound h₁
        (Real.one_le_exp (mul_nonneg (by dsimp [C]; positivity) hhr)) hKbound hEbound m
    _ ≤ (m : ℝ) * (d * ‖step m‖) * (Real.exp (C * step m)) ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmDiff (Nat.cast_nonneg m))
        (by positivity)
    _ = d * (t * Real.exp (C * t)) := by
      rw [hpowR, Real.norm_of_nonneg hhr, mul_left_comm (m : ℝ) d, hmulStep]
      ring
    _ < ε := hdsmall

end ProductLimit

section TangentLift

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous linear map and its tangent act on the state and tangent pair. -/
def tangentLift (L D : E →L[ℝ] E) : (E × E) →L[ℝ] (E × E) :=
  (L.comp (fst ℝ E E)).prod ((D.comp (fst ℝ E E)) + (L.comp (snd ℝ E E)))

@[simp]
theorem tangentLift_apply (L D : E →L[ℝ] E) (p : E × E) :
    tangentLift L D p = (L p.1, D p.1 + L p.2) := rfl

@[simp]
theorem tangentLift_one_zero : tangentLift (1 : E →L[ℝ] E) 0 = 1 := by
  exact ContinuousLinearMap.ext fun p => by simp

theorem tangentLift_mul (L D M V : E →L[ℝ] E) :
    tangentLift L D * tangentLift M V = tangentLift (L * M) (D * M + L * V) := by
  exact ContinuousLinearMap.ext fun p => by simp [mul_apply_eq_comp, add_assoc]

private noncomputable def tangentLiftCLM :
    ((E →L[ℝ] E) × (E →L[ℝ] E)) →L[ℝ] ((E × E) →L[ℝ] (E × E)) :=
  ({
    toFun := fun p => tangentLift p.1 p.2
    map_add' := by
      intro p q
      apply ContinuousLinearMap.ext
      intro x
      apply Prod.ext <;> simp [add_left_comm, add_comm]
    map_smul' := by
      intro r p
      exact ContinuousLinearMap.ext fun x => by simp [smul_add]
  } : ((E →L[ℝ] E) × (E →L[ℝ] E)) →ₗ[ℝ] ((E × E) →L[ℝ] (E × E))).mkContinuous 2
    (fun p => by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      simp only [LinearMap.coe_mk, AddHom.coe_mk, tangentLift_apply, Prod.norm_def]
      change max ‖p.1 x.1‖ ‖p.2 x.1 + p.1 x.2‖ ≤
        2 * max ‖p.1‖ ‖p.2‖ * max ‖x.1‖ ‖x.2‖
      have h₁ : ‖p.1 x.1‖ ≤ max ‖p.1‖ ‖p.2‖ * max ‖x.1‖ ‖x.2‖ :=
        (p.1.le_opNorm _).trans (by gcongr <;> exact le_max_left ..)
      have h₂ : ‖p.2 x.1‖ ≤ max ‖p.1‖ ‖p.2‖ * max ‖x.1‖ ‖x.2‖ :=
        (p.2.le_opNorm _).trans
          (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (le_max_left _ _)))
      have h₃ : ‖p.1 x.2‖ ≤ max ‖p.1‖ ‖p.2‖ * max ‖x.1‖ ‖x.2‖ :=
        (p.1.le_opNorm _).trans
          (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (le_max_left _ _)))
      refine max_le (h₁.trans ?_) ((norm_add_le _ _).trans ?_) <;>
        nlinarith [norm_nonneg (p.1 x.1)])

theorem hasDerivWithinAt_tangentLift {L D : ℝ → E →L[ℝ] E} {LG DG : E →L[ℝ] E}
    {s : Set ℝ} {u : ℝ} (hL : HasDerivWithinAt L LG s u)
    (hD : HasDerivWithinAt D DG s u) :
    HasDerivWithinAt (fun v => tangentLift (L v) (D v)) (tangentLift LG DG) s u :=
  (tangentLiftCLM (E := E)).hasFDerivAt.comp_hasDerivWithinAt u (hL.prodMk hD)

variable [CompleteSpace E]

/-- The state and frequency-tangent transfers have a common continuous-time limit. -/
theorem tendsto_tangentLift_step_pow_exp {step dStep : ℝ → E →L[ℝ] E}
    {L DL : E →L[ℝ] E} (hstep₀ : step 0 = 1) (hdStep₀ : dStep 0 = 0)
    (hstep : HasDerivWithinAt step L (Set.Ici 0) 0)
    (hdStep : HasDerivWithinAt dStep DL (Set.Ici 0) 0) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => tangentLift (step (t / m)) (dStep (t / m)) ^ m) atTop
      (𝓝 (NormedSpace.exp (t • tangentLift L DL))) :=
  tendsto_step_pow_exp ContinuousLinearMap.norm_id_le
    (by rw [hstep₀, hdStep₀, tangentLift_one_zero]) (hasDerivWithinAt_tangentLift hstep hdStep) ht

end TangentLift

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.norm_pow_sub_pow_le_of_bound,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tendsto_step_pow_exp,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tangentLift_apply,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tangentLift_one_zero,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tangentLift_mul,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.hasDerivWithinAt_tangentLift,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.tendsto_tangentLift_step_pow_exp] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
