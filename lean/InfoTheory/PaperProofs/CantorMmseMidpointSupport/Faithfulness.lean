import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Defs

/-!
# Faithfulness: the variational `mmse` versus the conditional-mean MMSE

The paper (eq. `(immse)`, following Wu–Verdú) defines
`mmse(X, γ) = E[(X - E[X | √γ X + Z])²]` on a probability space carrying independent `X` and
`Z ~ 𝒩(0,1)`. `condMeanMse P X Z γ` is exactly this quantity, with `E[X | Y]` Mathlib's
conditional expectation `P[X | σ(Y)]`, and `paperLowerMmseDim`/`paperUpperMmseDim` are the
paper's eq. `(mmse-dim-def)` built from it.

`mmse_le_condMeanMse`: the variational `mmse (law X) γ` is `≤ condMeanMse P X Z γ`
(Doob–Dynkin: `P[X | σ(Y)] = g ∘ Y` for a measurable `g`, which is an admissible estimator).
Consequently every lower bound on `mmse`, `lowerMmseDim`, `upperMmseDim` transfers to the
paper's quantities (`lowerMmseDim_le_paper`, `upperMmseDim_le_paper`).

Non-vacuity: `upperMmseDim_le_one` shows `D̲(μ) ≤ D̄(μ) ≤ 1` for every probability law `μ`
(estimator `y ↦ y/√γ`), so the lower bounds on `D̄(C_M)` are statements about a quantity in
`[0, 1]`, not about a junk value `∞`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-! ### Non-vacuity: `D̄ ≤ 1` -/

lemma lintegral_sq_gaussianReal :
    ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂(gaussianReal 0 1) = 1 := by
  have hmem : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop : AEMeasurable (fun x : ℝ => x) (gaussianReal 0 1))] at h
  simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
  simp [h]

/-- `mmse μ γ ≤ 1/γ` for every probability law `μ` and `γ > 0` (estimator `y ↦ y/√γ`). -/
theorem mmse_le_inv (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ) :
    mmse μ γ ≤ ENNReal.ofReal γ⁻¹ := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hss : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
  refine (mmse_le_lintegral μ γ (f := fun y => y / Real.sqrt γ) (by fun_prop)).trans_eq ?_
  have hpt : ∀ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - (Real.sqrt γ * p.1 + p.2) / Real.sqrt γ) ^ 2) =
      ENNReal.ofReal γ⁻¹ * ENNReal.ofReal (p.2 ^ 2) := by
    intro p
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le)]
    congr 1
    have : p.1 - (Real.sqrt γ * p.1 + p.2) / Real.sqrt γ = -(p.2 / Real.sqrt γ) := by
      field_simp; ring
    rw [this, neg_sq, div_pow, Real.sq_sqrt hγ.le]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp [lintegral_sq_gaussianReal]

/-- **Non-vacuity**: `D̄(μ) ≤ 1` for every probability law `μ` (hence also `D̲(μ) ≤ 1`). -/
theorem upperMmseDim_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : upperMmseDim μ ≤ 1 := by
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with γ hγ
  calc ENNReal.ofReal γ * mmse μ γ ≤ ENNReal.ofReal γ * ENNReal.ofReal γ⁻¹ := by
        gcongr; exact mmse_le_inv μ hγ
    _ = 1 := by rw [← ENNReal.ofReal_mul hγ.le, mul_inv_cancel₀ hγ.ne']; simp

lemma lowerMmseDim_le_upperMmseDim (μ : Measure ℝ) : lowerMmseDim μ ≤ upperMmseDim μ :=
  Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)

lemma isProbabilityMeasure_cantorLaw {M : ℕ} (hM : 2 ≤ M) :
    IsProbabilityMeasure (cantorLaw M) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_cantorMap hM).aemeasurable).mpr inferInstance

/-- `D̲(C_M) ≤ D̄(C_M) ≤ 1`: the Cantor dimensions are finite (the main theorems are not
vacuous). -/
theorem cantor_dims_le_one {M : ℕ} (hM : 2 ≤ M) :
    lowerMmseDim (cantorLaw M) ≤ upperMmseDim (cantorLaw M) ∧ upperMmseDim (cantorLaw M) ≤ 1 :=
  haveI := isProbabilityMeasure_cantorLaw hM
  ⟨lowerMmseDim_le_upperMmseDim _, upperMmseDim_le_one _⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The paper's MMSE `E[(X - E[X | Y])²]`, `Y = √γ X + Z`, with `E[X | Y] = P[X | σ(Y)]`. -/
noncomputable def condMeanMse (P : Measure Ω) (X Z : Ω → ℝ) (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((X ω - (P[X | MeasurableSpace.comap
    (fun ω => Real.sqrt γ * X ω + Z ω) inferInstance]) ω) ^ 2) ∂P

/-- The paper's upper MMSE dimension (eq. `(mmse-dim-def)`) built from `condMeanMse`. -/
noncomputable def paperUpperMmseDim (P : Measure Ω) (X Z : Ω → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun γ : ℝ => ENNReal.ofReal γ * condMeanMse P X Z γ) Filter.atTop

/-- The paper's lower MMSE dimension (eq. `(mmse-dim-def)`) built from `condMeanMse`. -/
noncomputable def paperLowerMmseDim (P : Measure Ω) (X Z : Ω → ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun γ : ℝ => ENNReal.ofReal γ * condMeanMse P X Z γ) Filter.atTop

variable {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}

/-- The variational MMSE of the law of `X` is at most the conditional-mean MSE. -/
theorem mmse_le_condMeanMse (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z P)
    (hZlaw : P.map Z = gaussianReal 0 1) (γ : ℝ) :
    mmse (P.map X) γ ≤ condMeanMse P X Z γ := by
  set Y : Ω → ℝ := fun ω => Real.sqrt γ * X ω + Z ω
  obtain ⟨g, hg, hEq⟩ :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap Y inferInstance) (μ := P)
      (f := X)).exists_eq_measurable_comp
  have hgm : Measurable g := hg.measurable
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - g (Real.sqrt γ * p.1 + p.2)) ^ 2) := by
    fun_prop
  calc mmse (P.map X) γ
      ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - g (Real.sqrt γ * p.1 + p.2)) ^ 2)
          ∂((P.map X).prod (gaussianReal 0 1)) := mmse_le_lintegral _ _ hgm
    _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - g (Real.sqrt γ * p.1 + p.2)) ^ 2)
          ∂(P.map fun ω => (X ω, Z ω)) := by
        rw [← hZlaw, hind.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable]
    _ = condMeanMse P X Z γ := by
        rw [lintegral_map hF (hX.prodMk hZ), condMeanMse, hEq]
        rfl

theorem upperMmseDim_le_paper (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z P)
    (hZlaw : P.map Z = gaussianReal 0 1) :
    upperMmseDim (P.map X) ≤ paperUpperMmseDim P X Z :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall fun γ =>
    mul_le_mul' le_rfl (mmse_le_condMeanMse hX hZ hind hZlaw γ))

theorem lowerMmseDim_le_paper (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z P)
    (hZlaw : P.map Z = gaussianReal 0 1) :
    lowerMmseDim (P.map X) ≤ paperLowerMmseDim P X Z :=
  Filter.liminf_le_liminf (Filter.Eventually.of_forall fun γ =>
    mul_le_mul' le_rfl (mmse_le_condMeanMse hX hZ hind hZlaw γ))

end InfoTheory.PaperProofs.CantorMmseMidpoint
