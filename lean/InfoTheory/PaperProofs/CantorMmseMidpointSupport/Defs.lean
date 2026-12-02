import Mathlib

/-!
# Definitions for the Cantor MMSE midpoint formalization

Standalone definitions (the repository's `Core` has no scalar MMSE of a general law):

* `mmse μ γ` — the scalar MMSE of `X ~ μ` observed as `Y = √γ X + Z`, `Z ~ 𝒩(0,1)`
  independent of `X`, in the variational form `inf_f E[(X - f(Y))²]` over measurable
  estimators `f`, valued in `ℝ≥0∞`. Since the conditional mean `E[X | Y]` is a measurable
  function of `Y`, this is `≤ E[(X - E[X | Y])²]` (paper eq. `(immse)`'s `mmse`; proved
  as `mmse_le_condMeanMse` in `Faithfulness.lean`), and the two are equal by `L²`-optimality of the conditional mean. Lower
  bounds on `mmse` therefore transfer verbatim to the paper's `mmse`.
* `lowerMmseDim μ`, `upperMmseDim μ` — `liminf`/`limsup` of `γ · mmse μ γ` as `γ → ∞`,
  paper eq. `(mmse-dim-def)` (Wu–Verdú 2011, Def. 1), in `ℝ≥0∞` (no boundedness side
  conditions, no junk values).
* `coin` — the fair coin on `Bool`; `rademacher` — the uniform law on `{-1, +1}`.
* `cantorMap M b = ∑_{k ≥ 0} (M - 1) b_k M^{-(k+1)}` and `cantorLaw M`, the law of
  `C_M = ∑_{j ≥ 1} (M - 1) B_j M^{-j}` with `B_j` i.i.d. `Bern(1/2)` (paper eq. `(CM-def)`;
  digit `k` here is the paper's `B_{k+1}`), realized as the push-forward of the infinite
  product `Measure.infinitePi (fun _ => coin)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- **Scalar MMSE** (paper eq. `(immse)`): for `X ~ μ`, `Z ~ 𝒩(0,1)` independent (joint law
`μ ⊗ 𝒩(0,1)`) and `Y = √γ X + Z`,
`mmse μ γ = inf_{f measurable} E[(X - f(Y))²] ∈ [0, ∞]`. -/
noncomputable def mmse (μ : Measure ℝ) (γ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℝ → ℝ) (_ : Measurable f),
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - f (Real.sqrt γ * p.1 + p.2)) ^ 2)
      ∂(μ.prod (gaussianReal 0 1))

/-- **Upper MMSE dimension** (paper eq. `(mmse-dim-def)`):
`D̄(X) = limsup_{γ → ∞} γ · mmse(X, γ)`. -/
noncomputable def upperMmseDim (μ : Measure ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun γ : ℝ => ENNReal.ofReal γ * mmse μ γ) Filter.atTop

/-- **Lower MMSE dimension** (paper eq. `(mmse-dim-def)`):
`D̲(X) = liminf_{γ → ∞} γ · mmse(X, γ)`. -/
noncomputable def lowerMmseDim (μ : Measure ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun γ : ℝ => ENNReal.ofReal γ * mmse μ γ) Filter.atTop

/-- The fair coin `Bern(1/2)` on `Bool` (`true ↔ 1`). -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- The Rademacher law `Unif{-1, +1}`. -/
noncomputable def rademacher : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (-1))

/-- The `k`-th term `(M - 1) b_k / M^{k+1}` of the Cantor series. -/
noncomputable def cantorTerm (M : ℕ) (b : ℕ → Bool) (k : ℕ) : ℝ :=
  ((M : ℝ) - 1) * (if b k then 1 else 0) / (M : ℝ) ^ (k + 1)

/-- The Cantor map `b ↦ ∑_{k ≥ 0} (M - 1) b_k M^{-(k+1)}`. -/
noncomputable def cantorMap (M : ℕ) (b : ℕ → Bool) : ℝ :=
  ∑' k, cantorTerm M b k

/-- **The symmetric `M`-ary Cantor law** (paper eq. `(CM-def)`): the law of
`C_M = ∑_{j ≥ 1} (M - 1) B_j M^{-j}`, `B_j` i.i.d. `Bern(1/2)`. -/
noncomputable def cantorLaw (M : ℕ) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ => coin)).map (cantorMap M)

/-! ### Basic facts -/

instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, smul_apply, add_apply, Measure.dirac_apply_of_mem,
    Set.mem_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel] <;> norm_num

instance : IsProbabilityMeasure rademacher := by
  constructor
  simp only [rademacher, smul_apply, add_apply, Measure.dirac_apply_of_mem,
    Set.mem_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel] <;> norm_num

/-- Any measurable estimator gives an upper bound: in particular `mmse μ γ ≤ E[(X - E[X|Y])²]`
for any measurable version `x̂` of the conditional mean, so lower bounds on `mmse` are lower
bounds on the paper's `mmse`. -/
theorem mmse_le_lintegral (μ : Measure ℝ) (γ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    mmse μ γ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - f (Real.sqrt γ * p.1 + p.2)) ^ 2)
      ∂(μ.prod (gaussianReal 0 1)) :=
  iInf₂_le f hf

lemma cantorTerm_nonneg {M : ℕ} (hM : 1 ≤ M) (b : ℕ → Bool) (k : ℕ) :
    0 ≤ cantorTerm M b k := by
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold cantorTerm
  apply div_nonneg
  · apply mul_nonneg (by linarith)
    split_ifs <;> norm_num
  · positivity

lemma cantorTerm_le {M : ℕ} (hM : 1 ≤ M) (b : ℕ → Bool) (k : ℕ) :
    cantorTerm M b k ≤ ((M : ℝ) - 1) / (M : ℝ) ^ (k + 1) := by
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  unfold cantorTerm
  apply div_le_div_of_nonneg_right _ (by positivity)
  split_ifs <;> nlinarith

lemma summable_geom_cantor {M : ℕ} (hM : 2 ≤ M) :
    Summable (fun k : ℕ => ((M : ℝ) - 1) / (M : ℝ) ^ (k + 1)) := by
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hr : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg : Summable (fun k : ℕ => ((M : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hr
  have := hg.mul_left (((M : ℝ) - 1) / M)
  refine this.congr fun k => ?_
  rw [pow_succ, inv_pow]
  field_simp

lemma summable_cantorTerm {M : ℕ} (hM : 2 ≤ M) (b : ℕ → Bool) :
    Summable (cantorTerm M b) :=
  (summable_geom_cantor hM).of_nonneg_of_le (cantorTerm_nonneg (by omega) b)
    (cantorTerm_le (by omega) b)

lemma measurable_cantorMap {M : ℕ} (hM : 2 ≤ M) : Measurable (cantorMap M) := by
  have hterm : ∀ k, Measurable fun b : ℕ → Bool => cantorTerm M b k := by
    intro k
    have : Measurable fun b : ℕ → Bool => b k := measurable_pi_apply k
    unfold cantorTerm
    exact Measurable.div_const (Measurable.const_mul
      (Measurable.ite (measurableSet_eq_fun this measurable_const) measurable_const
        measurable_const) _) _
  have heq : cantorMap M = fun b => (∑' k, ENNReal.ofReal (cantorTerm M b k)).toReal := by
    funext b
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    unfold cantorMap
    congr 1
    funext k
    rw [ENNReal.toReal_ofReal (cantorTerm_nonneg (by omega) b k)]
  rw [heq]
  exact (Measurable.tsum fun k => (hterm k).ennreal_ofReal).ennreal_toReal

end InfoTheory.PaperProofs.CantorMmseMidpoint
