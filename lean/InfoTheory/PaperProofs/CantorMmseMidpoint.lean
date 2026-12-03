import InfoTheory.PaperProofs.CantorMmseMidpointSupport.GeneralStrictRisk
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.LargeBase
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.C3Quantitative
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.DimensionTransfer
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.StrictRisk
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.ClusterProfile
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Posterior
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Quadrature
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.FiniteCantorLaw
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.FineTailRisk
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.CantorTruncationLaw
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Truncation
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Genie
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Numerics
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Faithfulness
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Profile
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.SingleCrossing
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.RademacherSharp
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.RiemannNumerics

/-!
# Lean proofs for "Disproof of the Wu–Verdú midpoint conjecture for Cantor MMSE dimensions"
(`paper/cantor-mmse-midpoint-disproof`)

Kernel-checked proofs of the analytic core of Theorem 1: the Rademacher lower bound (Lemma 1),
the universal bound `D̄(C_M) ≥ c_*`, and the strict failure of the Wu–Verdú midpoint identity
for every `M ≥ 22` (closed form) and every `M ≥ 19` (certified Riemann sum). All objects are defined from scratch in
`CantorMmseMidpointSupport/Defs.lean` (the repository's `Core` has no scalar MMSE of a general
law):

* `mmse μ γ = inf_{f measurable} E[(X - f(√γ X + Z))²]`, `X ~ μ`, `Z ~ 𝒩(0,1)` independent —
  the paper's `mmse(X, γ) = E[(X - E[X | √γ X + Z])²]` of eq. `(immse)` (equal, by optimality of
  the conditional mean; the Lean value is `≤` the paper's for every law, `mmse_le_condMeanMse`,
  so every lower bound below holds verbatim for the paper's `mmse`, see the `*_condMean`
  theorems);
* `lowerMmseDim`, `upperMmseDim`: `liminf`/`limsup_{γ → ∞} γ · mmse(X, γ)` in `ℝ≥0∞`,
  eq. `(mmse-dim-def)`;
* `cantorLaw M`: the law of `C_M = ∑_{j ≥ 1} (M-1) B_j M^{-j}`, `B_j` i.i.d. `Bern(1/2)`,
  eq. `(CM-def)`, as a push-forward of `Measure.infinitePi`;
* `rademacher`: `Unif{±1}`; `cStar = sup_{s > 0} s · mmse(R, s)`, eq. `(cstar)`.

| paper | Lean |
|---|---|
| (sanity, non-vacuity) `D̲(C_M) ≤ D̄(C_M) ≤ 1`; `mmse ≤ E[(X - E[X|Y])²]` | `cantor_dims_le_one`, `mmse_le_condMeanMse` |
| Lemma 1 / Thm 1 Part 1, eq. `(rad-lb)` (`s ≥ 0`) | `rademacher_identity_and_bound` |
| eq. `(cstar-lb)` / `(cstar-explicit)`: `c_* ≥ √2 e^{-1/√2}/√(1+√2)` | `cstar_lb_sqrt_two` |
| `c_* > 48/107` (rational evaluation point `s = 7/5`, used for `M ≥ 22`) | `cstar_gt` |
| Thm 1 Part 2, `D̄(C_M) ≥ c_*` (for every `M ≥ 2`) | `theorem1_part2_upper_ge_cstar` |
| Thm 1 Part 3, `D̲(C_M) < d_R(C_M) < D̄(C_M)` for `M ≥ 5` | `theorem1_part3_strict_oscillation` (published profile and regularity hypotheses) |
| Lemma 2, eq. `(sc-interval)` | `single_crossing_interval_bound` (positive/subunit scaled MMSE and published single crossing) |
| Lemma 2 for every nondegenerate finite Cantor truncation | `finiteCantorLaw_single_crossing_interval` |
| Thm 2, base-three peak, base-four dimension inequalities and all-base nonexistence | `theorem2_base3_peak`, `theorem2_base4`, `theorem2_dimension_nonexistence` |
| Thm 1 Part 3, eq. `(mid-fail-M)` for every `M ≥ 22` | `theorem1_part3_midpoint_fails` |
| `mmse(R, s) ≥ e^{-s/2} E[sech(√s Z)]` (inequality half of the identity in `(rad-lb)`) | `mmse_rademacher_ge_lintegral_sech` |
| Riemann lower bound `c_* > 42/89 > 2 ln 2 / ln 19` (`s = 3/2`, `h = 1/40`, `[0, 3]`) | `cstar_gt_riemann` |
| Thm 1 Part 3, eq. `(mid-fail-M)` extended to every `M ≥ 19` | `theorem1_part3_midpoint_fails_19` |
| the same Theorem 1 statements with the paper's conditional-mean MMSE `E[(X - E[X|Y])²]` on any probability space carrying independent `X ~ C_M`, `Z ~ 𝒩(0,1)` | `theorem1_part2_condMean`, `theorem1_part3_dR_lt_upper_condMean`, `theorem1_part3_midpoint_fails_condMean`, `theorem1_part3_midpoint_fails_19_condMean` |

Here `d_R(C_M)` is written out as its classical value `ln 2 / ln M` (Wu–Verdú 2011,
Theorem 4 and eq. (127)). Their Theorem 16 and Appendix F supply the published log-coordinate
profile used as a hypothesis in the strict lower oscillation proof. The Gaussian infimum for the exact finite Cantor law equals the reflected
posterior-variance integral. The midpoint bounds include the infinite Gaussian
observation tail. A general finite-input independent-shift theorem proves the
variance-dependent MMSE increment. The Cantor digit factorization gives the exact residual moment and the integrated cluster bound.
The increasing cluster limit equals the published log-SNR profile.
The paper's
1,000-cell Riemann bound and finite inequalities for C3 and C4 have a separate certified
interval evaluation.
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Asymptotics

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- `c_* = sup_{s > 0} s · mmse(R, s)` (paper eq. `(cstar)`), in `ℝ≥0∞`. -/
noncomputable def cStar : ℝ≥0∞ := ⨆ (s : ℝ) (_ : 0 < s), ENNReal.ofReal s * mmse rademacher s

/-- **Lemma 3 / Theorem 1, Part 1, eq. `(rad-lb)`** (inequality half): for every `s ≥ 0`,
`mmse(R, s) ≥ e^{-s/2} / √(1 + s)`. -/
theorem lemma3_rad_lb (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (rexp (-s / 2) / √(1 + s)) ≤ mmse rademacher s :=
  mmse_rademacher_ge s hs

/-- **Lemma 1 / Theorem 1(1), eq. (rad-lb)**, in the paper's Gaussian expectation form. -/
theorem rademacher_identity_and_bound (s : ℝ) (hs : 0 ≤ s) :
    mmse rademacher s =
      ENNReal.ofReal (rexp (-s / 2) * ∫ z, (Real.cosh (√s * z))⁻¹ ∂(gaussianReal 0 1)) ∧
    ENNReal.ofReal (rexp (-s / 2) / √(1 + s)) ≤ mmse rademacher s :=
  ⟨mmse_rademacher_eq_gaussian_sech s hs, lemma3_rad_lb s hs⟩

/-- `s e^{-s/2}/√(1+s) ≤ c_*` for every `s > 0`. -/
lemma closedForm_le_cStar {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s * rexp (-s / 2) / √(1 + s)) ≤ cStar := by
  refine le_trans ?_ (le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) =>
    ENNReal.ofReal s * mmse rademacher s) s hs)
  rw [mul_div_assoc, ENNReal.ofReal_mul hs.le]
  gcongr
  exact lemma3_rad_lb s hs.le

/-- **Eq. `(cstar-lb)` / `(cstar-explicit)`**: `c_* ≥ √2 e^{-1/√2} / √(1 + √2)`. -/
theorem cstar_lb_sqrt_two :
    ENNReal.ofReal (√2 * rexp (-1 / √2) / √(1 + √2)) ≤ cStar := by
  have h := closedForm_le_cStar (s := √2) (by positivity)
  have h2 : -√2 / 2 = -1 / √2 := by
    have : (0 : ℝ) < √2 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rwa [h2] at h

/-- `c_* > 48/107`, via the closed form at the rational point `s = 7/5`. -/
theorem cstar_gt : ENNReal.ofReal (48 / 107) < cStar :=
  lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) closedForm_gt)).mpr closedForm_gt)
    (closedForm_le_cStar (s := 7 / 5) (by norm_num))

/-- **Theorem 1, Part 2 (`D̄(C_M) ≥ c_*`)**: for every `M ≥ 2` (the paper states `M ≥ 3`),
`c_* ≤ D̄(C_M)`. Proof: genie on the digit `B_{j+1}` at `γ_j = s/a_j² → ∞`. -/
theorem theorem1_part2_upper_ge_cstar {M : ℕ} (hM : 2 ≤ M) :
    cStar ≤ upperMmseDim (cantorLaw M) :=
  iSup₂_le fun _ hs => upperMmseDim_cantor_ge hM hs

/-- **Theorem 1, Part 3, upper half of the strict oscillation**: for every `M ≥ 5`,
`d_R(C_M) = ln 2 / ln M < D̄(C_M)`. -/
theorem theorem1_part3_dR_lt_upper {M : ℕ} (hM : 5 ≤ M) :
    ENNReal.ofReal (Real.log 2 / Real.log M) < upperMmseDim (cantorLaw M) := by
  refine lt_trans ?_ ((cstar_gt).trans_le (theorem1_part2_upper_ge_cstar (M := M) (by omega)))
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
  linarith [log_two_div_log_lt_of_5_le hM]

/-- **Theorem 1(3), strict oscillation**. Wu–Verdú (2011), Theorem 16 and
Appendix F, Lemma 9 supply the Gaussian profile. Guo–Wu–Shamai–Verdú (2011),
Proposition 7 supplies positive-SNR continuity. -/
theorem theorem1_part3_strict_oscillation {M : ℕ} (hM : 5 ≤ M) {ψ : ℝ → ℝ}
    (hprofile : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    (hcontinuous : ContinuousOn (fun γ => (mmse (cantorLaw M) γ).toReal) (Ioi 0)) :
    lowerMmseDim (cantorLaw M) < ENNReal.ofReal (Real.log 2 / Real.log M) ∧
      ENNReal.ofReal (Real.log 2 / Real.log M) < upperMmseDim (cantorLaw M) :=
  ⟨cantor_lower_lt_dimension_of_profile (by omega) hprofile hcontinuous
    (theorem1_part3_dR_lt_upper hM), theorem1_part3_dR_lt_upper hM⟩

/-- The all-base nonexistence conclusion in Theorem 2. The two peak
comparisons refer to finite midpoint computations, and the base-three log
comparison is certified by Arb. The log profile is Wu and Verdú (2011),
Theorems 4 and 16 and Appendix F, Lemma 9. The positive-SNR continuity
comes from Guo et al. (2011), Proposition 7. -/
theorem theorem2_dimension_nonexistence {M : ℕ} (hM : 3 ≤ M) {ψ : ℝ → ℝ}
    (hprofile : WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
      (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    (hcontinuous : ContinuousOn (fun γ => (mmse (cantorLaw M) γ).toReal) (Ioi 0))
    (h3 : (0.640861973342 : ℝ) ≤
      finiteCantorMidpointLower 3 2 5 (11412365/10000000) (1/70) 722)
    (h3log : Real.log 2 / Real.log 3 < 0.640861973342)
    (h4 : (0.53637197433 : ℝ) ≤ finiteCantorMidpointLower 4 1 2 1 (1/40) 240) :
    let d := ENNReal.ofReal (Real.log 2 / Real.log M)
    lowerMmseDim (cantorLaw M) < d ∧ d < upperMmseDim (cantorLaw M) ∧
      ¬ ∃ l : ℝ≥0∞, Filter.Tendsto (fun γ : ℝ => ENNReal.ofReal γ * mmse (cantorLaw M) γ)
        Filter.atTop (nhds l) := by
  have hosc : lowerMmseDim (cantorLaw M) < ENNReal.ofReal (Real.log 2 / Real.log M) ∧
      ENNReal.ofReal (Real.log 2 / Real.log M) < upperMmseDim (cantorLaw M) := by
    rcases (show M = 3 ∨ M = 4 ∨ 5 ≤ M by omega) with rfl | rfl | hm
    · exact theorem2_base3_strict_oscillation hprofile hcontinuous h3 h3log
    · obtain ⟨_, _, _, _, _, hlo, hhi⟩ := theorem2_base4 hprofile hcontinuous h4
      exact ⟨hlo, hhi⟩
    · exact theorem1_part3_strict_oscillation hm hprofile hcontinuous
  refine ⟨hosc.1, hosc.2, ?_⟩
  rintro ⟨l, hl⟩
  have hlt := hosc.1.trans hosc.2
  rw [lowerMmseDim, upperMmseDim, hl.liminf_eq, hl.limsup_eq] at hlt
  exact (lt_irrefl l) hlt

/-- Theorem 2. The analytic reductions take only the finite directed
Arb comparisons and the published Gaussian profile, regularity, and
single-crossing premises documented by the component theorems. -/
theorem theorem2_certified_dimensions
    (hp : ∀ M : ℕ, 3 ≤ M → ∃ ψ,
      WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
        (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ)
    (hc : ∀ M : ℕ, 3 ≤ M → ContinuousOn (fun γ => (mmse (cantorLaw M) γ).toReal) (Ioi 0))
    (hx : ∀ m r, GaussianSingleCrossing (fun γ => (mmse (finiteCantorLaw 3 m r) γ).toReal))
    (hf : C3PeriodMidpointCertificate) (ht : C3TroughCertificate)
    (h3 : (0.640861973342 : ℝ) ≤
      finiteCantorMidpointLower 3 2 5 (11412365/10000000) (1/70) 722)
    (h4 : (0.53637197433 : ℝ) ≤ finiteCantorMidpointLower 4 1 2 1 (1/40) 240)
    (hlog : (0.621017740525+0.640861973342)/2 - Real.log 2/Real.log 3 ≥ 1.010336e-5) :
    let l := (lowerMmseDim (cantorLaw 3)).toReal
    let u := (upperMmseDim (cantorLaw 3)).toReal
    let q := ENNReal.ofReal 1 * mmse (finiteCantorLaw 4 1 2) 1
    let d := ENNReal.ofReal (Real.log 2/Real.log 4)
    (0.621017740525 ≤ l ∧ l ≤ 0.621592728651 ∧ 0.640861973342 ≤ u ∧
      1.010336e-5 ≤ (l+u)/2 - Real.log 2/Real.log 3) ∧
    (cantorClusterProfile 4 1 ≤ upperMmseDim (cantorLaw 4) ∧
      q ≤ cantorClusterProfile 4 1 ∧ ENNReal.ofReal 0.53637197433 ≤ q ∧
      d = ENNReal.ofReal (1/2) ∧ d < ENNReal.ofReal 0.53637197433) ∧
    ∀ M : ℕ, 3 ≤ M →
      let dim := ENNReal.ofReal (Real.log 2/Real.log M)
      lowerMmseDim (cantorLaw M) < dim ∧ dim < upperMmseDim (cantorLaw M) ∧
        ¬ ∃ l : ℝ≥0∞, Filter.Tendsto (fun γ : ℝ => ENNReal.ofReal γ*mmse (cantorLaw M) γ)
          Filter.atTop (nhds l) := by
  obtain ⟨ψ₃,hp₃⟩ := hp 3 (by decide)
  obtain ⟨ψ₄,hp₄⟩ := hp 4 (by decide)
  obtain ⟨ha,hb,hd,he,hf',_,_⟩ := theorem2_base4 hp₄ (hc 4 (by decide)) h4
  refine ⟨theorem2_base3_quantitative hp₃ hx hf ht h3 hlog,
    ⟨ha,hb,hd,he,hf'⟩,fun M hM => ?_⟩
  obtain ⟨ψ,hpM⟩ := hp M hM
  have hs : Real.log 2/Real.log 3 < 0.640861973342 := by linarith only [hlog]
  exact theorem2_dimension_nonexistence hM hpM (hc M hM) h3 hs h4

/-- **Theorem 1, Part 3, eq. `(mid-fail-M)`**: for every `M ≥ 22`, the Wu–Verdú midpoint
identity fails strictly,
`(D̲(C_M) + D̄(C_M)) / 2 > d_R(C_M) = ln 2 / ln M`. -/
theorem theorem1_part3_midpoint_fails {M : ℕ} (hM : 22 ≤ M) :
    ENNReal.ofReal (Real.log 2 / Real.log M) <
      (lowerMmseDim (cantorLaw M) + upperMmseDim (cantorLaw M)) / 2 := by
  have hup : ENNReal.ofReal (48 / 107) < upperMmseDim (cantorLaw M) :=
    cstar_gt.trans_le (theorem1_part2_upper_ge_cstar (M := M) (by omega))
  calc ENNReal.ofReal (Real.log 2 / Real.log M)
      < ENNReal.ofReal (24 / 107) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (log_two_div_log_lt_of_22_le hM)
    _ = ENNReal.ofReal (48 / 107) / 2 := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    _ ≤ upperMmseDim (cantorLaw M) / 2 := by gcongr
    _ ≤ (lowerMmseDim (cantorLaw M) + upperMmseDim (cantorLaw M)) / 2 := by
        gcongr; exact le_add_self

/-! ### Extension to `M ≥ 19` by a certified Riemann sum -/

lemma sechDensity_ge_gNum (x : ℝ) :
    (√(2 * π))⁻¹ * rexp (-(3 / 4)) * gNum x ≤ sechDensity (3 / 2) x := by
  unfold sechDensity gNum
  have hc1 := Real.cosh_pos (√(3 / 2) * x)
  have hc2 := Real.cosh_pos (49 / 40 * x)
  have hcosh : Real.cosh (√(3 / 2) * x) ≤ Real.cosh (49 / 40 * x) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    rw [abs_of_pos (by norm_num), Real.sqrt_le_left (by norm_num)]
    norm_num
  have he : rexp (-x ^ 2 / 2 - 3 / 2 / 2) = rexp (-(3 / 4)) * rexp (-x ^ 2 / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [he, mul_div_assoc, mul_div_assoc, mul_assoc]
  gcongr

/-- **Riemann extension (proof of Theorem 1, last paragraph)**: `c_* > 42/89`, from the
right-endpoint Riemann sum of `x ↦ φ(x) sech(√(3/2) x)` at `s = 3/2` with `h = 1/40` on
`[0, 3]` (both half-lines), in exact rational arithmetic. (`42/89 = 0.47191…`;
`2 ln 2 / ln 19 = 0.47082…`.) -/
theorem cstar_gt_riemann : ENNReal.ofReal (42 / 89) < cStar := by
  have hmm := mmse_rademacher_ge_riemann (3 / 2) (by norm_num) (h := 1 / 40) (by norm_num) 120
  have hc : ENNReal.ofReal (3 / 2) * mmse rademacher (3 / 2) ≤ cStar :=
    le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) => ENNReal.ofReal s * mmse rademacher s) (3 / 2)
      (by norm_num)
  -- the real-number inequality
  have hK : (√(2 * π))⁻¹ * rexp (-(3 / 4)) * 33.418852097971 ≤
      ∑ k ∈ Finset.range 120, sechDensity (3 / 2) ((k + 1) * (1 / 40)) := by
    calc (√(2 * π))⁻¹ * rexp (-(3 / 4)) * 33.418852097971
        ≤ (√(2 * π))⁻¹ * rexp (-(3 / 4)) *
            ∑ k ∈ Finset.range 120, gNum ((k + 1) * (1 / 40)) := by
          gcongr; exact sum_gNum_ge
      _ = ∑ k ∈ Finset.range 120,
            (√(2 * π))⁻¹ * rexp (-(3 / 4)) * gNum ((k + 1) * (1 / 40)) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun k _ => sechDensity_ge_gNum _
  generalize (∑ k ∈ Finset.range 120, sechDensity (3 / 2) ((k + 1) * (1 / 40))) = S at hmm hK
  have hsq : √(2 * π) < 2.5066285 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d6]
  have hsq0 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have he : rexp (3 / 4) ≤ 2.1170001 :=
    exp_le_of 0 (f := 3 / 4) (by norm_num) (by norm_num [abs_le]) (by norm_num [expUpper])
  have he0 : 0 < rexp (3 / 4) := Real.exp_pos _
  have hKlow : 1 / (2.5066285 * 2.1170001) ≤ (√(2 * π))⁻¹ * rexp (-(3 / 4)) := by
    rw [Real.exp_neg, ← mul_inv, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hsq.le he he0.le (by norm_num))
  have hreal : (42 / 89 : ℝ) < 3 / 2 * (2 * (1 / 40) * S) := by nlinarith
  calc ENNReal.ofReal (42 / 89) < ENNReal.ofReal (3 / 2 * (2 * (1 / 40) * S)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hreal
    _ = ENNReal.ofReal (3 / 2) * ENNReal.ofReal (2 * (1 / 40) * S) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ ENNReal.ofReal (3 / 2) * mmse rademacher (3 / 2) := by gcongr
    _ ≤ cStar := hc

lemma log_two_div_log_lt_of_19_le {M : ℕ} (hM : 19 ≤ M) :
    Real.log 2 / Real.log M < 21 / 89 := by
  have h19 : (19 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog19 : 0 < Real.log 19 := Real.log_pos (by norm_num)
  have hmono : Real.log 19 ≤ Real.log M := Real.log_le_log (by norm_num) h19
  have hkey : 89 * Real.log 2 < 21 * Real.log 19 := by
    have : Real.log ((2 : ℝ) ^ 89) < Real.log ((19 : ℝ) ^ 21) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simpa [Real.log_pow] using this
  rw [div_lt_iff₀ (hlog19.trans_le hmono)]
  nlinarith

/-- **Theorem 1, Part 3, eq. `(mid-fail-M)` for every `M ≥ 19`** (the paper's validated Riemann
extension): `(D̲(C_M) + D̄(C_M)) / 2 > d_R(C_M) = ln 2 / ln M`. -/
theorem theorem1_part3_midpoint_fails_19 {M : ℕ} (hM : 19 ≤ M) :
    ENNReal.ofReal (Real.log 2 / Real.log M) <
      (lowerMmseDim (cantorLaw M) + upperMmseDim (cantorLaw M)) / 2 := by
  have hup : ENNReal.ofReal (42 / 89) < upperMmseDim (cantorLaw M) :=
    cstar_gt_riemann.trans_le (theorem1_part2_upper_ge_cstar (M := M) (by omega))
  calc ENNReal.ofReal (Real.log 2 / Real.log M)
      < ENNReal.ofReal (21 / 89) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (log_two_div_log_lt_of_19_le hM)
    _ = ENNReal.ofReal (42 / 89) / 2 := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    _ ≤ upperMmseDim (cantorLaw M) / 2 := by gcongr
    _ ≤ (lowerMmseDim (cantorLaw M) + upperMmseDim (cantorLaw M)) / 2 := by
        gcongr; exact le_add_self

/-- The quantitative rates in Theorem 1 and the corresponding positive
limit of the midpoint discrepancy. -/
theorem theorem1_large_base_rates_and_midpoint_limit
    (hp : ∀ M : ℕ, 3 ≤ M → ∃ ψ,
      WuVerduGaussianProfile M (fun γ => (mmse (cantorLaw M) γ).toReal)
        (lowerMmseDim (cantorLaw M)) (upperMmseDim (cantorLaw M)) ψ) :
    (fun M : ℕ => (lowerMmseDim (cantorLaw M)).toReal) =O[atTop]
      (fun M => Real.log (M : ℝ)/(M : ℝ)^2) ∧
    (fun M : ℕ => (upperMmseDim (cantorLaw M)).toReal-cStar.toReal) =O[atTop]
      (fun M => (Real.log (M : ℝ))^3/(M : ℝ)^2) ∧
    Tendsto (fun M : ℕ => ((lowerMmseDim (cantorLaw M)).toReal +
      (upperMmseDim (cantorLaw M)).toReal)/2 - Real.log 2/Real.log (M : ℝ))
      atTop (𝓝 (cStar.toReal/2)) ∧ 0 < cStar.toReal/2 := by
  have hfin : cStar ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((theorem1_part2_upper_ge_cstar (M := 3) (by decide)).trans
      (cantor_dims_le_one (M := 3) (by decide)).2)
  have hC : 5/16 ≤ cStar.toReal := by
    have h := ENNReal.toReal_mono hfin cstar_gt.le
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    linarith only [h]
  have hR s (hs : 0 < s) :
      ENNReal.ofReal s*mmse rademacher s ≤ ENNReal.ofReal cStar.toReal := by
    rw [ENNReal.ofReal_toReal hfin]
    exact le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) => ENNReal.ofReal s*mmse rademacher s) s hs
  have hU M (hM : 3 ≤ M) : cStar.toReal ≤ (upperMmseDim (cantorLaw M)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (cantor_dims_le_one (by omega : 2 ≤ M)).2)
      (theorem1_part2_upper_ge_cstar (by omega : 2 ≤ M))
  obtain ⟨hl,hu,h⟩ := cantor_large_base_rates_and_midpoint_limit hp hC hR hU
  exact ⟨hl,hu,h,by linarith only [hC]⟩

/-- The 1,000-cell Riemann lower bound in the manuscript reduces to the
finite interval comparison for the same grid and SNR. -/
theorem cstar_ge_published_riemann
    (hcert : (0.4772483159 : ℝ) ≤
      (3/2)*(2*(1/125))*∑ k ∈ Finset.range 1000,
        sechDensity (3/2) ((k+1)*(1/125))) :
    ENNReal.ofReal 0.4772483159 ≤ cStar := by
  have hsum := mmse_rademacher_ge_riemann (3/2) (by norm_num) (h := 1/125)
    (by norm_num) 1000
  have hc : ENNReal.ofReal (3/2)*mmse rademacher (3/2) ≤ cStar :=
    le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) => ENNReal.ofReal s*mmse rademacher s)
      (3/2) (by norm_num)
  refine (ENNReal.ofReal_le_ofReal hcert).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : 0 ≤ (3/2 : ℝ))]
  exact (mul_le_mul' le_rfl hsum).trans hc

/-! ### The same statements for the paper's conditional-mean MMSE -/

section CondMean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}

/-- **Theorem 1, Part 2**, with the paper's `mmse(X, γ) = E[(X - E[X | √γ X + Z])²]`: if
`X ~ C_M` and `Z ~ 𝒩(0,1)` are independent on `(Ω, P)`, then `c_* ≤ D̄(X)`. -/
theorem theorem1_part2_condMean {M : ℕ} (hM : 2 ≤ M) (hX : Measurable X) (hZ : Measurable Z)
    (hind : IndepFun X Z P) (hXlaw : P.map X = cantorLaw M) (hZlaw : P.map Z = gaussianReal 0 1) :
    cStar ≤ paperUpperMmseDim P X Z :=
  (hXlaw ▸ theorem1_part2_upper_ge_cstar hM).trans (upperMmseDim_le_paper hX hZ hind hZlaw)

/-- **Theorem 1, Part 3** (`d_R(C_M) < D̄(C_M)` for `M ≥ 5`), with the paper's conditional-mean
MMSE. -/
theorem theorem1_part3_dR_lt_upper_condMean {M : ℕ} (hM : 5 ≤ M) (hX : Measurable X)
    (hZ : Measurable Z) (hind : IndepFun X Z P) (hXlaw : P.map X = cantorLaw M)
    (hZlaw : P.map Z = gaussianReal 0 1) :
    ENNReal.ofReal (Real.log 2 / Real.log M) < paperUpperMmseDim P X Z :=
  (hXlaw ▸ theorem1_part3_dR_lt_upper hM).trans_le (upperMmseDim_le_paper hX hZ hind hZlaw)

/-- **Theorem 1(3)** with the conditional-mean MMSE. The explicit profile hypothesis
is Wu–Verdú (2011), Theorem 16 and Appendix F, applied directly to the same conditional mean. -/
theorem theorem1_part3_strict_oscillation_condMean {M : ℕ} (hM : 5 ≤ M) (hX : Measurable X)
    (hZ : Measurable Z) (hind : IndepFun X Z P) (hXlaw : P.map X = cantorLaw M)
    (hZlaw : P.map Z = gaussianReal 0 1) {ψ : ℝ → ℝ}
    (hprofile : WuVerduGaussianProfile M (fun γ => (condMeanMse P X Z γ).toReal)
      (paperLowerMmseDim P X Z) (paperUpperMmseDim P X Z) ψ)
    (hcontinuous : ContinuousOn (fun γ => (condMeanMse P X Z γ).toReal) (Ioi 0)) :
    paperLowerMmseDim P X Z < ENNReal.ofReal (Real.log 2 / Real.log M) ∧
      ENNReal.ofReal (Real.log 2 / Real.log M) < paperUpperMmseDim P X Z := by
  have hhi := theorem1_part3_dR_lt_upper_condMean hM hX hZ hind hXlaw hZlaw
  exact ⟨cantor_lower_lt_dimension_of_profile (by omega) hprofile hcontinuous hhi, hhi⟩

/-- **Theorem 1, Part 3, eq. `(mid-fail-M)`**, with the paper's conditional-mean MMSE: if
`X ~ C_M` (`M ≥ 22`) and `Z ~ 𝒩(0,1)` are independent on `(Ω, P)`, then
`(D̲(X) + D̄(X)) / 2 > ln 2 / ln M = d_R(C_M)`. -/
theorem theorem1_part3_midpoint_fails_condMean {M : ℕ} (hM : 22 ≤ M) (hX : Measurable X)
    (hZ : Measurable Z) (hind : IndepFun X Z P) (hXlaw : P.map X = cantorLaw M)
    (hZlaw : P.map Z = gaussianReal 0 1) :
    ENNReal.ofReal (Real.log 2 / Real.log M) <
      (paperLowerMmseDim P X Z + paperUpperMmseDim P X Z) / 2 := by
  refine (theorem1_part3_midpoint_fails hM).trans_le ?_
  rw [← hXlaw]
  gcongr
  · exact lowerMmseDim_le_paper hX hZ hind hZlaw
  · exact upperMmseDim_le_paper hX hZ hind hZlaw

/-- **Theorem 1, Part 3, eq. `(mid-fail-M)` for every `M ≥ 19`**, with the paper's
conditional-mean MMSE. -/
theorem theorem1_part3_midpoint_fails_19_condMean {M : ℕ} (hM : 19 ≤ M) (hX : Measurable X)
    (hZ : Measurable Z) (hind : IndepFun X Z P) (hXlaw : P.map X = cantorLaw M)
    (hZlaw : P.map Z = gaussianReal 0 1) :
    ENNReal.ofReal (Real.log 2 / Real.log M) <
      (paperLowerMmseDim P X Z + paperUpperMmseDim P X Z) / 2 := by
  refine (theorem1_part3_midpoint_fails_19 hM).trans_le ?_
  rw [← hXlaw]
  gcongr
  · exact lowerMmseDim_le_paper hX hZ hind hZlaw
  · exact upperMmseDim_le_paper hX hZ hind hZlaw

end CondMean

end InfoTheory.PaperProofs.CantorMmseMidpoint

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_pos_of_variance_pos,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_lt_inv_of_memLp,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.single_crossing_interval_of_variance_pos,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.scaled_clusterRiskTail_eq,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor_profile_coordinates,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteCantorAtom_diameter,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor_dimension_large_base_estimates,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor_large_base_rates_and_midpoint_limit,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_large_base_rates_and_midpoint_limit,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cstar_ge_published_riemann,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.lemma3_rad_lb,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.rademacher_identity_and_bound,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_rademacher_eq_gaussian_sech,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.profile_inf_lt_mean,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor_lower_lt_dimension_of_profile,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_strict_oscillation,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_strict_oscillation_condMean,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteMMSEIntegrand_pos,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_finiteAtomicLaw_pos,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.inverse_scale_risk,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_finiteAtomicLaw_lt_inv,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteAtomicLaw_scaled_mmse_mem_Ioo,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteCantorAtom_exists_ne,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteCantorLaw_single_crossing_interval,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterProfile_le_upper_at,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteCantorMidpointLower_le_scaledMmse,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.c3_partition_size_and_end,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.c3_partition_covers,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor3_profile_floor,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor3_lower_dimension_floor,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.scaled_clusterRiskTail_le,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor3_profile_trough,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem2_base3_quantitative,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem2_certified_dimensions,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem2_base3_peak,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem2_base3_strict_oscillation,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem2_dimension_nonexistence,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem2_base4,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.single_crossing_interval_bound,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_map_affine,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_le_independentSum,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.scaled_cantorMap_split,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.gaussianPosteriorMoment_hasDerivAt,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteMMSEIntegrand_smooth,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteMMSEIntegrand_secondDerivative,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.midpoint_cell_lower,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.midpoint_cell_upper,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.midpoint_composite_enclosure,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.midpoint_composite_extrema,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteMMSEIntegrand_nonneg,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteMMSEIntegrand_composite_extrema,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteGaussianRiskDensity_eq,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_finiteAtomicLaw_eq_integral,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteMMSEIntegrand_reflect,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.standard_gaussian_pdf_Iic_le,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteMMSEIntegrand_Iic_le_gaussian_tail,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteCantorAtom_reflect,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_finiteCantorLaw_eq_twice_Iic,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteCantorLaw_midpoint_enclosure,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.posterior_shift_error_sq_le,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_finiteAtomicLaw_independentSum_le,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor_digit_prefix_suffix_law,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finiteCantorLaw_eq_digit_pushforward,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorLaw_eq_fine_prefix_prod,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterLaw_eq_finite_add_residual,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.finite_posteriorVariance_mem_Icc,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_finiteAtomicLaw_independentSum_bounds,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.fine_cantorAtom_mem_Icc,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterLaw_mmse_fineTail_bounds,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorMap_mem_Icc,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorLaw_eq_coin_prod,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorLaw_centered_mean,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorLaw_centered_secondMoment,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorCenteredResidual_secondMoment,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterLaw_scaled_mmse_fineTail,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_independentSum_le_cluster_tail,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorCoarseBlock_separated,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterLaw_eq_scale_map,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterLaw_mmse_monotone,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterLaw_scaled_mmse_eq,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor_scaled_mmse_cluster_bounds,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterProfile_limit,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterProfile_le_one,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterProfile_midpoint_enclosure,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.scaled_finiteCantorLaw_le_clusterProfile,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterProfile_le_cluster_tail,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantorClusterProfile_eq_wuVerdu,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.nearest_cluster_identification_and_error,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.exists_measurable_nearest_cluster,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cstar_lb_sqrt_two,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cstar_gt,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part2_upper_ge_cstar,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_dR_lt_upper,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_midpoint_fails,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_le_condMeanMse,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor_dims_le_one,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part2_condMean,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_dR_lt_upper_condMean,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_midpoint_fails_condMean,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_rademacher_ge_lintegral_sech,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cstar_gt_riemann,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_midpoint_fails_19,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_midpoint_fails_19_condMean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
