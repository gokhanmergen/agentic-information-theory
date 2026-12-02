import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Genie
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Numerics
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Faithfulness

/-!
# Lean proofs for "Disproof of the Wu–Verdú midpoint conjecture for Cantor MMSE dimensions"
(`paper/cantor-mmse-midpoint-disproof`)

Kernel-checked proofs of the analytic core of Theorem 1: the Rademacher lower bound (Lemma 3),
the universal bound `D̄(C_M) ≥ c_*`, and the strict failure of the Wu–Verdú midpoint identity
for every `M ≥ 22`. All objects are defined from scratch in
`CantorMmseMidpointSupport/Defs.lean` (the repository's `Core` has no scalar MMSE of a general
law):

* `mmse μ γ = inf_{f measurable} E[(X - f(√γ X + Z))²]`, `X ~ μ`, `Z ~ 𝒩(0,1)` independent —
  the paper's `mmse(X, γ) = E[(X - E[X | √γ X + Z])²]` of eq. `(immse)` (equal, by optimality of
  the conditional mean; the Lean value is `≤` the paper's for every law, `mmse_le_lintegral`, so
  every lower bound below holds verbatim for the paper's `mmse`);
* `lowerMmseDim`, `upperMmseDim`: `liminf`/`limsup_{γ → ∞} γ · mmse(X, γ)` in `ℝ≥0∞`,
  eq. `(mmse-dim-def)`;
* `cantorLaw M`: the law of `C_M = ∑_{j ≥ 1} (M-1) B_j M^{-j}`, `B_j` i.i.d. `Bern(1/2)`,
  eq. `(CM-def)`, as a push-forward of `Measure.infinitePi`;
* `rademacher`: `Unif{±1}`; `cStar = sup_{s > 0} s · mmse(R, s)`, eq. `(cstar)`.

| paper | Lean |
|---|---|
| (sanity, non-vacuity) `D̲(C_M) ≤ D̄(C_M) ≤ 1`; `mmse ≤ E[(X - E[X|Y])²]` | `cantor_dims_le_one`, `mmse_le_condMeanMse` |
| Lemma 3 / Thm 1 Part 1, eq. `(rad-lb)`, inequality half (`s ≥ 0`) | `lemma3_rad_lb` |
| eq. `(cstar-lb)` / `(cstar-explicit)`: `c_* ≥ √2 e^{-1/√2}/√(1+√2)` | `cstar_lb_sqrt_two` |
| `c_* > 48/107` (rational evaluation point `s = 7/5`, used for `M ≥ 22`) | `cstar_gt` |
| Thm 1 Part 2, `D̄(C_M) ≥ c_*` (for every `M ≥ 2`) | `theorem1_part2_upper_ge_cstar` |
| Thm 1 Part 3, `d_R(C_M) < D̄(C_M)` for `M ≥ 5` (upper half of the strict oscillation) | `theorem1_part3_dR_lt_upper` |
| Thm 1 Part 3, eq. `(mid-fail-M)` for every `M ≥ 22` | `theorem1_part3_midpoint_fails` |
| the same three Theorem 1 statements with the paper's conditional-mean MMSE `E[(X - E[X|Y])²]` on any probability space carrying independent `X ~ C_M`, `Z ~ 𝒩(0,1)` | `theorem1_part2_condMean`, `theorem1_part3_dR_lt_upper_condMean`, `theorem1_part3_midpoint_fails_condMean` |

Here `d_R(C_M)` is written out as its classical value `ln 2 / ln M` (Rényi 1959; Wu–Verdú 2010);
the identification `d_R(C_M) = ln 2 / ln M` is not formalized. Not formalized: the uniform
convergence to `Φ_M` and its log-average (Proposition 1, Theorem 1 preamble), the asymptotics
`(asymptotics)` and the limit `(mid-limit)`, the lower half `D̲(C_M) < d_R(C_M)` of the strict
oscillation (it needs the log-average identity), the Riemann extension to `M ≥ 19`, the identity
half of `(rad-lb)`, and Theorem 2 (interval certificates at `M = 3, 4`); see
`attempts/mmse-dimension-single-crossing/2026-12-02-claude-opus-5-5-paper-lean-coverage.md`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- `c_* = sup_{s > 0} s · mmse(R, s)` (paper eq. `(cstar)`), in `ℝ≥0∞`. -/
noncomputable def cStar : ℝ≥0∞ := ⨆ (s : ℝ) (_ : 0 < s), ENNReal.ofReal s * mmse rademacher s

/-- **Lemma 3 / Theorem 1, Part 1, eq. `(rad-lb)`** (inequality half): for every `s ≥ 0`,
`mmse(R, s) ≥ e^{-s/2} / √(1 + s)`. -/
theorem lemma3_rad_lb (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (rexp (-s / 2) / √(1 + s)) ≤ mmse rademacher s :=
  mmse_rademacher_ge s hs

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

end CondMean

end InfoTheory.PaperProofs.CantorMmseMidpoint

-- Fail the build if any headline result depends on a non-standard axiom.
run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.lemma3_rad_lb,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cstar_lb_sqrt_two,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cstar_gt,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part2_upper_ge_cstar,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_dR_lt_upper,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_midpoint_fails,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.mmse_le_condMeanMse,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.cantor_dims_le_one,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part2_condMean,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_dR_lt_upper_condMean,
      ``InfoTheory.PaperProofs.CantorMmseMidpoint.theorem1_part3_midpoint_fails_condMean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
