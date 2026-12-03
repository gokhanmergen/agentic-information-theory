import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.RationalEnclosures
import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.UniformCountLimit
import Lean.Util.CollectAxioms

/-!
# Affine tangent bound for the limiting uniform-support test

The count-zero constraint cuts the normalized two-offset parameters into a simplex.
A finite affine tangent suffices on that simplex because the Poisson first moment
controls the discarded count terms.
-/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

open InfoTheory.Solutions.MinimaxKlLargeAlphabet
  (rationalLogBounds rationalLogBounds_correct rationalExpUpper rationalExpUpper_correct)

/-- Affine actions in the normalization used by the second test. -/
def normalizedOffsetAction {R : Type*} [Semiring R] (U D V : R) : ℕ → R
  | 0 => U
  | j + 1 => (j + 1 : ℕ) * D + V

/-- The reference action where the logarithm is linearized. -/
def tangentReference (j : ℕ) : ℚ :=
  normalizedOffsetAction (93 / 250 : ℚ) 1 (23 / 20) j / (2197 / 1000)

private theorem tangentReference_pos (j : ℕ) : 0 < tangentReference j := by
  cases j <;> unfold tangentReference normalizedOffsetAction <;> positivity

/-- A rational simplex containing all normalized actions allowed by the point mass. -/
def UniformTestSimplex (U D V : ℝ) : Prop :=
  0 ≤ U ∧ 0 ≤ D ∧ 0 ≤ V ∧ U ≤ 0.372 * D ∧
    D + 2 * (1 - 0.29118) * U + 2 * 0.29116 * V ≤ 1

/-- The finite affine expression after adding the exact count first-moment term. -/
noncomputable def uniformLimitTangent (p : ℕ → ℝ) (U D V : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 15, p j *
    ((j : ℝ) + 3 - Real.log (tangentReference j : ℝ) -
      normalizedOffsetAction U D V j / (tangentReference j : ℝ))

/-- The value of the third nonzero vertex has these rational coordinates. -/
def lastVertexScale : ℚ := 1 / (1 + 2 * (1 - 0.29118) * 0.372)

/-- A bound at the four vertices proves the bound at every feasible parameter. -/
theorem uniformLimitTangent_ge_of_vertices (p : ℕ → ℝ) {U D V B : ℝ}
    (hS : UniformTestSimplex U D V)
    (h0 : B ≤ uniformLimitTangent p 0 0 0)
    (h1 : B ≤ uniformLimitTangent p 0 0 (1 / (2 * 0.29116)))
    (h2 : B ≤ uniformLimitTangent p 0 1 0)
    (h3 : B ≤ uniformLimitTangent p (0.372 * (lastVertexScale : ℝ)) (lastVertexScale : ℝ) 0) :
    B ≤ uniformLimitTangent p U D V := by
  obtain ⟨hU, hD, hV, hUD, hB⟩ := hS
  let L1 : ℝ := (2 * 0.29116) * V
  let L2 : ℝ := D - U / 0.372
  let L3 : ℝ := (1 + 2 * (1 - 0.29118) * 0.372) * (U / 0.372)
  let L0 : ℝ := 1 - L1 - L2 - L3
  have hL0 : 0 ≤ L0 := by
    dsimp [L0, L1, L2, L3]
    ring_nf at hB ⊢
    linarith
  have hL1 : 0 ≤ L1 := by dsimp [L1]; positivity
  have hL2 : 0 ≤ L2 := by
    dsimp [L2]
    exact sub_nonneg.mpr ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.372)).mpr
      (by linarith only [hUD]))
  have hL3 : 0 ≤ L3 := by dsimp [L3]; positivity
  have hsum : L0 + L1 + L2 + L3 = 1 := by dsimp [L0]; ring
  have hact (j : ℕ) : normalizedOffsetAction U D V j =
      L0 * normalizedOffsetAction 0 0 0 j +
      L1 * normalizedOffsetAction 0 0 (1 / (2 * 0.29116)) j +
      L2 * normalizedOffsetAction 0 1 0 j +
      L3 * normalizedOffsetAction (0.372 * (lastVertexScale : ℝ)) (lastVertexScale : ℝ) 0 j := by
    cases j <;> simp [normalizedOffsetAction, L0, L1, L2, L3, lastVertexScale] <;> ring
  have ht : uniformLimitTangent p U D V =
      L0 * uniformLimitTangent p 0 0 0 +
      L1 * uniformLimitTangent p 0 0 (1 / (2 * 0.29116)) +
      L2 * uniformLimitTangent p 0 1 0 +
      L3 * uniformLimitTangent p (0.372 * (lastVertexScale : ℝ)) (lastVertexScale : ℝ) 0 := by
    unfold uniformLimitTangent
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hact]
    linear_combination (p j *
      ((j : ℝ) + 3 - Real.log (tangentReference j : ℝ))) * (-hsum)
  rw [ht]
  calc
    B = L0 * B + L1 * B + L2 * B + L3 * B := by linear_combination -B * hsum
    _ ≤ _ := add_le_add
      (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left h0 hL0) (mul_le_mul_of_nonneg_left h1 hL1))
        (mul_le_mul_of_nonneg_left h2 hL2))
      (mul_le_mul_of_nonneg_left h3 hL3)

/-- Normalize the count rule after taking the limit of the seen fraction. -/
theorem uniformTestSimplex_normalized {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (humax : u ≤ 0.372) (hwl : 0.29116 ≤ w) (hwu : w ≤ 0.29118) :
    let Z := 1 + 2 * ((1 - w) * u + w * v)
    UniformTestSimplex (u / Z) (1 / Z) (v / Z) := by
  let Z := 1 + 2 * ((1 - w) * u + w * v)
  have hw : 0 ≤ w := by linarith
  have hw1 : 0 ≤ 1 - w := by linarith
  have hz : 0 < Z := by dsimp [Z]; positivity
  change UniformTestSimplex (u / Z) (1 / Z) (v / Z)
  refine ⟨div_nonneg hu hz.le, div_nonneg zero_le_one hz.le, div_nonneg hv hz.le, ?_, ?_⟩
  · rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right humax hz.le
  · have hnum : 1 + 2 * (1 - 0.29118) * u + 2 * 0.29116 * v ≤ Z := by
      dsimp [Z]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hwu) hu,
        mul_nonneg (sub_nonneg.mpr hwl) hv]
    simpa only [add_div, mul_div_assoc] using (div_le_one hz).mpr hnum

private theorem normalizedOffsetAction_le {U D V : ℝ} (hS : UniformTestSimplex U D V)
    (j : ℕ) : normalizedOffsetAction U D V j ≤ (j : ℝ) + 2 := by
  obtain ⟨hU, hD, hV, hUD, h⟩ := hS
  have hd : D ≤ 1 := by linarith
  have hv : V ≤ 2 := by linarith
  cases j with
  | zero =>
    simp [normalizedOffsetAction]
    linarith
  | succ j =>
    simp only [normalizedOffsetAction]
    have h := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (j + 1))
    exact add_le_add (by simpa using h) hv

/-- With a nonnegative count law, the tangent lower-bounds the log term using only
the first moment and the first fifteen count masses. -/
theorem uniformLimit_logRisk_ge_tangent {p : ℕ → ℝ} {U D V M : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hS : UniformTestSimplex U D V)
    (ha : ∀ j, 0 < normalizedOffsetAction U D V j)
    (hmoment : HasSum (fun j => p j * ((j : ℝ) + 2)) M)
    (hlog : Summable (fun j => p j * Real.log (normalizedOffsetAction U D V j))) :
    uniformLimitTangent p U D V ≤
      M - ∑' j, p j * Real.log (normalizedOffsetAction U D V j) := by
  let f (j : ℕ) := p j * ((j : ℝ) + 2 - Real.log (normalizedOffsetAction U D V j))
  have hsum : HasSum f (M - ∑' j, p j * Real.log (normalizedOffsetAction U D V j)) := by
    simpa only [f, mul_sub] using hmoment.sub hlog.hasSum
  have hpos (j : ℕ) : 0 ≤ f j := by
    have hlogle := Real.log_le_sub_one_of_pos (ha j)
    have hle := normalizedOffsetAction_le hS j
    exact mul_nonneg (hp j) (by linarith)
  have htangent (j : ℕ) : Real.log (normalizedOffsetAction U D V j) ≤
      Real.log (tangentReference j : ℝ) +
        normalizedOffsetAction U D V j / (tangentReference j : ℝ) - 1 := by
    have href : 0 < (tangentReference j : ℝ) := by exact_mod_cast tangentReference_pos j
    have h := Real.log_le_sub_one_of_pos (div_pos (ha j) href)
    rw [Real.log_div (ha j).ne' href.ne'] at h
    linarith
  calc
    uniformLimitTangent p U D V ≤ ∑ j ∈ Finset.range 15, f j := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (by linarith [htangent j]) (hp j)
    _ ≤ _ := hsum.tsum_eq ▸ hsum.summable.sum_le_tsum _ (fun j _ => hpos j)

/-- Finite-support form of the analytic tangent bound. -/
theorem uniformLimit_logRisk_ge_tangent_finite {p : ℕ → ℝ} {U D V : ℝ} {m : ℕ}
    (hp : ∀ j, 0 ≤ p j) (hpzero : ∀ j ≥ m, p j = 0) (hS : UniformTestSimplex U D V)
    (ha : ∀ j, 0 < normalizedOffsetAction U D V j) :
    uniformLimitTangent p U D V ≤
      (∑ j ∈ Finset.range m, p j * ((j : ℝ) + 2)) -
        ∑ j ∈ Finset.range m, p j * Real.log (normalizedOffsetAction U D V j) := by
  have houtside (g : ℕ → ℝ) (j : ℕ) (hj : j ∉ Finset.range m) : p j * g j = 0 := by
    rw [hpzero j (Nat.le_of_not_lt fun h => hj (Finset.mem_range.mpr h)), zero_mul]
  have hlog : HasSum (fun j => p j * Real.log (normalizedOffsetAction U D V j))
      (∑ j ∈ Finset.range m, p j * Real.log (normalizedOffsetAction U D V j)) :=
    hasSum_sum_of_ne_finset_zero (houtside _)
  simpa only [hlog.tsum_eq] using uniformLimit_logRisk_ge_tangent hp hS ha
    (hasSum_sum_of_ne_finset_zero (houtside (fun j => (j : ℝ) + 2))) hlog.summable

/-- Limiting count masses for the chosen uniform-support alternative. -/
noncomputable def uniformTestPoisson (j : ℕ) : ℝ :=
  Real.exp (-(6 / 5)) * ((6 / 5 : ℝ) ^ j / j.factorial)

private def testKernelQ (j : ℕ) : ℚ := (6 / 5) ^ j / j.factorial

private def expLowerQ : ℚ := ∑ j ∈ Finset.range 16, testKernelQ j
private def expUpperQ : ℚ := rationalExpUpper (6 / 5)
private def testMassLo : ℚ := expUpperQ⁻¹
private def testMassHi : ℚ := expLowerQ⁻¹

private theorem testMass_bounds :
    (testMassLo : ℝ) ≤ Real.exp (-(6 / 5)) ∧ Real.exp (-(6 / 5)) ≤ testMassHi := by
  have hl : (expLowerQ : ℝ) ≤ Real.exp (6 / 5) := by
    unfold expLowerQ testKernelQ
    push_cast
    exact Real.sum_le_exp_of_nonneg (by norm_num) 16
  have hu : Real.exp (6 / 5) ≤ (expUpperQ : ℝ) := by
    simpa [expUpperQ] using rationalExpUpper_correct (6 / 5) (by norm_num) (by norm_num)
  have hlpos : 0 < expLowerQ := by decide +kernel
  have hlpos' : (0 : ℝ) < expLowerQ := by exact_mod_cast hlpos
  simpa only [testMassLo, testMassHi, Real.exp_neg, Rat.cast_inv] using
    And.intro ((inv_le_inv₀ ((Real.exp_pos _).trans_le hu) (Real.exp_pos _)).2 hu)
      ((inv_le_inv₀ (Real.exp_pos _) hlpos').2 hl)

/-- The limiting seen fraction fits inside the rational simplex enclosures. -/
theorem uniformTest_seenFraction_bounds :
    (0.29116 : ℝ) ≤ (1 - Real.exp (-(6 / 5))) / (2 * (6 / 5)) ∧
      (1 - Real.exp (-(6 / 5))) / (2 * (6 / 5)) ≤ 0.29118 := by
  have hlo : (0.29116 : ℚ) ≤ (1 - testMassHi) / (2 * (6 / 5)) := by decide +kernel
  have hhi : (1 - testMassLo) / (2 * (6 / 5)) ≤ (0.29118 : ℚ) := by decide +kernel
  have hlo' := Rat.cast_mono (K := ℝ) hlo
  have hhi' := Rat.cast_mono (K := ℝ) hhi
  push_cast at hlo' hhi'
  obtain ⟨hl, hu⟩ := testMass_bounds
  constructor
  · exact hlo'.trans (div_le_div_of_nonneg_right (sub_le_sub_left hu 1) (by norm_num))
  · exact (div_le_div_of_nonneg_right (sub_le_sub_left hl 1) (by norm_num)).trans hhi'

/-- The exact point-mass log loss is already above the lower-test cutoff at u=0.372. -/
theorem uniformTest_pointMass_cutoff : (0.556 : ℝ) < Real.log (1 + 2 * 0.372) := by
  have h : (0.556 : ℚ) < (rationalLogBounds (1 + 2 * 0.372)).1 := by decide +kernel
  have hh := (Rat.cast_lt (K := ℝ)).mpr h
  have hl := (rationalLogBounds_correct (1 + 2 * 0.372) (by norm_num)).1
  push_cast at hl
  exact hh.trans_le hl

private def tangentPolyQ (U D V : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 15, testKernelQ j *
    ((j : ℚ) + 3 - (rationalLogBounds (tangentReference j)).2 -
      normalizedOffsetAction U D V j / tangentReference j)

private def checkedVertexQ (U D V : ℚ) : ℚ :=
  (rationalLogBounds (6 / 5)).1 - 16 / 5 +
    min (testMassLo * tangentPolyQ U D V) (testMassHi * tangentPolyQ U D V)

private theorem rational_normalizedOffsetAction (U D V : ℚ) (j : ℕ) :
    ((normalizedOffsetAction U D V j : ℚ) : ℝ) = normalizedOffsetAction (U : ℝ) (D : ℝ) (V : ℝ) j := by
  cases j <;> simp [normalizedOffsetAction]

private theorem checkedVertexQ_correct (U D V : ℚ) :
    (checkedVertexQ U D V : ℝ) ≤
      Real.log (6 / 5) - 16 / 5 + uniformLimitTangent uniformTestPoisson U D V := by
  have hlog : ((rationalLogBounds (6 / 5)).1 : ℝ) ≤ Real.log (6 / 5) := by
    simpa using (rationalLogBounds_correct (6 / 5) (by norm_num)).1
  have hpoly : Real.exp (-(6 / 5)) * (tangentPolyQ U D V : ℝ) ≤
      uniformLimitTangent uniformTestPoisson U D V := by
    unfold tangentPolyQ uniformLimitTangent uniformTestPoisson testKernelQ
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    have h := (rationalLogBounds_correct (tangentReference j) (tangentReference_pos j)).2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [rational_normalizedOffsetAction U D V j]
    linarith only [h]
  have hmin :
      (min (testMassLo * tangentPolyQ U D V) (testMassHi * tangentPolyQ U D V) : ℝ) ≤
        Real.exp (-(6 / 5)) * (tangentPolyQ U D V : ℝ) := by
    obtain ⟨hl, hu⟩ := testMass_bounds
    by_cases h : 0 ≤ (tangentPolyQ U D V : ℝ)
    · have hml := (Rat.cast_mono (K := ℝ)) (min_le_left
        (testMassLo * tangentPolyQ U D V) (testMassHi * tangentPolyQ U D V))
      rw [Rat.cast_mul] at hml
      exact hml.trans (mul_le_mul_of_nonneg_right hl h)
    · have hmr := (Rat.cast_mono (K := ℝ)) (min_le_right
        (testMassLo * tangentPolyQ U D V) (testMassHi * tangentPolyQ U D V))
      rw [Rat.cast_mul] at hmr
      exact hmr.trans (mul_le_mul_of_nonpos_right hu (le_of_not_ge h))
  unfold checkedVertexQ
  push_cast
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem uniformTest_checkedVertices :
    (0.559 : ℚ) ≤ checkedVertexQ 0 0 0 ∧
    (0.559 : ℚ) ≤ checkedVertexQ 0 0 (1 / (2 * 0.29116)) ∧
    (0.559 : ℚ) ≤ checkedVertexQ 0 1 0 ∧
    (0.559 : ℚ) ≤ checkedVertexQ (0.372 * lastVertexScale) lastVertexScale 0 := by
  decide +kernel

private theorem uniformTest_checkedVertex_real {U D V : ℚ}
    (h : 0.559 ≤ checkedVertexQ U D V) :
    0.559 - Real.log (6 / 5) + 16 / 5 ≤ uniformLimitTangent uniformTestPoisson U D V := by
  have hh := Rat.cast_mono (K := ℝ) h
  norm_num at hh ⊢
  linarith [checkedVertexQ_correct U D V]

/-- A strict lower certificate with room for the finite-sample transfer. -/
theorem uniformTest_poissonTangent_lower {U D V : ℝ} (hS : UniformTestSimplex U D V) :
    0.559 - Real.log (6 / 5) + 16 / 5 ≤ uniformLimitTangent uniformTestPoisson U D V := by
  obtain ⟨h0, h1, h2, h3⟩ := uniformTest_checkedVertices
  apply uniformLimitTangent_ge_of_vertices uniformTestPoisson hS
  · simpa using uniformTest_checkedVertex_real h0
  · simpa using uniformTest_checkedVertex_real h1
  · simpa using uniformTest_checkedVertex_real h2
  · simpa using uniformTest_checkedVertex_real h3

/-- A coordinatewise Lipschitz bound for the tangent as a function of the count law. -/
noncomputable def uniformTangentWeight (j : ℕ) : ℝ :=
  (j : ℝ) + 3 + |Real.log (tangentReference j : ℝ)| +
    ((j : ℝ) + 2) / (tangentReference j : ℝ)

theorem uniformLimitTangent_abs_sub_le (p q : ℕ → ℝ) {U D V : ℝ}
    (hS : UniformTestSimplex U D V) :
    |uniformLimitTangent p U D V - uniformLimitTangent q U D V| ≤
      ∑ j ∈ Finset.range 15, |p j - q j| * uniformTangentWeight j := by
  unfold uniformLimitTangent
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have href : 0 < (tangentReference j : ℝ) := by exact_mod_cast tangentReference_pos j
  have ha : 0 ≤ normalizedOffsetAction U D V j := by
    obtain ⟨hU, hD, hV, _, _⟩ := hS
    cases j <;> simp [normalizedOffsetAction] <;> positivity
  have hdiv := div_nonneg ha href.le
  have hdiv' := div_le_div_of_nonneg_right (normalizedOffsetAction_le hS j) href.le
  have hj : 0 ≤ (j : ℝ) := by positivity
  apply abs_le.mpr
  unfold uniformTangentWeight
  constructor <;>
    linarith only [hdiv, hdiv', hj, le_abs_self (Real.log (tangentReference j : ℝ)),
      neg_abs_le (Real.log (tangentReference j : ℝ))]

/-- Pointwise convergence of the fifteen relevant masses implies a uniform
finite-sample lower tangent bound, even for parameters that vary with the sample size. -/
theorem uniformLimitTangent_eventually_ge {p : ℕ → ℕ → ℝ}
    (hp : ∀ j < 15, Tendsto (fun n => p n j) atTop (𝓝 (uniformTestPoisson j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U D V, UniformTestSimplex U D V →
      0.559 - Real.log (6 / 5) + 16 / 5 - ε ≤ uniformLimitTangent (p n) U D V := by
  have hlim : Tendsto
      (fun n => ∑ j ∈ Finset.range 15, |p n j - uniformTestPoisson j| * uniformTangentWeight j)
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range 15) fun j hj =>
      ((hp j (Finset.mem_range.mp hj)).sub
        (tendsto_const_nhds (x := uniformTestPoisson j))).abs.mul_const
        (uniformTangentWeight j)
    simpa using h
  filter_upwards [hlim.eventually_lt_const hε] with n hn U D V hS
  have habs := uniformLimitTangent_abs_sub_le (p n) uniformTestPoisson hS
  have hPoisson := uniformTest_poissonTangent_lower hS
  linarith only [hPoisson, hn, habs, neg_abs_le
    (uniformLimitTangent (p n) U D V - uniformLimitTangent uniformTestPoisson U D V)]

/-- A uniform log-risk bound for the finite binomial count in the lower test. -/
theorem uniformTest_binomial_logRisk_lower :
    ∀ᶠ m : ℕ in atTop, ∀ U D V, UniformTestSimplex U D V →
      (∀ j, 0 < normalizedOffsetAction U D V j) →
      (0.558 : ℝ) ≤ Real.log (6 / 5) - binomialCountAverage (6 * m) (1 / (5 * (m : ℝ)))
        (fun j => Real.log (normalizedOffsetAction U D V j)) := by
  have hconv (j : ℕ) (_ : j < 15) :
      Tendsto (fun m : ℕ => binomialCountMass (6 * m) (1 / (5 * (m : ℝ))) j)
        atTop (𝓝 (uniformTestPoisson j)) := by
    convert uniformTest_binomialCountMass_tendsto j using 2
    unfold uniformTestPoisson poissonCountMass
    ring
  filter_upwards [uniformLimitTangent_eventually_ge hconv (ε := 0.001) (by norm_num),
    eventually_ge_atTop 1] with m hm hpos U D V hS ha
  let p : ℝ := 1 / (5 * (m : ℝ))
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hpos
  have hppos : 0 ≤ p := by dsimp [p]; positivity
  have hple : p ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by linarith only [hm'])
  have hzero (j : ℕ) (hj : j ≥ 6 * m + 1) : binomialCountMass (6 * m) p j = 0 := by
    simp [binomialCountMass, Nat.choose_eq_zero_of_lt (by omega : 6 * m < j)]
  have h := uniformLimit_logRisk_ge_tangent_finite
    (fun _ => binomialCountMass_nonneg hppos hple) hzero hS ha
  have hM : (∑ j ∈ Finset.range (6 * m + 1),
      binomialCountMass (6 * m) p j * ((j : ℝ) + 2)) = 16 / 5 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, binomialCountMass_sum]
    change binomialCountAverage (6 * m) p (fun j => (j : ℝ)) + 1 * 2 = 16 / 5
    rw [binomialCountAverage_mean]
    have hm0 : (m : ℝ) ≠ 0 := by linarith only [hm']
    dsimp [p]
    push_cast
    field_simp
    ring
  rw [hM] at h
  change (0.558 : ℝ) ≤ Real.log (6 / 5) -
    ∑ j ∈ Finset.range (6 * m + 1), binomialCountMass (6 * m) p j *
      Real.log (normalizedOffsetAction U D V j)
  linarith only [hm U D V hS, h]

run_cmd do
  for decl in [`uniformLimitTangent_ge_of_vertices, `uniformTestSimplex_normalized,
    `uniformLimit_logRisk_ge_tangent, `uniformLimit_logRisk_ge_tangent_finite,
    `uniformTest_seenFraction_bounds,
    `uniformTest_pointMass_cutoff, `uniformTest_poissonTangent_lower,
    `uniformLimitTangent_abs_sub_le, `uniformLimitTangent_eventually_ge,
    `uniformTest_binomial_logRisk_lower] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "Nonstandard axioms in {decl}: {axioms}"

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
