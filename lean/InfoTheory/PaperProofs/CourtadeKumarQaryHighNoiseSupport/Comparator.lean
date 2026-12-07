import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Entropy

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

open scoped Topology

/-- Weighted entropy of the two masses in the one-coordinate comparator. -/
noncomputable def G (r p : ℝ) : ℝ :=
  p * phi p (p + r * (1 - p)) + (1 - p) * phi p (p * (1 - r))

private noncomputable def closedG (a c p : ℝ) : ℝ :=
  p * Real.log a + a * p * (p + c) * Real.log (1 + c / p)

private noncomputable def Gslope (a c p : ℝ) : ℝ :=
  Real.log a + a * ((2 * p + c) * Real.log (1 + c / p) - c)

private theorem G_eq_closedG {r p : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hp : 0 < p) :
    G r p = closedG (1 - r) (r / (1 - r)) p := by
  have ha : 0 < 1 - r := by linarith
  have hlogarg : 0 < 1 + (r / (1 - r)) / p := by positivity
  have h₁ : (p + r * (1 - p)) / p = (1 - r) * (1 + (r / (1 - r)) / p) := by
    field_simp; ring
  have h₂ : p * (1 - r) / p = 1 - r := by field_simp
  unfold G phi closedG
  rw [h₁, h₂, Real.log_mul ha.ne' hlogarg.ne']
  field_simp
  ring

private theorem closedG_deriv {a c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    HasDerivAt (closedG a c) (Gslope a c p) p := by
  have hl : 0 < 1 + c / p := by positivity
  have hlog := (Real.hasDerivAt_log hl.ne').comp p
    (((hasDerivAt_const p c).div (hasDerivAt_id p) hp.ne').const_add 1)
  have h := ((hasDerivAt_id p).mul_const (Real.log a)).add
    (((((hasDerivAt_id p).const_mul a).mul ((hasDerivAt_id p).add_const c))).mul hlog)
  convert h using 1
  · rfl
  · simp only [Gslope, Function.comp_apply, id_eq, Pi.div_apply, Pi.mul_apply, Pi.add_apply]
    have hpc : 0 < p + c := by positivity
    rw [show (1 : ℝ) + c / p = (p + c) / p by field_simp]
    field_simp
    ring

private theorem Gslope_deriv {a c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    HasDerivAt (Gslope a c)
      (a * (2 * Real.log (1 + c / p) - c * (2 * p + c) / (p * (p + c)))) p := by
  have hl : 0 < 1 + c / p := by positivity
  have hlog := (Real.hasDerivAt_log hl.ne').comp p
    (((hasDerivAt_const p c).div (hasDerivAt_id p) hp.ne').const_add 1)
  have h := (((((hasDerivAt_id p).const_mul 2).add_const c).mul hlog).sub_const c).const_mul a
  convert h.const_add (Real.log a) using 1
  · rfl
  · simp only [Function.comp_apply, id_eq, Pi.div_apply, Pi.mul_apply, Pi.add_apply]
    have hpc : 0 < p + c := by positivity
    rw [show (1 : ℝ) + c / p = (p + c) / p by field_simp]
    field_simp
    ring

private theorem curvature_sign {x : ℝ} (hx : 0 < x) :
    2 * Real.log (1 + x) - x * (2 + x) / (1 + x) < 0 := by
  let g : ℝ → ℝ := fun t => 2 * Real.log (1 + t) - t * (2 + t) / (1 + t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (-(t^2) / (1 + t)^2) t := by
    have ha : 0 < 1 + t := by positivity
    have hlog := ((Real.hasDerivAt_log ha.ne').comp t ((hasDerivAt_id t).const_add 1)).const_mul 2
    have hdiv := ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)).div
      ((hasDerivAt_id t).const_add 1) ha.ne'
    convert hlog.sub hdiv using 1
    · rfl
    · dsimp
      field_simp
      ring
  have hm : StrictAntiOn g (Set.Icc 0 x) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht.1.le).deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ht.1)) (sq_pos_of_pos (by linarith [ht.1] : 0 < 1 + t))
  have hh := hm (show (0 : ℝ) ∈ Set.Icc 0 x from ⟨le_rfl, hx.le⟩)
    (show x ∈ Set.Icc 0 x from ⟨hx.le, le_rfl⟩) hx
  simpa [g] using hh

private theorem closedG_strictConcave {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    StrictConcaveOn ℝ (Set.Ioi 0) (closedG a c) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi 0)
  · exact fun p hp => (closedG_deriv hc.le hp).continuousAt.continuousWithinAt
  intro p hp
  have hp' : 0 < p := hp
  have hcongr : deriv (deriv (closedG a c)) p = deriv (Gslope a c) p := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hp'] with y hy
    exact (closedG_deriv hc.le hy).deriv
  change deriv (deriv (closedG a c)) p < 0
  rw [hcongr, (Gslope_deriv hc.le hp').deriv]
  have hpc : 0 < p + c := by positivity
  rw [show c * (2 * p + c) / (p * (p + c)) = (c / p) * (2 + c / p) / (1 + c / p) by
    rw [show (1 : ℝ) + c / p = (p + c) / p by field_simp]
    field_simp]
  exact mul_neg_of_pos_of_neg ha (curvature_sign (div_pos hc hp'))

/-- Affine tangent to the comparator at the uniform label mass. -/
noncomputable def tangent (r s p : ℝ) : ℝ :=
  G r s + (p - s) * Gslope (1 - r) (r / (1 - r)) s

theorem G_lt_tangent {r s p : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hs : 0 < s) (hp : 0 < p) (hne : p ≠ s) : G r p < tangent r s p := by
  have ha : 0 < 1 - r := by linarith
  have hc : 0 < r / (1 - r) := div_pos hr ha
  have hconc := closedG_strictConcave ha hc
  have hd := closedG_deriv (a := 1 - r) hc.le hs
  rw [tangent, G_eq_closedG hr.le hr1 hp, G_eq_closedG hr.le hr1 hs]
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := hconc.lt_slope_of_hasDerivAt
      (show p ∈ Set.Ioi 0 from hp) (show s ∈ Set.Ioi 0 from hs) h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · have hh := hconc.slope_lt_of_hasDerivAt
      (show s ∈ Set.Ioi 0 from hs) (show p ∈ Set.Ioi 0 from hp) h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hh
    linarith

theorem tangent_zero_ge {r s : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hs : 0 < s) :
    r^2 / (2 * (1 - r + r / s)) ≤ tangent r s 0 := by
  let a := 1 - r
  let c := r / a
  let x := c / s
  have ha : 0 < a := by dsimp [a]; linarith
  have hx : 0 ≤ x := by dsimp [x, c]; positivity
  have h1x : 0 < 1 + x := by positivity
  have ht : tangent r s 0 = a * s^2 * (x - Real.log (1 + x)) := by
    rw [tangent, G_eq_closedG hr hr1 hs]
    change closedG a c s + (0 - s) * Gslope a c s = _
    unfold closedG Gslope x
    field_simp
    ring
  have hlog := log_le_rational_of_one_le (show (1 : ℝ) ≤ 1 + x by linarith)
  have hb : x^2 / (2 * (1 + x)) ≤ x - Real.log (1 + x) := by
    linarith only [hlog, show x - (1 + x - 1 / (1 + x)) / 2 = x^2 / (2 * (1 + x)) by
      field_simp; ring]
  rw [ht]
  convert mul_le_mul_of_nonneg_left hb (show 0 ≤ a * s^2 by positivity) using 1
  have harg : 1 - r + r / s = a * (1 + x) := by
    dsimp [a, x, c]
    have ha' : 1 - r ≠ 0 := by linarith
    field_simp
  rw [harg]
  dsimp [x, c]
  field_simp

theorem G_ge_quadratic {r s : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hs : 0 < s) (hs1 : s ≤ 1) :
    r^2 * (1 - s) / (2 * (1 + r / s)) ≤ G r s := by
  have hu : 0 < s + r * (1 - s) := by positivity
  have hv : 0 < s * (1 - r) := mul_pos hs (sub_pos.mpr hr1)
  have hM : s ≤ s + r := by linarith
  have huM : s + r * (1 - s) ≤ s + r := by nlinarith
  have hvM : s * (1 - r) ≤ s + r := by nlinarith
  have hh := add_le_add (mul_le_mul_of_nonneg_left (phi_ge_quadratic hs hu hM huM) hs.le)
    (mul_le_mul_of_nonneg_left (phi_ge_quadratic hs hv hM hvM) (sub_nonneg.mpr hs1))
  have hsp : 0 < s + r := by positivity
  convert hh using 1
  · rw [show (1 : ℝ) + r / s = (s + r) / s by field_simp]
    field_simp
    ring
  · rfl

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
