import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

/-- Generalized relative entropy of a single mass, in nats. -/
noncomputable def phi (p u : ℝ) : ℝ := u * Real.log (u / p) - u + p

private theorem log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) :
    1 - 1 / x ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith [one_div x]

theorem phi_le_chiSquare {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    phi p u ≤ (u - p)^2 / p := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [phi, pow_two, hp.ne']
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hp)) hu.le
  calc
    phi p u ≤ u * (u / p - 1) - u + p := by unfold phi; linarith
    _ = (u - p)^2 / p := by field_simp; ring

private theorem log_le_rational_of_le_one {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    Real.log x ≤ 2 * (x - 1) / (x + 1) := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt g (1 / t - 4 / (t + 1)^2) t := by
    have hdiv := (((hasDerivAt_id t).sub_const 1).const_mul 2).div
      ((hasDerivAt_id t).add_const 1) (show t + 1 ≠ 0 by linarith)
    convert (Real.hasDerivAt_log ht.ne').sub hdiv using 1
    · rfl
    · dsimp
      field_simp
      ring
  have hm : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht' : 0 < t := ht
      rw [(hd t ht').deriv]
      have hs : 0 < (t + 1)^2 := by positivity
      rw [sub_nonneg, le_div_iff₀ ht', div_mul_eq_mul_div, div_le_iff₀ hs]
      nlinarith [sq_nonneg (t - 1)]
  have hh := hm hx (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos) h
  simpa [g, sub_nonpos] using hh

theorem log_le_rational_of_one_le {x : ℝ} (h : 1 ≤ x) :
    Real.log x ≤ (x - 1 / x) / 2 := by
  let g : ℝ → ℝ := fun t => (t - 1 / t) / 2 - Real.log t
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((1 + 1 / t^2) / 2 - 1 / t) t := by
    have hi := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht.ne'
    convert ((((hasDerivAt_id t).sub hi).div_const 2).sub
      (Real.hasDerivAt_log ht.ne')) using 1
    · rfl
    · dsimp
      ring
  have hm : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht' : 0 < t := ht
      rw [(hd t ht').deriv, sub_nonneg]
      have hrewrite : (1 + 1 / t^2) / 2 - 1 / t = (t - 1)^2 / (2 * t^2) := by
        field_simp
        ring
      linarith [show 0 ≤ (t - 1)^2 / (2 * t^2) by positivity]
  have hx : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le one_pos h
  have hh := hm (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos) hx h
  simpa [g, sub_nonneg] using hh

private theorem phi_one_le {x : ℝ} (hx : 0 ≤ x) :
    phi 1 x ≤ (x - 1)^2 / 2 + |x - 1|^3 / 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num [phi]
  by_cases h : x ≤ 1
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hbound := mul_le_mul_of_nonneg_left (log_le_rational_of_le_one hx h) hx.le
    have hpoly : (x - 1)^2 / (1 + x) ≤ (x - 1)^2 / 2 + (-(x - 1))^3 / 2 := by
      rw [div_le_iff₀ (show 0 < 1 + x by linarith)]
      have hterm := mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr h)) (sq_nonneg (x - 1))
      nlinarith only [hterm]
    calc
      phi 1 x ≤ x * (2 * (x - 1) / (x + 1)) - x + 1 := by
        simp only [phi, div_one]; linarith
      _ = (x - 1)^2 / (1 + x) := by field_simp; ring
      _ ≤ _ := hpoly
  · have h' : 1 ≤ x := le_of_not_ge h
    have hbound := mul_le_mul_of_nonneg_left (log_le_rational_of_one_le h') hx.le
    calc
      phi 1 x ≤ x * ((x - 1 / x) / 2) - x + 1 := by
        simp only [phi, div_one]; linarith
      _ = (x - 1)^2 / 2 := by field_simp; ring
      _ ≤ _ := by linarith [show 0 ≤ |x - 1|^3 / 2 by positivity]

/-- The quadratic plus cubic bound on the Bregman remainder, including zero posterior mass. -/
theorem phi_bregman_le {p Q P : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hP : 0 ≤ P) :
    phi p P - phi p Q - Real.log (Q / p) * (P - Q) ≤
      (P - Q)^2 / (2 * Q) + |P - Q|^3 / (2 * Q^2) := by
  have hid : phi p P - phi p Q - Real.log (Q / p) * (P - Q) = Q * phi 1 (P / Q) := by
    rcases hP.eq_or_lt with rfl | hP
    · simp [phi]; ring
    have hlog : Real.log (P / p) = Real.log (Q / p) + Real.log (P / Q) := by
      rw [Real.log_div hP.ne' hp.ne', Real.log_div hQ.ne' hp.ne',
        Real.log_div hP.ne' hQ.ne']
      ring
    simp only [phi, div_one, hlog]
    field_simp
    ring
  rw [hid]
  refine (mul_le_mul_of_nonneg_left (phi_one_le (div_nonneg hP hQ.le)) hQ.le).trans_eq ?_
  rw [show P / Q - 1 = (P - Q) / Q by field_simp, abs_div, abs_of_pos hQ]
  field_simp

/-- Difference of slopes of the entropy at the two comparator masses. -/
theorem comparator_log_gap {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hr1 : r < 1) :
    r / (p + r * (1 - p)) ≤
      Real.log ((p + r * (1 - p)) / p) - Real.log ((p * (1 - r)) / p) := by
  let a := p * (1 - r)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < a + r := by linarith
  have hsum : p + r * (1 - p) = a + r := by dsimp [a]; ring
  rw [hsum]
  change _ ≤ Real.log ((a + r) / p) - Real.log (a / p)
  rw [Real.log_div hb.ne' hp.ne', Real.log_div ha.ne' hp.ne', sub_sub_sub_cancel_right,
    ← Real.log_div hb.ne' ha.ne']
  have h := log_ge_one_sub_inv (div_pos hb ha)
  convert h using 1
  field_simp
  ring

/-- Curvature lower bound when both masses are at most a common upper bound. -/
theorem phi_ge_quadratic {p u M : ℝ} (hp : 0 < p) (hu : 0 < u)
    (hpM : p ≤ M) (huM : u ≤ M) :
    (u - p)^2 / (2 * M) ≤ phi p u := by
  let g : ℝ → ℝ := fun x => phi p x - (x - p)^2 / (2 * M)
  have hM : 0 < M := lt_of_lt_of_le hp hpM
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt g (Real.log (x / p) - (x - p) / M) x := by
    have hlog := (Real.hasDerivAt_log (div_pos hx hp).ne').comp x
      ((hasDerivAt_id x).div_const p)
    have hphi := ((((hasDerivAt_id x).mul hlog).sub (hasDerivAt_id x)).add_const p)
    have hquad := (((hasDerivAt_id x).sub_const p).pow 2).div_const (2 * M)
    convert hphi.sub hquad using 1
    · rfl
    · dsimp
      field_simp
      ring
  have hgp : g p = 0 := by simp [g, phi, hp.ne']
  have hder (x : ℝ) (hx : x ∈ Set.Ioc 0 M) :
      deriv g x = Real.log (x / p) - (x - p) / M := (hd x hx.1).deriv
  have hdiff : DifferentiableOn ℝ g (Set.Ioc 0 M) :=
    fun x hx => (hd x hx.1).differentiableAt.differentiableWithinAt
  by_cases h : p ≤ u
  · have hm : MonotoneOn g (Set.Icc p M) := by
      have hsub : Set.Icc p M ⊆ Set.Ioc 0 M :=
        fun x hx => ⟨lt_of_lt_of_le hp hx.1, hx.2⟩
      apply monotoneOn_of_deriv_nonneg (convex_Icc p M) (hdiff.continuousOn.mono hsub)
        (hdiff.mono (interior_subset.trans hsub))
      intro x hx
      have hx' := interior_subset hx
      have hxM := hsub hx'
      rw [hder x hxM, sub_nonneg]
      calc
        (x - p) / M ≤ (x - p) / x :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hx'.1) hxM.1 hxM.2
        _ = 1 - 1 / (x / p) := by have := hxM.1.ne'; field_simp
        _ ≤ _ := log_ge_one_sub_inv (div_pos hxM.1 hp)
    have hg := hm (show p ∈ Set.Icc p M from ⟨le_rfl, hpM⟩)
      (show u ∈ Set.Icc p M from ⟨h, huM⟩) h
    rw [hgp] at hg
    exact sub_nonneg.mp hg
  · have h' : u ≤ p := le_of_not_ge h
    have hm : AntitoneOn g (Set.Icc u p) := by
      have hsub : Set.Icc u p ⊆ Set.Ioc 0 M :=
        fun x hx => ⟨lt_of_lt_of_le hu hx.1, hx.2.trans hpM⟩
      apply antitoneOn_of_deriv_nonpos (convex_Icc u p) (hdiff.continuousOn.mono hsub)
        (hdiff.mono (interior_subset.trans hsub))
      intro x hx
      have hx' := interior_subset hx
      have hxM := hsub hx'
      rw [hder x hxM, sub_nonpos]
      calc
        Real.log (x / p) ≤ x / p - 1 := Real.log_le_sub_one_of_pos (div_pos hxM.1 hp)
        _ = -(p - x) / p := by field_simp; ring
        _ ≤ -(p - x) / M := by
          have hh := div_le_div_of_nonneg_left (sub_nonneg.mpr hx'.2) hp hpM
          simpa only [neg_div] using neg_le_neg hh
        _ = (x - p) / M := by ring
    have hg := hm (show u ∈ Set.Icc u p from ⟨le_rfl, h'⟩)
      (show p ∈ Set.Icc u p from ⟨h', le_rfl⟩) h'
    rw [hgp] at hg
    exact sub_nonneg.mp hg

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
