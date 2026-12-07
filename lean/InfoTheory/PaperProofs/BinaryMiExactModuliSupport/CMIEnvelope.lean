import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Rational parametrization of the stationary branch in the binary CMI tangent bound. -/

open Set

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

private noncomputable def cmiNumerator (k t : ℝ) : ℝ :=
  (1 - k) * t + (2 - k) * t ^ 2

private noncomputable def cmiDenominator (k t : ℝ) : ℝ :=
  k - (1 - k) * t

/-- The smaller diagonal entry of the symmetric table at its critical off-diagonal mass. -/
noncomputable def cmiRational (k t : ℝ) : ℝ :=
  cmiNumerator k t / cmiDenominator k t

private noncomputable def cmiRationalDeriv (k t : ℝ) : ℝ :=
  (((1 - k) + 2 * (2 - k) * t) * cmiDenominator k t + cmiNumerator k t * (1 - k)) /
    cmiDenominator k t ^ 2

private lemma cmiDenominator_pos {k T t : ℝ} (hk : k < 1) (hT : 0 < k - (1 - k) * T)
    (ht : t ≤ T) : 0 < cmiDenominator k t := by
  unfold cmiDenominator
  linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hk.le)]

private lemma hasDerivAt_cmiRational {k t : ℝ} (hd : cmiDenominator k t ≠ 0) :
    HasDerivAt (cmiRational k) (cmiRationalDeriv k t) t := by
  have hnum : HasDerivAt (cmiNumerator k) ((1 - k) + 2 * (2 - k) * t) t := by
    convert ((hasDerivAt_id t).const_mul (1 - k)).add
      (((hasDerivAt_id t).pow 2).const_mul (2 - k)) using 1
    · funext u
      simp [cmiNumerator]
    · simp
      ring
  have hden : HasDerivAt (cmiDenominator k) (-(1 - k)) t := by
    convert (hasDerivAt_const t k).sub ((hasDerivAt_id t).const_mul (1 - k)) using 1
    · rfl
    · ring
  convert hnum.div hden hd using 1
  · rfl
  · unfold cmiRationalDeriv
    ring

private lemma cmiRationalDeriv_nonneg {k t : ℝ} (hk : k < 1) (ht : 0 ≤ t)
    (hd : 0 < cmiDenominator k t) : 0 ≤ cmiRationalDeriv k t := by
  have hk1 : 0 ≤ 1 - k := by linarith
  have hk2 : 0 ≤ 2 - k := by linarith
  unfold cmiRationalDeriv cmiNumerator
  positivity

private lemma cmiRational_pos {k t : ℝ} (hk : k < 1) (ht : 0 < t)
    (hd : 0 < cmiDenominator k t) : 0 < cmiRational k t := by
  have hk1 : 0 < 1 - k := by linarith
  have hk2 : 0 < 2 - k := by linarith
  unfold cmiRational cmiNumerator
  positivity

private noncomputable def xlogx (x : ℝ) : ℝ := x * Real.log x

/-- Homogeneous mutual information in nats of the table with entries
`1, t, t, z`, plus the linear penalty on its mass. -/
noncomputable def cmiSymmetricCost (K z t : ℝ) : ℝ :=
  xlogx z + 2 * xlogx t + xlogx (1 + z + 2 * t) -
    2 * xlogx (1 + t) - 2 * xlogx (z + t) + K * (1 + z + 2 * t)

private lemma hasDerivAt_xlogx {f : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt f v t) (hf : 0 < f t) :
    HasDerivAt (fun u => xlogx (f u)) ((Real.log (f t) + 1) * v) t := by
  exact (Real.hasDerivAt_mul_log hf.ne').comp t h

private lemma cmi_stationary_identities {k t : ℝ} (hk : k < 1) (ht : 0 < t)
    (hd : 0 < cmiDenominator k t) :
    let z := cmiRational k t
    (1 + z + 2 * t) * t = k * ((1 + t) * (z + t)) ∧
      z * (1 + t) / (t * (z + t)) = 2 - k + (1 - k) / t := by
  dsimp only
  have hz := cmiRational_pos hk ht hd
  have hzt : 0 < cmiRational k t + t := by positivity
  constructor
  · unfold cmiRational cmiNumerator
    field_simp
    unfold cmiDenominator
    ring
  · apply (div_eq_iff (by positivity : t * (cmiRational k t + t) ≠ 0)).2
    unfold cmiRational cmiNumerator
    field_simp
    unfold cmiDenominator
    ring

private lemma cmi_stationary_logs {k t : ℝ} (hk0 : 0 < k) (hk : k < 1) (ht : 0 < t)
    (hd : 0 < cmiDenominator k t) :
    let z := cmiRational k t
    Real.log t + Real.log (1 + z + 2 * t) - Real.log (1 + t) - Real.log (z + t) - Real.log k = 0 ∧
      Real.log z + Real.log (1 + z + 2 * t) - 2 * Real.log (z + t) - Real.log k =
        Real.log (2 - k + (1 - k) / t) := by
  dsimp only
  set z := cmiRational k t
  have hz : 0 < z := cmiRational_pos hk ht hd
  have ha : 0 < 1 + t := by positivity
  have hb : 0 < z + t := by positivity
  have hq : 0 < 1 + z + 2 * t := by positivity
  obtain ⟨hstation, hslope⟩ := cmi_stationary_identities hk ht hd
  change (1 + z + 2 * t) * t = k * ((1 + t) * (z + t)) at hstation
  change z * (1 + t) / (t * (z + t)) = _ at hslope
  have hstation' := congrArg Real.log hstation
  rw [Real.log_mul hq.ne' ht.ne', Real.log_mul hk0.ne' (mul_pos ha hb).ne',
    Real.log_mul ha.ne' hb.ne'] at hstation'
  have hslope' := congrArg Real.log hslope
  rw [Real.log_div (mul_pos hz ha).ne' (mul_pos ht hb).ne',
    Real.log_mul hz.ne' ha.ne', Real.log_mul ht.ne' hb.ne'] at hslope'
  exact ⟨by linarith, by linarith⟩

private noncomputable def cmiEnvelopeGap (k ell t : ℝ) : ℝ :=
  cmiSymmetricCost (-Real.log k) (cmiRational k t) t + Real.log k - ell * cmiRational k t

private lemma cmiEnvelopeGap_hasDerivAt {k ell t : ℝ} (hk0 : 0 < k) (hk : k < 1) (ht : 0 < t)
    (hd : 0 < cmiDenominator k t) :
    HasDerivAt (cmiEnvelopeGap k ell)
      (cmiRationalDeriv k t * (Real.log (2 - k + (1 - k) / t) - ell)) t := by
  let z := cmiRational k t
  let d := cmiRationalDeriv k t
  have hz : 0 < z := cmiRational_pos hk ht hd
  have hzt : HasDerivAt (cmiRational k) d t := hasDerivAt_cmiRational hd.ne'
  have hu : HasDerivAt (fun u => 1 + cmiRational k u + 2 * u) (d + 2) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).add hzt).add ((hasDerivAt_id t).const_mul 2) using 1
    · rfl
    · simp
  have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun u => cmiRational k u + u) (d + 1) t := hzt.add (hasDerivAt_id t)
  have H := (((((hasDerivAt_xlogx hzt hz).add
    ((hasDerivAt_xlogx (hasDerivAt_id t) ht).const_mul 2)).add
    (hasDerivAt_xlogx hu (by positivity))).sub
    ((hasDerivAt_xlogx ha (by positivity)).const_mul 2)).sub
    ((hasDerivAt_xlogx hb (by positivity)).const_mul 2)).add
    (hu.const_mul (-Real.log k))
  have H' := (H.const_add (Real.log k)).sub (hzt.const_mul ell)
  obtain ⟨hterm, hcoef⟩ := cmi_stationary_logs hk0 hk ht hd
  change Real.log t + Real.log (1 + z + 2 * t) - Real.log (1 + t) - Real.log (z + t) -
    Real.log k = 0 at hterm
  change Real.log z + Real.log (1 + z + 2 * t) - 2 * Real.log (z + t) - Real.log k =
    Real.log (2 - k + (1 - k) / t) at hcoef
  convert H' using 1
  · funext u
    simp only [cmiEnvelopeGap, cmiSymmetricCost, Pi.add_apply, Pi.sub_apply, id_eq]
    ring
  · change d * (Real.log (2 - k + (1 - k) / t) - ell) =
      (Real.log z + 1) * d + 2 * ((Real.log t + 1) * 1) +
        (Real.log (1 + z + 2 * t) + 1) * (d + 2) -
        2 * ((Real.log (1 + t) + 1) * 1) - 2 * ((Real.log (z + t) + 1) * (d + 1)) +
        -Real.log k * (d + 2) - ell * d
    linear_combination -2 * hterm - d * hcoef

private lemma cmiEnvelopeGap_continuousOn {k ell T : ℝ} (hk : k < 1)
    (hT : 0 < k - (1 - k) * T) : ContinuousOn (cmiEnvelopeGap k ell) (Icc 0 T) := by
  have hz : ContinuousOn (cmiRational k) (Icc 0 T) := fun t ht =>
    (hasDerivAt_cmiRational (cmiDenominator_pos hk hT ht.2).ne').continuousAt.continuousWithinAt
  have hx : Continuous xlogx := Real.continuous_mul_log
  unfold cmiEnvelopeGap cmiSymmetricCost
  fun_prop

private lemma cmiEnvelopeGap_zero (k ell : ℝ) : cmiEnvelopeGap k ell 0 = 0 := by
  simp [cmiEnvelopeGap, cmiSymmetricCost, cmiRational, cmiNumerator, xlogx]

private lemma cmiSlope_antitone {k : ℝ} (hk : k < 1) :
    AntitoneOn (fun t => Real.log (2 - k + (1 - k) / t)) (Ioi 0) := by
  intro s hs t ht hst
  have h1 : 0 < 1 - k := by linarith
  have h2 : 0 < 2 - k := by linarith
  have hs' : 0 < s := hs
  have ht' : 0 < t := ht
  apply Real.log_le_log (by positivity)
  exact add_le_add_right (div_le_div_of_nonneg_left h1.le hs' hst) _

/-- On the explicit stationary branch, a linear tangent bound which holds at the right
endpoint and at the origin holds on the entire interval. -/
theorem cmi_rational_envelope {k ell T t : ℝ} (hk0 : 0 < k) (hk : k < 1)
    (hT : 0 < k - (1 - k) * T) (ht : t ∈ Icc 0 T)
    (hend : -Real.log k + ell * cmiRational k T ≤
      cmiSymmetricCost (-Real.log k) (cmiRational k T) T) :
    -Real.log k + ell * cmiRational k t ≤ cmiSymmetricCost (-Real.log k) (cmiRational k t) t := by
  suffices h : 0 ≤ cmiEnvelopeGap k ell t by unfold cmiEnvelopeGap at h; linarith
  by_cases ht0 : t = 0
  · simp [ht0, cmiEnvelopeGap_zero]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let g := cmiEnvelopeGap k ell
  let slope := fun u => Real.log (2 - k + (1 - k) / u)
  have hc : ContinuousOn g (Icc 0 T) := cmiEnvelopeGap_continuousOn hk hT
  have hz : g 0 = 0 := cmiEnvelopeGap_zero k ell
  have hd {u : ℝ} (hu : 0 < u) (huT : u ≤ T) :
      HasDerivAt g (cmiRationalDeriv k u * (slope u - ell)) u :=
    cmiEnvelopeGap_hasDerivAt hk0 hk hu (cmiDenominator_pos hk hT huT)
  by_cases hsign : ell ≤ slope t
  · have hmono : MonotoneOn g (Icc 0 t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (hc.mono (Icc_subset_Icc le_rfl ht.2)) (f' := fun u => cmiRationalDeriv k u * (slope u - ell))
      · intro u hu
        rw [interior_Icc] at hu
        exact (hd hu.1 (hu.2.le.trans ht.2)).hasDerivWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact mul_nonneg (cmiRationalDeriv_nonneg hk hu.1.le
          (cmiDenominator_pos hk hT (hu.2.le.trans ht.2)))
          (sub_nonneg.mpr (hsign.trans (cmiSlope_antitone hk hu.1 htpos hu.2.le)))
    simpa only [hz] using hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  · have hanti : AntitoneOn g (Icc t T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t T)
        (hc.mono (Icc_subset_Icc ht.1 le_rfl)) (f' := fun u => cmiRationalDeriv k u * (slope u - ell))
      · intro u hu
        rw [interior_Icc] at hu
        exact (hd (htpos.trans hu.1) hu.2.le).hasDerivWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := htpos.trans hu.1
        exact mul_nonpos_of_nonneg_of_nonpos
          (cmiRationalDeriv_nonneg hk hu0.le (cmiDenominator_pos hk hT hu.2.le))
          (sub_nonpos.mpr ((cmiSlope_antitone hk htpos hu0 hu.1.le).trans (le_of_not_ge hsign)))
    have hT' : 0 ≤ g T := by dsimp [g, cmiEnvelopeGap]; linarith
    exact hT'.trans (hanti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2)

private noncomputable def stationaryRatio (z t : ℝ) : ℝ :=
  (1 + z + 2 * t) * t / ((1 + t) * (z + t))

private lemma ratio_monoOn {z : ℝ} (hz : 0 < z) : MonotoneOn (stationaryRatio z) (Ici 0) := by
  have hd (t : ℝ) (ht : 0 ≤ t) : 0 < (1 + t) * (z + t) := by positivity
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (stationaryRatio z)
      (((1 + z) * z + 4 * z * t + (1 + z) * t ^ 2) / ((1 + t) * (z + t)) ^ 2) t := by
    have hnum : HasDerivAt (fun u => (1 + z + 2 * u) * u) (2 * t + (1 + z + 2 * t)) t := by
      convert (((hasDerivAt_id t).const_mul 2).const_add (1 + z)).mul (hasDerivAt_id t)
        using 1
      · rfl
      · simp
    have hden : HasDerivAt (fun u => (1 + u) * (z + u)) (z + t + (1 + t)) t := by
      convert ((hasDerivAt_id t).const_add 1).mul ((hasDerivAt_id t).const_add z)
        using 1
      · rfl
      · simp
    convert hnum.div hden (hd t ht).ne' using 1
    · rfl
    · ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (f' := fun t => ((1 + z) * z + 4 * z * t + (1 + z) * t ^ 2) / ((1 + t) * (z + t)) ^ 2)
  · intro t ht
    rw [interior_Ici] at ht
    exact (hD t (le_of_lt ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    positivity

private lemma symmetricCost_hasDerivAt_offdiag {K z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    HasDerivAt (cmiSymmetricCost K z) (2 * (Real.log (stationaryRatio z t) + K)) t := by
  have ht1 : 0 < 1 + t := by positivity
  have ht2 : 0 < z + t := by positivity
  have ht3 : 0 < 1 + z + 2 * t := by positivity
  have hq : HasDerivAt (fun u : ℝ => 1 + z + 2 * u) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_add (1 + z)
  have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun u : ℝ => z + u) 1 t := by simpa using (hasDerivAt_id t).const_add z
  have hD := (((((hasDerivAt_const t (xlogx z)).add
    ((hasDerivAt_xlogx (hasDerivAt_id t) ht).const_mul 2)).add
    (hasDerivAt_xlogx hq ht3)).sub
    ((hasDerivAt_xlogx ha ht1).const_mul 2)).sub
    ((hasDerivAt_xlogx hb ht2).const_mul 2)).add (hq.const_mul K)
  convert hD using 1
  · rfl
  · unfold stationaryRatio
    rw [Real.log_div (mul_pos ht3 ht).ne' (mul_pos ht1 ht2).ne',
      Real.log_mul ht3.ne' ht.ne', Real.log_mul ht1.ne' ht2.ne']
    change _ = 0 + 2 * ((Real.log t + 1) * 1) +
      (Real.log (1 + z + 2 * t) + 1) * 2 - 2 * ((Real.log (1 + t) + 1) * 1) -
      2 * ((Real.log (z + t) + 1) * 1) + K * 2
    ring

private lemma continuous_symmetricCost (K z : ℝ) : Continuous (cmiSymmetricCost K z) := by
  have hx : Continuous xlogx := Real.continuous_mul_log
  unfold cmiSymmetricCost
  fun_prop

/-- The stationary point minimizes the symmetric block cost over nonnegative off-diagonal entries. -/
theorem cmi_symmetric_cost_min {k z u t : ℝ} (hk : 0 < k) (hz : 0 < z) (hu : 0 < u) (ht : 0 ≤ t)
    (hstation : (1 + z + 2 * u) * u = k * ((1 + u) * (z + u))) :
    cmiSymmetricCost (-Real.log k) z u ≤ cmiSymmetricCost (-Real.log k) z t := by
  let f := cmiSymmetricCost (-Real.log k) z
  have hr : stationaryRatio z u = k := (div_eq_iff (by positivity)).2 hstation
  have hrp {v : ℝ} (hv : 0 < v) : 0 < stationaryRatio z v := by
    unfold stationaryRatio
    positivity
  let f' := fun v => 2 * (Real.log (stationaryRatio z v) - Real.log k)
  have hD {v : ℝ} (hv : 0 < v) : HasDerivAt f (f' v) v := by
    simpa only [f', sub_eq_add_neg] using symmetricCost_hasDerivAt_offdiag (K := -Real.log k) hz.le hv
  have hf : Continuous f := continuous_symmetricCost _ _
  by_cases htu : t ≤ u
  · have hanti : AntitoneOn f (Icc t u) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t u) hf.continuousOn (f' := f')
      · intro v hv
        rw [interior_Icc] at hv
        exact (hD (lt_of_le_of_lt ht hv.1)).hasDerivWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        have hv0 : 0 < v := lt_of_le_of_lt ht hv.1
        have hs := ratio_monoOn hz hv0.le hu.le hv.2.le
        rw [hr] at hs
        have hl := Real.log_le_log (hrp hv0) hs
        dsimp [f']
        linarith
    exact hanti ⟨le_rfl, htu⟩ ⟨htu, le_rfl⟩ htu
  · have hut : u ≤ t := le_of_not_ge htu
    have hmono : MonotoneOn f (Icc u t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u t) hf.continuousOn (f' := f')
      · intro v hv
        rw [interior_Icc] at hv
        exact (hD (hu.trans hv.1)).hasDerivWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        have hs := ratio_monoOn hz hu.le (hu.trans hv.1).le hv.1.le
        rw [hr] at hs
        have hl := Real.log_le_log hk hs
        dsimp [f']
        linarith
    exact hmono ⟨le_rfl, hut⟩ ⟨hut, le_rfl⟩ hut

private lemma cmiRational_zero (k : ℝ) : cmiRational k 0 = 0 := by
  simp [cmiRational, cmiNumerator]

private lemma cmiRational_continuousOn {k T : ℝ} (hk : k < 1) (hT : 0 < k - (1 - k) * T) :
    ContinuousOn (cmiRational k) (Icc 0 T) := fun u hu =>
  (hasDerivAt_cmiRational (cmiDenominator_pos hk hT hu.2).ne').continuousAt.continuousWithinAt

private lemma endpoint_stationary {k r : ℝ} (hk0 : 0 < k) (hk : k < 1) (hr : 0 < r) :
    ∃ T, 0 < T ∧ 0 < k - (1 - k) * T ∧ cmiRational k T = r := by
  have hR : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsq := Real.sq_sqrt hr.le
  have hcont : ContinuousOn (stationaryRatio r) (Icc 0 (Real.sqrt r)) := by
    unfold stationaryRatio
    refine (by fun_prop : Continuous (fun t : ℝ => (1 + r + 2 * t) * t)).continuousOn.div
      (by fun_prop) fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    positivity
  have h0 : stationaryRatio r 0 = 0 := by simp [stationaryRatio]
  have h1 : stationaryRatio r (Real.sqrt r) = 1 := by
    apply (div_eq_iff (by positivity)).2
    linear_combination hsq
  obtain ⟨T, hT, hratio⟩ := intermediate_value_Icc hR.le hcont
    (show k ∈ Icc (stationaryRatio r 0) (stationaryRatio r (Real.sqrt r)) by
      rw [h0, h1]; exact ⟨hk0.le, hk.le⟩)
  have hpos : 0 < T := by
    rcases eq_or_lt_of_le hT.1 with h | h
    · rw [← h, h0] at hratio
      linarith
    · exact h
  have hstat : (1 + r + 2 * T) * T = k * ((1 + T) * (r + T)) :=
    (div_eq_iff (by positivity)).mp hratio
  have heq : r * (k - (1 - k) * T) = cmiNumerator k T := by
    unfold cmiNumerator
    linear_combination -hstat
  have hnum : 0 < cmiNumerator k T := by
    have hk1 : 0 < 1 - k := by linarith
    have hk2 : 0 < 2 - k := by linarith
    unfold cmiNumerator
    positivity
  have hden : 0 < k - (1 - k) * T := by
    contrapose! hnum
    rw [← heq]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le hnum
  refine ⟨T, hpos, hden, ?_⟩
  exact (div_eq_iff hden.ne').2 (by rw [← heq])

/-- Symmetric blocks with smaller diagonal entry between zero and `r` obey the tangent
once the endpoint `r` obeys it. -/
theorem cmi_symmetric_cost_tangent_of_endpoint {k ell r z t : ℝ}
    (hk0 : 0 < k) (hk : k < 1) (hr : 0 < r) (hz : 0 < z) (hzr : z ≤ r) (ht : 0 ≤ t)
    (hend : ∀ u, 0 ≤ u → -Real.log k + ell * r ≤ cmiSymmetricCost (-Real.log k) r u) :
    -Real.log k + ell * z ≤ cmiSymmetricCost (-Real.log k) z t := by
  obtain ⟨T, hT0, hTden, hT⟩ := endpoint_stationary hk0 hk hr
  obtain ⟨u, hu, huz⟩ := intermediate_value_Icc hT0.le (cmiRational_continuousOn hk hTden)
    (show z ∈ Icc (cmiRational k 0) (cmiRational k T) by
      rw [cmiRational_zero, hT]; exact ⟨hz.le, hzr⟩)
  have hu0 : 0 < u := by
    rcases eq_or_lt_of_le hu.1 with heq | h
    · rw [← heq, cmiRational_zero] at huz
      linarith
    · exact h
  have hstat := (cmi_stationary_identities hk hu0
    (cmiDenominator_pos hk hTden hu.2)).1
  rw [huz] at hstat
  have hbound := cmi_rational_envelope hk0 hk hTden hu (by rw [hT]; exact hend T hT0.le)
  rw [huz] at hbound
  exact hbound.trans (cmi_symmetric_cost_min hk0 hz hu0 ht hstat)

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``cmi_rational_envelope, ``cmi_symmetric_cost_min, ``cmi_symmetric_cost_tangent_of_endpoint] do
    let axioms ← collectAxioms thm
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {thm}"

end InfoTheory.PaperProofs.BinaryMiExactModuli
