import IVSK.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# IVSK.Convex — BEC(1/2) is less noisy than BSC(1/5)

`φ(q) = h(1/5 + 3q/5) − ½ h(q)` is convex on `[0, 1]`, because
`φ'' ∝ ½/(q(1 − q)) − (9/25)/(r(1 − r)) ≥ 0` with `r = 1/5 + 3q/5`. Its perspective
`Φ(x, y) = (x + y) φ(x/(x + y))` is therefore subadditive on the quadrant. Written out, this is
the column inequality `ivsk_bec_bsc`:
`½(G(v₀) + G(v₁) + G(v₀ + v₁)) ≤ G(⅘v₀ + ⅕v₁) + G(⅕v₀ + ⅘v₁)`, i.e. `H(U | Z) ≤ H(U | J)`.
-/

open scoped BigOperators

namespace InfoTheory.Attempts.IVSK

open InfoTheory InfoTheory.Bridge

/-- `φ` in nats. -/
noncomputable def ivskPhiNat (q : ℝ) : ℝ :=
  Real.binEntropy (1 / 5 + 3 / 5 * q) - 1 / 2 * Real.binEntropy q

lemma ivsk_curv_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ 3 / 5 * (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) -
      1 / 2 * (-1 / (1 - q) - 1 / q) := by
  set r := 1 / 5 + 3 / 5 * q with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : 0 < 1 - r := by rw [hr]; linarith
  have hq1' : 0 < 1 - q := by linarith
  have e1 : 3 / 5 * (-(3 / 5) / (1 - r) - 3 / 5 / r) = -(9 / 25) / ((1 - r) * r) := by
    field_simp; ring
  have e2 : 1 / 2 * (-1 / (1 - q) - 1 / q) = -(1 / 2) / ((1 - q) * q) := by
    field_simp; ring
  rw [e1, e2]
  have key : 9 / 25 / ((1 - r) * r) ≤ 1 / 2 / ((1 - q) * q) := by
    rw [div_le_div_iff₀ (mul_pos hr1 hr0) (mul_pos hq1' hq0)]
    have : (1 - r) * r = 4 / 25 + 9 / 25 * (q * (1 - q)) := by rw [hr]; ring
    rw [this]
    nlinarith [sq_nonneg (q - 1 / 2), mul_pos hq0 hq1']
  have h3 : -(9 / 25) / ((1 - r) * r) = -(9 / 25 / ((1 - r) * r)) := by ring
  have h4 : -(1 / 2) / ((1 - q) * q) = -(1 / 2 / ((1 - q) * q)) := by ring
  rw [h3, h4]
  linarith

theorem ivskPhiNat_convexOn : ConvexOn ℝ (Set.Icc 0 1) ivskPhiNat := by
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun q => 3 / 5 * (Real.log (1 - (1 / 5 + 3 / 5 * q)) - Real.log (1 / 5 + 3 / 5 * q)) -
      1 / 2 * (Real.log (1 - q) - Real.log q))
    (f'' := fun q => 3 / 5 * (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) -
      1 / 2 * (-1 / (1 - q) - 1 / q)) ?_ ?_ ?_ ?_
  · exact Continuous.continuousOn (by unfold ivskPhiNat; fun_prop)
  · intro q hq
    rw [hint] at hq ⊢
    obtain ⟨hq0, hq1⟩ := hq
    have hr0 : (1 / 5 + 3 / 5 * q : ℝ) ≠ 0 := by linarith
    have hr1 : (1 / 5 + 3 / 5 * q : ℝ) ≠ 1 := by linarith
    have ha : HasDerivAt (fun q : ℝ => 1 / 5 + 3 / 5 * q) (3 / 5) q := by
      simpa using ((hasDerivAt_id q).const_mul (3 / 5 : ℝ)).const_add (1 / 5 : ℝ)
    have h1 := (Real.hasDerivAt_binEntropy hr0 hr1).comp q ha
    have h2 := (Real.hasDerivAt_binEntropy hq0.ne' hq1.ne).const_mul (1 / 2 : ℝ)
    have h3 : HasDerivAt ivskPhiNat
        ((Real.log (1 - (1 / 5 + 3 / 5 * q)) - Real.log (1 / 5 + 3 / 5 * q)) * (3 / 5) -
          1 / 2 * (Real.log (1 - q) - Real.log q)) q := h1.sub h2
    exact (h3.congr_deriv (by ring)).hasDerivWithinAt
  · intro q hq
    rw [hint] at hq ⊢
    obtain ⟨hq0, hq1⟩ := hq
    have hr0 : (1 / 5 + 3 / 5 * q : ℝ) ≠ 0 := by linarith
    have hr1 : (1 - (1 / 5 + 3 / 5 * q) : ℝ) ≠ 0 := by linarith
    have ha : HasDerivAt (fun q : ℝ => 1 / 5 + 3 / 5 * q) (3 / 5) q := by
      simpa using ((hasDerivAt_id q).const_mul (3 / 5 : ℝ)).const_add (1 / 5 : ℝ)
    have hb : HasDerivAt (fun q : ℝ => 1 - (1 / 5 + 3 / 5 * q)) (-(3 / 5)) q := by
      simpa using ha.const_sub 1
    have hc : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by
      simpa using (hasDerivAt_id q).const_sub 1
    have d1 := (hb.log hr1).sub (ha.log hr0)
    have d2 := (hc.log (by linarith : (1 - q : ℝ) ≠ 0)).sub ((hasDerivAt_id' q).log hq0.ne')
    have d3 : HasDerivAt (fun q => 3 / 5 * (Real.log (1 - (1 / 5 + 3 / 5 * q)) -
          Real.log (1 / 5 + 3 / 5 * q)) - 1 / 2 * (Real.log (1 - q) - Real.log q))
        (3 / 5 * (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) -
          1 / 2 * (-1 / (1 - q) - 1 / q)) q :=
      (d1.const_mul (3 / 5 : ℝ)).sub (d2.const_mul (1 / 2 : ℝ))
    exact d3.hasDerivWithinAt
  · intro q hq
    rw [hint] at hq
    exact ivsk_curv_nonneg hq.1 hq.2

/-- `φ` in bits. -/
noncomputable def ivskPhi (q : ℝ) : ℝ := binaryEntropy (1 / 5 + 3 / 5 * q) - 1 / 2 * binaryEntropy q

theorem ivskPhi_convexOn : ConvexOn ℝ (Set.Icc 0 1) ivskPhi := by
  have hl : 0 ≤ 1 / Real.log 2 := by have := Real.log_pos one_lt_two; positivity
  refine (ivskPhiNat_convexOn.smul hl).congr ?_
  intro q hq
  obtain ⟨hq0, hq1⟩ := hq
  simp only [ivskPhi, ivskPhiNat, smul_eq_mul]
  rw [Known.binaryEntropy_eq_binEntropy (by linarith) (by linarith),
    Known.binaryEntropy_eq_binEntropy hq0 hq1]
  ring

/-- The perspective `Φ(x, y) = ψ(⅘x + ⅕y, ⅕x + ⅘y) − ½ ψ(x, y)` of `φ`, where
    `ψ(x, y) = negPLogP x + negPLogP y − negPLogP (x + y)`. -/
noncomputable def ivskBigPhi (x y : ℝ) : ℝ :=
  negPLogP (4 / 5 * x + 1 / 5 * y) + negPLogP (1 / 5 * x + 4 / 5 * y) - negPLogP (x + y) -
    1 / 2 * (negPLogP x + negPLogP y - negPLogP (x + y))

lemma ivsk_psi_homog {s q : ℝ} (hs : 0 ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    negPLogP (s * q) + negPLogP (s * (1 - q)) - negPLogP s = s * binaryEntropy q := by
  rw [ivsk_negPLogP_mul hs hq0, ivsk_negPLogP_mul hs (by linarith), binaryEntropy]
  ring

lemma ivsk_bigPhi_homog {s q : ℝ} (hs : 0 ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ivskBigPhi (s * q) (s * (1 - q)) = s * ivskPhi q := by
  have e1 : 4 / 5 * (s * q) + 1 / 5 * (s * (1 - q)) = s * (1 / 5 + 3 / 5 * q) := by ring
  have e2 : 1 / 5 * (s * q) + 4 / 5 * (s * (1 - q)) = s * (1 - (1 / 5 + 3 / 5 * q)) := by ring
  have e3 : s * q + s * (1 - q) = s := by ring
  have hJ := ivsk_psi_homog hs (q := 1 / 5 + 3 / 5 * q) (by linarith) (by linarith)
  have hL := ivsk_psi_homog hs hq0 hq1
  unfold ivskBigPhi ivskPhi
  rw [e1, e2, e3]
  linarith

lemma ivsk_bigPhi_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x + y) :
    ivskBigPhi x y = (x + y) * ivskPhi (x / (x + y)) := by
  have h1 : (x + y) * (x / (x + y)) = x := by field_simp
  have h2 : (x + y) * (1 - x / (x + y)) = y := by field_simp; ring
  have h := ivsk_bigPhi_homog hs.le (q := x / (x + y)) (by positivity)
    (by rw [div_le_one hs]; linarith)
  rw [h1, h2] at h
  exact h

lemma ivsk_bigPhi_zero : ivskBigPhi 0 0 = 0 := by simp [ivskBigPhi, negPLogP]

/-- Two-point subadditivity of the perspective of a convex function. -/
lemma ivsk_bigPhi_add {xa ya xb yb : ℝ} (hxa : 0 ≤ xa) (hya : 0 ≤ ya) (hxb : 0 ≤ xb)
    (hyb : 0 ≤ yb) :
    ivskBigPhi (xa + xb) (ya + yb) ≤ ivskBigPhi xa ya + ivskBigPhi xb yb := by
  rcases (add_nonneg hxa hya).eq_or_lt with ha | ha
  · have : xa = 0 := by linarith
    have : ya = 0 := by linarith
    subst xa ya
    simp [ivsk_bigPhi_zero]
  rcases (add_nonneg hxb hyb).eq_or_lt with hb | hb
  · have : xb = 0 := by linarith
    have : yb = 0 := by linarith
    subst xb yb
    simp [ivsk_bigPhi_zero]
  set sa := xa + ya with hsa
  set sb := xb + yb with hsb
  have hS : 0 < sa + sb := by linarith
  have hsum : xa + xb + (ya + yb) = sa + sb := by rw [hsa, hsb]; ring
  rw [ivsk_bigPhi_eq hxa hya ha, ivsk_bigPhi_eq hxb hyb hb,
    ivsk_bigPhi_eq (add_nonneg hxa hxb) (add_nonneg hya hyb) (by linarith), hsum]
  have hqa : xa / sa ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hxa ha.le, by rw [div_le_one ha]; linarith⟩
  have hqb : xb / sb ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hxb hb.le, by rw [div_le_one hb]; linarith⟩
  have hla : (0 : ℝ) ≤ sa / (sa + sb) := div_nonneg ha.le hS.le
  have hlb : (0 : ℝ) ≤ sb / (sa + sb) := div_nonneg hb.le hS.le
  have hlab : sa / (sa + sb) + sb / (sa + sb) = 1 := by rw [← add_div, div_self hS.ne']
  have hconv := ivskPhi_convexOn.2 hqa hqb hla hlb hlab
  have hsa0 : sa ≠ 0 := ha.ne'
  have hsb0 : sb ≠ 0 := hb.ne'
  have hS0 : sa + sb ≠ 0 := hS.ne'
  have hmix : (sa / (sa + sb)) • (xa / sa) + (sb / (sa + sb)) • (xb / sb) =
      (xa + xb) / (sa + sb) := by
    simp only [smul_eq_mul]; field_simp
  rw [hmix] at hconv
  simp only [smul_eq_mul] at hconv
  have e : ∀ t, (sa + sb) * (t / (sa + sb)) = t := fun t => by field_simp
  calc (sa + sb) * ivskPhi ((xa + xb) / (sa + sb))
      ≤ (sa + sb) * (sa / (sa + sb) * ivskPhi (xa / sa) + sb / (sa + sb) * ivskPhi (xb / sb)) :=
        mul_le_mul_of_nonneg_left hconv hS.le
    _ = sa * ivskPhi (xa / sa) + sb * ivskPhi (xb / sb) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, e, e]

lemma ivsk_bigPhi_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) :
    ivskBigPhi (∑ i ∈ s, x i) (∑ i ∈ s, y i) ≤ ∑ i ∈ s, ivskBigPhi (x i) (y i) := by
  classical
  refine Finset.induction_on s (by simp [ivsk_bigPhi_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
  calc _ ≤ ivskBigPhi (x a) (y a) + ivskBigPhi (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
        ivsk_bigPhi_add (hx a) (hy a) (Finset.sum_nonneg fun i _ => hx i)
          (Finset.sum_nonneg fun i _ => hy i)
    _ ≤ _ := by linarith

/-- **BEC(1/2) is less noisy than BSC(1/5)**, in column form: for nonnegative columns
    `v₀ = P(·, L = 0)` and `v₁ = P(·, L = 1)`, `H(U | Z) ≤ H(U | J)`. -/
theorem ivsk_bec_bsc {K : Type*} [Fintype K] (v0 v1 : K → ℝ) (h0 : ∀ k, 0 ≤ v0 k)
    (h1 : ∀ k, 0 ≤ v1 k) :
    1 / 2 * (colEnt v0 + colEnt v1 + colEnt (fun k => v0 k + v1 k)) ≤
      colEnt (fun k => 4 / 5 * v0 k + 1 / 5 * v1 k) +
        colEnt (fun k => 1 / 5 * v0 k + 4 / 5 * v1 k) := by
  have hsub := ivsk_bigPhi_sum Finset.univ v0 v1 h0 h1
  have e1 : ∑ k, (4 / 5 * v0 k + 1 / 5 * v1 k) = 4 / 5 * ∑ k, v0 k + 1 / 5 * ∑ k, v1 k := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have e2 : ∑ k, (1 / 5 * v0 k + 4 / 5 * v1 k) = 1 / 5 * ∑ k, v0 k + 4 / 5 * ∑ k, v1 k := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have e3 : ∑ k, (v0 k + v1 k) = ∑ k, v0 k + ∑ k, v1 k := Finset.sum_add_distrib
  unfold colEnt
  rw [e1, e2, e3]
  unfold ivskBigPhi at hsub
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsub
  linarith

end InfoTheory.Attempts.IVSK
