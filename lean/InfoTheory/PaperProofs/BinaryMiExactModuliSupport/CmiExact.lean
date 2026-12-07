import InfoTheory.Core.Sanity
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.CMIEnvelope
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.CmiTangent
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Conditioning
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.BinaryBounds

/-! The homogeneous block tangent and the binary conditional-information converse. -/

open scoped BigOperators Topology
open Filter InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

private lemma cost_conversion (K z t : ℝ) :
    cmiSymmetricCost K z t = tableInfoNat 1 t t z + K * (1 + t + t + z) := by
  change z * Real.log z + 2 * (t * Real.log t) +
      ((1 + z + 2 * t) * Real.log (1 + z + 2 * t)) -
      2 * ((1 + t) * Real.log (1 + t)) - 2 * ((z + t) * Real.log (z + t)) +
      K * (1 + z + 2 * t) = _
  unfold tableInfoNat entropyNat
  rw [Real.log_one, add_comm t z, show 1 + t + t + z = 1 + z + 2 * t by ring]
  ring

private lemma normalized_block_tangent {r u v a b z : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    let c := Real.log (1 + r)
    let L := Real.log ((1 + r) / r)
    let K := L - Real.log 2
    let slope := 2 * L - Real.log 2 - c
    entropyPairNat u v - L * (u + v) + slope * (min u 1 + min v z) ≤
      tableInfoNat 1 a b z + K * (1 + a + b + z) := by
  dsimp only
  let c := Real.log (1 + r)
  let L := Real.log ((1 + r) / r)
  let K := L - Real.log 2
  let slope := 2 * L - Real.log 2 - c
  change entropyPairNat u v - L * (u + v) + slope * (min u 1 + min v z) ≤
    tableInfoNat 1 a b z + K * (1 + a + b + z)
  have hK : 0 ≤ K := sub_nonneg.mpr (Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hr]
    linarith))
  let bound (z : ℝ) := if z ≤ r then K + slope * z else entropyPairNat 1 z + (slope - L) * (1 + z)
  refine (diagonal_tangent_upper hu hv hr hr1.le hz hz1).trans ?_
  change bound z ≤ _
  have hsym (t : ℝ) (ht : 0 ≤ t) : bound z ≤ tableInfoNat 1 t t z + K * (1 + t + t + z) := by
    by_cases hzr : z ≤ r
    · simp only [bound, ite_eq_left hzr]
      rcases eq_or_lt_of_le hz with hzeq | hzpos
      · rw [← hzeq]
        have hI := tableInfoNat_nonneg zero_le_one ht ht (le_refl 0)
        nlinarith only [hI, mul_nonneg hK ht]
      let k := 2 * r / (1 + r)
      have hk : 0 < k := by positivity
      have hk1 : k < 1 := (div_lt_one (show 0 < 1 + r by positivity)).mpr (by linarith)
      have heq : -Real.log k = K := by
        dsimp [k, K, L]
        rw [Real.log_div (by positivity : 2 * r ≠ 0) (by positivity : 1 + r ≠ 0),
          Real.log_mul (by norm_num) hr.ne', Real.log_div (by positivity : 1 + r ≠ 0) hr.ne']
        ring
      have hend (t : ℝ) (ht : 0 ≤ t) :
          -Real.log k + slope * r ≤ cmiSymmetricCost (-Real.log k) r t := by
        rw [heq, cost_conversion]
        have he := entropyPairNat_tangent_eq one_pos hr
        rw [div_one] at he
        change entropyPairNat 1 r = 1 * c + r * L at he
        have h := symmetric_cost_ge_diagonal hr hr.le ht
        change entropyPairNat 1 r + (K - c) * (1 + r) ≤ _ at h
        dsimp [slope, K] at *
        nlinarith only [he, h]
      have h := cmi_symmetric_cost_tangent_of_endpoint hk hk1 hr hzpos hzr ht hend
      rwa [heq, cost_conversion] at h
    · simp only [bound, ite_eq_right hzr]
      have h := symmetric_cost_ge_diagonal hr hz ht
      have heq : slope - L = K - c := by dsimp [slope, K]; ring
      rwa [heq]
  by_cases hd : ((a + b) / 2) ^ 2 ≤ z
  · have hi := tableInfoNat_symmetrize zero_le_one ha hb hz (by simpa using hd)
    have h := hsym ((a + b) / 2) (by positivity)
    linarith only [h, hi,
      show K * (1 + (a + b) / 2 + (a + b) / 2 + z) = K * (1 + a + b + z) by ring]
  · have hs := Real.sqrt_nonneg z
    have hsq := Real.sq_sqrt hz
    have hsle : Real.sqrt z ≤ (a + b) / 2 := by
      apply le_of_not_gt
      intro h
      exact hd (by nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ Real.sqrt z + (a + b) / 2 by positivity)])
    have hi0 := tableInfoNat_independent zero_le_one hs hs hz (by nlinarith only [hsq])
    have hi := tableInfoNat_nonneg zero_le_one ha hb hz
    have h := hsym _ hs
    rw [hi0, zero_add] at h
    have hmass : 1 + Real.sqrt z + Real.sqrt z + z ≤ 1 + a + b + z := by linarith only [hsle]
    have hcost := add_le_add hi (mul_le_mul_of_nonneg_left hmass hK)
    rw [zero_add] at hcost
    exact h.trans hcost

/-- The homogeneous two-by-two CMI tangent. The masses of the two tables may differ.
The first table is diagonal with entries u and v, and the second has entries x,a,b,y. -/
theorem binary_cmi_block_tangent {r u v x a b y : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    let c := Real.log (1 + r)
    let L := Real.log ((1 + r) / r)
    let K := L - Real.log 2
    let m := min u x + min v y
    entropyPairNat u v - tableInfoNat x a b y ≤
      c * m + L * (u + v - m) + K * (x + a + b + y - m) := by
  wlog hxy : y ≤ x generalizing u v x a b y
  · dsimp only
    have h := this hv hu hy ha hb hx (le_of_not_ge hxy)
    dsimp only at h
    rw [← tableInfoNat_swap_diag x a b y] at h
    have he : entropyPairNat v u = entropyPairNat u v := by
      unfold entropyPairNat
      rw [add_comm v u]
      ring
    rw [he] at h
    convert h using 1; ring
  let c := Real.log (1 + r)
  let L := Real.log ((1 + r) / r)
  let K := L - Real.log 2
  let slope := 2 * L - Real.log 2 - c
  change entropyPairNat u v - tableInfoNat x a b y ≤
    c * (min u x + min v y) + L * (u + v - (min u x + min v y)) +
    K * (x + a + b + y - (min u x + min v y))
  suffices h : entropyPairNat u v - L * (u + v) + slope * (min u x + min v y) ≤
      tableInfoNat x a b y + K * (x + a + b + y) by
    dsimp [slope, K] at *
    linarith only [h]
  rcases eq_or_lt_of_le hx with heq | hx0
  · have hy0 : y = 0 := by linarith
    have hK : 0 ≤ K := sub_nonneg.mpr (Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ hr]
      linarith))
    have htan := entropyPairNat_tangent hu hv (a := 1) (b := 1) zero_lt_one zero_lt_one
    norm_num at htan
    have hi := tableInfoNat_nonneg hx ha hb hy
    rw [← heq, hy0] at hi
    rw [← heq, hy0, min_eq_right hu, min_eq_right hv]
    dsimp [K] at *
    nlinarith only [htan, hi, mul_nonneg hK (add_nonneg hu hv), mul_nonneg hK (add_nonneg ha hb)]
  have hxinv : 0 < x⁻¹ := inv_pos.mpr hx0
  have hnorm := normalized_block_tangent hr hr1 (mul_nonneg hxinv.le hu) (mul_nonneg hxinv.le hv)
    (mul_nonneg hxinv.le ha) (mul_nonneg hxinv.le hb) (mul_nonneg hxinv.le hy)
    (by calc x⁻¹ * y ≤ x⁻¹ * x := mul_le_mul_of_nonneg_left hxy hxinv.le
            _ = 1 := inv_mul_cancel₀ hx0.ne')
  change entropyPairNat (x⁻¹ * u) (x⁻¹ * v) - L * (x⁻¹ * u + x⁻¹ * v) +
    slope * (min (x⁻¹ * u) 1 + min (x⁻¹ * v) (x⁻¹ * y)) ≤
    tableInfoNat 1 (x⁻¹ * a) (x⁻¹ * b) (x⁻¹ * y) + K * (1 + x⁻¹ * a + x⁻¹ * b + x⁻¹ * y) at hnorm
  have hOne : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0.ne'
  rw [← hOne, ← mul_min_of_nonneg _ _ hxinv.le, ← mul_min_of_nonneg _ _ hxinv.le,
    entropyPairNat_smul hxinv.le hu hv, tableInfoNat_smul hxinv.le hx ha hb hy] at hnorm
  apply le_of_mul_le_mul_left _ hxinv
  convert hnorm using 1 <;> ring

private lemma block_tangent_for_tables {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (P Q : Fin 2 × Fin 2 → ℝ) (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a)
    (hdiag : ∀ x y, x ≠ y → P (x,y) = 0) :
    let c := Real.log (1 + r)
    let L := Real.log ((1 + r) / r)
    let K := L - Real.log 2
    let m := overlap P Q
    Real.log 2 * (J P - J Q) ≤
      c * m + L * ((∑ a, P a) - m) + K * ((∑ a, Q a) - m) := by
  let u := P (0, 0)
  let v := P (1, 1)
  let x := Q (0, 0)
  let a := Q (0, 1)
  let b := Q (1, 0)
  let y := Q (1, 1)
  have hp : tab2 u 0 0 v = P := by
    have h := tab2_eta P
    rw [hdiag 0 1 (by decide), hdiag 1 0 (by decide)] at h
    exact h
  have hq : tab2 x a b y = Q := tab2_eta Q
  have h := binary_cmi_block_tangent hr hr1 (hP (0, 0)) (hP (1, 1)) (hQ (0, 0))
    (hQ (0, 1)) (hQ (1, 0)) (hQ (1, 1))
  change _ ≤ _ at h
  rw [← hp, ← hq]
  dsimp only
  rw [mul_sub, ← tableInfoNat_eq (hP (0, 0)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (hP (1, 1)),
    ← tableInfoNat_eq (hQ (0, 0)) (hQ (0, 1)) (hQ (1, 0)) (hQ (1, 1)), tableInfoNat_diag]
  unfold overlap
  rw [sum_tab2_two, sum_tab2 (fun r => r) u 0 0 v, sum_tab2 (fun r => r) x a b y,
    min_eq_left (hQ (0, 1)), min_eq_left (hQ (1, 0))]
  simpa only [add_zero] using h

private lemma cmi_block_sum_bound {Z : Type*} [Fintype Z] (P Q : ProbDist (Fin 2 × Fin 2 × Z))
    (hp : ∀ x y z, x ≠ y → P.pmf (x,y,z) = 0) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Real.log 2 * (condMutualInfo P - condMutualInfo Q) ≤ Real.log (1 + r) +
      (2 * Real.log ((1 + r) / r) - Real.log 2 - Real.log (1 + r)) * tvDistance P Q := by
  let c := Real.log (1 + r)
  let L := Real.log ((1 + r) / r)
  let K := L - Real.log 2
  let m (z : Z) := overlap (block P.pmf z) (block Q.pmf z)
  have hM : ∑ z, m z = 1 - tvDistance P Q := by
    rw [tvDistance_eq_one_sub_sum_min, sub_sub_cancel, sum_triple_reorder]
    simp [m, overlap, block, Fintype.sum_prod_type]
  have hPsum : ∑ z, ∑ a, block P.pmf z a = 1 := by
    rw [← P.sum_one, sum_triple_reorder]
    simp [block, Fintype.sum_prod_type]
  have hQsum : ∑ z, ∑ a, block Q.pmf z a = 1 := by
    rw [← Q.sum_one, sum_triple_reorder]
    simp [block, Fintype.sum_prod_type]
  have h := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    block_tangent_for_tables hr hr1 (block P.pmf z) (block Q.pmf z)
      (fun _ => P.nonneg _) (fun _ => Q.nonneg _) (fun x y h => hp x y z h)
  change (∑ z, Real.log 2 * (J (block P.pmf z) - J (block Q.pmf z))) ≤
    ∑ z, (c * m z + L * ((∑ a, block P.pmf z a) - m z) +
      K * ((∑ a, block Q.pmf z a) - m z)) at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hM, hPsum, hQsum] at h
  rw [cmi_eq_sum_blocks, cmi_eq_sum_blocks]
  dsimp [c, L, K] at h
  linarith only [h]

/-- The exact unrestricted total-variation continuity modulus of binary CMI, in bits. -/
theorem binary_cmi_exact_modulus {ε : ℝ} (hε : 0 ≤ ε) :
    cmiModulus 2 ε = binaryCmiModulus ε := by
  refine le_antisymm ?_ (binary_cmi_modulus_lower hε)
  by_cases hsat : 1 / 3 ≤ ε
  · rw [binary_cmi_saturation hsat, binaryCmiModulus]
    split
    · rename_i hε'
      have he : ε = 1 / 3 := hε'.antisymm hsat
      rw [he, binary_cmi_example_third]
    · exact le_rfl
  rcases eq_or_lt_of_le hε with rfl | hε0
  · simp [binary_cmi_zero, binaryCmiModulus, Sanity.binaryEntropy_zero]
  have hε1 : ε < 1 / 3 := lt_of_not_ge hsat
  obtain ⟨P, Q, htv, heq⟩ := cmi_modulus_attained (d := 2) (by decide) hε
  obtain ⟨P', Q', htv', hdiag, _, _, hgap⟩ := cmi_output_compression P Q
  let m := (1 - ε) / 2
  have hm : 0 < m := by dsimp [m]; linarith
  let r := ε / m
  have hr : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one hm).mpr (by dsimp [m]; linarith)
  let c := Real.log (1 + r)
  let L := Real.log ((1 + r) / r)
  let slope := 2 * L - Real.log 2 - c
  have hcL : c ≤ L := Real.log_le_log (by positivity) (by
    rw [le_div_iff₀ hr]
    nlinarith only [mul_nonneg (show 0 ≤ 1 + r by positivity) (sub_nonneg.mpr hr1.le)])
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hr]
    linarith)
  have hslope : 0 ≤ slope := by dsimp [slope]; linarith
  have h1 := cmi_block_sum_bound P' Q' hdiag hr hr1
  change Real.log 2 * (condMutualInfo P' - condMutualInfo Q') ≤ c + slope * tvDistance P' Q' at h1
  have hfinal : Real.log 2 * cmiModulus 2 ε ≤ c + slope * ε := by
    rw [← heq]
    exact (mul_le_mul_of_nonneg_left hgap (Real.log_nonneg (by norm_num))).trans
      (h1.trans (add_le_add (le_refl c) (mul_le_mul_of_nonneg_left (htv'.trans htv) hslope)))
  have hL : L = Real.log ((m + ε) / ε) := by
    dsimp [L, r]
    rw [show (1 + ε / m) / (ε / m) = (m + ε) / ε by field_simp [hm.ne', hε0.ne']]
  have hc : c = Real.log ((m + ε) / m) := by
    dsimp [c, r]
    rw [show 1 + ε / m = (m + ε) / m by field_simp [hm.ne']]
  have htent : entropyPairNat m ε = m * c + ε * L := by
    rw [entropyPairNat_tangent_eq hm hε0, hc, hL]
  have hexp : c + slope * ε = 2 * entropyPairNat m ε - ε * Real.log 2 := by
    rw [htent]
    dsimp [slope, m]
    ring
  rw [hexp, entropyPairNat_eq hm.le hε, G2_comm,
    G2_eq_mul_bE hε hm.le (by positivity)] at hfinal
  rw [show ε + m = (1 + ε) / 2 by dsimp [m]; ring,
    show ε / ((1 + ε) / 2) = 2 * ε / (1 + ε) by field_simp [show 1 + ε ≠ 0 by positivity]] at hfinal
  rw [binaryCmiModulus, ite_eq_left hε1.le]
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  linarith only [hfinal]

/-- The closed form of the binary CMI modulus through its saturation threshold. -/
theorem binary_cmi_exact_modulus_of_le_third {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 3) :
    cmiModulus 2 ε = (1 + ε) * binaryEntropy (2 * ε / (1 + ε)) - ε := by
  rw [binary_cmi_exact_modulus hε, binaryCmiModulus, ite_eq_left hε']

/-- The small-radius expansion of the exact binary CMI modulus. -/
theorem binary_cmi_exact_expansion :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ => cmiModulus 2 ε -
        (2 * ε * log2 (1 / ε) + (2 / Real.log 2 - 3) * ε)) (fun ε => ε ^ 2) := by
  refine binary_cmi_candidate_expansion.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [binary_cmi_exact_modulus hε.le]

/-- The exact binary CMI modulus is twice the binary entropy minus three times
the radius, up to a quadratic remainder. -/
theorem binary_cmi_exact_entropy_expansion :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun ε : ℝ => cmiModulus 2 ε - (2 * binaryEntropy ε - 3 * ε)) (fun ε => ε ^ 2) := by
  refine binary_cmi_candidate_entropy_expansion.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [binary_cmi_exact_modulus hε.le]

end InfoTheory.PaperProofs.BinaryMiExactModuli
