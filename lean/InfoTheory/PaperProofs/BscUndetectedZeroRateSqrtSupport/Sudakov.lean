import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Concentration

/-! A Sudakov minoration for separated binary masks. A one-bit change of the
exponential weights gives the lower bound directly on the finite Bernoulli cube. -/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open scoped BigOperators Classical

section Maximum
variable {I : Type*} [Fintype I] [Nonempty I] {n : ℕ}

noncomputable def maxScore (p : ℝ) (S : I → Finset (Fin n)) (z : Word n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => noiseScore p (S i) z)

theorem score_le_maxScore (p : ℝ) (S : I → Finset (Fin n)) (z : Word n) (i : I) :
    noiseScore p (S i) z ≤ maxScore p S z :=
  Finset.le_sup' (fun i => noiseScore p (S i) z) (Finset.mem_univ i)

theorem exists_score_eq_maxScore (p : ℝ) (S : I → Finset (Fin n)) (z : Word n) :
    ∃ i, noiseScore p (S i) z = maxScore p S z := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => noiseScore p (S i) z)
  exact ⟨i, hi.symm⟩

theorem maxScore_unitDifferences (p : ℝ) (S : I → Finset (Fin n)) :
    UnitDifferences (maxScore p S) := by
  intro k z z' hz
  obtain ⟨i, hi⟩ := exists_score_eq_maxScore p S z
  obtain ⟨j, hj⟩ := exists_score_eq_maxScore p S z'
  have h1 := (abs_le.mp (noiseScore_unitDifferences p (S i) k z z' hz)).2
  have h2 := (abs_le.mp (noiseScore_unitDifferences p (S j) k z z' hz)).1
  exact abs_le.mpr ⟨by linarith [score_le_maxScore p S z j],
    by linarith [score_le_maxScore p S z' i]⟩

end Maximum

private theorem binaryTilt {a v : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hv : 1 ≤ v) :
    let D := 1 + (v - 1) * a
    let b := v * a / D
    (1 - 1 / v) * (a * (1 - a)) ≤ b - a ∧
      (1 - 1 / v) * (b * (1 - b)) ≤ b - a := by
  dsimp only
  let D := 1 + (v - 1) * a
  let b := v * a / D
  have hD : 1 ≤ D := by dsimp [D]; nlinarith
  have hDv : D ≤ v := by dsimp [D]; nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ha₁)]
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hvp : 0 < v := zero_lt_one.trans_le hv
  have hb : 0 ≤ b := by positivity
  have hb₁ : b ≤ 1 := (div_le_iff₀ hDp).mpr (by dsimp [D]; linarith)
  have he₀ : b - a = (v - 1) / D * (a * (1 - a)) := by
    dsimp [b]
    field_simp
    dsimp [D]
    ring
  have he₁ : b - a = (v - 1) * D / v * (b * (1 - b)) := by
    dsimp [b]
    field_simp
    dsimp [D]
    ring
  change _ ≤ b - a ∧ _ ≤ b - a
  constructor
  · rw [he₀]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show 1 - 1 / v = (v - 1) / v by field_simp]
    exact div_le_div_of_nonneg_left (by linarith) hDp hDv
  · rw [he₁]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show 1 - 1 / v = (v - 1) / v by field_simp]
    apply div_le_div_of_nonneg_right _ hvp.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hD)]

section Gibbs

variable {I : Type*} [Fintype I] [Nonempty I] {n : ℕ}

private noncomputable def numerator (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n) (i : I) :=
  Real.exp (l * noiseScore p (S i) z)

private noncomputable def partition (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n) :=
  ∑ i, numerator p l S z i

private noncomputable def weight (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n) (i : I) :=
  numerator p l S z i / partition p l S z

private theorem partition_pos (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n) :
    0 < partition p l S z :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem weight_nonneg (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n) (i : I) :
    0 ≤ weight p l S z i := div_nonneg (Real.exp_pos _).le (partition_pos p l S z).le

private theorem weight_sum (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n) :
    ∑ i, weight p l S z i = 1 := by
  simp only [weight, ← Finset.sum_div]
  change partition p l S z / partition p l S z = 1
  exact div_self (partition_pos p l S z).ne'

private noncomputable def cutWeight (p l : ℝ) (S : I → Finset (Fin n))
    (z : Word n) (k : Fin n) : ℝ :=
  ∑ i with k ∈ S i, weight p l S z i

private theorem cutWeight_bounds (p l : ℝ) (S : I → Finset (Fin n))
    (z : Word n) (k : Fin n) : 0 ≤ cutWeight p l S z k ∧ cutWeight p l S z k ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => weight_nonneg p l S z i), ?_⟩
  rw [← weight_sum p l S z]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
    weight_nonneg p l S z i

private theorem update_score (p : ℝ) (S : Finset (Fin n)) (z : Word n) (k : Fin n) :
    noiseScore p S (Function.update z k true) =
      noiseScore p S (Function.update z k false) + (if k ∈ S then 1 else 0) := by
  classical
  unfold noiseScore
  by_cases hk : k ∈ S
  · rw [← Finset.sum_erase_add S _ hk, ← Finset.sum_erase_add S _ hk]
    have he : (∑ i ∈ S.erase k, (bit (Function.update z k true i) - p)) =
        ∑ i ∈ S.erase k, (bit (Function.update z k false i) - p) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [he]
    simp only [Function.update_self, if_pos hk, bit]
    norm_num
    ring
  · rw [ite_eq_right hk, add_zero]
    exact Finset.sum_congr rfl (fun i hi => by
      have h : i ≠ k := fun he => hk (he ▸ hi)
      simp [Function.update_of_ne h])

private theorem cutWeight_update (p l : ℝ) (S : I → Finset (Fin n))
    (z : Word n) (k : Fin n) :
    let a : ℝ := cutWeight p l S (Function.update z k false) k
    (cutWeight p l S (Function.update z k true) k : ℝ) =
      Real.exp l * a / (1 + (Real.exp l - 1) * a) := by
  classical
  let z₀ := Function.update z k false
  let z₁ := Function.update z k true
  let T := Finset.univ.filter (fun i => k ∈ S i)
  let v := Real.exp l
  let U := ∑ i ∈ T, numerator p l S z₀ i
  let Z := partition p l S z₀
  have hZ : 0 < Z := partition_pos p l S z₀
  have hnum (i : I) : numerator p l S z₁ i =
      numerator p l S z₀ i + if k ∈ S i then (v - 1) * numerator p l S z₀ i else 0 := by
    unfold numerator
    rw [show noiseScore p (S i) z₁ = noiseScore p (S i) z₀ + _ from update_score p (S i) z k]
    by_cases hi : k ∈ S i
    · simp only [hi, ite_true, mul_add, mul_one, Real.exp_add, v]
      ring
    · simp [hi]
  have hz₁ : partition p l S z₁ = Z + (v - 1) * U := by
    unfold partition
    simp_rw [hnum, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
    rfl
  have hu₁ : (∑ i ∈ T, numerator p l S z₁ i) = v * U := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hnum, ite_eq_left (Finset.mem_filter.mp hi).2]
    ring
  have hcut (w : Word n) : cutWeight p l S w k =
      (∑ i ∈ T, numerator p l S w i) / partition p l S w := by
    simp [cutWeight, weight, T, Finset.sum_div]
  change cutWeight p l S z₁ k =
    v * cutWeight p l S z₀ k / (1 + (v - 1) * cutWeight p l S z₀ k)
  rw [hcut, hcut, ← show Z = partition p l S z₀ from rfl, hu₁, hz₁]
  have hh : Z + (v - 1) * U ≠ 0 := by
    rw [← hz₁]
    exact (partition_pos p l S z₁).ne'
  have hd : 1 + (v - 1) * (U / Z) ≠ 0 := by
    intro h
    apply hh
    field_simp [hZ.ne'] at h
    linear_combination h
  field_simp
  ring

private theorem coordinate_covariance (p l : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hl : 0 ≤ l) (S : I → Finset (Fin n)) (k : Fin n) :
    p * (1 - p) * (1 - 1 / Real.exp l) *
      noiseMean p (fun z => cutWeight p l S z k * (1 - cutWeight p l S z k)) ≤
    noiseMean p (fun z => (bit (z k) - p) * cutWeight p l S z k) := by
  rw [bernoulli_integration_by_parts]
  rw [mul_assoc, ← noiseMean_smul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp (by linarith))
  apply noiseMean_mono hp hp₁
  intro z
  let z₀ := Function.update z k false
  let z₁ := Function.update z k true
  let a := cutWeight p l S z₀ k
  let b := cutWeight p l S z₁ k
  have hab := cutWeight_bounds p l S z₀ k
  have htilt := binaryTilt hab.1 hab.2 (Real.one_le_exp hl)
  dsimp only at htilt
  have heq : b = Real.exp l * a / (1 + (Real.exp l - 1) * a) := cutWeight_update p l S z k
  change (1 - 1 / Real.exp l) * (a * (1 - a)) ≤ _ - a ∧ _ at htilt
  rw [← heq] at htilt
  cases hz : z k
  · have he : z₀ = z := by
      dsimp [z₀]
      rw [← hz, Function.update_eq_self]
    change (1 - 1 / Real.exp l) * (cutWeight p l S z k * (1 - cutWeight p l S z k)) ≤ b - a
    have hh : cutWeight p l S z k = a := congrArg (fun u => cutWeight p l S u k) he.symm
    rw [hh]
    exact htilt.1
  · have he : z₁ = z := by
      dsimp [z₁]
      rw [← hz, Function.update_eq_self]
    change (1 - 1 / Real.exp l) * (cutWeight p l S z k * (1 - cutWeight p l S z k)) ≤ b - a
    have hh : cutWeight p l S z k = b := congrArg (fun u => cutWeight p l S u k) he.symm
    rw [hh]
    exact htilt.2

private def crossing (S T : Finset (Fin n)) (k : Fin n) : ℝ :=
  if (k ∈ S ↔ k ∈ T) then 0 else 1

private theorem sum_crossing (S T : Finset (Fin n)) :
    ∑ k, crossing S T k =
      (InfoTheory.hammingDistVec (fun k => decide (k ∈ S)) (fun k => decide (k ∈ T)) : ℝ) := by
  classical
  unfold crossing InfoTheory.hammingDistVec
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter, ne_eq]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hs : k ∈ S <;> by_cases ht : k ∈ T <;> simp [hs, ht]

private theorem cut_variance_crossing (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n)
    (k : Fin n) :
    (∑ i, ∑ j, weight p l S z i * weight p l S z j * crossing (S i) (S j) k) =
      2 * (cutWeight p l S z k * (1 - cutWeight p l S z k)) := by
  let w := weight p l S z
  let a (i : I) := if k ∈ S i then w i else 0
  let b (i : I) := if k ∈ S i then 0 else w i
  have hpoint (i j : I) : w i * w j * crossing (S i) (S j) k = a i * b j + b i * a j := by
    by_cases hi : k ∈ S i <;> by_cases hj : k ∈ S j <;> simp [a, b, crossing, hi, hj]
  have ha : ∑ i, a i = cutWeight p l S z k := by simp [a, w, cutWeight, Finset.sum_filter]
  have hb : ∑ i, b i = 1 - cutWeight p l S z k := by
    have he (i : I) : b i = w i - a i := by
      by_cases h : k ∈ S i <;> simp [a, b, h]
    simp_rw [he, Finset.sum_sub_distrib, ha, w, weight_sum]
  change (∑ i, ∑ j, w i * w j * crossing (S i) (S j) k) = _
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ha, hb]
  ring

private theorem sum_cut_variance_ge (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n)
    (hsep : ∀ i j : I, i ≠ j → (n : ℝ) / 4 ≤ ∑ k, crossing (S i) (S j) k)
    (hsmall : ∀ i, weight p l S z i ≤ 1 / 2) :
    (n : ℝ) / 16 ≤ ∑ k, cutWeight p l S z k * (1 - cutWeight p l S z k) := by
  let w := weight p l S z
  have htotal : 2 * (∑ k, cutWeight p l S z k * (1 - cutWeight p l S z k)) =
      ∑ i, ∑ j, w i * w j * ∑ k, crossing (S i) (S j) k := by
    rw [Finset.mul_sum]
    simp_rw [← cut_variance_crossing]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, w]
  have hle : (∑ i, ∑ j, w i * w j * (if i = j then 0 else (n : ℝ) / 4)) ≤
      ∑ i, ∑ j, w i * w j * ∑ k, crossing (S i) (S j) k := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (weight_nonneg ..) (weight_nonneg ..))
    by_cases h : i = j
    · subst j
      simp [crossing]
    · simpa [h] using hsep i j h
  have hrow (i : I) : (∑ j, w i * w j * (if i = j then 0 else (n : ℝ) / 4)) =
      w i * (1 - w i) * ((n : ℝ) / 4) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ite_true, mul_zero, add_zero]
    rw [show (∑ j ∈ Finset.univ.erase i, w i * w j * (if i = j then 0 else (n : ℝ)/4)) =
        ∑ j ∈ Finset.univ.erase i, w i * w j * ((n : ℝ)/4) by
      apply Finset.sum_congr rfl; intro j hj; rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hw := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
    change _ = ∑ j, w j at hw
    rw [show (∑ j, w j) = 1 from weight_sum p l S z] at hw
    rw [show (∑ j ∈ Finset.univ.erase i, w j) = 1 - w i by linarith]
  have hlower : (n : ℝ) / 8 ≤ ∑ i, w i * (1 - w i) * ((n : ℝ) / 4) := by
    calc
      _ = ∑ i, w i * (1 / 2 * ((n : ℝ) / 4)) := by
        rw [← Finset.sum_mul, show (∑ i, w i) = 1 from weight_sum p l S z]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have hi : 1 / 2 ≤ 1 - w i := by linarith [hsmall i]
        calc
          _ = w i * (1 / 2) * ((n : ℝ) / 4) := by ring
          _ ≤ _ := by gcongr; exact weight_nonneg p l S z i
  simp_rw [hrow] at hle
  linarith [hlower.trans hle, htotal]

private theorem sum_coordinate_covariance (p l : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hl : 0 ≤ l) (S : I → Finset (Fin n)) :
    p * (1 - p) * (1 - 1 / Real.exp l) *
      noiseMean p (fun z => ∑ k, cutWeight p l S z k * (1 - cutWeight p l S z k)) ≤
      noiseMean p (maxScore p S) := by
  have he (z : Word n) : (∑ k, (bit (z k) - p) * cutWeight p l S z k) =
      ∑ i, weight p l S z i * noiseScore p (S i) z := by
    simp only [cutWeight, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold noiseScore
    rw [Finset.mul_sum, ← show Finset.univ.filter (fun k => k ∈ S i) = S i by simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k ∈ S i <;> simp [h, mul_comm]
  calc
    _ = ∑ k, p * (1 - p) * (1 - 1 / Real.exp l) *
        noiseMean p (fun z => cutWeight p l S z k * (1 - cutWeight p l S z k)) := by
      rw [noiseMean_sum, Finset.mul_sum]
    _ ≤ ∑ k, noiseMean p (fun z => (bit (z k) - p) * cutWeight p l S z k) :=
      Finset.sum_le_sum fun k _ => coordinate_covariance p l hp hp₁ hl S k
    _ = noiseMean p (fun z => ∑ i, weight p l S z i * noiseScore p (S i) z) := by
      rw [← noiseMean_sum]
      simp only [he]
    _ ≤ noiseMean p (maxScore p S) := by
      apply noiseMean_mono hp hp₁
      intro z
      conv_rhs => rw [← one_mul (maxScore p S z), ← weight_sum p l S z, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (score_le_maxScore p S z i) (weight_nonneg p l S z i)

private noncomputable def meanScore (p : ℝ) (S : I → Finset (Fin n)) (z : Word n) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, noiseScore p (S i) z

private theorem meanScore_le_maxScore (p : ℝ) (S : I → Finset (Fin n)) (z : Word n) :
    meanScore p S z ≤ maxScore p S z := by
  unfold meanScore
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card I)]
  calc
    _ ≤ ∑ _ : I, maxScore p S z := Finset.sum_le_sum fun i _ => score_le_maxScore p S z i
    _ = _ := by simp [mul_comm]

private theorem partition_ge (p l : ℝ) (S : I → Finset (Fin n)) (z : Word n) :
    (Fintype.card I : ℝ) * Real.exp (l * meanScore p S z) ≤ partition p l S z := by
  have ht (i : I) :
      Real.exp (l * meanScore p S z) * (l * (noiseScore p (S i) z - meanScore p S z) + 1) ≤
        numerator p l S z i := by
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (l * (noiseScore p (S i) z - meanScore p S z)))
      (Real.exp_pos (l * meanScore p S z)).le
    rw [← Real.exp_add, show l * meanScore p S z +
      l * (noiseScore p (S i) z - meanScore p S z) = l * noiseScore p (S i) z by ring] at h
    exact h
  have hcenter : (∑ i, (noiseScore p (S i) z - meanScore p S z)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    simp [meanScore, ← mul_assoc, show (Fintype.card I : ℝ) ≠ 0 by positivity]
  unfold partition
  have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hcenter, mul_zero,
    zero_add, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one, mul_comm] at he
  exact he

private theorem weight_le_half_of_gap (p l : ℝ) (hl : 0 ≤ l)
    (S : I → Finset (Fin n)) (z : Word n) (i : I)
    (hM : 2 * Real.exp (l ^ 2 * n) ≤ (Fintype.card I : ℝ))
    (hz : maxScore p S z - meanScore p S z ≤ l * n) :
    weight p l S z i ≤ 1 / 2 := by
  unfold weight
  apply (div_le_iff₀ (partition_pos p l S z)).mpr
  have ha : Real.exp (l * (noiseScore p (S i) z - meanScore p S z)) ≤
      Real.exp (l ^ 2 * n) := by
    rw [Real.exp_le_exp]
    calc
      _ ≤ l * (l * n) := mul_le_mul_of_nonneg_left
        ((sub_le_sub_right (score_le_maxScore p S z i) _).trans hz) hl
      _ = _ := by ring
  have h := mul_le_mul_of_nonneg_right (ha.trans (by linarith [hM] :
      Real.exp (l ^ 2 * n) ≤ (Fintype.card I : ℝ) / 2))
    (Real.exp_pos (l * meanScore p S z)).le
  rw [← Real.exp_add, show l * (noiseScore p (S i) z - meanScore p S z) +
    l * meanScore p S z = l * noiseScore p (S i) z by ring] at h
  exact h.trans (by linarith [partition_ge p l S z])

/-- A finite Sudakov minoration for product Bernoulli noise tested against
pairwise separated indicator masks. The packing bound provides the scale. -/
theorem bernoulli_mask_minoration (p l : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hl : 0 < l) (hl₁ : l ≤ 1) (hn : 0 < n) (S : I → Finset (Fin n))
    (hsep : ∀ i j : I, i ≠ j →
      (n : ℝ) / 4 ≤ (InfoTheory.hammingDistVec (fun k => decide (k ∈ S i))
        (fun k => decide (k ∈ S j)) : ℝ))
    (hM : 2 * Real.exp (l ^ 2 * n) ≤ (Fintype.card I : ℝ)) :
    p * (1 - p) * l * n / 64 ≤ noiseMean p (maxScore p S) := by
  classical
  let Y := maxScore p S
  let B (z : Word n) := Y z - meanScore p S z
  let G (z : Word n) : Prop := B z ≤ l * n
  have hB : ∀ z, 0 ≤ B z := fun z => sub_nonneg.mpr (meanScore_le_maxScore p S z)
  have hEB : noiseMean p B = noiseMean p Y := by
    unfold B meanScore
    rw [noiseMean_sub, noiseMean_smul, noiseMean_sum]
    simp [noiseMean_score]
  have hpn : 0 ≤ p * (1 - p) := by positivity
  have hpb : p * (1 - p) ≤ 1 := by nlinarith
  have hln : 0 < l * (n : ℝ) := by positivity
  by_cases hb : l * (n : ℝ) / 2 ≤ noiseMean p Y
  · apply le_trans _ hb
    have hh := mul_le_mul_of_nonneg_right hpb hln.le
    nlinarith
  · have hmark : (l * n) * noiseProb p (fun z => ¬ G z) ≤ noiseMean p B :=
      noiseProb_mul_le_mean hp hp₁ hB (fun z hz => le_of_lt (lt_of_not_ge hz))
    have hG : 1 / 2 ≤ noiseProb p G := by
      rw [noiseProb_compl, hEB] at hmark
      have ht : l * (n : ℝ) * (1 - noiseProb p G) ≤ l * n * (1 / 2) :=
        hmark.trans (by linarith [lt_of_not_ge hb])
      have h := le_of_mul_le_mul_left ht hln
      linarith
    have hv : (n : ℝ) / 16 * noiseProb p G ≤
        noiseMean p (fun z => ∑ k, cutWeight p l S z k * (1 - cutWeight p l S z k)) := by
      apply noiseProb_mul_le_mean hp hp₁
      · intro z
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (cutWeight_bounds p l S z k).1 (sub_nonneg.mpr (cutWeight_bounds p l S z k).2)
      · intro z hz
        apply sum_cut_variance_ge p l S z
        · intro i j hij
          rw [sum_crossing]
          exact hsep i j hij
        · exact fun i => weight_le_half_of_gap p l hl.le S z i hM hz
    have hfactor : l / 2 ≤ 1 - 1 / Real.exp l := by
      have he := Real.add_one_le_exp l
      have hq : 1 / Real.exp l ≤ 1 / (l + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith) he
      have hh : l / 2 ≤ 1 - 1 / (l + 1) := by
        rw [show 1 - 1 / (l + 1) = l / (l + 1) by field_simp; ring]
        exact div_le_div_of_nonneg_left hl.le (by linarith) (by linarith)
      linarith
    have hnfac : 0 ≤ p * (1 - p) * (1 - 1 / Real.exp l) :=
      mul_nonneg hpn ((by positivity : 0 ≤ l / 2).trans hfactor)
    calc
      _ = p * (1 - p) * (l / 2) * ((n : ℝ) / 16 * (1 / 2)) := by ring
      _ ≤ p * (1 - p) * (1 - 1 / Real.exp l) * ((n : ℝ) / 16 * noiseProb p G) := by
        gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_left hv hnfac).trans
        (sum_coordinate_covariance p l hp hp₁ hl.le S)

end Gibbs

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
