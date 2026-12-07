import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.LowerColumns
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Witness
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Sum

/-! # Cell loss for the uniform-observation witness -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- The column contribution when equal-weight rows are placed in one cell. -/
noncomputable def columnEntropyLoss {k : ℕ} (X : Fin k → ℝ) : ℝ :=
  (∑ j, X j * Real.log (X j)) - (∑ j, X j) * Real.log ((∑ j, X j) / (k : ℝ))

theorem columnEntropyLoss_nonneg {k : ℕ} (hk : 0 < k) (X : Fin k → ℝ)
    (hX : ∀ j, 0 ≤ X j) : 0 ≤ columnEntropyLoss X := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let f := fun x : ℝ => x * Real.log x
  let w : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  have hw : ∑ j, w j = 1 := by simp [w, nsmul_eq_mul, mul_inv_cancel₀ hk'.ne']
  have hj := Real.strictConvexOn_mul_log.convexOn.map_sum_le
    (t := Finset.univ) (w := w) (p := X) (fun _ _ => inv_nonneg.mpr hk'.le) hw
    (fun j _ => hX j)
  change f (∑ j, w j * X j) ≤ ∑ j, w j * f (X j) at hj
  simp only [w, ← Finset.mul_sum] at hj
  have hh := mul_le_mul_of_nonneg_left hj hk'.le
  change (k : ℝ) * (((k : ℝ)⁻¹ * ∑ j, X j) * Real.log ((k : ℝ)⁻¹ * ∑ j, X j)) ≤
    (k : ℝ) * ((k : ℝ)⁻¹ * ∑ j, X j * Real.log (X j)) at hh
  have hc (a : ℝ) : (k : ℝ) * ((k : ℝ)⁻¹ * a) = a := by
    rw [← mul_assoc, mul_inv_cancel₀ hk'.ne', one_mul]
  rw [← mul_assoc] at hh
  simp only [hc] at hh
  apply sub_nonneg.mpr
  simpa only [columnEntropyLoss, div_eq_mul_inv, mul_comm ((k : ℝ)⁻¹)] using hh

/-- If a \(k\)-row cell contains at least \(k\) columns with exactly one
zero and each other entry is at least \(w\), its loss is at least
\(w c_{k-1}\). Other columns give nonnegative contributions. -/
theorem cell_loss_ge_of_unique_zeros {κ : Type*} [Fintype κ] {k : ℕ} (hk : 2 ≤ k)
    (z : Fin k → κ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hz : ∀ j c, 0 ≤ z j c) (U : Finset κ) (hU : k ≤ U.card)
    (hzero : ∀ c ∈ U, ∃ j, z j c = 0 ∧ ∀ i ≠ j, w ≤ z i c) :
    w * cConst (k - 1) ≤ ∑ c, columnEntropyLoss (fun j => z j c) := by
  have hk₁ : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  let q := ((k : ℝ) - 1) * w * Real.log ((k : ℝ) / ((k : ℝ) - 1))
  have hq : 0 ≤ q := by
    apply mul_nonneg (mul_nonneg (sub_nonneg.mpr hk₁.le) hw)
    apply Real.log_nonneg
    exact (le_div_iff₀ (sub_pos.mpr hk₁)).mpr (by linarith)
  have hco : (k : ℝ) * q = w * cConst (k - 1) := by
    have hh : (1 : ℝ) + 1 / ((k : ℝ) - 1) = (k : ℝ) / ((k : ℝ) - 1) := by
      field_simp [show (k : ℝ) - 1 ≠ 0 by linarith]
      ring
    unfold cConst q
    rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, hh]
    ring
  have hcard : (k : ℝ) ≤ U.card := by exact_mod_cast hU
  rw [← hco]
  calc
    (k : ℝ) * q ≤ (U.card : ℝ) * q := mul_le_mul_of_nonneg_right hcard hq
    _ = ∑ c ∈ U, q := by simp [nsmul_eq_mul]
    _ ≤ ∑ c ∈ U, columnEntropyLoss (fun j => z j c) := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨j, hj, hother⟩ := hzero c hc
      exact single_zero_column_loss hk (fun i => z i c) j hw (fun i => hz i c) hj hother
    _ ≤ ∑ c, columnEntropyLoss (fun j => z j c) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun c _ _ => columnEntropyLoss_nonneg (by omega) _ (fun j => hz j c))

/-- Every cell of two to \(r+1\) distinct witness rows has the required
sharp lower loss in nats. -/
theorem fixedReductionWitness_cell_loss {M r k : ℕ} (hr : 1 ≤ r)
    (hM : r * (2 * r + 1) < M) (hk : 2 ≤ k) (hkr : k ≤ r + 1)
    (s : Fin k → Fin (M + r)) (hs : Function.Injective s) :
    (((M + r : ℕ) : ℝ)⁻¹ / ((M - 1 : ℕ) : ℝ)) * cConst (k - 1) ≤
      ∑ c, columnEntropyLoss (fun j => (fixedReductionWitness hr hM).pmf (s j, c)) := by
  classical
  let e : Fin M ⊕ Fin r ≃ Fin (M + r) := finSumFinEquiv
  let S := Finset.univ.image (e.symm ∘ s)
  let R := S.toLeft
  let E := S.toRight.biUnion (extraZeroSet hM)
  let w := ((M + r : ℕ) : ℝ)⁻¹ / ((M - 1 : ℕ) : ℝ)
  let v := ((M + r : ℕ) : ℝ)⁻¹ / ((M - (2 * r + 1) : ℕ) : ℝ)
  let z := fun (j : Fin k) (c : Fin M) => (fixedReductionWitness hr hM).pmf (s j, c)
  have hsize : S.card = k := by
    change (Finset.univ.image (e.symm ∘ s)).card = k
    rw [Finset.card_image_of_injective _ (e.symm.injective.comp hs)]
    simp
  have hRE : R.card + S.toRight.card = k := by
    rw [Finset.card_toLeft_add_card_toRight, hsize]
  have hCardE : E.card = (2 * r + 1) * S.toRight.card := by
    unfold E
    rw [Finset.card_biUnion (fun i _ j _ hij => extraZeroSet_disjoint hM hij)]
    simp [Nat.mul_comm]
  have hlarge := one_zero_columns_ge R E hCardE (hRE ▸ hkr)
  rw [hRE] at hlarge
  refine cell_loss_ge_of_unique_zeros hk z (w := w) (by dsimp [w]; positivity)
    (fun j c => (fixedReductionWitness hr hM).nonneg (s j, c))
    ((R \ E) ∪ (E \ R)) hlarge ?_
  have hpos : (0 : ℝ) < ((M - (2 * r + 1) : ℕ) : ℝ) := by
    have h : 2 * r + 1 ≤ r * (2 * r + 1) := by
      simpa using Nat.mul_le_mul_right (2 * r + 1) hr
    exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt (h.trans_lt hM))
  have hvw : w ≤ v := by
    exact div_le_div_of_nonneg_left (by positivity) hpos
      (by exact_mod_cast (show M - (2 * r + 1) ≤ M - 1 by omega))
  have hreg (i : Fin k) (c d : Fin M) (h : e.symm (s i) = Sum.inl d) :
      z i c = if c = d then 0 else w := by
    have he : s i = Fin.castAdd r d := by
      have := congrArg e h
      simpa [e] using this
    simpa [z, he, w] using fixedReductionWitness_regular_pmf hr hM d c
  have hext (i : Fin k) (c : Fin M) (d : Fin r) (h : e.symm (s i) = Sum.inr d) :
      z i c = if c ∈ extraZeroSet hM d then 0 else v := by
    have he : s i = Fin.natAdd M d := by
      have := congrArg e h
      simpa [e] using this
    simpa [z, he, v] using fixedReductionWitness_extra_pmf hr hM d c
  have hmem (i : Fin k) : e.symm (s i) ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  intro c hc
  rcases Finset.mem_union.mp hc with hc | hc
  · obtain ⟨hcR, hcE⟩ := Finset.mem_sdiff.mp hc
    have hcS : Sum.inl c ∈ S := Finset.mem_toLeft.mp hcR
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hcS
    refine ⟨j, by rw [hreg j c c hj]; simp, ?_⟩
    intro i hi
    rcases hd : e.symm (s i) with d | d
    · have hdc : c ≠ d := by
        intro h
        subst d
        exact hi (hs (e.symm.injective (hd.trans hj.symm)))
      rw [hreg i c d hd, if_neg hdc]
    · have hdc : c ∉ extraZeroSet hM d := by
        intro hcZ
        have hdS : Sum.inr d ∈ S := hd ▸ hmem i
        exact hcE (Finset.mem_biUnion.mpr ⟨d, Finset.mem_toRight.mpr hdS, hcZ⟩)
      rw [hext i c d hd, if_neg hdc]
      exact hvw
  · obtain ⟨hcE, hcR⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨d, hd, hcZ⟩ := Finset.mem_biUnion.mp hcE
    have hdS : Sum.inr d ∈ S := Finset.mem_toRight.mp hd
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hdS
    refine ⟨j, by rw [hext j c d hj, if_pos hcZ], ?_⟩
    intro i hi
    rcases hh : e.symm (s i) with a | a
    · have hca : c ≠ a := by
        intro h
        subst a
        exact hcR (Finset.mem_toLeft.mpr (hh ▸ hmem i))
      rw [hreg i c a hh, if_neg hca]
    · have had : a ≠ d := by
        intro h
        subst a
        exact hi (hs (e.symm.injective (hh.trans hj.symm)))
      have hcZa : c ∉ extraZeroSet hM a := fun h =>
        (Finset.disjoint_left.mp (extraZeroSet_disjoint hM had)) h hcZ
      rw [hext i c a hh, if_neg hcZa]
      exact hvw

end InfoTheory.PaperProofs.EssentialMIFixedReduction
