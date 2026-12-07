import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.SatAttain

/-! Compression of the output alphabet of two finite, possibly unnormalized, tables. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Row sums of a finite table. -/
noncomputable def rows (R : X × Y → ℝ) (x : X) : ℝ :=
  ∑ y, R (x, y)

/-- The sum of the homogeneous conditional entropies of the columns. -/
noncomputable def columnEntropy (R : X × Y → ℝ) : ℝ :=
  ∑ y, Gu (fun x => R (x, y))

/-- Mutual information multiplied by the mass of the table, in bits. -/
noncomputable def J (R : X × Y → ℝ) : ℝ :=
  Gu (rows R) - columnEntropy R

/-- Common mass of two tables on the same alphabet. -/
noncomputable def overlap (P Q : X × Y → ℝ) : ℝ :=
  ∑ xy, min (P xy) (Q xy)

private lemma Gu_le_of_le {v w : X → ℝ} (hv : ∀ x, 0 ≤ v x) (hvw : ∀ x, v x ≤ w x) :
    Gu v ≤ Gu w := by
  convert Gu_mono v (fun x => w x - v x) hv (fun x => sub_nonneg.mpr (hvw x)) using 1
  congr 1
  funext x
  ring

private lemma Gu_superadd {v w : X → ℝ} (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) :
    Gu v + Gu w ≤ Gu (fun x => v x + w x) := by
  have h := G2_sum_le v w hv hw
  simp only [G2, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  unfold Gu
  rw [Finset.sum_add_distrib]
  linarith

private lemma sum_Gu_le {ι : Type*} (s : Finset ι) (v : ι → X → ℝ)
    (hv : ∀ i ∈ s, ∀ x, 0 ≤ v i x) :
    ∑ i ∈ s, Gu (v i) ≤ Gu (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Gu_zero]
  | insert i s hi ih =>
    have hvi := hv i (Finset.mem_insert_self i s)
    have hvs : ∀ j ∈ s, ∀ x, 0 ≤ v j x := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact (add_le_add (le_refl (Gu (v i))) (ih hvs)).trans
      (Gu_superadd hvi (fun x => Finset.sum_nonneg fun j hj => hvs j hj x))

/-- A vector supported on a single coordinate. -/
noncomputable def spike (t : X) (mass : ℝ) (x : X) : ℝ := by
  classical
  exact if x = t then mass else 0

@[simp] private lemma sum_spike (t : X) (m : ℝ) : ∑ x, spike t m x = m := by
  classical
  simp [spike]

@[simp] private lemma Gu_spike (t : X) (m : ℝ) : Gu (spike t m) = 0 := by
  classical
  unfold Gu
  rw [sum_spike]
  simp [spike, apply_ite negPLogP, nplp_zero]

private noncomputable def splitWeight (fallback : X) (M : X → ℝ) (t : X) : ℝ :=
  if ∑ x, M x = 0 then spike fallback 1 t else M t / ∑ x, M x

private lemma splitWeight_nonneg (fallback : X) {M : X → ℝ} (hM : ∀ x, 0 ≤ M x) (t : X) :
    0 ≤ splitWeight fallback M t := by
  classical
  unfold splitWeight
  split
  · simp only [spike]
    split <;> norm_num
  · exact div_nonneg (hM t) (Finset.sum_nonneg fun x _ => hM x)

private lemma sum_splitWeight (fallback : X) (M : X → ℝ) : ∑ t, splitWeight fallback M t = 1 := by
  classical
  by_cases hm : ∑ x, M x = 0
  · simp [splitWeight, hm]
  · simp [splitWeight, hm, ← Finset.sum_div]

private lemma splitWeight_mul_mass (fallback : X) {M : X → ℝ} (hM : ∀ x, 0 ≤ M x) (t : X) :
    splitWeight fallback M t * (∑ x, M x) = M t := by
  classical
  by_cases hm : ∑ x, M x = 0
  · have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hM x)).mp hm t (Finset.mem_univ t)
    simp [hm, ht]
  · simp [splitWeight, hm]

/-- The new column indexed by t, before merging contributions from old columns. -/
private noncomputable def splitColumn (fallback : X) (M B : X → ℝ) (t x : X) : ℝ :=
  spike t (M t) x + splitWeight fallback M t * B x

private lemma splitColumn_nonneg (fallback : X) {M B : X → ℝ}
    (hM : ∀ x, 0 ≤ M x) (hB : ∀ x, 0 ≤ B x) (t x : X) :
    0 ≤ splitColumn fallback M B t x := by
  classical
  exact add_nonneg (by unfold spike; split <;> simp [hM])
    (mul_nonneg (splitWeight_nonneg fallback hM t) (hB x))

private lemma sum_splitColumn (fallback : X) (M B : X → ℝ) (x : X) :
    ∑ t, splitColumn fallback M B t x = M x + B x := by
  classical
  simp only [splitColumn, Finset.sum_add_distrib, ← Finset.sum_mul, sum_splitWeight, one_mul]
  congr 1
  simp [spike]

/-- Splitting can lower the column entropy by at most the entropy of the common part.
The scalar chord inequality for G2 gives the entropy estimate in each row. -/
private lemma splitColumn_entropy (fallback : X) {M B : X → ℝ}
    (hM : ∀ x, 0 ≤ M x) (hB : ∀ x, 0 ≤ B x) :
    Gu (fun x => M x + B x) - Gu M ≤ ∑ t, Gu (splitColumn fallback M B t) := by
  classical
  set m := ∑ x, M x with hm
  by_cases hm0 : m = 0
  · have hMz : ∀ x, M x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hM x)).mp (hm ▸ hm0) x (Finset.mem_univ x)
    have hMeq : M = fun _ => 0 := funext hMz
    subst M
    have hs : ∀ t, splitColumn fallback (fun _ => 0) B t = fun x => spike fallback 1 t * B x := by
      intro t
      funext x
      simp [splitColumn, splitWeight, spike, ite_mul]
    simp only [zero_add, Gu_zero, sub_zero, hs]
    have hsw (t : X) : 0 ≤ spike fallback 1 t := by
      unfold spike
      split <;> norm_num
    simp_rw [Gu_smul (hsw _) hB]
    rw [← Finset.sum_mul, sum_spike, one_mul]
  have hmpos : 0 < m := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hM x) (Ne.symm hm0)
  set w := splitWeight fallback M with hw
  have hsum : ∑ x, w x = 1 := sum_splitWeight fallback M
  have hw' (t : X) : w t * m = M t := splitWeight_mul_mass fallback hM t
  have hpoint (t : X) :
      splitColumn fallback M B t = fun x => w t * (B x + spike t m x) := by
    funext x
    change spike t (M t) x + w t * B x = _
    unfold spike
    rw [mul_add]
    split <;> simp_all only [mul_zero, add_comm]
  have hGu (t : X) :
      Gu (fun x => B x + spike t m x) =
        (∑ x, negPLogP (B x)) + (negPLogP (B t + m) - negPLogP (B t)) -
          negPLogP ((∑ x, B x) + m) := by
    unfold Gu
    rw [Finset.sum_add_distrib, sum_spike]
    rw [show (∑ x, negPLogP (B x + spike t m x)) =
      _ from sum_single_add B t m negPLogP]
  have hscalar (x : X) :
      negPLogP (M x + B x) - negPLogP (M x) ≤
        negPLogP (B x) + w x *
          (negPLogP (B x + m) - negPLogP (B x) - negPLogP m) := by
    have hx : M x ≤ m := Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ x)
    have h := G2_chord (hM x) hx (hB x)
    have hh : w x * G2 m (B x) ≤ G2 (M x) (B x) := by
      apply le_of_mul_le_mul_left _ hmpos
      convert h using 1
      rw [← mul_assoc, mul_comm m (w x), hw']
    unfold G2 at hh
    rw [add_comm m (B x)] at hh
    linarith
  have hscalarSum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hscalar x)
  change (∑ x, negPLogP (M x + B x)) - negPLogP (∑ x, (M x + B x)) -
    ((∑ x, negPLogP (M x)) - negPLogP (∑ x, M x)) ≤
      ∑ t, Gu (splitColumn fallback M B t)
  have hscaled (t : X) : Gu (splitColumn fallback M B t) =
      w t * Gu (fun x => B x + spike t m x) := by
    rw [hpoint]
    exact Gu_smul (splitWeight_nonneg fallback hM t) (fun x =>
      add_nonneg (hB x) (by unfold spike; split <;> simp [hmpos.le]))
  simp_rw [hscaled, hGu]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hscalarSum ⊢
  rw [show (∑ x, M x) = m from hm.symm,
    show m + (∑ x, B x) = (∑ x, B x) + m from add_comm _ _]
  have hs (c : ℝ) : ∑ x, w x * c = c := by rw [← Finset.sum_mul, hsum, one_mul]
  simp_rw [mul_sub] at hscalarSum ⊢
  simp_rw [mul_add] at hscalarSum ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs] at hscalarSum ⊢
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [hscalarSum]

/-- Output compression on the input alphabet. The row sums of both tables are
preserved, the common mass increases, and the signed information gap increases.
The construction applies to unequal masses, for use inside conditioning blocks. -/
theorem output_compression_block (P Q : X × Y → ℝ)
    (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a) :
    ∃ P' Q' : X × X → ℝ,
      (∀ a, 0 ≤ P' a) ∧ (∀ a, 0 ≤ Q' a) ∧
      (∀ x t, x ≠ t → P' (x, t) = 0) ∧
      rows P' = rows P ∧ rows Q' = rows Q ∧
      overlap P Q ≤ overlap P' Q' ∧ J P - J Q ≤ J P' - J Q' := by
  classical
  by_cases hX : Nonempty X
  swap
  · let : IsEmpty X := not_nonempty_iff.mp hX
    refine ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · funext x; exact isEmptyElim x
    · funext x; exact isEmptyElim x
    · simp [overlap]
    · simp [J, columnEntropy, Gu, nplp_zero]
  let fallback := Classical.choice hX
  let M (y : Y) (x : X) := min (P (x, y)) (Q (x, y))
  let B (y : Y) (x : X) := Q (x, y) - M y x
  have hM (y : Y) (x : X) : 0 ≤ M y x := le_min (hP _) (hQ _)
  have hB (y : Y) (x : X) : 0 ≤ B y x := sub_nonneg.mpr (min_le_right _ _)
  have hMQ (y : Y) (x : X) : M y x + B y x = Q (x, y) := by dsimp [B]; ring
  let P' (a : X × X) := spike a.2 (rows P a.2) a.1
  let Q' (a : X × X) := ∑ y, splitColumn fallback (M y) (B y) a.2 a.1
  have hP' (a : X × X) : 0 ≤ P' a := by
    simp only [P', spike]
    split
    · exact Finset.sum_nonneg fun y _ => hP _
    · exact le_rfl
  have hQ' (a : X × X) : 0 ≤ Q' a :=
    Finset.sum_nonneg fun y _ => splitColumn_nonneg fallback (hM y) (hB y) _ _
  have hdiag (x t : X) (h : x ≠ t) : P' (x, t) = 0 := by simp [P', spike, h]
  have hProws : rows P' = rows P := by
    funext x
    simp [rows, P', spike]
  have hQrows : rows Q' = rows Q := by
    funext x
    simp only [rows, Q']
    rw [Finset.sum_comm]
    simp_rw [sum_splitColumn, hMQ]
  refine ⟨P', Q', hP', hQ', hdiag, hProws, hQrows, ?_, ?_⟩
  · have hmP (x : X) : ∑ y, M y x ≤ P' (x, x) := by
      simp only [P', spike, ite_eq_left rfl, rows]
      exact Finset.sum_le_sum fun y _ => min_le_left _ _
    have hmQ (x : X) : ∑ y, M y x ≤ Q' (x, x) := by
      apply Finset.sum_le_sum
      intro y _
      simp only [splitColumn, spike]
      exact le_add_of_nonneg_right (mul_nonneg (splitWeight_nonneg fallback (hM y) x) (hB y x))
    unfold overlap
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    gcongr with x
    exact (le_min (hmP x) (hmQ x)).trans
      (Finset.single_le_sum (fun t _ => le_min (hP' (x, t)) (hQ' (x, t))) (Finset.mem_univ x))
  have hPzero : columnEntropy P' = 0 := by simp [columnEntropy, P']
  have hPc : ∑ y, Gu (M y) ≤ columnEntropy P := by
    exact Finset.sum_le_sum fun y _ => Gu_le_of_le (hM y) (fun x => min_le_left _ _)
  have hrow (y : Y) : Gu (fun x => Q (x, y)) - Gu (M y) ≤
      ∑ t, Gu (splitColumn fallback (M y) (B y) t) := by
    simpa only [hMQ] using splitColumn_entropy fallback (hM y) (hB y)
  have hsplit := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hrow y)
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ)] at hsplit
  change columnEntropy Q - (∑ y, Gu (M y)) ≤
    ∑ t, ∑ y, Gu (splitColumn fallback (M y) (B y) t) at hsplit
  have hmerge : (∑ t, ∑ y, Gu (splitColumn fallback (M y) (B y) t)) ≤ columnEntropy Q' :=
    Finset.sum_le_sum fun t _ => sum_Gu_le Finset.univ _ fun y _ =>
      splitColumn_nonneg fallback (hM y) (hB y) t
  have hC := hsplit.trans hmerge
  rw [J, J, J, J, hProws, hQrows, hPzero]
  linarith

end InfoTheory.PaperProofs.BinaryMiExactModuli
