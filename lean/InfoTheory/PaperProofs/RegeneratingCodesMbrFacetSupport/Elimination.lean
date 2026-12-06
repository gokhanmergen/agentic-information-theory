import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.DualCertificate

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

noncomputable def outgoingResidual (a o e : ℕ → ℝ) (i : ℕ) : ℝ :=
  a (i + 1) - a i - a 1 + o i - (i : ℝ) * e i

noncomputable def orderedResidual (k : ℕ) (d : ℝ) (a o e : ℕ → ℝ) (j : ℕ) : ℝ :=
  a (j + 1) - a j + (∑ i ∈ Ico (j + 1) k, e i) - (d - (j : ℝ)) * o 1

noncomputable def triangularResidual (k : ℕ) (t : ℝ) (a o : ℕ → ℝ) (m : ℕ) : ℝ :=
  a k - a m - ((t + 1) * o (k - m) + ∑ r ∈ Ico 1 (k - m), o r)

noncomputable def DualCertificate.storageCoeff {k : ℕ} {t : ℝ} (W : DualCertificate k t) : ℝ :=
  W.u 1 + (∑ i ∈ Ico 1 k, W.u i) + W.w 1

noncomputable def DualCertificate.bandwidthCoeff {k : ℕ} {t : ℝ} (W : DualCertificate k t)
    (d : ℝ) : ℝ :=
  (t + 1) * W.w (k - 1) + (∑ m ∈ Ico 1 (k - 1), W.w m) - W.u 1 +
    ∑ j ∈ Ico 0 k, W.v j * (d - (j : ℝ))

noncomputable def DualCertificate.fileCoeff {k : ℕ} {t : ℝ} (W : DualCertificate k t) : ℝ :=
  W.u (k - 1) + W.v (k - 1) + ∑ i ∈ Ico 1 k, W.w i

theorem DualCertificate.fileCoeff_pos {k : ℕ} {t : ℝ} (W : DualCertificate k t)
    (hk : 3 ≤ k) : 0 < W.fileCoeff := by
  unfold fileCoeff
  have h1 : 1 ∈ Ico 1 k := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hw := single_le_sum W.w_nonneg h1
  rw [W.w_one] at hw
  have hu := W.u_nonneg (k - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
  have hv := W.v_nonneg (k - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
  linarith

theorem DualCertificate.eliminate {k : ℕ} {t : ℝ} (W : DualCertificate k t)
    (hk : 3 ≤ k) (d : ℝ) (a o e : ℕ → ℝ) (ha : a 0 = 0) :
    (∑ i ∈ Ico 1 k, W.u i * outgoingResidual a o e i) +
      (∑ j ∈ Ico 0 k, W.v j * orderedResidual k d a o e j) +
      (∑ m ∈ Ico 1 k, W.w m * triangularResidual k t a o m) =
      W.fileCoeff * a k - W.storageCoeff * a 1 - W.bandwidthCoeff d * o 1 := by
  have hA : (∑ i ∈ Ico 1 k, W.u i * (a (i + 1) - a i)) +
        (∑ j ∈ Ico 0 k, W.v j * (a (j + 1) - a j)) -
        (∑ m ∈ Ico 1 k, W.w m * a m) =
      (W.u (k - 1) + W.v (k - 1)) * a k - (W.u 1 + W.w 1) * a 1 := by
    rw [sum_Ico_by_parts _ _ (by omega : 1 < k), sum_Ico_by_parts _ _ (by omega : 0 < k), ha]
    have hsplit (f : ℕ → ℝ) :
        (∑ i ∈ Ico 1 k, f i) = f 1 + ∑ i ∈ Ico 2 k, f i := by
      rw [← sum_Ico_consecutive f (by decide : 1 ≤ 2) (by omega : 2 ≤ k)]
      simp
    rw [hsplit (fun i => (W.v (i - 1) - W.v i) * a i), hsplit (fun i => W.w i * a i)]
    have he : (∑ i ∈ Ico 2 k, (W.u (i - 1) - W.u i) * a i) +
        (∑ i ∈ Ico 2 k, (W.v (i - 1) - W.v i) * a i) =
        ∑ i ∈ Ico 2 k, W.w i * a i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← add_mul, W.prefix_cancel i hi]
    norm_num at *
    rw [W.v_eq, sub_self, zero_mul, zero_add]
    linear_combination he
  have hE : (∑ j ∈ Ico 0 k, W.v j * ∑ i ∈ Ico (j + 1) k, e i) =
      ∑ i ∈ Ico 1 k, W.u i * ((i : ℝ) * e i) := by
    rw [sum_weighted_tail, ← sum_Ico_consecutive
      (fun i => (∑ j ∈ Ico 0 i, W.v j) * e i) (by decide : 0 ≤ 1) (by omega : 1 ≤ k)]
    have hzero : (∑ i ∈ Ico 0 1, (∑ j ∈ Ico 0 i, W.v j) * e i) = 0 := by
      simp [Nat.Ico_zero_eq_range]
    rw [hzero, zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [W.overlap_cancel i hi]
    ring
  have hO : (∑ m ∈ Ico 1 k, W.w m * ((t + 1) * o (k - m) + ∑ r ∈ Ico 1 (k - m), o r)) -
      (∑ i ∈ Ico 1 k, W.u i * o i) =
      ((t + 1) * W.w (k - 1) + (∑ m ∈ Ico 1 (k - 1), W.w m) - W.u 1) * o 1 := by
    rw [sum_triangular_coefficients, ← sum_sub_distrib,
      ← sum_Ico_consecutive _ (by decide : 1 ≤ 2) (by omega : 2 ≤ k)]
    have he : (∑ i ∈ Ico 2 k,
        (((t + 1) * W.w (k - i) + ∑ m ∈ Ico 1 (k - i), W.w m) * o i - W.u i * o i)) = 0 :=
      sum_eq_zero fun i hi => by rw [W.outgoing_cancel i hi, sub_self]
    rw [he, add_zero]
    simp
    ring
  have h₁ : (∑ i ∈ Ico 1 k, W.u i * outgoingResidual a o e i) =
      (∑ i ∈ Ico 1 k, W.u i * (a (i + 1) - a i)) - (∑ i ∈ Ico 1 k, W.u i) * a 1 +
        (∑ i ∈ Ico 1 k, W.u i * o i) - ∑ i ∈ Ico 1 k, W.u i * ((i : ℝ) * e i) := by
    have h (i : ℕ) : W.u i * outgoingResidual a o e i =
        W.u i * (a (i + 1) - a i) - W.u i * a 1 + W.u i * o i -
          W.u i * ((i : ℝ) * e i) := by
      unfold outgoingResidual
      ring
    simp_rw [h]
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  have h₂ : (∑ j ∈ Ico 0 k, W.v j * orderedResidual k d a o e j) =
      (∑ j ∈ Ico 0 k, W.v j * (a (j + 1) - a j)) +
        (∑ j ∈ Ico 0 k, W.v j * ∑ i ∈ Ico (j + 1) k, e i) -
          (∑ j ∈ Ico 0 k, W.v j * (d - (j : ℝ))) * o 1 := by
    have h (j : ℕ) : W.v j * orderedResidual k d a o e j =
        W.v j * (a (j + 1) - a j) +
        W.v j * (∑ i ∈ Ico (j + 1) k, e i) - (W.v j * (d - (j : ℝ))) * o 1 := by
      unfold orderedResidual
      ring
    simp_rw [h]
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul]
  have h₃ : (∑ m ∈ Ico 1 k, W.w m * triangularResidual k t a o m) =
      (∑ m ∈ Ico 1 k, W.w m) * a k - (∑ m ∈ Ico 1 k, W.w m * a m) -
        ∑ m ∈ Ico 1 k, W.w m * ((t + 1) * o (k - m) + ∑ r ∈ Ico 1 (k - m), o r) := by
    have h (m : ℕ) : W.w m * triangularResidual k t a o m =
        W.w m * a k - W.w m * a m -
          W.w m * ((t + 1) * o (k - m) + ∑ r ∈ Ico 1 (k - m), o r) := by
      unfold triangularResidual
      ring
    simp_rw [h]
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul]
  unfold fileCoeff storageCoeff bandwidthCoeff
  linear_combination h₁ + h₂ + h₃ + hA + hE - hO

theorem DualCertificate.bound {k : ℕ} {t : ℝ} (W : DualCertificate k t)
    (hk : 3 ≤ k) {d : ℝ} {a o e : ℕ → ℝ} (ha : a 0 = 0)
    (h1 : ∀ i ∈ Ico 1 k, outgoingResidual a o e i ≤ 0)
    (h2 : ∀ j ∈ Ico 0 k, orderedResidual k d a o e j ≤ 0)
    (h3 : ∀ i ∈ Ico 1 k, triangularResidual k t a o i ≤ 0) :
    W.fileCoeff * a k ≤ W.storageCoeff * a 1 + W.bandwidthCoeff d * o 1 := by
  have h₁ := sum_nonpos (s := Ico 1 k) fun i hi => mul_nonpos_of_nonneg_of_nonpos (W.u_nonneg i hi) (h1 i hi)
  have h₂ := sum_nonpos (s := Ico 0 k) fun j hj => mul_nonpos_of_nonneg_of_nonpos (W.v_nonneg j hj) (h2 j hj)
  have h₃ := sum_nonpos (s := Ico 1 k) fun i hi => mul_nonpos_of_nonneg_of_nonpos (W.w_nonneg i hi) (h3 i hi)
  linarith [W.eliminate hk d a o e ha]

end InfoTheory.PaperProofs.RegeneratingCodesMbrFacet
