import IVSK.Witness

/-!
# IVSK.Intrinsic — `I(X; Y ↓ Z) ≥ 1/(5832 ln 2) > 0` for the PGR source

For every channel `W : Z → Z̄` the output law `Q` satisfies
`TV(Q, Q_{X|Z̄} Q_{Y|Z̄} Q_{Z̄}) ≥ 1/108`, by the 2×2 slice identity
`Σ |N − N_{x+}N_{+y}/m| = 4|det N|/m ≥ (s − |t|)/18`, `Σ_k s_k = 2`, `Σ_k |t_k| ≤ 5/3`.
Pinsker (`Bridge.pinsker_inequality`) then gives `I(X; Y | Z̄) ≥ 1/(5832 ln 2)`.
-/

open scoped BigOperators

namespace InfoTheory.Attempts.IVSK

open InfoTheory InfoTheory.Bridge

section Marginals

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma ivsk_map_z (Q : ProbDist (α × β × γ)) (c : γ) :
    (Q.map (fun t : α × β × γ => t.2.2)).pmf c = ∑ a', ∑ b', Q.pmf (a', b', c) := by
  rw [ivsk_map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ h => if_neg h) (fun h => absurd (Finset.mem_univ c) h),
    if_pos rfl]

lemma ivsk_map_xz (Q : ProbDist (α × β × γ)) (a : α) (c : γ) :
    (Q.map (fun t : α × β × γ => (t.1, t.2.2))).pmf (a, c) = ∑ b', Q.pmf (a, b', c) := by
  rw [ivsk_map_pmf, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single c, if_pos rfl]
    · intro c' _ h; exact if_neg (by simp [h])
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro a' _ h
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => if_neg (by simp [h])
  · intro h; exact absurd (Finset.mem_univ a) h

lemma ivsk_map_yz (Q : ProbDist (α × β × γ)) (b : β) (c : γ) :
    (Q.map (fun t : α × β × γ => (t.2.1, t.2.2))).pmf (b, c) = ∑ a', Q.pmf (a', b, c) := by
  rw [ivsk_map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c, if_pos rfl]
    · intro c' _ h; exact if_neg (by simp [h])
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro b' _ h
    exact Finset.sum_eq_zero fun c' _ => if_neg (by simp [h])
  · intro h; exact absurd (Finset.mem_univ b) h

/-- `if m = 0 then 0 else r c / m`, kept opaque so that `simp` leaves it alone. -/
noncomputable def ivskCI (m r c : ℝ) : ℝ := if m = 0 then 0 else r * c / m

lemma ivsk_condIndep_pmf (Q : ProbDist (α × β × γ)) (a : α) (b : β) (c : γ) :
    (condIndepDist Q).pmf (a, b, c) =
      ivskCI (∑ a', ∑ b', Q.pmf (a', b', c)) (∑ b', Q.pmf (a, b', c))
        (∑ a', Q.pmf (a', b, c)) := by
  rw [← ivsk_map_z, ← ivsk_map_xz, ← ivsk_map_yz]
  rfl

end Marginals

/-- One slice of the processed PGR source: `Σ |N − N_{x+}N_{+y}/m| ≥ (s − |t|)/18`. -/
lemma ivsk_slice_real (w0 w1 w2 n00 n01 n10 n11 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1)
    (h2 : 0 ≤ w2) (e00 : n00 = 5 / 36 * w0 + 5 / 36 * w2)
    (e01 : n01 = 1 / 18 * w0 + 1 / 18 * w1 + 1 / 9 * w2)
    (e10 : n10 = 1 / 18 * w0 + 1 / 18 * w1 + 1 / 9 * w2)
    (e11 : n11 = 5 / 36 * w1 + 5 / 36 * w2) :
    ((w0 + w1) / 2 + w2 - |5 / 6 * (w0 - w1)|) / 18 ≤
      |n00 - ivskCI (n00 + n01 + (n10 + n11)) (n00 + n01) (n00 + n10)| +
        |n01 - ivskCI (n00 + n01 + (n10 + n11)) (n00 + n01) (n01 + n11)| +
      (|n10 - ivskCI (n00 + n01 + (n10 + n11)) (n10 + n11) (n00 + n10)| +
        |n11 - ivskCI (n00 + n01 + (n10 + n11)) (n10 + n11) (n01 + n11)|) := by
  set s := (w0 + w1) / 2 + w2 with hs
  set t := 5 / 6 * (w0 - w1) with ht
  set m := n00 + n01 + (n10 + n11) with hm
  have hms : m = s / 2 := by rw [hm, hs, e00, e01, e10, e11]; ring
  have habs : 0 ≤ |n00 - ivskCI m (n00 + n01) (n00 + n10)| +
        |n01 - ivskCI m (n00 + n01) (n01 + n11)| +
      (|n10 - ivskCI m (n10 + n11) (n00 + n10)| +
        |n11 - ivskCI m (n10 + n11) (n01 + n11)|) := by positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rcases hs0.eq_or_lt with hs00 | hspos
  · have : (s - |t|) / 18 ≤ 0 := by rw [← hs00]; have := abs_nonneg t; linarith
    linarith
  have hmpos : 0 < m := by rw [hms]; linarith
  have hmne : m ≠ 0 := hmpos.ne'
  set d := n00 * n11 - n01 * n10 with hd
  have hdet : d = (s ^ 2 - t ^ 2) / 144 := by rw [hd, hs, ht, e00, e01, e10, e11]; ring
  have hmsum : m = n00 + n01 + n10 + n11 := by rw [hm]; ring
  simp only [ivskCI, if_neg hmne]
  have k00 : n00 - (n00 + n01) * (n00 + n10) / m = d / m := by
    rw [hmsum] at hmne ⊢; field_simp; rw [hd]; ring
  have k01 : n01 - (n00 + n01) * (n01 + n11) / m = -(d / m) := by
    rw [hmsum] at hmne ⊢; field_simp; rw [hd]; ring
  have k10 : n10 - (n10 + n11) * (n00 + n10) / m = -(d / m) := by
    rw [hmsum] at hmne ⊢; field_simp; rw [hd]; ring
  have k11 : n11 - (n10 + n11) * (n01 + n11) / m = d / m := by
    rw [hmsum] at hmne ⊢; field_simp; rw [hd]; ring
  rw [k00, k01, k10, k11, abs_neg, abs_div, abs_of_pos hmpos, hdet, hms]
  -- goal: (s - |t|)/18 ≤ 4 * (|(s²-t²)/144| / (s/2))
  have key : s * (s - |t|) ≤ |s ^ 2 - t ^ 2| := by
    have hta : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hat := abs_nonneg t
    rcases le_or_gt |t| s with hle | hlt
    · have h1 : s * (s - |t|) ≤ s ^ 2 - t ^ 2 := by
        rw [hta]; nlinarith [mul_nonneg hat (sub_nonneg.2 hle)]
      exact le_trans h1 (le_abs_self _)
    · have : s * (s - |t|) < 0 := mul_neg_of_pos_of_neg hspos (by linarith)
      linarith [abs_nonneg (s ^ 2 - t ^ 2)]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 144)]
  have hfin : (s - |t|) / 18 ≤ |s ^ 2 - t ^ 2| / (18 * s) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  calc (s - |t|) / 18 ≤ |s ^ 2 - t ^ 2| / (18 * s) := hfin
    _ = _ := by field_simp; ring

/-- `TV(Q, Q_{X|Z̄} Q_{Y|Z̄} Q_{Z̄}) ≥ 1/108` for every processing `Z → Z̄` of the PGR source. -/
theorem ivsk_tv_bound {kZb : ℕ} (W : DMC (Fin 3) (Fin kZb))
    (Q : ProbDist (Fin 2 × Fin 2 × Fin kZb))
    (hQ : ∀ x y k, Q.pmf (x, y, k) = ∑ z, ivskP.pmf (x, y, z) * W.trans z k) :
    1 / 108 ≤ tvDistance Q (condIndepDist Q) := by
  unfold tvDistance
  have hslice : ∀ k : Fin kZb,
      ((W.trans 0 k + W.trans 1 k) / 2 + W.trans 2 k -
          |5 / 6 * (W.trans 0 k - W.trans 1 k)|) / 18 ≤
        ∑ x : Fin 2, ∑ y : Fin 2, |Q.pmf (x, y, k) - (condIndepDist Q).pmf (x, y, k)| := by
    intro k
    simp only [ivsk_condIndep_pmf, Fin.sum_univ_two]
    have m00 := hQ 0 0 k
    have m01 := hQ 0 1 k
    have m10 := hQ 1 0 k
    have m11 := hQ 1 1 k
    rw [ivskP_mix] at m00 m01 m10 m11
    simp at m00 m01 m10 m11
    exact ivsk_slice_real _ _ _ _ _ _ _ (W.nonneg _ _) (W.nonneg _ _) (W.nonneg _ _)
      (by rw [m00]) (by rw [m01]; ring) (by rw [m10]; ring) (by rw [m11])
  have hreorg : ∑ t : Fin 2 × Fin 2 × Fin kZb, |Q.pmf t - (condIndepDist Q).pmf t| =
      ∑ k : Fin kZb, ∑ x : Fin 2, ∑ y : Fin 2,
        |Q.pmf (x, y, k) - (condIndepDist Q).pmf (x, y, k)| := by
    calc ∑ t : Fin 2 × Fin 2 × Fin kZb, |Q.pmf t - (condIndepDist Q).pmf t|
        = ∑ x : Fin 2, ∑ y : Fin 2, ∑ k : Fin kZb,
            |Q.pmf (x, y, k) - (condIndepDist Q).pmf (x, y, k)| := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin 2, ∑ k : Fin kZb, ∑ y : Fin 2,
            |Q.pmf (x, y, k) - (condIndepDist Q).pmf (x, y, k)| := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsum_s : ∑ k : Fin kZb, ((W.trans 0 k + W.trans 1 k) / 2 + W.trans 2 k) = 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, W.sum_one]; norm_num
  have hsum_t : ∑ k : Fin kZb, |5 / 6 * (W.trans 0 k - W.trans 1 k)| ≤ 5 / 3 := by
    calc ∑ k : Fin kZb, |5 / 6 * (W.trans 0 k - W.trans 1 k)|
        ≤ ∑ k : Fin kZb, 5 / 6 * (W.trans 0 k + W.trans 1 k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)]
          have h0 := W.nonneg 0 k
          have h1 := W.nonneg 1 k
          have : |W.trans 0 k - W.trans 1 k| ≤ W.trans 0 k + W.trans 1 k :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
      _ = 5 / 3 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, W.sum_one, W.sum_one]; norm_num
  rw [hreorg]
  have h1 := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin kZb))) => hslice k)
  have h2 : ∑ k : Fin kZb, ((W.trans 0 k + W.trans 1 k) / 2 + W.trans 2 k -
        |5 / 6 * (W.trans 0 k - W.trans 1 k)|) / 18 =
      (∑ k : Fin kZb, ((W.trans 0 k + W.trans 1 k) / 2 + W.trans 2 k) -
        ∑ k : Fin kZb, |5 / 6 * (W.trans 0 k - W.trans 1 k)|) / 18 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
  linarith

/-- Every processing `Z → Z̄` of the PGR source leaves `I(X; Y | Z̄) ≥ 1/(5832 ln 2)`. -/
theorem ivsk_cmi_bound {kZb : ℕ} (W : DMC (Fin 3) (Fin kZb))
    (Q : ProbDist (Fin 2 × Fin 2 × Fin kZb))
    (hQ : ∀ x y k, Q.pmf (x, y, k) = ∑ z, ivskP.pmf (x, y, z) * W.trans z k) :
    1 / (5832 * Real.log 2) ≤ condMutualInfo Q := by
  rw [condMutualInfo_eq_klDivergence]
  have hp := pinsker_inequality Q (condIndepDist Q) (absCont_condIndepDist Q)
  have htv := ivsk_tv_bound W Q hQ
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : (1 / 108 : ℝ) ^ 2 ≤ (tvDistance Q (condIndepDist Q)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) htv 2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- A one-output channel, used only to show that the infimum is over a nonempty set. -/
def ivskConstChannel : DMC (Fin 3) (Fin 1) where
  trans _ _ := 1
  nonneg _ _ := zero_le_one
  sum_one _ := by simp

/-- **Positive intrinsic information** for the PGR source:
    `I(X; Y ↓ Z) ≥ 1/(5832 ln 2) > 0`. -/
theorem ivsk_intrinsicInfo_ge : 1 / (5832 * Real.log 2) ≤ intrinsicInfo ivskP := by
  unfold intrinsicInfo
  apply le_csInf
  · exact ⟨_, 1, ivskConstChannel, rfl⟩
  · rintro r ⟨kZb, W, hr⟩
    dsimp only at hr
    rw [hr]
    exact ivsk_cmi_bound W _ (fun x y k => rfl)

theorem ivsk_intrinsicInfo_pos : 0 < intrinsicInfo ivskP :=
  lt_of_lt_of_le (by have := Real.log_pos one_lt_two; positivity) ivsk_intrinsicInfo_ge

end InfoTheory.Attempts.IVSK
