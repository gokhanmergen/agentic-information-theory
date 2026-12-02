import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.SatAlgebra

/-!
# Exact-extremizer converse for the classical saturation thresholds (paper, Theorem 4)

If `|X| = d ≥ 2`, `I(X;Y|Z)_P = log₂ d` and `I(X;Y|Z)_Q = 0`, then
`TV(P, Q) ≥ ε*_CMI(d) = 1 - (d + m² + m)/(d(2m+1))`, `m = ⌊√d⌋`; for mutual information
(`I(X;Y)_P = log₂ d`, `I(X;Y)_Q = 0`), `TV(P, Q) ≥ ε*_MI(d) = 1 - m/d - (1 - m/√d)²`.

This is the paper's argument for exact extremizers (proof of Theorem 4, Parts 1–2, after the
reduction by Lemma 1): `I_P = log₂ d` forces `P_{X|Z=z}` uniform and `X` a function of `(Y,Z)`
on the support; `I_Q = 0` forces `Q = Q_{XZ} Q_{YZ} / Q_Z`; the overlap `1 - TV` is then bounded
fibrewise through `tₓ = √(d · min(1/d, r uₓ wₓ))` and `(2m+1)∑t² ≤ (∑t)² + m(m+1)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Structure

variable {α : Type*} [Fintype α]

lemma Gu_nonneg {v : α → ℝ} (hv : ∀ x, 0 ≤ v x) : 0 ≤ Gu v := by
  have h := Gu_mono (fun _ => 0) v (fun _ => le_rfl) hv
  simp only [zero_add] at h
  rwa [Gu_zero] at h

lemma binaryEntropy_pos' {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < binaryEntropy t := by
  rw [Known.binaryEntropy_eq_binEntropy h0.le h1.le]
  exact div_pos (Real.binEntropy_pos h0 h1) log2_two_pos

lemma G2_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < G2 u v := by
  rw [G2_eq_mul_bE hu.le hv.le (by linarith)]
  exact mul_pos (by linarith) (binaryEntropy_pos' (div_pos hu (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith)))

lemma Gu_ge_G2 [DecidableEq α] {v : α → ℝ} (hv : ∀ x, 0 ≤ v x) {a b : α} (hab : a ≠ b) :
    G2 (v a) (v b) ≤ Gu v := by
  set v' : α → ℝ := fun x => (if x = a then v x else 0) + (if x = b then v x else 0)
  set r : α → ℝ := fun x => v x - v' x
  have hv' : ∀ x, 0 ≤ v' x := fun x => by
    simp only [v']; split_ifs <;> linarith [hv x]
  have hr : ∀ x, 0 ≤ r x := fun x => by
    simp only [r, v']
    by_cases ha : x = a
    · subst ha; simp [hab]
    · by_cases hb : x = b
      · subst hb; simp [ha]
      · simp [ha, hb, hv x]
  have hmono := Gu_mono v' r hv' hr
  have hsum : (fun x => v' x + r x) = v := funext fun x => by simp [r]
  rw [hsum] at hmono
  have hG : Gu v' = G2 (v a) (v b) := by
    unfold Gu G2
    have hs : ∑ x, v' x = v a + v b := by
      simp only [v', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hn : ∑ x, negPLogP (v' x) = negPLogP (v a) + negPLogP (v b) := by
      have : ∀ x, negPLogP (v' x) =
          (if x = a then negPLogP (v a) else 0) + (if x = b then negPLogP (v b) else 0) := by
        intro x
        by_cases ha : x = a
        · subst ha; simp [v', hab, nplp_zero]
        · by_cases hb : x = b
          · subst hb; simp [v', ha, nplp_zero]
          · simp [v', ha, hb, nplp_zero]
      simp_rw [this]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hs, hn]
  linarith

lemma Gu_zero_support [DecidableEq α] {v : α → ℝ} (hv : ∀ x, 0 ≤ v x) (h0 : Gu v = 0)
    {a b : α} (hab : a ≠ b) : v a = 0 ∨ v b = 0 := by
  by_contra hcon
  push_neg at hcon
  have := G2_pos (lt_of_le_of_ne (hv a) (Ne.symm hcon.1)) (lt_of_le_of_ne (hv b) (Ne.symm hcon.2))
  have := Gu_ge_G2 hv hab
  linarith

lemma Gu_le_mass_log (hd : 2 ≤ Fintype.card α) {v : α → ℝ} (hv : ∀ x, 0 ≤ v x) :
    Gu v ≤ (∑ x, v x) * log2 (Fintype.card α : ℝ) := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have h := Gu_le_phi hd v hv hne.some (b := ∑ x, v x)
    (Finset.sum_nonneg fun x _ => hv x) le_rfl (by simp [hv hne.some])
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun x _ => hv x : 0 ≤ ∑ x, v x) with h0 | hpos
  · rw [← h0] at h ⊢; simpa using h
  · rwa [div_self hpos.ne', phi_one hd] at h

/-- `log₂|α| - H(p) = D(p ‖ uniform)`. -/
lemma klDivergence_uniform [Nonempty α] (p : ProbDist α) :
    klDivergence p ProbDist.uniform = log2 (Fintype.card α : ℝ) - shannonEntropy p := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold klDivergence shannonEntropy
  have : ∀ x, (if p.pmf x ≤ 0 then 0 else
      p.pmf x * log2 (p.pmf x / (ProbDist.uniform : ProbDist α).pmf x)) =
      p.pmf x * log2 (Fintype.card α : ℝ) - negPLogP (p.pmf x) := by
    intro x
    change (if p.pmf x ≤ 0 then 0 else p.pmf x * log2 (p.pmf x / (1 / (Fintype.card α : ℝ)))) = _
    unfold negPLogP
    split_ifs with h
    · have : p.pmf x = 0 := le_antisymm h (p.nonneg x)
      rw [this]; ring
    · have hp : 0 < p.pmf x := lt_of_not_ge h
      rw [show p.pmf x / (1 / (Fintype.card α : ℝ)) = p.pmf x * Fintype.card α by field_simp,
        log2_mul_pos hp hc]; ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]

lemma Gu_eq_mul_entropy {v : α → ℝ} (hv : ∀ x, 0 ≤ v x) (hpos : 0 < ∑ x, v x) :
    Gu v = (∑ x, v x) * shannonEntropy
      ({ pmf := fun x => v x / ∑ x, v x
         nonneg := fun x => div_nonneg (hv x) hpos.le
         sum_one := by rw [← Finset.sum_div, div_self hpos.ne'] } : ProbDist α) := by
  set w := ∑ x, v x with hw
  unfold Gu shannonEntropy
  have : ∀ x, negPLogP (v x) = w * negPLogP (v x / w) + v x / w * negPLogP w := by
    intro x
    rw [← nplp_mul hpos.le (div_nonneg (hv x) hpos.le)]
    congr 1; field_simp
  simp_rw [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← hw,
    div_self hpos.ne', one_mul]
  ring

/-- Equality in `G(v) ≤ (∑ v) log₂ d` forces `v` uniform. -/
lemma Gu_eq_max_uniform (hd : 2 ≤ Fintype.card α) {v : α → ℝ} (hv : ∀ x, 0 ≤ v x)
    (heq : Gu v = (∑ x, v x) * log2 (Fintype.card α : ℝ)) (x : α) :
    v x = (∑ x, v x) / Fintype.card α := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun x _ => hv x : 0 ≤ ∑ x, v x) with h0 | hpos
  · rw [← h0, zero_div]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hv x)).mp h0.symm x (Finset.mem_univ x)
  · set p : ProbDist α :=
      { pmf := fun x => v x / ∑ x, v x
        nonneg := fun x => div_nonneg (hv x) hpos.le
        sum_one := by rw [← Finset.sum_div, div_self hpos.ne'] } with hpdef
    have hH := Gu_eq_mul_entropy hv hpos
    rw [heq] at hH
    have hHp : shannonEntropy p = log2 (Fintype.card α : ℝ) :=
      (mul_left_cancel₀ hpos.ne' hH).symm
    have hkl : klDivergence p ProbDist.uniform = 0 := by rw [klDivergence_uniform, hHp, sub_self]
    have hac : AbsCont p ProbDist.uniform := by
      intro a ha
      exfalso
      have : (0 : ℝ) < (ProbDist.uniform : ProbDist α).pmf a := by
        change (0 : ℝ) < 1 / (Fintype.card α : ℝ); positivity
      linarith
    have heqp := (klDivergence_eq_zero_iff p ProbDist.uniform hac).mp hkl
    have hx : p.pmf x = (ProbDist.uniform : ProbDist α).pmf x := by rw [heqp]
    change v x / ∑ x, v x = 1 / (Fintype.card α : ℝ) at hx
    field_simp at hx ⊢
    linarith

end Structure

section Overlap

variable {α : Type*} [Fintype α]

lemma sqrt_mul_le_avg {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) : Real.sqrt (u * w) ≤ (u + w) / 2 := by
  rw [Real.sqrt_mul hu]
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hw, sq_nonneg (Real.sqrt u - Real.sqrt w),
    Real.sqrt_nonneg u, Real.sqrt_nonneg w]

/-- The `t`-vector of a fibre: `tₓ = √(d min(1/d, r uₓ wₓ))` lies in `[0,1]`, satisfies
`∑ t ≤ √(d r)` and `∑ tₓ² = d ∑ min(1/d, r uₓ wₓ)`. -/
lemma fibre_t {d : ℝ} (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) (u w : α → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hw : ∀ x, 0 ≤ w x) (hu1 : ∑ x, u x ≤ 1) (hw1 : ∑ x, w x ≤ 1) :
    ∃ t : α → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ 1) ∧ (∑ x, t x) ^ 2 ≤ d * r ∧
      ∑ x, t x ^ 2 = d * ∑ x, min (1 / d) (r * u x * w x) := by
  refine ⟨fun x => Real.sqrt (d * min (1 / d) (r * u x * w x)), fun x => ⟨Real.sqrt_nonneg _, ?_⟩,
    ?_, ?_⟩
  · rw [Real.sqrt_le_one]
    calc d * min (1 / d) (r * u x * w x) ≤ d * (1 / d) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le
      _ = 1 := by field_simp
  · have hbound : ∀ x, Real.sqrt (d * min (1 / d) (r * u x * w x)) ≤
        Real.sqrt (d * r) * ((u x + w x) / 2) := by
      intro x
      calc Real.sqrt (d * min (1 / d) (r * u x * w x)) ≤ Real.sqrt (d * (r * u x * w x)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le)
        _ = Real.sqrt (d * r) * Real.sqrt (u x * w x) := by
            rw [← Real.sqrt_mul (mul_nonneg hd.le hr)]; ring_nf
        _ ≤ Real.sqrt (d * r) * ((u x + w x) / 2) :=
            mul_le_mul_of_nonneg_left (sqrt_mul_le_avg (hu x) (hw x)) (Real.sqrt_nonneg _)
    have hs : ∑ x, Real.sqrt (d * min (1 / d) (r * u x * w x)) ≤ Real.sqrt (d * r) := by
      calc ∑ x, Real.sqrt (d * min (1 / d) (r * u x * w x))
          ≤ ∑ x, Real.sqrt (d * r) * ((u x + w x) / 2) := Finset.sum_le_sum fun x _ => hbound x
        _ = Real.sqrt (d * r) * ((∑ x, u x + ∑ x, w x) / 2) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
        _ ≤ Real.sqrt (d * r) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ = Real.sqrt (d * r) := mul_one _
    have h0 : 0 ≤ ∑ x, Real.sqrt (d * min (1 / d) (r * u x * w x)) :=
      Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _
    calc (∑ x, Real.sqrt (d * min (1 / d) (r * u x * w x))) ^ 2 ≤ Real.sqrt (d * r) ^ 2 :=
          pow_le_pow_left₀ h0 hs 2
      _ = d * r := Real.sq_sqrt (mul_nonneg hd.le hr)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.sq_sqrt (mul_nonneg hd.le (le_min (by positivity)
      (mul_nonneg (mul_nonneg hr (hu x)) (hw x))))]

/-- CMI fibre bound: `(2m+1) ∑ₓ min(a/d, b uₓ wₓ) ≤ b + a m(m+1)/d`. -/
lemma fibre_cmi {d : ℝ} (hd : 0 < d) (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u w : α → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 ≤ w x) (hu1 : ∑ x, u x ≤ 1) (hw1 : ∑ x, w x ≤ 1) :
    (2 * (m : ℝ) + 1) * ∑ x, min (a / d) (b * u x * w x) ≤
      b + a * ((m : ℝ) * ((m : ℝ) + 1)) / d := by
  rcases eq_or_lt_of_le ha with h0 | hapos
  · subst h0
    have : ∀ x, min (0 / d) (b * u x * w x) = 0 := fun x => by
      rw [zero_div]; exact min_eq_left (mul_nonneg (mul_nonneg hb (hu x)) (hw x))
    simp_rw [this]; simp; exact hb
  · set r := b / a
    have hr : 0 ≤ r := div_nonneg hb ha
    obtain ⟨t, ht, hts, htt⟩ := fibre_t hd hr u w hu hw hu1 hw1
    have hq := quad_box_bound t ht m
    have hsplit : ∀ x, min (a / d) (b * u x * w x) = a * min (1 / d) (r * u x * w x) := by
      intro x
      rw [mul_min_of_nonneg _ _ ha]
      congr 1
      · ring
      · simp only [r]; field_simp
    simp_rw [hsplit]
    rw [← Finset.mul_sum]
    have h3 : (2 * (m : ℝ) + 1) * (d * ∑ x, min (1 / d) (r * u x * w x)) ≤
        d * r + (m : ℝ) * ((m : ℝ) + 1) := by rw [← htt]; linarith [hq, hts]
    have key : (2 * (m : ℝ) + 1) * ∑ x, min (1 / d) (r * u x * w x) ≤
        r + (m : ℝ) * ((m : ℝ) + 1) / d := by
      have e1 : (2 * (m : ℝ) + 1) * ∑ x, min (1 / d) (r * u x * w x) =
          ((2 * (m : ℝ) + 1) * (d * ∑ x, min (1 / d) (r * u x * w x))) / d := by
        field_simp
      have e2 : (r + (m : ℝ) * ((m : ℝ) + 1) / d) * d = d * r + (m : ℝ) * ((m : ℝ) + 1) := by
        field_simp
      rw [e1, div_le_iff₀ hd, e2]
      exact h3
    have := mul_le_mul_of_nonneg_left key ha
    have e2 : a * (r + (m : ℝ) * ((m : ℝ) + 1) / d) = b + a * ((m : ℝ) * ((m : ℝ) + 1)) / d := by
      simp only [r]; field_simp
    nlinarith

/-- MI fibre bound (`a = b = 1`): `∑ₓ min(1/d, uₓ wₓ) ≤ m/d + (1 - m/√d)²`, `m = ⌊√d⌋`. -/
lemma fibre_mi {d : ℕ} (hd : 1 ≤ d) (u w : α → ℝ) (hu : ∀ x, 0 ≤ u x) (hw : ∀ x, 0 ≤ w x)
    (hu1 : ∑ x, u x ≤ 1) (hw1 : ∑ x, w x ≤ 1) :
    ∑ x, min (1 / (d : ℝ)) (1 * u x * w x) ≤
      (⌊Real.sqrt d⌋₊ : ℝ) / d + (1 - (⌊Real.sqrt d⌋₊ : ℝ) / Real.sqrt d) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨t, ht, hts, htt⟩ := fibre_t hd0 zero_le_one u w hu hw hu1 hw1
  have hS0 : 0 ≤ ∑ x, t x := Finset.sum_nonneg fun x _ => (ht x).1
  have hSle : ∑ x, t x ≤ Real.sqrt d := by
    rw [mul_one] at hts
    calc ∑ x, t x = Real.sqrt ((∑ x, t x) ^ 2) := (Real.sqrt_sq hS0).symm
      _ ≤ Real.sqrt d := Real.sqrt_le_sqrt hts
  have h1 := sum_sq_le_floor_fract t ht
  have h2 := floorFract_mono hSle
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hfl : ((⌊Real.sqrt d⌋ : ℤ) : ℝ) = (⌊Real.sqrt d⌋₊ : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hs0]; rfl
  have hfr : Int.fract (Real.sqrt d) = Real.sqrt d - ⌊Real.sqrt d⌋₊ := by
    unfold Int.fract; rw [hfl]
  rw [hfl, hfr] at h2
  have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hspos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have : ∑ x, min (1 / (d : ℝ)) (1 * u x * w x) = (∑ x, t x ^ 2) / d := by
    rw [htt]; field_simp
  rw [this, div_le_iff₀ hd0]
  set s := Real.sqrt (d : ℝ) with hsdef
  set mm : ℝ := (⌊s⌋₊ : ℝ)
  have e : (mm / d + (1 - mm / s) ^ 2) * d = mm + (s - mm) ^ 2 := by
    rw [← hsd]; field_simp
  rw [e]
  linarith

end Overlap

section Converse

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma pXZ_pmf (P : ProbDist (α × β × γ)) (x : α) (z : γ) :
    (P.map (fun t => (t.1, t.2.2))).pmf (x, z) = ∑ y, P.pmf (x, y, z) := by
  classical
  rw [map_pmf_eq_push]
  unfold push
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hx; exact Finset.sum_eq_zero fun p _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pZ_pmf (P : ProbDist (α × β × γ)) (z : γ) :
    (P.map (fun t => t.2.2)).pmf z = ∑ x, ∑ y, P.pmf (x, y, z) := by
  classical
  rw [map_pmf_eq_push]
  unfold push
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Structure of a CMI maximizer: `X` is a function of `(Y, Z)` on the support, and
`P_{X|Z=z}` is uniform. -/
lemma cmi_max_struct (hd : 2 ≤ Fintype.card α) (P : ProbDist (α × β × γ))
    (hP : condMutualInfo P = log2 (Fintype.card α : ℝ)) :
    (∀ (w : β × γ) (a b : α), a ≠ b → P.pmf (a, w) = 0 ∨ P.pmf (b, w) = 0) ∧
    (∀ x z, ∑ y, P.pmf (x, y, z) = (∑ x', ∑ y, P.pmf (x', y, z)) / Fintype.card α) := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hsplit := cmi_eq_condEntropy_sub P
  have h1 := condEntropy_le_log2_card (P.map (fun t => (t.1, t.2.2)))
  have h2 := condEntropy_nonneg P
  have hCE0 : condEntropy P = 0 := by linarith
  have hCE1 : condEntropy (P.map (fun t => (t.1, t.2.2))) = log2 (Fintype.card α : ℝ) := by
    linarith
  constructor
  · intro w a b hab
    rw [condEntropy_eq_sum_Gu] at hCE0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Gu_nonneg (fun x => P.nonneg (x, w)))).mp
      hCE0 w (Finset.mem_univ w)
    exact Gu_zero_support (fun x => P.nonneg (x, w)) hz hab
  · rw [condEntropy_eq_sum_Gu] at hCE1
    simp_rw [pXZ_pmf] at hCE1
    set v : γ → α → ℝ := fun z x => ∑ y, P.pmf (x, y, z)
    have hv : ∀ z x, 0 ≤ v z x := fun z x => Finset.sum_nonneg fun y _ => P.nonneg _
    have hle : ∀ z, Gu (v z) ≤ (∑ x, v z x) * log2 (Fintype.card α : ℝ) :=
      fun z => Gu_le_mass_log hd (hv z)
    have htot : ∑ z, ∑ x, v z x = 1 := by
      rw [← P.sum_one, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hgap : ∑ z, ((∑ x, v z x) * log2 (Fintype.card α : ℝ) - Gu (v z)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, htot, one_mul]
      have : ∑ z, Gu (v z) = log2 (Fintype.card α : ℝ) := hCE1
      linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sub_nonneg.mpr (hle z))).mp hgap
    intro x z
    have hz := heach z (Finset.mem_univ z)
    exact Gu_eq_max_uniform hd (hv z) (by linarith) x

/-- Fibre decomposition of the overlap `∑ min(P, Q)` for a CMI maximizer `P` and a
conditionally independent `Q`. -/
lemma overlap_le_fibres (hd : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β × γ))
    (hP : condMutualInfo P = log2 (Fintype.card α : ℝ)) (hQ : condMutualInfo Q = 0) :
    ∃ (a b : γ → ℝ) (u w : γ → α → ℝ),
      (∀ z, 0 ≤ a z) ∧ (∀ z, 0 ≤ b z) ∧ ∑ z, a z = 1 ∧ ∑ z, b z = 1 ∧
      (∀ z x, 0 ≤ u z x) ∧ (∀ z x, 0 ≤ w z x) ∧ (∀ z, ∑ x, u z x ≤ 1) ∧
      (∀ z, ∑ x, w z x ≤ 1) ∧
      ∑ t, min (P.pmf t) (Q.pmf t) ≤
        ∑ z, ∑ x, min (a z / Fintype.card α) (b z * u z x * w z x) := by
  classical
  obtain ⟨hfun, hunif⟩ := cmi_max_struct hd P hP
  have hQind : Q = condIndepDist Q := (condMutualInfo_eq_zero_iff Q).mp hQ
  set a : γ → ℝ := fun z => ∑ x, ∑ y, P.pmf (x, y, z)
  set b : γ → ℝ := fun z => (Q.map (fun t => t.2.2)).pmf z
  set u : γ → α → ℝ := fun z x =>
    if b z = 0 then 0 else (Q.map (fun t => (t.1, t.2.2))).pmf (x, z) / b z
  set v : γ → β → ℝ := fun z y =>
    if b z = 0 then 0 else (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, z) / b z
  set w : γ → α → ℝ := fun z x => ∑ y, if 0 < P.pmf (x, y, z) then v z y else 0
  have hb0 : ∀ z, 0 ≤ b z := fun z => (Q.map _).nonneg z
  have hv0 : ∀ z y, 0 ≤ v z y := fun z y => by
    simp only [v]; split_ifs
    · exact le_rfl
    · exact div_nonneg ((Q.map _).nonneg _) (hb0 z)
  have hu0 : ∀ z x, 0 ≤ u z x := fun z x => by
    simp only [u]; split_ifs
    · exact le_rfl
    · exact div_nonneg ((Q.map _).nonneg _) (hb0 z)
  have hw0 : ∀ z x, 0 ≤ w z x := fun z x =>
    Finset.sum_nonneg fun y _ => by split_ifs; exact hv0 z y; exact le_rfl
  have hQform : ∀ x y z, Q.pmf (x, y, z) = b z * u z x * v z y := by
    intro x y z
    have h := congrFun (congrArg ProbDist.pmf hQind) (x, y, z)
    rw [h]
    change (if b z = 0 then 0 else (Q.map (fun t => (t.1, t.2.2))).pmf (x, z) *
      (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, z) / b z) = _
    simp only [u, v]
    split_ifs with hb
    · simp
    · field_simp
  have hsumxz : ∀ z, ∑ x, (Q.map (fun t => (t.1, t.2.2))).pmf (x, z) = b z := by
    intro z; simp only [b]; rw [pZ_pmf]; simp_rw [pXZ_pmf]
  have hsumyz : ∀ z, ∑ y, (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, z) = b z := by
    intro z; simp only [b]; rw [pZ_pmf]; simp_rw [pYZ_pmf]; exact Finset.sum_comm
  have hu1 : ∀ z, ∑ x, u z x ≤ 1 := by
    intro z; simp only [u]
    split_ifs with hb
    · simp
    · rw [← Finset.sum_div, hsumxz, div_self hb]
  have hv1 : ∀ z, ∑ y, v z y ≤ 1 := by
    intro z; simp only [v]
    split_ifs with hb
    · simp
    · rw [← Finset.sum_div, hsumyz, div_self hb]
  have hw1 : ∀ z, ∑ x, w z x ≤ 1 := by
    intro z
    simp only [w]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hv1 z)
    -- at most one `x` has `P(x, y, z) > 0`
    have hcard : (Finset.univ.filter fun x => 0 < P.pmf (x, y, z)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx x' hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      by_contra hne
      rcases hfun (y, z) x x' hne with h | h
      · linarith
      · linarith
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((Finset.univ.filter fun x => 0 < P.pmf (x, y, z)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    nlinarith [hv0 z y]
  have ha0 : ∀ z, 0 ≤ a z := fun z => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => P.nonneg _
  have ha1 : ∑ z, a z = 1 := by
    simp only [a]
    rw [← P.sum_one, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hb1 : ∑ z, b z = 1 := (Q.map (fun t => t.2.2)).sum_one
  refine ⟨a, b, u, w, ha0, hb0, ha1, hb1, hu0, hw0, hu1, hw1, ?_⟩
  -- the overlap estimate
  have hreorder : ∑ t, min (P.pmf t) (Q.pmf t) =
      ∑ z, ∑ x, ∑ y, min (P.pmf (x, y, z)) (Q.pmf (x, y, z)) := by
    calc ∑ t, min (P.pmf t) (Q.pmf t)
        = ∑ x, ∑ p : β × γ, min (P.pmf (x, p)) (Q.pmf (x, p)) := Fintype.sum_prod_type _
      _ = ∑ x, ∑ y, ∑ z, min (P.pmf (x, y, z)) (Q.pmf (x, y, z)) :=
          Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
      _ = ∑ x, ∑ z, ∑ y, min (P.pmf (x, y, z)) (Q.pmf (x, y, z)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hreorder]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ => le_min ?_ ?_
  · calc ∑ y, min (P.pmf (x, y, z)) (Q.pmf (x, y, z)) ≤ ∑ y, P.pmf (x, y, z) :=
          Finset.sum_le_sum fun y _ => min_le_left _ _
      _ = a z / Fintype.card α := hunif x z
  · have hite : ∀ y, min (P.pmf (x, y, z)) (Q.pmf (x, y, z)) ≤
        b z * u z x * (if 0 < P.pmf (x, y, z) then v z y else 0) := by
      intro y
      split_ifs with hpos
      · rw [← hQform]; exact min_le_right _ _
      · have : P.pmf (x, y, z) = 0 := le_antisymm (not_lt.mp hpos) (P.nonneg _)
        rw [this, mul_zero]; exact min_le_left _ _
    calc ∑ y, min (P.pmf (x, y, z)) (Q.pmf (x, y, z))
        ≤ ∑ y, b z * u z x * (if 0 < P.pmf (x, y, z) then v z y else 0) :=
          Finset.sum_le_sum fun y _ => hite y
      _ = b z * u z x * w z x := by rw [← Finset.mul_sum]

/-- CMI converse with an arbitrary integer parameter `m`. -/
lemma cmi_saturation_converse_m (hd : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β × γ))
    (hP : condMutualInfo P = log2 (Fintype.card α : ℝ)) (hQ : condMutualInfo Q = 0) (m : ℕ) :
    1 - (1 + (m : ℝ) * ((m : ℝ) + 1) / Fintype.card α) / (2 * (m : ℝ) + 1) ≤ tvDistance P Q := by
  obtain ⟨a, b, u, w, ha0, hb0, ha1, hb1, hu0, hw0, hu1, hw1, hov⟩ :=
    overlap_le_fibres hd P Q hP hQ
  have hdpos : (0 : ℝ) < Fintype.card α := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
    linarith
  have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hz : ∀ z, (2 * (m : ℝ) + 1) * ∑ x, min (a z / Fintype.card α) (b z * u z x * w z x) ≤
      b z + a z * ((m : ℝ) * ((m : ℝ) + 1)) / Fintype.card α := fun z =>
    fibre_cmi hdpos m (ha0 z) (hb0 z) (u z) (w z) (hu0 z) (hw0 z) (hu1 z) (hw1 z)
  have hsum : (2 * (m : ℝ) + 1) *
      ∑ z, ∑ x, min (a z / Fintype.card α) (b z * u z x * w z x) ≤
      1 + (m : ℝ) * ((m : ℝ) + 1) / Fintype.card α := by
    rw [Finset.mul_sum]
    calc ∑ z, (2 * (m : ℝ) + 1) * ∑ x, min (a z / Fintype.card α) (b z * u z x * w z x)
        ≤ ∑ z, (b z + a z * ((m : ℝ) * ((m : ℝ) + 1)) / Fintype.card α) :=
          Finset.sum_le_sum fun z _ => hz z
      _ = ∑ z, b z + (∑ z, a z) * ((m : ℝ) * ((m : ℝ) + 1)) / Fintype.card α := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div]
      _ = 1 + (m : ℝ) * ((m : ℝ) + 1) / Fintype.card α := by rw [ha1, hb1, one_mul]
  have hov' : ∑ t, min (P.pmf t) (Q.pmf t) ≤
      (1 + (m : ℝ) * ((m : ℝ) + 1) / Fintype.card α) / (2 * (m : ℝ) + 1) := by
    rw [le_div_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left hov hm.le]
  rw [tvDistance_eq_one_sub_sum_min]
  linarith

/-- **Theorem 4 (CMI), exact-extremizer converse**: if `|X| = d ≥ 2`, `I(X;Y|Z)_P = log₂ d` and
`I(X;Y|Z)_Q = 0`, then `TV(P, Q) ≥ ε*_CMI(d) = 1 - (d + m² + m)/(d(2m+1))`, `m = ⌊√d⌋`. -/
theorem cmi_saturation_converse (hd : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β × γ))
    (hP : condMutualInfo P = log2 (Fintype.card α : ℝ)) (hQ : condMutualInfo Q = 0) :
    epsCMI (Fintype.card α) ≤ tvDistance P Q := by
  have h := cmi_saturation_converse_m hd P Q hP hQ ⌊Real.sqrt (Fintype.card α)⌋₊
  have hdpos : (0 : ℝ) < Fintype.card α := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
    linarith
  unfold epsCMI
  convert h using 2
  field_simp
  ring

/-- **Theorem 4 (MI), exact-extremizer converse**: if `|X| = d ≥ 2`, `I(X;Y)_P = log₂ d` and
`I(X;Y)_Q = 0`, then `TV(P, Q) ≥ ε*_MI(d) = 1 - m/d - (1 - m/√d)²`, `m = ⌊√d⌋`. -/
theorem mi_saturation_converse {α β : Type*} [Fintype α] [Fintype β] (hd : 2 ≤ Fintype.card α)
    (P Q : ProbDist (α × β)) (hP : mutualInfo P = log2 (Fintype.card α : ℝ))
    (hQ : mutualInfo Q = 0) :
    epsMI (Fintype.card α) ≤ tvDistance P Q := by
  rw [mutualInfo_eq_withUnit] at hP hQ
  obtain ⟨a, b, u, w, ha0, hb0, ha1, hb1, hu0, hw0, hu1, hw1, hov⟩ :=
    overlap_le_fibres hd (withUnit P) (withUnit Q) hP hQ
  simp only [Fintype.univ_punit, Finset.sum_singleton] at ha1 hb1 hov
  rw [ha1, hb1] at hov
  have hf := fibre_mi (d := Fintype.card α) (by omega) (u ()) (w ()) (hu0 ()) (hw0 ())
    (by simpa using hu1 ()) (by simpa using hw1 ())
  have htv := tvDistance_withUnit_le P Q
  rw [tvDistance_eq_one_sub_sum_min] at htv
  unfold epsMI
  linarith

end Converse

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
