import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.CouplingB

/-!
# Lemma 4 (simplex maxima) for every `b ≥ 4`

* `phiIndB_le_tangent` — `L_ind(x) - φ_ind(x) = (x - 1/b)²(3 - 4/b - 2x) ≥ 0` on `[0, 1/2]`.
* `phiSepB_tangent_identity` — eq. (bivariate_tangent), verified as a polynomial identity in
  `(b, x)`; `P0_shift`, `P1_shift` — the expansions of `P₀(4+t)`, `P₁(4+t)` with positive
  coefficients.
* `lemma4B_ind`, `lemma4B_sep`, `lemma4B_uniform` — Lemma 4 for every `b ≥ 4`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

namespace GenB

/-! ### `Ψ_ind` -/

/-- The tangent line to `φ_ind` at `1/b`. -/
noncomputable def LInd (B x : ℝ) : ℝ :=
  (B - 1) * (B - 2) / B ^ 3 + (B ^ 2 - 6 * B + 6) / B ^ 2 * (x - 1 / B)

lemma phiIndB_le_tangent {B x : ℝ} (hB : 4 ≤ B) (hx1 : x ≤ 1 / 2) : phiIndB x ≤ LInd B x := by
  have hB0 : B ≠ 0 := by linarith
  have hid : LInd B x - phiIndB x = (B * x - 1) ^ 2 * (3 * B - 4 - 2 * B * x) / B ^ 3 := by
    unfold LInd phiIndB; field_simp; ring
  have hpos : 0 ≤ (B * x - 1) ^ 2 * (3 * B - 4 - 2 * B * x) / B ^ 3 := by
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (sq_nonneg _)
    nlinarith
  linarith

lemma LInd_nonneg {B x : ℝ} (hB : 4 ≤ B) (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) : 0 ≤ LInd B x := by
  have hB0 : 0 < B := by linarith
  have hid : LInd B x = (2 * (1 - x) * ((B - 2) ^ 3 / 2) + (2 * x - 1) * ((B - 1) ^ 2 * (B - 4))) /
      B ^ 3 := by
    unfold LInd; field_simp; ring
  rw [hid]
  apply div_nonneg _ (by positivity)
  have h1 : 0 ≤ 2 * (1 - x) * ((B - 2) ^ 3 / 2) := by
    apply mul_nonneg (by linarith); apply div_nonneg _ (by norm_num); apply pow_nonneg; linarith
  have h2 : 0 ≤ (2 * x - 1) * ((B - 1) ^ 2 * (B - 4)) := by
    apply mul_nonneg (by linarith); apply mul_nonneg (sq_nonneg _); linarith
  linarith

lemma sum_tangent {b : ℕ} (hb : 0 < b) (p : Fin b → ℝ) (hsum : ∑ a, p a = 1) (v β : ℝ) :
    ∑ a, (v + β * (p a - 1 / (b : ℝ))) = b * v := by
  have hB : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- If some coordinate exceeds `1/2`, it is unique and the others are below `1/2`. -/
lemma others_le_half {b : ℕ} {p : Fin b → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    {a0 : Fin b} (ha0 : 1 / 2 < p a0) {a : Fin b} (ha : a ≠ a0) : p a < 1 / 2 := by
  have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ a0)
  have h2 : p a ≤ ∑ x ∈ Finset.univ.erase a0, p x :=
    Finset.single_le_sum (fun x _ => hp0 x) (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
  linarith

lemma le_one_of_simplex {b : ℕ} {p : Fin b → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (a : Fin b) : p a ≤ 1 :=
  hsum ▸ Finset.single_le_sum (fun x _ => hp0 x) (Finset.mem_univ a)

/-- **Lemma 4, `Ψ_ind` part, every `b ≥ 4`:** `Ψ_ind(p) ≤ (b-1)(b-2)/b²` on `Δ_b`. -/
theorem lemma4B_ind {b : ℕ} (hb : 4 ≤ b) (p : Fin b → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) :
    PsiIndB p ≤ ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 := by
  have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : (b : ℝ) ≠ 0 := by linarith
  have htot : ∑ a, LInd b (p a) = ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 := by
    unfold LInd
    rw [sum_tangent (by omega) p hsum]
    field_simp
  unfold PsiIndB
  by_cases hall : ∀ a, p a ≤ 1 / 2
  · rw [← htot]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [if_pos (hall a)]
    exact phiIndB_le_tangent hB (hall a)
  · push Not at hall
    obtain ⟨a0, ha0⟩ := hall
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), if_neg (not_le.2 ha0), zero_add]
    have hle : ∑ a ∈ Finset.univ.erase a0, (if p a ≤ 1 / 2 then phiIndB (p a) else 0) ≤
        ∑ a ∈ Finset.univ.erase a0, LInd b (p a) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hlt := others_le_half hp0 hsum ha0 (Finset.mem_erase.1 ha).1
      rw [if_pos hlt.le]
      exact phiIndB_le_tangent hB hlt.le
    have hsplit := Finset.add_sum_erase Finset.univ (fun a => LInd b (p a)) (Finset.mem_univ a0)
    have hL0 := LInd_nonneg hB ha0.le (le_one_of_simplex hp0 hsum a0)
    linarith

/-! ### `Ψ_{sep,b}` -/

/-- `P₀(b)`. -/
noncomputable def P0 (B : ℝ) : ℝ := B ^ 6 - 3 * B ^ 5 + 2 * B ^ 4 - 2 * B ^ 3 + 6 * B ^ 2 - B - 4

/-- `P₁(b)`. -/
noncomputable def P1 (B : ℝ) : ℝ := B ^ 6 - 7 * B ^ 5 + 13 * B ^ 4 - 16 * B ^ 2 + 4 * B + 6

lemma P0_shift (t : ℝ) :
    P0 (4 + t) = 1496 + 2767 * t + 2094 * t ^ 2 + 830 * t ^ 3 + 182 * t ^ 4 + 21 * t ^ 5 + t ^ 6 := by
  unfold P0; ring

lemma P1_shift (t : ℝ) :
    P1 (4 + t) = 22 + 388 * t + 592 * t ^ 2 + 368 * t ^ 3 + 113 * t ^ 4 + 17 * t ^ 5 + t ^ 6 := by
  unfold P1; ring

lemma P0_pos {B : ℝ} (hB : 4 ≤ B) : 0 < P0 B := by
  have h := P0_shift (B - 4)
  rw [show 4 + (B - 4) = B by ring] at h
  rw [h]
  have ht : 0 ≤ B - 4 := by linarith
  positivity

lemma P1_pos {B : ℝ} (hB : 4 ≤ B) : 0 < P1 B := by
  have h := P1_shift (B - 4)
  rw [show 4 + (B - 4) = B by ring] at h
  rw [h]
  have ht : 0 ≤ B - 4 := by linarith
  positivity

/-- `v_b = φ_{sep,b}(1/b)`. -/
noncomputable def vSep (B : ℝ) : ℝ := (B - 2) * (2 * B - 3) / (B ^ 3 * (B - 1))

/-- `β_b = φ_{sep,b}'(1/b)`. -/
noncomputable def betaSep (B : ℝ) : ℝ :=
  (B ^ 4 - 9 * B ^ 3 + 21 * B ^ 2 - 16 * B + 2) / (B ^ 2 * (B - 1) ^ 3)

/-- `D_b(x) = (1 + b(b-2)x)((b²-b-1) - b(b-2)x)`. -/
noncomputable def DSep (B x : ℝ) : ℝ := (1 + B * (B - 2) * x) * ((B ^ 2 - B - 1) - B * (B - 2) * x)

lemma DSep_pos {B x : ℝ} (hB : 4 ≤ B) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < DSep B x := by
  unfold DSep
  have h1 : 0 ≤ B * (B - 2) * x := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx0
  have h2 : B * (B - 2) * x ≤ B * (B - 2) * 1 :=
    mul_le_mul_of_nonneg_left hx1 (mul_nonneg (by linarith) (by linarith))
  apply mul_pos <;> nlinarith

/-- **eq. (bivariate_tangent)**, as an identity of rational functions in `(b, x)`. -/
lemma phiSepB_tangent_identity {B x : ℝ} (hB : 4 ≤ B) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    B ^ 3 * (B - 1) ^ 3 * DSep B x * ((vSep B + betaSep B * (x - 1 / B)) - phiSepB B x) =
      (B * x - 1) ^ 2 * (P0 B + B * P1 B * x + 2 * B ^ 2 * (B - 1) ^ 3 * (B - 2) ^ 2 * x * (1 / 2 - x)) := by
  have hB0 : B ≠ 0 := by linarith
  have hB1 : B - 1 ≠ 0 := by linarith
  have hD := (DSep_pos hB hx0 hx1).ne'
  unfold DSep at hD
  have hd1 : (1 + B * (B - 2) * x) ≠ 0 := left_ne_zero_of_mul hD
  have hd2 : ((B ^ 2 - B - 1) - B * (B - 2) * x) ≠ 0 := right_ne_zero_of_mul hD
  unfold phiSepB DSep
  set d1 := 1 + B * (B - 2) * x with hd1def
  set d2 := (B ^ 2 - B - 1) - B * (B - 2) * x with hd2def
  set N := x * (1 - x) * ((B ^ 2 - B - 1) + B * (B - 2) ^ 2 * x) * (1 - 2 * x) with hNdef
  have hdd : d1 * d2 ≠ 0 := mul_ne_zero hd1 hd2
  have e : d1 * d2 * ((vSep B + betaSep B * (x - 1 / B)) - N / (d1 * d2)) =
      d1 * d2 * (vSep B + betaSep B * (x - 1 / B)) - N := by
    rw [mul_sub, mul_div_cancel₀ _ hdd]
  rw [mul_assoc (B ^ 3 * (B - 1) ^ 3), e, hd1def, hd2def, hNdef]
  unfold vSep betaSep P0 P1
  field_simp
  ring

lemma phiSepB_le_tangent {B x : ℝ} (hB : 4 ≤ B) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    phiSepB B x ≤ vSep B + betaSep B * (x - 1 / B) := by
  have hid := phiSepB_tangent_identity hB hx0 (by linarith : x ≤ 1)
  have hpos : 0 < B ^ 3 * (B - 1) ^ 3 * DSep B x := by
    have := DSep_pos hB hx0 (by linarith : x ≤ 1)
    have : 0 < B - 1 := by linarith
    positivity
  have hrhs : 0 ≤ (B * x - 1) ^ 2 *
      (P0 B + B * P1 B * x + 2 * B ^ 2 * (B - 1) ^ 3 * (B - 2) ^ 2 * x * (1 / 2 - x)) := by
    apply mul_nonneg (sq_nonneg _)
    have h0 := P0_pos hB
    have h1 := P1_pos hB
    have h2 : 0 ≤ B * P1 B * x := mul_nonneg (mul_nonneg (by linarith) h1.le) hx0
    have h3 : 0 ≤ 2 * B ^ 2 * (B - 1) ^ 3 * (B - 2) ^ 2 * x * (1 / 2 - x) := by
      have : 0 ≤ B - 1 := by linarith
      have : 0 ≤ 1 / 2 - x := by linarith
      positivity
    linarith
  rw [← hid] at hrhs
  have := nonneg_of_mul_nonneg_right (by linarith [hrhs] : 0 ≤ B ^ 3 * (B - 1) ^ 3 * DSep B x *
    ((vSep B + betaSep B * (x - 1 / B)) - phiSepB B x)) hpos
  linarith [(mul_nonneg_iff_of_pos_left hpos).1 hrhs]

/-- Case 2 for `b ≥ 5`: the tangent line is nonnegative on `[1/2, 1]`. -/
lemma tangentSep_nonneg {B x : ℝ} (hB : 5 ≤ B) (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ vSep B + betaSep B * (x - 1 / B) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  set u := B - 5 with hu
  have hu0 : 0 ≤ u := by linarith
  have hid : vSep B + betaSep B * (x - 1 / B) =
      (2 * (1 - x) * ((513 + 756 * u + 441 * u ^ 2 + 127 * u ^ 3 + 18 * u ^ 4 + u ^ 5) / 2) +
        (2 * x - 1) * (124 + 399 * u + 320 * u ^ 2 + 109 * u ^ 3 + 17 * u ^ 4 + u ^ 5)) /
        (B ^ 3 * (B - 1) ^ 3) := by
    have hB' : B = u + 5 := by rw [hu]; ring
    unfold vSep betaSep
    rw [hB']
    have : (u + 5) ≠ 0 := by linarith
    have : (u + 5 - 1) ≠ 0 := by linarith
    field_simp
    ring
  rw [hid]
  apply div_nonneg _ (by positivity)
  have h1 : 0 ≤ 2 * (1 - x) * ((513 + 756 * u + 441 * u ^ 2 + 127 * u ^ 3 + 18 * u ^ 4 + u ^ 5) / 2) :=
    mul_nonneg (by linarith) (by positivity)
  have h2 : 0 ≤ (2 * x - 1) * (124 + 399 * u + 320 * u ^ 2 + 109 * u ^ 3 + 17 * u ^ 4 + u ^ 5) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- Case 2 for `b = 4`: eq. (b4_case2), `φ_{sep,4} ≤ 5/72` on `[0, 1/2]`. -/
lemma phiSep4_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : phiSepB 4 x ≤ 5 / 72 := by
  have hden : 0 < (1 + 8 * x) * (11 - 8 * x) := by nlinarith
  have hphi : phiSepB 4 x = x * (1 - x) * (11 + 16 * x) * (1 - 2 * x) / ((1 + 8 * x) * (11 - 8 * x)) := by
    unfold phiSepB; ring_nf
  rw [hphi, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 72)]
  have hfac :
      5 * ((1 + 8 * x) * (11 - 8 * x)) -
          x * (1 - x) * (11 + 16 * x) * (1 - 2 * x) * 72 =
        (7 - 28 * x) ^ 2 + 6 + 120 * x ^ 2 + 720 * x ^ 3 + 2304 * x ^ 3 * (1 / 2 - x) := by
    ring
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hmul : 0 ≤ 2304 * x ^ 3 * (1 / 2 - x) := mul_nonneg (by positivity) (by linarith)
  nlinarith [sq_nonneg (7 - 28 * x), sq_nonneg x]

/-- **Lemma 4, `Ψ_sep` part, every `b ≥ 4`:** `Ψ_{sep,b}(p) ≤ (b-2)(2b-3)/(b²(b-1))` on `Δ_b`. -/
theorem lemma4B_sep {b : ℕ} (hb : 4 ≤ b) (p : Fin b → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) :
    PsiSepB p ≤ ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) := by
  have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : (b : ℝ) ≠ 0 := by linarith
  have hB1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have htot : ∑ a, (vSep b + betaSep b * (p a - 1 / (b : ℝ))) =
      ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) := by
    rw [sum_tangent (by omega) p hsum]
    unfold vSep
    field_simp
  unfold PsiSepB
  by_cases hall : ∀ a, p a ≤ 1 / 2
  · rw [← htot]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [if_pos (hall a)]
    exact phiSepB_le_tangent hB (hp0 a) (hall a)
  · push Not at hall
    obtain ⟨a0, ha0⟩ := hall
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), if_neg (not_le.2 ha0), zero_add]
    rcases Nat.lt_or_ge 4 b with h5 | h4
    · -- `b ≥ 5`
      have hB5 : (5 : ℝ) ≤ b := by exact_mod_cast h5
      have hle : ∑ a ∈ Finset.univ.erase a0, (if p a ≤ 1 / 2 then phiSepB b (p a) else 0) ≤
          ∑ a ∈ Finset.univ.erase a0, (vSep b + betaSep b * (p a - 1 / (b : ℝ))) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hlt := others_le_half hp0 hsum ha0 (Finset.mem_erase.1 ha).1
        rw [if_pos hlt.le]
        exact phiSepB_le_tangent hB (hp0 a) hlt.le
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun a => vSep b + betaSep b * (p a - 1 / (b : ℝ))) (Finset.mem_univ a0)
      have hL0 := tangentSep_nonneg hB5 ha0.le (le_one_of_simplex hp0 hsum a0)
      linarith
    · -- `b = 4`
      have hb4 : b = 4 := le_antisymm h4 hb
      subst hb4
      calc ∑ a ∈ Finset.univ.erase a0, (if p a ≤ 1 / 2 then phiSepB ((4 : ℕ) : ℝ) (p a) else 0)
          ≤ ∑ _a ∈ Finset.univ.erase a0, ((5 : ℝ) / 72) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hlt := others_le_half hp0 hsum ha0 (Finset.mem_erase.1 ha).1
            rw [if_pos hlt.le]
            have := phiSep4_le (hp0 a) hlt.le
            simpa using this
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ,
              Fintype.card_fin]
            norm_num

/-- **Lemma 4, equality at the uniform distribution, every `b ≥ 4`.** -/
theorem lemma4B_uniform {b : ℕ} (hb : 4 ≤ b) :
    PsiIndB (fun _ : Fin b => 1 / (b : ℝ)) = ((b : ℝ) - 1) * ((b : ℝ) - 2) / (b : ℝ) ^ 2 ∧
    PsiSepB (fun _ : Fin b => 1 / (b : ℝ)) =
      ((b : ℝ) - 2) * (2 * (b : ℝ) - 3) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) := by
  have hB : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : (b : ℝ) ≠ 0 := by linarith
  have hB1 : (b : ℝ) - 1 ≠ 0 := by linarith
  have hhalf : 1 / (b : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  constructor
  · unfold PsiIndB
    simp only [if_pos hhalf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold phiIndB
    field_simp
  · unfold PsiSepB
    simp only [if_pos hhalf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold phiSepB
    have h1 : (1 + (b : ℝ) * ((b : ℝ) - 2) * (1 / b)) = (b : ℝ) - 1 := by field_simp; ring
    have h2 : (((b : ℝ) ^ 2 - b - 1) - (b : ℝ) * ((b : ℝ) - 2) * (1 / b)) = ((b : ℝ) - 1) ^ 2 := by
      field_simp; ring
    rw [h1, h2]
    field_simp
    ring

end GenB

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
