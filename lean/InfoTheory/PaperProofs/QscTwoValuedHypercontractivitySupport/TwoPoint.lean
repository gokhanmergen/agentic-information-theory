import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.WeightTransfer

/-!
# Lemma 4 of the paper in finite-dimensional form

The paper's weak-* relaxation `D_m` is replaced by the compact set `K_m ⊂ ℝ × ℝ³ × ℝ³` of
three-point mixtures `ν = (1/m) δ_b + ((m-1)/m) ∑ⱼ wⱼ δ_{yⱼ}` with `1 ≤ b ≤ m`, `0 ≤ yⱼ ≤ b`
and mean one (`Km`, `mixB`, `mixC`, `mixF` of the formal solution). By Carathéodory's
theorem (`finite_mix_le_max_Km`) every finitely supported competitor in `D_m` is dominated
by the maximum of `F` on `K_m`, and every `f ∈ S` embeds (`embed_simplex_le_Km`).

The proof below is the two-point reduction from the formal solution's
`opnorm_le_one_lower_corner`, with its hypothesis "all two-valued functions pass the
test" replaced by the paper's single-partition test `k = m - 1` (used in the spectral
bound, Lemma 3, and at the vertex `b* = m`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

set_option maxHeartbeats 1600000 in
/-- Two-point collapse of any maximizer of `F` on `K_m` with value `> 1`. -/
theorem twoPoint_of_max {m : ℕ} (hm : 3 ≤ m) {μ p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / ((m : ℝ) - 1))
    (hp : 1 < p) (hp_lt : p < 1 + μ) (hq2 : 2 < q)
    (i0 : Fin m) (htest : TestTop m (-μ) p q i0)
    (zstar : Mix3) (hzstar_mem : zstar ∈ Km m)
    (hzstar_max : IsMaxOn (mixF m μ p q) (Km m) zstar)
    (hM_gt1 : 1 < mixF m μ p q zstar) :
    ∃ y₁ wstar : ℝ, 0 ≤ y₁ ∧ y₁ < 1 ∧ 1 < zstar.1 ∧ zstar.1 < (m : ℝ) ∧
      0 < wstar ∧ wstar ≤ ((m : ℝ) - 1) / (m : ℝ) ∧
      wstar * y₁ + (1 - wstar) * zstar.1 = 1 ∧
      mixB m μ q zstar = wstar * (1 + μ - μ * y₁) ^ q + (1 - wstar) * (1 + μ - μ * zstar.1) ^ q ∧
      mixC m p zstar = wstar * y₁ ^ p + (1 - wstar) * zstar.1 ^ p ∧
      (∀ j : Fin 3, 0 < zstar.2.2 j → zstar.2.1 j = y₁ ∨ zstar.2.1 j = zstar.1) ∧
      wstar = ((m : ℝ) - 1) / (m : ℝ) *
        ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => zstar.2.1 j = y₁), zstar.2.2 j := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hμ_half : μ ≤ 1 / 2 := le_trans hμ1 (by rw [div_le_div_iff₀ hm1pos (by norm_num)]; linarith)
  have hq : 1 < q := by linarith
  have hpq : p < q := by linarith
  have hspec : (q - 1) * μ ^ 2 ≤ p - 1 := by
    have h := lemma3_spectral hm2 (lam := -μ) (by linarith) (by linarith) hp hpq.le i0 htest
    rwa [neg_sq] at h
  have hmμ : (m : ℝ) * μ ≤ 1 + μ := by
    have := mul_le_mul_of_nonneg_right hμ1 (le_of_lt hm1pos)
    rw [one_div_mul_cancel (ne_of_gt hm1pos)] at this; linarith
  rcases zstar with ⟨b, y, w⟩
  obtain ⟨hC_ge1, hB_ge1⟩ := one_le_mixC_and_mixB hm hμ0 hμ1 hp hq hzstar_mem
  obtain ⟨hb1, hbm, hy0, hyb, hw0, hw1, hmean⟩ := hzstar_mem
  dsimp only at hb1 hbm hy0 hyb hw0 hw1 hmean
  set B := mixB m μ q (b, y, w)
  set C := mixC m p (b, y, w)
  have hB_pos : 0 < B := by linarith
  have hC_pos : 0 < C := by linarith
  -- Strict interiority `1 < b < m`
  have hb_gt1 : 1 < b := by
    rcases eq_or_lt_of_le hb1 with rfl | hlt
    · exfalso
      have hmean1 : ∑ j : Fin 3, w j * (1 - y j) = 0 := by
        have h1 : ∑ j : Fin 3, w j * (1 - y j) = (∑ j : Fin 3, w j) - ∑ j : Fin 3, w j * y j := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
        rw [h1, hw1, hmean, div_self (ne_of_gt hm1pos), sub_self]
      have hy_eq1 : ∀ j : Fin 3, w j > 0 → y j = 1 := by
        intro j hj
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hw0 i) (by linarith [hyb i])).mp hmean1 j (Finset.mem_univ j)
        have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hj)
        linarith
      have hB1 : B = 1 := by
        dsimp only [B]; unfold mixB; dsimp only
        have hs : ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q = 1 := by
          have hc : ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q = ∑ j : Fin 3, w j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases (hw0 j).eq_or_lt with hj0 | hjpos
            · rw [← hj0]; simp
            · rw [hy_eq1 j hjpos, show 1 + μ - μ * 1 = 1 by ring, Real.one_rpow, mul_one]
          rw [hc, hw1]
        rw [hs, show 1 + μ - μ * 1 = 1 by ring, Real.one_rpow]
        field_simp [ne_of_gt hmpos]; ring
      have hC1 : C = 1 := by
        dsimp only [C]; unfold mixC; dsimp only
        have hs : ∑ j : Fin 3, w j * (y j) ^ p = 1 := by
          have hc : ∑ j : Fin 3, w j * (y j) ^ p = ∑ j : Fin 3, w j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases (hw0 j).eq_or_lt with hj0 | hjpos
            · rw [← hj0]; simp
            · rw [hy_eq1 j hjpos, Real.one_rpow, mul_one]
          rw [hc, hw1]
        rw [hs, Real.one_rpow]; field_simp [ne_of_gt hmpos]; ring
      have hF1 : mixF m μ p q (1, y, w) = 1 := by
        unfold mixF; change B ^ (1 / q) / C ^ (1 / p) = 1; rw [hB1, hC1]; simp
      linarith
    · exact hlt
  have hb_ltm : b < (m : ℝ) := by
    rcases eq_or_lt_of_le hbm with rfl | hlt
    · exfalso
      have hmean0 : ∑ j : Fin 3, w j * y j = 0 := by rw [hmean]; simp
      have hy_eq0 : ∀ j : Fin 3, w j > 0 → y j = 0 := by
        intro j hj
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hw0 i) (hy0 i)).mp hmean0 j (Finset.mem_univ j)
        exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hj)
      let f : Fin m → ℝ := fun i => if i = i0 then (m : ℝ) else 0
      have hf_nn : ∀ i, 0 ≤ f i := fun i => by dsimp only [f]; split_ifs <;> linarith
      have hf_2v : IsTwoValued f := ⟨(m : ℝ), 0, fun i => by dsimp only [f]; split_ifs <;> simp⟩
      have hf_avg : avg f = 1 := by
        unfold avg f; simp [ne_of_gt hmpos]
      have hC_eq : C = meanPow p f := by
        dsimp only [C]; unfold mixC meanPow f; dsimp only
        have hs : ∑ j : Fin 3, w j * (y j) ^ p = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rcases (hw0 j).eq_or_lt with hj0 | hjpos
          · rw [← hj0, zero_mul]
          · rw [hy_eq0 j hjpos, Real.zero_rpow (by linarith), mul_zero]
        have hsf : ∑ i : Fin m, (if i = i0 then (m : ℝ) else 0) ^ p = (m : ℝ) ^ p := by
          have : ∀ i : Fin m, (if i = i0 then (m : ℝ) else 0) ^ p = if i = i0 then (m : ℝ) ^ p else 0 := by
            intro i; split_ifs
            · rfl
            · exact Real.zero_rpow (by linarith)
          simp [this]
        rw [hs, hsf]; ring
      have hB_eq : B = meanPow q (Tlam (-μ) f) := by
        dsimp only [B]; unfold mixB meanPow; dsimp only
        have hs : ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q = (1 + μ) ^ q := by
          have hc : ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q = ∑ j : Fin 3, w j * (1 + μ) ^ q := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases (hw0 j).eq_or_lt with hj0 | hjpos
            · rw [← hj0]; simp
            · rw [hy_eq0 j hjpos]; ring_nf
          rw [hc, ← Finset.sum_mul, hw1, one_mul]
        have hT : ∀ i, Tlam (-μ) f i = if i = i0 then 1 + μ - μ * (m : ℝ) else 1 + μ := by
          intro i; unfold Tlam; rw [hf_avg]; dsimp only [f]; split_ifs <;> ring
        simp_rw [hT]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        have hrest : ∑ i ∈ Finset.univ.erase i0,
            (if i = i0 then 1 + μ - μ * (m : ℝ) else 1 + μ) ^ q = ((m : ℝ) - 1) * (1 + μ) ^ q := by
          have hc : ∑ i ∈ Finset.univ.erase i0,
              (if i = i0 then 1 + μ - μ * (m : ℝ) else 1 + μ) ^ q =
              ∑ _i ∈ Finset.univ.erase i0, (1 + μ) ^ q :=
            Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
          rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hs, hrest]; field_simp [ne_of_gt hmpos]
      have hle : normR q (Tlam (-μ) f) ≤ normR p f :=
        bound_single_of_testTop hm2 (by linarith) (by linarith) (by linarith) (by linarith)
          htest (le_refl 0) (Nat.cast_nonneg m)
      have hF_le : mixF m μ p q ((m : ℝ), y, w) ≤ 1 := by
        unfold mixF; change B ^ (1 / q) / C ^ (1 / p) ≤ 1
        rw [hB_eq, hC_eq]
        have hden : 0 < (meanPow p f) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith [hC_eq]) _
        exact (div_le_one hden).mpr hle
      linarith
    · exact hlt
  -- `xbar ∈ (0, 1) ⊂ (0, b)` and `1 + μ - μ x > 0` on `[0, b]`
  set xbar : ℝ := ((m : ℝ) - b) / ((m : ℝ) - 1)
  have hxbar_pos : 0 < xbar := div_pos (by linarith) hm1pos
  have hxbar_lt1 : xbar < 1 := (div_lt_one hm1pos).mpr (by linarith)
  have hxbar_ltb : xbar < b := lt_trans hxbar_lt1 hb_gt1
  have hu_pos : ∀ x : ℝ, x ≤ b → 0 < 1 + μ - μ * x := fun x hx => by nlinarith
  -- First-order functional `φ(x) = (1 + μ - μ x)^q / (q B) - x^p / (p C)`
  let φ : ℝ → ℝ := fun x => (1 + μ - μ * x) ^ q / (q * B) - x ^ p / (p * C)
  set Φstar : ℝ := ∑ j : Fin 3, w j * φ (y j)
  -- Every 2-point mixture on `[0, b]` with mean `xbar` has `E[φ] ≤ Φstar`
  have h2pt_opt : ∀ z₁ z₂ s₁ s₂ : ℝ, 0 ≤ z₁ → z₁ ≤ b → 0 ≤ z₂ → z₂ ≤ b →
      0 ≤ s₁ → 0 ≤ s₂ → s₁ + s₂ = 1 → s₁ * z₁ + s₂ * z₂ = xbar →
      s₁ * φ z₁ + s₂ * φ z₂ ≤ Φstar := by
    intro z₁ z₂ s₁ s₂ hz₁0 hz₁b hz₂0 hz₂b hs₁ hs₂ hs12 hsmean
    by_contra hgt
    push Not at hgt
    -- 5-point mixture `(1 - ε) * (y, w) + ε * (z₁, z₂; s₁, s₂)`
    let y5 : Fin 5 → ℝ := ![y 0, y 1, y 2, z₁, z₂]
    let w5 : ℝ → Fin 5 → ℝ := fun ε =>
      ![(1 - ε) * w 0, (1 - ε) * w 1, (1 - ε) * w 2, ε * s₁, ε * s₂]
    let B5 : ℝ → ℝ := fun ε =>
      (1 / (m : ℝ)) * (1 + μ - μ * b) ^ q +
      (((m : ℝ) - 1) / (m : ℝ)) * ∑ i : Fin 5, w5 ε i * (1 + μ - μ * y5 i) ^ q
    let C5 : ℝ → ℝ := fun ε =>
      (1 / (m : ℝ)) * b ^ p +
      (((m : ℝ) - 1) / (m : ℝ)) * ∑ i : Fin 5, w5 ε i * (y5 i) ^ p
    let G5 : ℝ → ℝ := fun ε => (1 / q) * Real.log (B5 ε) - (1 / p) * Real.log (C5 ε)
    have hB5_eq : ∀ ε, B5 ε = B + ε * ((((m : ℝ) - 1) / (m : ℝ)) *
        ((s₁ * (1 + μ - μ * z₁) ^ q + s₂ * (1 + μ - μ * z₂) ^ q) -
          ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q)) := by
      intro ε
      dsimp only [B5, B]; unfold mixB
      rw [Fin.sum_univ_five, Fin.sum_univ_three]
      simp only [y5, w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hC5_eq : ∀ ε, C5 ε = C + ε * ((((m : ℝ) - 1) / (m : ℝ)) *
        ((s₁ * z₁ ^ p + s₂ * z₂ ^ p) - ∑ j : Fin 3, w j * (y j) ^ p)) := by
      intro ε
      dsimp only [C5, C]; unfold mixC
      rw [Fin.sum_univ_five, Fin.sum_univ_three]
      simp only [y5, w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hd_G5 : HasDerivAt G5 ((((m : ℝ) - 1) / (m : ℝ)) * (s₁ * φ z₁ + s₂ * φ z₂ - Φstar)) 0 := by
      set dB := (((m : ℝ) - 1) / (m : ℝ)) *
        ((s₁ * (1 + μ - μ * z₁) ^ q + s₂ * (1 + μ - μ * z₂) ^ q) -
          ∑ j : Fin 3, w j * (1 + μ - μ * y j) ^ q)
      set dC := (((m : ℝ) - 1) / (m : ℝ)) *
        ((s₁ * z₁ ^ p + s₂ * z₂ ^ p) - ∑ j : Fin 3, w j * (y j) ^ p)
      have hB5d : HasDerivAt B5 dB 0 := by
        have h : HasDerivAt (fun ε : ℝ => B + ε * dB) dB 0 := by
          simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const dB).const_add B
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hB5_eq)
      have hC5d : HasDerivAt C5 dC 0 := by
        have h : HasDerivAt (fun ε : ℝ => C + ε * dC) dC 0 := by
          simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const dC).const_add C
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hC5_eq)
      have hB50 : B5 0 = B := by rw [hB5_eq 0]; ring
      have hC50 : C5 0 = C := by rw [hC5_eq 0]; ring
      have hsub := ((hB5d.log (by rw [hB50]; exact ne_of_gt hB_pos)).const_mul (1 / q)).sub
        ((hC5d.log (by rw [hC50]; exact ne_of_gt hC_pos)).const_mul (1 / p))
      rw [hB50, hC50] at hsub
      have heq : 1 / q * (dB / B) - 1 / p * (dC / C) =
          ((m : ℝ) - 1) / (m : ℝ) * (s₁ * φ z₁ + s₂ * φ z₂ - Φstar) := by
        dsimp only [dB, dC, Φstar, φ]
        rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith, ne_of_gt hB_pos, ne_of_gt hC_pos]
        ring
      rw [heq] at hsub; exact hsub
    -- `G5 ε ≤ G5 0` for `ε ∈ [0, 1]`
    have hG5_le : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → G5 ε ≤ G5 0 := by
      intro ε hε0 hε1
      have hle := finite_mix_le_max_Km hm hμ0 hμ1 hp hq hzstar_max hb1 hbm y5 (w5 ε)
        (fun i => by fin_cases i <;> simp [y5, hy0, hz₁0, hz₂0])
        (fun i => by fin_cases i <;> simp [y5, hyb, hz₁b, hz₂b])
        (fun i => by
          fin_cases i
          · exact mul_nonneg (by linarith) (hw0 0)
          · exact mul_nonneg (by linarith) (hw0 1)
          · exact mul_nonneg (by linarith) (hw0 2)
          · exact mul_nonneg hε0 hs₁
          · exact mul_nonneg hε0 hs₂)
        (by
          rw [Fin.sum_univ_five]
          have hw1' : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
          simp only [w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hrew : (1 - ε) * w 0 + (1 - ε) * w 1 + (1 - ε) * w 2 + ε * s₁ + ε * s₂ =
              (1 - ε) * (w 0 + w 1 + w 2) + ε * (s₁ + s₂) := by ring
          rw [hrew, hw1', hs12]; ring)
        (by
          rw [Fin.sum_univ_five]
          have hmean' : w 0 * y 0 + w 1 * y 1 + w 2 * y 2 = xbar := by
            simpa [Fin.sum_univ_three, xbar] using hmean
          simp only [y5, w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hrew : (1 - ε) * w 0 * y 0 + (1 - ε) * w 1 * y 1 + (1 - ε) * w 2 * y 2 +
              ε * s₁ * z₁ + ε * s₂ * z₂ =
              (1 - ε) * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2) + ε * (s₁ * z₁ + s₂ * z₂) := by ring
          rw [hrew, hmean', hsmean]; dsimp only [xbar]; ring)
      have hB5_pos : 0 < B5 ε := by
        dsimp only [B5]
        have h1 : 0 < (1 / (m : ℝ)) * (1 + μ - μ * b) ^ q :=
          mul_pos (by positivity) (Real.rpow_pos_of_pos (hu_pos b le_rfl) _)
        have h2 : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) * ∑ i : Fin 5, w5 ε i * (1 + μ - μ * y5 i) ^ q :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (by
              fin_cases i
              · exact mul_nonneg (by linarith) (hw0 0)
              · exact mul_nonneg (by linarith) (hw0 1)
              · exact mul_nonneg (by linarith) (hw0 2)
              · exact mul_nonneg hε0 hs₁
              · exact mul_nonneg hε0 hs₂)
              (Real.rpow_nonneg (le_of_lt (hu_pos (y5 i) (by fin_cases i <;> simp [y5, hyb, hz₁b, hz₂b]))) _))
        linarith
      have hC5_pos : 0 < C5 ε := by
        dsimp only [C5]
        have h1 : 0 < (1 / (m : ℝ)) * b ^ p :=
          mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
        have h2 : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) * ∑ i : Fin 5, w5 ε i * (y5 i) ^ p :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
            mul_nonneg (by
              fin_cases i
              · exact mul_nonneg (by linarith) (hw0 0)
              · exact mul_nonneg (by linarith) (hw0 1)
              · exact mul_nonneg (by linarith) (hw0 2)
              · exact mul_nonneg hε0 hs₁
              · exact mul_nonneg hε0 hs₂)
              (Real.rpow_nonneg (by fin_cases i <;> simp [y5, hy0, hz₁0, hz₂0]) _))
        linarith
      have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hB5_pos _) (Real.rpow_pos_of_pos hC5_pos _)) hle
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hB5_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hC5_pos _)),
        Real.log_rpow hB5_pos, Real.log_rpow hC5_pos] at hlog
      unfold mixF at hlog
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hB_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hC_pos _)),
        Real.log_rpow hB_pos, Real.log_rpow hC_pos] at hlog
      have hB50 : B5 0 = B := by rw [hB5_eq 0]; ring
      have hC50 : C5 0 = C := by rw [hC5_eq 0]; ring
      dsimp only [G5]; rw [hB50, hC50]; exact hlog
    -- Contradict positive derivative at `0`
    have hd_pos : 0 < ((m : ℝ) - 1) / (m : ℝ) * (s₁ * φ z₁ + s₂ * φ z₂ - Φstar) :=
      mul_pos (by positivity) (by linarith)
    have htend : Filter.Tendsto (slope G5 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (((m : ℝ) - 1) / (m : ℝ) * (s₁ * φ z₁ + s₂ * φ z₂ - Φstar))) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd_G5.hasDerivWithinAt (s := Set.Ici 0))
      have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
      rwa [hdiff] at h
    have hev1 : {ε : ℝ | 0 < slope G5 0 ε} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      htend (lt_mem_nhds hd_pos)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev1
    set ε := min (δ / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have hdist : ε ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hslope : 0 < slope G5 0 ε := hδ ⟨hdist, hε0⟩
    rw [slope_def_field, sub_zero] at hslope
    have := hG5_le ε (le_of_lt hε0) hε1
    have hdiv : (G5 ε - G5 0) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε0)
    linarith
  -- Explicit supporting affine line via `sSup`
  let SR : Set ℝ := {r | ∃ z₂ : ℝ, xbar < z₂ ∧ z₂ ≤ b ∧ r = (φ z₂ - Φstar) / (z₂ - xbar)}
  have hSR_nonempty : SR.Nonempty := ⟨(φ b - Φstar) / (b - xbar), b, hxbar_ltb, le_rfl, rfl⟩
  have hSR_ub : ∀ z₁ : ℝ, 0 ≤ z₁ → z₁ < xbar → ∀ r ∈ SR, r ≤ (Φstar - φ z₁) / (xbar - z₁) := by
    intro z₁ hz₁0 hz₁x
    rintro r ⟨z₂, hxbar_z₂, hz₂b, rfl⟩
    have hden : 0 < z₂ - z₁ := by linarith
    set s₁ := (z₂ - xbar) / (z₂ - z₁)
    set s₂ := (xbar - z₁) / (z₂ - z₁)
    have hs12 : s₁ + s₂ = 1 := by dsimp only [s₁, s₂]; field_simp [ne_of_gt hden]; ring
    have hsmean : s₁ * z₁ + s₂ * z₂ = xbar := by dsimp only [s₁, s₂]; field_simp [ne_of_gt hden]; ring
    have hopt := h2pt_opt z₁ z₂ s₁ s₂ hz₁0 (by linarith) (by linarith) hz₂b
      (div_nonneg (by linarith) (le_of_lt hden)) (div_nonneg (by linarith) (le_of_lt hden)) hs12 hsmean
    rw [div_le_div_iff₀ (by linarith : 0 < z₂ - xbar) (by linarith : 0 < xbar - z₁)]
    have hmul := mul_le_mul_of_nonneg_right hopt (le_of_lt hden)
    have hlhs : (s₁ * φ z₁ + s₂ * φ z₂) * (z₂ - z₁) = (z₂ - xbar) * φ z₁ + (xbar - z₁) * φ z₂ := by
      dsimp only [s₁, s₂]; field_simp [ne_of_gt hden]
    linarith
  have hSR_bdd : BddAbove SR := ⟨(Φstar - φ 0) / (xbar - 0), hSR_ub 0 le_rfl hxbar_pos⟩
  set α₁ : ℝ := sSup SR
  let L : ℝ → ℝ := fun x => φ x - Φstar - α₁ * (x - xbar)
  have hL_nonpos : ∀ x : ℝ, 0 ≤ x → x ≤ b → L x ≤ 0 := by
    intro x hx0 hxb
    rcases lt_trichotomy x xbar with hlt | rfl | hgt
    · have hle : α₁ ≤ (Φstar - φ x) / (xbar - x) := csSup_le hSR_nonempty (hSR_ub x hx0 hlt)
      have hmul := (le_div_iff₀ (by linarith : 0 < xbar - x)).mp hle
      dsimp only [L]; linarith
    · have hopt := h2pt_opt xbar xbar 1 0 (le_of_lt hxbar_pos) (le_of_lt hxbar_ltb)
        (le_of_lt hxbar_pos) (le_of_lt hxbar_ltb) zero_le_one le_rfl (by norm_num) (by ring)
      dsimp only [L]; linarith
    · have hmem : (φ x - Φstar) / (x - xbar) ∈ SR := ⟨x, hgt, hxb, rfl⟩
      have hle : (φ x - Φstar) / (x - xbar) ≤ α₁ := le_csSup hSR_bdd hmem
      have hmul := (div_le_iff₀ (by linarith : 0 < x - xbar)).mp hle
      dsimp only [L]; linarith
  have hL_support : ∀ j : Fin 3, 0 < w j → L (y j) = 0 := by
    have hsum_L : ∑ j : Fin 3, w j * L (y j) = 0 := by
      dsimp only [L]
      have hrew : ∀ j : Fin 3, w j * (φ (y j) - Φstar - α₁ * (y j - xbar)) =
          w j * φ (y j) - Φstar * w j - α₁ * (w j * y j) + α₁ * xbar * w j := fun j => by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hw1, hmean]; dsimp only [Φstar, xbar]; ring
    intro j hj
    have hneg_sum : ∑ i : Fin 3, w i * (-L (y i)) = 0 := by
      have : ∑ i : Fin 3, w i * (-L (y i)) = -(∑ i : Fin 3, w i * L (y i)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hsum_L, neg_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hw0 i) (neg_nonneg.mpr (hL_nonpos (y i) (hy0 i) (hyb i)))).mp
      hneg_sum j (Finset.mem_univ j)
    have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hj)
    linarith
  -- Derivatives of `L` on `(0, b]`
  let L' : ℝ → ℝ := fun x => -(μ * (1 + μ - μ * x) ^ (q - 1) / B) - x ^ (p - 1) / C - α₁
  let L'' : ℝ → ℝ := fun x =>
    μ ^ 2 * (q - 1) * (1 + μ - μ * x) ^ (q - 2) / B - (p - 1) * x ^ (p - 2) / C
  have hL_cont : ContinuousOn L (Set.Icc 0 b) := by
    dsimp only [L, φ]
    refine (((((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
      fun _ => Or.inr (by linarith)).div_const (q * B)).sub
      ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).div_const (p * C))).sub
      continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const)) |>.continuousOn
  have hd_L : ∀ x ∈ Set.Ioc (0 : ℝ) b, HasDerivAt L (L' x) x := fun x hx => by
    have hu := hu_pos x hx.2
    have hl : HasDerivAt (fun t : ℝ => 1 + μ - μ * t) (-μ) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul μ).const_sub (1 + μ)
    have h1 := (hl.rpow_const (p := q) (Or.inl (ne_of_gt hu))).div_const (q * B)
    have h2 := ((hasDerivAt_id x).rpow_const (p := p) (Or.inl (ne_of_gt hx.1))).div_const (p * C)
    have h3 : HasDerivAt (fun t : ℝ => α₁ * (t - xbar)) α₁ x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).sub_const xbar).const_mul α₁
    have htot := ((h1.fun_sub h2).sub_const Φstar).fun_sub h3
    have heq : -μ * q * (1 + μ - μ * x) ^ (q - 1) / (q * B) -
        1 * p * id x ^ (p - 1) / (p * C) - α₁ = L' x := by
      dsimp only [L', id_eq]
      field_simp [show p ≠ 0 by linarith, show q ≠ 0 by linarith, ne_of_gt hB_pos, ne_of_gt hC_pos]
    rw [heq] at htot; exact htot
  have hd_L' : ∀ x ∈ Set.Ioc (0 : ℝ) b, HasDerivAt L' (L'' x) x := fun x hx => by
    have hu := hu_pos x hx.2
    have hl : HasDerivAt (fun t : ℝ => 1 + μ - μ * t) (-μ) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul μ).const_sub (1 + μ)
    have h1 := (((hl.rpow_const (p := q - 1) (Or.inl (ne_of_gt hu))).const_mul μ).div_const B).fun_neg
    have h2 := ((hasDerivAt_id x).rpow_const (p := p - 1) (Or.inl (ne_of_gt hx.1))).div_const C
    have htot := (h1.fun_sub h2).sub_const α₁
    have heq : -(μ * (-μ * (q - 1) * (1 + μ - μ * x) ^ (q - 1 - 1)) / B) -
        1 * (p - 1) * id x ^ (p - 1 - 1) / C = L'' x := by
      dsimp only [L'', id_eq]
      rw [show q - 1 - 1 = q - 2 by ring, show p - 1 - 1 = p - 2 by ring]
      field_simp [ne_of_gt hB_pos, ne_of_gt hC_pos]
    rw [heq] at htot; exact htot
  -- Sign factorization of `L''` via unimodal `ψ(x) = (q - 2) ln(1 + μ - μ x) + (2 - p) ln x`
  let ψ : ℝ → ℝ := fun x => (q - 2) * Real.log (1 + μ - μ * x) + (2 - p) * Real.log x
  have hc1_gt1 : 1 < B / C := by
    have hM : 1 < B ^ (1 / q) / C ^ (1 / p) := hM_gt1
    have hCpow : 0 < C ^ (1 / p) := Real.rpow_pos_of_pos hC_pos _
    have hBgt : C ^ (1 / p) < B ^ (1 / q) := (one_lt_div hCpow).mp hM
    have hpow := Real.rpow_lt_rpow (le_of_lt hCpow) hBgt (by linarith : 0 < q)
    rw [← Real.rpow_mul (le_of_lt hC_pos), ← Real.rpow_mul (le_of_lt hB_pos),
      one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one] at hpow
    have hC_le : C ≤ C ^ (1 / p * q) := by
      have hexp : 1 ≤ 1 / p * q := by rw [one_div_mul_eq_div, one_le_div (by linarith)]; linarith
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC_ge1 hexp
    exact (one_lt_div hC_pos).mpr (lt_of_le_of_lt hC_le hpow)
  set K : ℝ := Real.log ((B / C) * (p - 1) / (μ ^ 2 * (q - 1)))
  have hK_pos : 0 < K := by
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    have h1 : p - 1 < (B / C) * (p - 1) := lt_mul_of_one_lt_left (by linarith) hc1_gt1
    linarith
  have hL''_fac : ∀ x ∈ Set.Ioc (0 : ℝ) b,
      L'' x = (μ ^ 2 * (q - 1) * x ^ (p - 2) / B) * (Real.exp (ψ x) - Real.exp K) := by
    intro x hx
    have hu := hu_pos x hx.2
    have hfrac : 0 < (B / C) * (p - 1) / (μ ^ 2 * (q - 1)) := by positivity
    rw [Real.exp_log hfrac]
    have hexp_ψ : Real.exp (ψ x) = (1 + μ - μ * x) ^ (q - 2) / x ^ (p - 2) := by
      dsimp only [ψ]
      rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hx.1, ← Real.exp_sub]
      congr 1; ring
    rw [hexp_ψ]
    dsimp only [L'']
    have hxp : x ^ (p - 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx.1 _)
    field_simp [ne_of_gt hB_pos, ne_of_gt hC_pos, ne_of_gt hμ0, show q - 1 ≠ 0 by linarith, hxp]
  -- Unimodality of `ψ` around `x₀ = (2 - p)(1 + μ) / ((q - p) μ) > 1`
  set x₀ : ℝ := (2 - p) * (1 + μ) / ((q - p) * μ)
  have hx₀_gt1 : 1 < x₀ := by
    dsimp only [x₀]
    rw [one_lt_div (mul_pos (by linarith) hμ0)]
    have h1 : (q - 1) * μ ≤ (p - 1) / μ := by
      rw [le_div_iff₀ hμ0]
      calc (q - 1) * μ * μ = (q - 1) * μ ^ 2 := by ring
        _ ≤ p - 1 := hspec
    have h2 : (q - p) * μ ≤ (p - 1) / μ * (1 - μ ^ 2) := by
      have hrew : (q - p) * μ = (q - 1) * μ - (p - 1) * μ := by ring
      have hrew2 : (p - 1) / μ * (1 - μ ^ 2) = (p - 1) / μ - (p - 1) * μ := by
        field_simp [ne_of_gt hμ0]
      linarith
    have h3 : (p - 1) / μ * (1 - μ ^ 2) < 1 - μ ^ 2 := by
      have hp1 : (p - 1) / μ < 1 := (div_lt_one hμ0).mpr (by linarith)
      have h1m : 0 < 1 - μ ^ 2 := by
        have : μ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hμ0) hμ_half 2
        linarith
      exact mul_lt_of_lt_one_left h1m hp1
    have h4 : 1 - μ ^ 2 < (2 - p) * (1 + μ) := by
      have hfac : 1 - μ ^ 2 = (1 - μ) * (1 + μ) := by ring
      rw [hfac]
      exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith
  have hd_ψ : ∀ x ∈ Set.Ioc (0 : ℝ) b,
      HasDerivAt ψ (((2 - p) * (1 + μ) - (q - p) * μ * x) / (x * (1 + μ - μ * x))) x := by
    intro x hx
    have hu := hu_pos x hx.2
    have hl : HasDerivAt (fun t : ℝ => 1 + μ - μ * t) (-μ) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul μ).const_sub (1 + μ)
    have h1 := (hl.log (ne_of_gt hu)).const_mul (q - 2)
    have h2 := (Real.hasDerivAt_log (ne_of_gt hx.1)).const_mul (2 - p)
    have hsum := h1.fun_add h2
    have heq : (q - 2) * (-μ / (1 + μ - μ * x)) + (2 - p) * x⁻¹ =
        ((2 - p) * (1 + μ) - (q - p) * μ * x) / (x * (1 + μ - μ * x)) := by
      field_simp [ne_of_gt hx.1, ne_of_gt hu]; ring
    rw [heq] at hsum; exact hsum
  have hψ_mono : StrictMonoOn ψ (Set.Ioc 0 (min x₀ b)) := by
    have hqpμ : 0 < (q - p) * μ := mul_pos (by linarith) hμ0
    have hx0eq : (q - p) * μ * x₀ = (2 - p) * (1 + μ) := by
      dsimp only [x₀]; field_simp [ne_of_gt hqpμ]
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (min x₀ b))
      (fun t ht => (hd_ψ t ⟨ht.1, le_trans ht.2 (min_le_right _ _)⟩).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioc] at ht
        have htb : t ≤ b := le_trans (le_of_lt ht.2) (min_le_right _ _)
        rw [(hd_ψ t ⟨ht.1, htb⟩).deriv]
        have htx : t < x₀ := lt_of_lt_of_le ht.2 (min_le_left _ _)
        have hmul : (q - p) * μ * t < (q - p) * μ * x₀ := mul_lt_mul_of_pos_left htx hqpμ
        exact div_pos (by linarith) (mul_pos ht.1 (hu_pos t htb)))
  have hψ_anti : StrictAntiOn ψ (Set.Icc (min x₀ b) b) := by
    have hqpμ : 0 < (q - p) * μ := mul_pos (by linarith) hμ0
    have hx0eq : (q - p) * μ * x₀ = (2 - p) * (1 + μ) := by
      dsimp only [x₀]; field_simp [ne_of_gt hqpμ]
    have hmin_pos : 0 < min x₀ b := lt_min (by linarith) (by linarith)
    refine strictAntiOn_of_deriv_neg (convex_Icc (min x₀ b) b)
      (fun t ht => (hd_ψ t ⟨lt_of_lt_of_le hmin_pos ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have htpos : 0 < t := lt_trans hmin_pos ht.1
        rw [(hd_ψ t ⟨htpos, le_of_lt ht.2⟩).deriv]
        have htx : x₀ < t := by
          rcases le_total x₀ b with h | h
          · rw [min_eq_left h] at ht; exact ht.1
          · rw [min_eq_right h] at ht; linarith [ht.1, ht.2]
        have hmul : (q - p) * μ * x₀ < (q - p) * μ * t := mul_lt_mul_of_pos_left htx hqpμ
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos htpos (hu_pos t (le_of_lt ht.2))))
  -- Helper: between any two zeros `u < v` of `L` in `[0, b]`, there exists `d ∈ (u, v)` with `ψ d ≥ K`
  have hex_d_between : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ b → L u = 0 → L v = 0 →
      ∃ d ∈ Set.Ioo u v, K ≤ ψ d := by
    intro u v hu0 huv hvb hLu hLv
    set mid := (u + v) / 2
    have hum : u < mid := by dsimp only [mid]; linarith
    have hmv : mid < v := by dsimp only [mid]; linarith
    have hLmid : L mid ≤ 0 := hL_nonpos mid (by linarith) (by linarith)
    obtain ⟨a₁, ha₁, hsa₁⟩ := exists_hasDerivAt_eq_slope L L' hum
      (hL_cont.mono (Set.Icc_subset_Icc hu0 (by linarith)))
      (fun t ht => hd_L t ⟨lt_of_le_of_lt hu0 ht.1, by linarith [ht.2]⟩)
    obtain ⟨b₁, hb₁, hsb₁⟩ := exists_hasDerivAt_eq_slope L L' hmv
      (hL_cont.mono (Set.Icc_subset_Icc (by linarith) hvb))
      (fun t ht => hd_L t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hL'a₁ : L' a₁ ≤ 0 := by rw [hsa₁, hLu, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hLmid (by linarith)
    have hL'b₁ : 0 ≤ L' b₁ := by rw [hsb₁, hLv, zero_sub]; exact div_nonneg (by linarith) (by linarith)
    have hab₁ : a₁ < b₁ := lt_trans ha₁.2 hb₁.1
    have ha₁_pos : 0 < a₁ := lt_of_le_of_lt hu0 ha₁.1
    obtain ⟨d, hd, hsd⟩ := exists_hasDerivAt_eq_slope L' L'' hab₁
      (fun t ht => (hd_L' t ⟨lt_of_lt_of_le ha₁_pos ht.1, le_trans ht.2 (le_trans (le_of_lt hb₁.2) hvb)⟩).continuousAt.continuousWithinAt)
      (fun t ht => hd_L' t ⟨lt_trans ha₁_pos ht.1, le_trans (le_of_lt (lt_trans ht.2 hb₁.2)) hvb⟩)
    have hL''d : 0 ≤ L'' d := by rw [hsd]; exact div_nonneg (by linarith) (by linarith)
    have hd_in : d ∈ Set.Ioo u v := ⟨lt_trans ha₁.1 hd.1, lt_trans hd.2 hb₁.2⟩
    have hd_pos : 0 < d := lt_of_le_of_lt hu0 hd_in.1
    have hd_leb : d ≤ b := le_trans (le_of_lt hd_in.2) hvb
    rw [hL''_fac d ⟨hd_pos, hd_leb⟩] at hL''d
    have hfac : 0 < μ ^ 2 * (q - 1) * d ^ (p - 2) / B := by positivity
    have hexp : Real.exp K ≤ Real.exp (ψ d) := by
      have := nonneg_of_mul_nonneg_right hL''d hfac; linarith
    exact ⟨d, hd_in, Real.exp_le_exp.mp hexp⟩
  -- At most 2 zeros of `L` in `[0, b]`
  have hL_at_most_2 : ∀ z₁ z₂ z₃ : ℝ, 0 ≤ z₁ → z₁ < z₂ → z₂ < z₃ → z₃ ≤ b →
      L z₁ = 0 → L z₂ = 0 → L z₃ = 0 → False := by
    intro z₁ z₂ z₃ hz₁0 h12 h23 hz₃b hL1 hL2 hL3
    obtain ⟨d₁, hd₁, hψd₁⟩ := hex_d_between z₁ z₂ hz₁0 h12 (le_trans (le_of_lt h23) hz₃b) hL1 hL2
    obtain ⟨d₂, hd₂, hψd₂⟩ := hex_d_between z₂ z₃ (by linarith) h23 hz₃b hL2 hL3
    -- For all `x ∈ (d₁, d₂)`, `K < ψ x`, hence `L'' x > 0`
    have hL''_pos_mid : ∀ x ∈ Set.Ioo d₁ d₂, 0 < L'' x := by
      intro x hx
      have hxpos : 0 < x := lt_trans (lt_of_le_of_lt hz₁0 hd₁.1) hx.1
      have hxb : x ≤ b := le_trans (le_of_lt (lt_trans hx.2 hd₂.2)) hz₃b
      have hK_lt_ψ : K < ψ x := by
        rcases le_or_gt x (min x₀ b) with hxm | hxm
        · have h1 := hψ_mono ⟨lt_of_le_of_lt hz₁0 hd₁.1, le_trans (le_of_lt hx.1) hxm⟩ ⟨hxpos, hxm⟩ hx.1
          linarith
        · have h2 := hψ_anti ⟨le_of_lt hxm, hxb⟩
            ⟨le_of_lt (lt_trans hxm hx.2), le_trans (le_of_lt hd₂.2) hz₃b⟩ hx.2
          linarith
      rw [hL''_fac x ⟨hxpos, hxb⟩]
      exact mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr hK_lt_ψ))
    -- `z₂ ∈ (d₁, d₂)` is an interior maximum of `L`, so `L' z₂ = 0`
    have hloc_z₂ : IsLocalMax L z₂ := by
      have hδ : 0 < min z₂ (b - z₂) := lt_min (by linarith) (by linarith)
      filter_upwards [Metric.ball_mem_nhds z₂ hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht0 : 0 ≤ t := by linarith [(abs_lt.mp ht).1, min_le_left z₂ (b - z₂)]
      have htb : t ≤ b := by linarith [(abs_lt.mp ht).2, min_le_right z₂ (b - z₂)]
      rw [hL2]; exact hL_nonpos t ht0 htb
    have hL'z₂ : L' z₂ = 0 := hloc_z₂.hasDerivAt_eq_zero (hd_L z₂ ⟨by linarith, by linarith⟩)
    -- `L'` is strictly increasing on `(d₁, d₂)`, so `L' > 0` on `(z₂, d₂)`, forcing `L > 0`
    have hL'_strict : StrictMonoOn L' (Set.Ioo d₁ d₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo d₁ d₂)
        (fun t ht => (hd_L' t ⟨lt_trans (lt_of_le_of_lt hz₁0 hd₁.1) ht.1,
          le_trans (le_of_lt (lt_trans ht.2 hd₂.2)) hz₃b⟩).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ioo] at ht
          rw [(hd_L' t ⟨lt_trans (lt_of_le_of_lt hz₁0 hd₁.1) ht.1,
            le_trans (le_of_lt (lt_trans ht.2 hd₂.2)) hz₃b⟩).deriv]
          exact hL''_pos_mid t ht)
    set wmid := (z₂ + d₂) / 2
    have hzw : z₂ < wmid := by dsimp only [wmid]; linarith [hd₂.1]
    have hwmid_le : wmid ≤ b := by dsimp only [wmid]; linarith [hd₂.2]
    obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope L L' hzw
      (hL_cont.mono (Set.Icc_subset_Icc (by linarith) hwmid_le))
      (fun t ht => hd_L t ⟨by linarith [ht.1], by linarith [ht.2, hwmid_le]⟩)
    have hL'c : 0 < L' c := by
      rw [← hL'z₂]
      exact hL'_strict ⟨hd₁.2, hd₂.1⟩ ⟨lt_trans hd₁.2 hc.1, lt_trans hc.2 (by dsimp only [wmid]; linarith [hd₂.1])⟩ hc.1
    rw [hsc, hL2, sub_zero] at hL'c
    have hLw_pos : 0 < L wmid := (div_pos_iff_of_pos_right (by linarith)).mp hL'c
    linarith [hL_nonpos wmid (by linarith) hwmid_le]
  -- Show every positive-weight atom `y j` is either `< 1` or `= b`, with at most one value `< 1`
  have hno_interior_upper : ∀ j₂ : Fin 3, 0 < w j₂ → xbar < y j₂ → y j₂ < b → False := by
    intro j₂ hj₂_pos hj₂_gt hj₂_lt
    set y₂ := y j₂
    -- There must be some `j₁` with `w j₁ > 0` and `y j₁ < xbar`
    have hex_j₁ : ∃ j₁ : Fin 3, 0 < w j₁ ∧ y j₁ < xbar := by
      by_contra hall
      push Not at hall
      have hdiff : ∑ j : Fin 3, w j * (y j - xbar) = 0 := by
        have : ∑ j : Fin 3, w j * (y j - xbar) = (∑ j : Fin 3, w j * y j) - xbar * ∑ j : Fin 3, w j := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
        rw [this, hmean, hw1]; dsimp only [xbar]; ring
      have hterm_nn : ∀ j : Fin 3, 0 ≤ w j * (y j - xbar) := fun j => by
        rcases (hw0 j).eq_or_lt with hj0 | hjpos
        · rw [← hj0, zero_mul]
        · exact mul_nonneg (le_of_lt hjpos) (by linarith [hall j hjpos])
      have hj₂_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hdiff j₂ (Finset.mem_univ j₂)
      have : 0 < w j₂ * (y j₂ - xbar) := mul_pos hj₂_pos (by linarith)
      linarith
    obtain ⟨j₁, hj₁_pos, hj₁_lt⟩ := hex_j₁
    set y₁ := y j₁
    have hLy₁ : L y₁ = 0 := hL_support j₁ hj₁_pos
    have hLy₂ : L y₂ = 0 := hL_support j₂ hj₂_pos
    -- Every positive-weight `j` has `y j = y₁` or `y j = y₂` (since `L` has at most 2 zeros)
    have hall_two : ∀ j : Fin 3, 0 < w j → y j = y₁ ∨ y j = y₂ := by
      intro j hj
      by_contra hne
      push Not at hne
      have hLj : L (y j) = 0 := hL_support j hj
      rcases lt_or_gt_of_ne hne.1 with hlt1 | hgt1
      · exact hL_at_most_2 (y j) y₁ y₂ (hy0 j) hlt1 (lt_trans hj₁_lt hj₂_gt) (le_of_lt hj₂_lt) hLj hLy₁ hLy₂
      · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
        · exact hL_at_most_2 y₁ (y j) y₂ (hy0 j₁) hgt1 hlt2 (le_of_lt hj₂_lt) hLy₁ hLj hLy₂
        · exact hL_at_most_2 y₁ y₂ (y j) (hy0 j₁) (lt_trans hj₁_lt hj₂_gt) hgt2 (hyb j) hLy₁ hLy₂ hLj
    -- Prove `L' b < 0`
    obtain ⟨d₁, hd₁, hψd₁⟩ := hex_d_between y₁ y₂ (hy0 j₁) (lt_trans hj₁_lt hj₂_gt) (le_of_lt hj₂_lt) hLy₁ hLy₂
    have hloc_y₂ : IsLocalMax L y₂ := by
      have hδ : 0 < min y₂ (b - y₂) := lt_min (by linarith) (by linarith)
      filter_upwards [Metric.ball_mem_nhds y₂ hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      rw [hLy₂]; exact hL_nonpos t (by linarith [(abs_lt.mp ht).1, min_le_left y₂ (b - y₂)])
        (by linarith [(abs_lt.mp ht).2, min_le_right y₂ (b - y₂)])
    have hy₂_pos : 0 < y₂ := lt_trans hxbar_pos hj₂_gt
    have hL'y₂ : L' y₂ = 0 := hloc_y₂.hasDerivAt_eq_zero (hd_L y₂ ⟨hy₂_pos, le_of_lt hj₂_lt⟩)
    have hψy₂_le : ψ y₂ ≤ K := by
      by_contra hgtK
      push Not at hgtK
      have hL''y₂_pos : 0 < L'' y₂ := by
        rw [hL''_fac y₂ ⟨hy₂_pos, le_of_lt hj₂_lt⟩]
        have hfac : 0 < μ ^ 2 * (q - 1) * y₂ ^ (p - 2) / B :=
          div_pos (mul_pos (mul_pos (sq_pos_of_pos hμ0) (by linarith)) (Real.rpow_pos_of_pos hy₂_pos _)) hB_pos
        exact mul_pos hfac (sub_pos.mpr (Real.exp_lt_exp.mpr hgtK))
      have htend : Filter.Tendsto (slope L' y₂) (nhdsWithin y₂ (Set.Ioi y₂)) (nhds (L'' y₂)) := by
        have h := hasDerivWithinAt_iff_tendsto_slope.mp
          ((hd_L' y₂ ⟨by linarith, le_of_lt hj₂_lt⟩).hasDerivWithinAt (s := Set.Ici y₂))
        have hdiff : Set.Ici y₂ \ {y₂} = Set.Ioi y₂ := by ext x; simp [lt_iff_le_and_ne, ne_comm]
        rwa [hdiff] at h
      have hev : {t : ℝ | 0 < slope L' y₂ t} ∈ nhdsWithin y₂ (Set.Ioi y₂) :=
        htend (lt_mem_nhds hL''y₂_pos)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
      set ε := min (δ / 2) ((b - y₂) / 2)
      have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
      have hL'_pos_on : ∀ t ∈ Set.Ioo y₂ (y₂ + ε), 0 < L' t := by
        intro t ht
        have hdist : t ∈ Metric.ball y₂ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [ht.1])]
          exact lt_of_lt_of_le (by linarith [ht.2]) (le_trans (min_le_left _ _) (by linarith))
        have hs : 0 < slope L' y₂ t := hδ ⟨hdist, ht.1⟩
        rw [slope_def_field, hL'y₂, sub_zero] at hs
        exact (div_pos_iff_of_pos_right (by linarith [ht.1])).mp hs
      obtain ⟨c, hc, hsc⟩ := exists_hasDerivAt_eq_slope L L' (by linarith : y₂ < y₂ + ε)
        (hL_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith [min_le_right (δ / 2) ((b - y₂) / 2)])))
        (fun t ht => hd_L t ⟨by linarith [ht.1], by linarith [ht.2, min_le_right (δ / 2) ((b - y₂) / 2)]⟩)
      have hL'c := hL'_pos_on c hc
      rw [hsc, hLy₂, sub_zero] at hL'c
      have hLpos : 0 < L (y₂ + ε) := (div_pos_iff_of_pos_right (by linarith)).mp hL'c
      linarith [hL_nonpos (y₂ + ε) (by linarith) (by linarith [min_le_right (δ / 2) ((b - y₂) / 2)])]
    -- Since `ψ y₂ ≤ K ≤ ψ d₁` with `d₁ < y₂`, we must have `x₀ < y₂`
    have hx₀_lt_y₂ : x₀ < y₂ := by
      by_contra hle
      push Not at hle
      have hlt := hψ_mono ⟨lt_of_le_of_lt (hy0 j₁) hd₁.1, le_trans (le_of_lt hd₁.2) (le_min hle (le_of_lt hj₂_lt))⟩
        ⟨by linarith, le_min hle (le_of_lt hj₂_lt)⟩ hd₁.2
      linarith
    -- Hence `L'' < 0` on `(y₂, b]`, so `L' b < L' y₂ = 0`
    have hL'_anti : StrictAntiOn L' (Set.Icc y₂ b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc y₂ b)
        (fun t ht => (hd_L' t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hd_L' t ⟨by linarith [ht.1], le_of_lt ht.2⟩).deriv]
          rw [hL''_fac t ⟨by linarith [ht.1], le_of_lt ht.2⟩]
          have hψ_lt : ψ t < ψ y₂ :=
            hψ_anti ⟨le_trans (min_le_left _ _) (le_of_lt hx₀_lt_y₂), le_of_lt hj₂_lt⟩
              ⟨le_trans (min_le_left _ _) (le_of_lt (lt_trans hx₀_lt_y₂ ht.1)), le_of_lt ht.2⟩ ht.1
          have htpos : 0 < t := lt_trans hy₂_pos ht.1
          have hfac : 0 < μ ^ 2 * (q - 1) * t ^ (p - 2) / B :=
            div_pos (mul_pos (mul_pos (sq_pos_of_pos hμ0) (by linarith)) (Real.rpow_pos_of_pos htpos _)) hB_pos
          exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))))
    have hL'b_neg : L' b < 0 := by
      rw [← hL'y₂]; exact hL'_anti ⟨le_rfl, le_of_lt hj₂_lt⟩ ⟨le_of_lt hj₂_lt, le_rfl⟩ hj₂_lt
    -- Perturb `(b, (y₁, y₂), (1 - s, s))` in `Km m`: `b_ε = b - ε`, `s_ε = s + ε / ((m - 1)(y₂ - y₁))`
    set s : ℝ := (xbar - y₁) / (y₂ - y₁)
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hsum_w_eq : ∀ ψf : ℝ → ℝ, ∑ j : Fin 3, w j * ψf (y j) = (1 - s) * ψf y₁ + s * ψf y₂ := by
      intro ψf
      set s₁tot := ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁), w j
      set s₂tot := ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₂), w j
      have hdisj : Disjoint ((Finset.univ : Finset (Fin 3)).filter fun j => y j = y₁)
          ((Finset.univ : Finset (Fin 3)).filter fun j => y j = y₂) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; linarith [h1.symm.trans h2]
      have hsplit_any : ∀ g : ℝ → ℝ, ∑ j : Fin 3, w j * g (y j) = s₁tot * g y₁ + s₂tot * g y₂ := by
        intro g
        have h1 : ∑ j : Fin 3, w j * g (y j) =
            ∑ j ∈ ((Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁)) ∪
                  ((Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₂)), w j * g (y j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
          rcases (hw0 j).eq_or_lt with hj0 | hjpos
          · rw [← hj0, zero_mul]
          · exfalso; apply hj_not
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            rcases hall_two j hjpos with h | h
            · exact Or.inl ⟨Finset.mem_univ j, h⟩
            · exact Or.inr ⟨Finset.mem_univ j, h⟩
        rw [h1, Finset.sum_union hdisj]
        have ha : ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁), w j * g (y j) =
            s₁tot * g y₁ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        have hb' : ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₂), w j * g (y j) =
            s₂tot * g y₂ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [ha, hb']
      have hs12_sum : s₁tot + s₂tot = 1 := by
        have := hsplit_any (fun _ => 1); simp only [mul_one] at this; linarith [hw1]
      have hs12_mean : s₁tot * y₁ + s₂tot * y₂ = xbar := by
        have := hsplit_any id; simp only [id_eq] at this; linarith [hmean]
      have hs2_eq : s₂tot = s := by
        dsimp only [s]
        rw [eq_div_iff (by linarith : y₂ - y₁ ≠ 0)]
        have hs1_sub : s₁tot = 1 - s₂tot := by linarith
        rw [hs1_sub] at hs12_mean
        linarith
      have hs1_eq : s₁tot = 1 - s := by linarith
      rw [hsplit_any ψf, hs1_eq, hs2_eq]
    set δ₀ : ℝ := min (min (b - 1) (b - y₂)) ((1 - s) * ((m : ℝ) - 1) * (y₂ - y₁))
    have hδ₀_pos : 0 < δ₀ :=
      lt_min (lt_min (by linarith) (by linarith))
        (mul_pos (mul_pos (by linarith) hm1pos) (by linarith))
    let yP : Fin 3 → ℝ := ![y₁, y₂, y₂]
    let wP : ℝ → Fin 3 → ℝ := fun ε =>
      ![1 - s - ε / (((m : ℝ) - 1) * (y₂ - y₁)), s + ε / (((m : ℝ) - 1) * (y₂ - y₁)), 0]
    let zP : ℝ → Mix3 := fun ε => (b - ε, yP, wP ε)
    let GP : ℝ → ℝ := fun ε => (1 / q) * Real.log (mixB m μ q (zP ε)) -
      (1 / p) * Real.log (mixC m p (zP ε))
    have hBP_eq : ∀ ε, mixB m μ q (zP ε) =
        (1 / (m : ℝ)) * (1 + μ - μ * (b - ε)) ^ q +
        (((m : ℝ) - 1) / (m : ℝ)) * ((1 - s) * (1 + μ - μ * y₁) ^ q + s * (1 + μ - μ * y₂) ^ q) +
        (ε / ((m : ℝ) * (y₂ - y₁))) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q) := by
      intro ε
      unfold mixB zP; rw [Fin.sum_univ_three]
      simp only [yP, wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hmpos, ne_of_gt hm1pos, show y₂ - y₁ ≠ 0 by linarith]; ring
    have hCP_eq : ∀ ε, mixC m p (zP ε) =
        (1 / (m : ℝ)) * (b - ε) ^ p +
        (((m : ℝ) - 1) / (m : ℝ)) * ((1 - s) * y₁ ^ p + s * y₂ ^ p) +
        (ε / ((m : ℝ) * (y₂ - y₁))) * (y₂ ^ p - y₁ ^ p) := by
      intro ε
      unfold mixC zP; rw [Fin.sum_univ_three]
      simp only [yP, wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hmpos, ne_of_gt hm1pos, show y₂ - y₁ ≠ 0 by linarith]; ring
    have hBP0 : mixB m μ q (zP 0) = B := by
      rw [hBP_eq 0]; dsimp only [B]; unfold mixB; rw [hsum_w_eq (fun x => (1 + μ - μ * x) ^ q)]; ring
    have hCP0 : mixC m p (zP 0) = C := by
      rw [hCP_eq 0]; dsimp only [C]; unfold mixC; rw [hsum_w_eq (fun x => x ^ p)]; ring
    have hd_GP : HasDerivAt GP (-(L' b / (m : ℝ))) 0 := by
      have hlin_u : HasDerivAt (fun ε : ℝ => 1 + μ - μ * (b - ε)) μ 0 := by
        have h : HasDerivAt (fun ε : ℝ => (1 + μ - μ * b) + μ * ε) μ 0 := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul μ).const_add (1 + μ - μ * b)
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by ring)
      have hlin_b : HasDerivAt (fun ε : ℝ => b - ε) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub b
      have hlin_e : HasDerivAt (fun ε : ℝ => ε / ((m : ℝ) * (y₂ - y₁))) (1 / ((m : ℝ) * (y₂ - y₁))) 0 := by
        simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).div_const ((m : ℝ) * (y₂ - y₁))
      have hdB : HasDerivAt (fun ε => mixB m μ q (zP ε))
          ((1 / (m : ℝ)) * (μ * q * (1 + μ - μ * b) ^ (q - 1)) +
            (1 / ((m : ℝ) * (y₂ - y₁))) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q)) 0 := by
        have h := (((hlin_u.rpow_const (p := q) (Or.inl (by simp [ne_of_gt (hu_pos b le_rfl)]))).const_mul (1 / (m : ℝ))).add_const
          ((((m : ℝ) - 1) / (m : ℝ)) * ((1 - s) * (1 + μ - μ * y₁) ^ q + s * (1 + μ - μ * y₂) ^ q))).fun_add
          (hlin_e.mul_const ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q))
        have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => hBP_eq ε)
        simpa only [sub_zero] using h'
      have hdC : HasDerivAt (fun ε => mixC m p (zP ε))
          ((1 / (m : ℝ)) * (-1 * p * b ^ (p - 1)) +
            (1 / ((m : ℝ) * (y₂ - y₁))) * (y₂ ^ p - y₁ ^ p)) 0 := by
        have h := (((hlin_b.rpow_const (p := p) (Or.inl (by simp [show b ≠ 0 by linarith]))).const_mul (1 / (m : ℝ))).add_const
          ((((m : ℝ) - 1) / (m : ℝ)) * ((1 - s) * y₁ ^ p + s * y₂ ^ p))).fun_add
          (hlin_e.mul_const (y₂ ^ p - y₁ ^ p))
        have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => hCP_eq ε)
        simpa only [sub_zero] using h'
      have hsub := ((hdB.log (by rw [hBP0]; exact ne_of_gt hB_pos)).const_mul (1 / q)).fun_sub
        ((hdC.log (by rw [hCP0]; exact ne_of_gt hC_pos)).const_mul (1 / p))
      rw [hBP0, hCP0] at hsub
      have hφ_diff : (φ y₂ - φ y₁) / (y₂ - y₁) = α₁ := by
        have h0 : L y₂ - L y₁ = 0 := by rw [hLy₂, hLy₁, sub_self]
        dsimp only [L] at h0
        rw [div_eq_iff (show y₂ - y₁ ≠ 0 by linarith)]; linarith
      have heq : 1 / q * ((1 / (m : ℝ) * (μ * q * (1 + μ - μ * b) ^ (q - 1)) +
          1 / ((m : ℝ) * (y₂ - y₁)) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q)) / B) -
          1 / p * ((1 / (m : ℝ) * (-1 * p * b ^ (p - 1)) +
          1 / ((m : ℝ) * (y₂ - y₁)) * (y₂ ^ p - y₁ ^ p)) / C) = -(L' b / (m : ℝ)) := by
        have hrew : (1 / q) * ((1 / ((m : ℝ) * (y₂ - y₁))) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q) / B) -
            (1 / p) * ((1 / ((m : ℝ) * (y₂ - y₁))) * (y₂ ^ p - y₁ ^ p) / C) =
            ((φ y₂ - φ y₁) / (y₂ - y₁)) / (m : ℝ) := by
          dsimp only [φ]
          field_simp [ne_of_gt hmpos, show y₂ - y₁ ≠ 0 by linarith, show p ≠ 0 by linarith,
            show q ≠ 0 by linarith, ne_of_gt hB_pos, ne_of_gt hC_pos]; ring
        have htot_eq : 1 / q * ((1 / (m : ℝ) * (μ * q * (1 + μ - μ * b) ^ (q - 1)) +
            1 / ((m : ℝ) * (y₂ - y₁)) * ((1 + μ - μ * y₂) ^ q - (1 + μ - μ * y₁) ^ q)) / B) -
            1 / p * ((1 / (m : ℝ) * (-1 * p * b ^ (p - 1)) +
            1 / ((m : ℝ) * (y₂ - y₁)) * (y₂ ^ p - y₁ ^ p)) / C) =
            ((μ * (1 + μ - μ * b) ^ (q - 1) / B + b ^ (p - 1) / C) / (m : ℝ)) +
            ((φ y₂ - φ y₁) / (y₂ - y₁)) / (m : ℝ) := by
          rw [← hrew]
          field_simp [ne_of_gt hmpos, show y₂ - y₁ ≠ 0 by linarith, show p ≠ 0 by linarith,
            show q ≠ 0 by linarith, ne_of_gt hB_pos, ne_of_gt hC_pos]; ring
        rw [htot_eq, hφ_diff]; dsimp only [L']; ring
      rw [heq] at hsub; exact hsub
    -- `GP ε ≤ GP 0` for `ε ∈ (0, δ₀)`
    have hGP_le : ∀ ε : ℝ, 0 < ε → ε < δ₀ → GP ε ≤ GP 0 := by
      intro ε hε0 hεd
      have hε_b1 : ε < b - 1 := lt_of_lt_of_le hεd (le_trans (min_le_left _ _) (min_le_left _ _))
      have hε_by2 : ε < b - y₂ := lt_of_lt_of_le hεd (le_trans (min_le_left _ _) (min_le_right _ _))
      have hε_s : ε < (1 - s) * ((m : ℝ) - 1) * (y₂ - y₁) := lt_of_lt_of_le hεd (min_le_right _ _)
      have hden_pos : 0 < ((m : ℝ) - 1) * (y₂ - y₁) := mul_pos hm1pos (by linarith)
      have hzP_mem : zP ε ∈ Km m := by
        refine ⟨by dsimp only [zP]; linarith, by dsimp only [zP]; linarith,
          fun j => by
            dsimp only [zP]
            fin_cases j
            · simp [yP, y₁, hy0 j₁]
            · simp [yP, le_of_lt hy₂_pos]
            · simp [yP, le_of_lt hy₂_pos],
          fun j => by
            dsimp only [zP]
            fin_cases j
            · simp [yP]; linarith
            · simp [yP]; linarith
            · simp [yP]; linarith,
          fun j => by
            dsimp only [zP]
            fin_cases j
            · simp only [wP, Fin.zero_eta, Matrix.cons_val_zero]
              have : ε / (((m : ℝ) - 1) * (y₂ - y₁)) ≤ 1 - s :=
                (div_le_iff₀ hden_pos).mpr (by linarith)
              linarith
            · simp only [wP, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
              exact add_nonneg (le_of_lt hs0) (div_nonneg (le_of_lt hε0) (le_of_lt hden_pos))
            · simp [wP],
          by
            dsimp only [zP]; rw [Fin.sum_univ_three]
            simp only [wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring,
          by
            dsimp only [zP]; rw [Fin.sum_univ_three]
            simp only [yP, wP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            dsimp only [s, xbar]
            field_simp [ne_of_gt hm1pos, show y₂ - y₁ ≠ 0 by linarith]; ring⟩
      have hle := hzstar_max hzP_mem
      obtain ⟨hCε, hBε⟩ := one_le_mixC_and_mixB hm hμ0 hμ1 hp hq hzP_mem
      have hBε_pos : 0 < mixB m μ q (zP ε) := by linarith
      have hCε_pos : 0 < mixC m p (zP ε) := by linarith
      have hlog := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hBε_pos _) (Real.rpow_pos_of_pos hCε_pos _)) hle
      unfold mixF at hlog
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hBε_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hCε_pos _)),
        Real.log_rpow hBε_pos, Real.log_rpow hCε_pos,
        Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hB_pos _)) (ne_of_gt (Real.rpow_pos_of_pos hC_pos _)),
        Real.log_rpow hB_pos, Real.log_rpow hC_pos] at hlog
      dsimp only [GP]; rw [hBP0, hCP0]; exact hlog
    have hd_pos : 0 < -(L' b / (m : ℝ)) := neg_pos.mpr (div_neg_of_neg_of_pos hL'b_neg hmpos)
    have htend : Filter.Tendsto (slope GP 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (-(L' b / (m : ℝ)))) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd_GP.hasDerivWithinAt (s := Set.Ici 0))
      have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
      rwa [hdiff] at h
    have hev1 : {ε : ℝ | 0 < slope GP 0 ε} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      htend (lt_mem_nhds hd_pos)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev1
    set ε := min (δ / 2) (δ₀ / 2)
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεd : ε < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hdist : ε ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hslope : 0 < slope GP 0 ε := hδ ⟨hdist, hε0⟩
    rw [slope_def_field, sub_zero] at hslope
    have := hGP_le ε hε0 hεd
    have hdiv : (GP ε - GP 0) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε0)
    linarith
  -- Therefore all positive-weight atoms lie in `{y₁, b}` for a single `y₁ ∈ [0, xbar]`
  have hex_low : ∃ j₁ : Fin 3, 0 < w j₁ ∧ y j₁ ≤ xbar := by
    by_contra hall
    push Not at hall
    have hdiff : ∑ j : Fin 3, w j * (y j - xbar) = 0 := by
      have : ∑ j : Fin 3, w j * (y j - xbar) = (∑ j : Fin 3, w j * y j) - xbar * ∑ j : Fin 3, w j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      rw [this, hmean, hw1]; dsimp only [xbar]; ring
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin 3, 0 < w j0 := by
      by_contra hnone; push Not at hnone
      have : ∑ j : Fin 3, w j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hnone j) (hw0 j)
      linarith [hw1]
    have hpos_sum : 0 < ∑ j : Fin 3, w j * (y j - xbar) :=
      lt_of_lt_of_le (mul_pos hj0 (by linarith [hall j0 hj0]))
        (Finset.single_le_sum (f := fun j => w j * (y j - xbar)) (fun j _ => by
          rcases (hw0 j).eq_or_lt with h0j | hpos
          · rw [← h0j, zero_mul]
          · exact mul_nonneg (le_of_lt hpos) (by linarith [hall j hpos])) (Finset.mem_univ j0))
    linarith
  obtain ⟨j₁, hj₁_pos, hj₁_le⟩ := hex_low
  set y₁ := y j₁
  -- Every positive-weight `j` has `y j = y₁` or `y j = b`
  have hall_y1_b : ∀ j : Fin 3, 0 < w j → y j = y₁ ∨ y j = b := by
    intro j hj
    by_cases hgt : xbar < y j
    · right
      rcases eq_or_lt_of_le (hyb j) with h | h
      · exact h
      · exfalso; exact hno_interior_upper j hj hgt h
    · left
      have hle : y j ≤ xbar := not_lt.mp hgt
      -- On `[0, 1]`, `L'' < 0` strictly since `ψ(x) ≤ ψ(1) = 0 < K`! So `L` has at most 1 zero in `[0, 1]`!
      by_contra hne
      have hLy1 : L y₁ = 0 := hL_support j₁ hj₁_pos
      have hLyj : L (y j) = 0 := hL_support j hj
      have hψ_le0 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ψ t ≤ 0 := fun t ht => by
        have h1 := hψ_mono.monotoneOn ⟨ht.1, le_trans ht.2 (le_min (le_of_lt hx₀_gt1) (le_of_lt hb_gt1))⟩
          ⟨zero_lt_one, le_min (le_of_lt hx₀_gt1) (le_of_lt hb_gt1)⟩ ht.2
        have hψ1 : ψ 1 = 0 := by dsimp only [ψ]; simp
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · obtain ⟨d, hd, hψd⟩ := hex_d_between (y j) y₁ (hy0 j) hlt (le_trans hj₁_le (le_of_lt hxbar_ltb)) hLyj hLy1
        have hd1 : d ≤ 1 := le_trans (le_of_lt hd.2) (le_trans hj₁_le (le_of_lt hxbar_lt1))
        have := hψ_le0 d ⟨lt_of_le_of_lt (hy0 j) hd.1, hd1⟩
        linarith
      · obtain ⟨d, hd, hψd⟩ := hex_d_between y₁ (y j) (hy0 j₁) hgt' (hyb j) hLy1 hLyj
        have hd1 : d ≤ 1 := le_trans (le_of_lt hd.2) (le_trans hle (le_of_lt hxbar_lt1))
        have := hψ_le0 d ⟨lt_of_le_of_lt (hy0 j₁) hd.1, hd1⟩
        linarith
  -- Collapse `ν*` to `w* δ_{y₁} + (1 - w*) δ_b` with `0 < w* ≤ (m - 1) / m`
  set s₁ : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁), w j
  set s₂ : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = b), w j
  have hy1_lt1 : y₁ < 1 := lt_of_le_of_lt hj₁_le hxbar_lt1
  have hdisj : Disjoint ((Finset.univ : Finset (Fin 3)).filter fun j => y j = y₁)
      ((Finset.univ : Finset (Fin 3)).filter fun j => y j = b) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith [h1.symm.trans h2]
  have hsplit_any : ∀ g : ℝ → ℝ, ∑ j : Fin 3, w j * g (y j) = s₁ * g y₁ + s₂ * g b := by
    intro g
    have h1 : ∑ j : Fin 3, w j * g (y j) =
        ∑ j ∈ ((Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁)) ∪
              ((Finset.univ : Finset (Fin 3)).filter (fun j => y j = b)), w j * g (y j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
      rcases (hw0 j).eq_or_lt with hj0 | hjpos
      · rw [← hj0, zero_mul]
      · exfalso; apply hj_not
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases hall_y1_b j hjpos with h | h
        · exact Or.inl ⟨Finset.mem_univ j, h⟩
        · exact Or.inr ⟨Finset.mem_univ j, h⟩
    rw [h1, Finset.sum_union hdisj]
    have ha : ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = y₁), w j * g (y j) = s₁ * g y₁ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    have hb' : ∑ j ∈ (Finset.univ : Finset (Fin 3)).filter (fun j => y j = b), w j * g (y j) = s₂ * g b := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    rw [ha, hb']
  have hs1_pos : 0 < s₁ :=
    lt_of_lt_of_le hj₁_pos (Finset.single_le_sum (fun j _ => hw0 j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, rfl⟩))
  have hs12_sum : s₁ + s₂ = 1 := by
    have := hsplit_any (fun _ => 1); simp only [mul_one] at this; linarith [hw1]
  have hs2_nn : 0 ≤ s₂ := Finset.sum_nonneg fun j _ => hw0 j
  have hs1_le1 : s₁ ≤ 1 := by linarith
  set wstar : ℝ := (((m : ℝ) - 1) / (m : ℝ)) * s₁
  have hwstar_pos : 0 < wstar := mul_pos (by positivity) hs1_pos
  have hwstar_le : wstar ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    dsimp only [wstar]
    exact mul_le_of_le_one_right (by positivity) hs1_le1
  have h1mwstar : 1 - wstar = 1 / (m : ℝ) + (((m : ℝ) - 1) / (m : ℝ)) * s₂ := by
    dsimp only [wstar]; have : s₂ = 1 - s₁ := by linarith
    rw [this]; field_simp [ne_of_gt hmpos]; ring
  have hmean_star : wstar * y₁ + (1 - wstar) * b = 1 := by
    rw [h1mwstar]
    have hms := hsplit_any id; simp only [id_eq] at hms
    rw [hmean] at hms
    have hfac : wstar * y₁ + (1 / (m : ℝ) + ((m : ℝ) - 1) / (m : ℝ) * s₂) * b =
        1 / (m : ℝ) * b + ((m : ℝ) - 1) / (m : ℝ) * (s₁ * y₁ + s₂ * b) := by
      dsimp only [wstar]; ring
    rw [hfac, ← hms]; dsimp only [xbar]; field_simp [ne_of_gt hmpos, ne_of_gt hm1pos]; ring
  have hB_star : B = wstar * (1 + μ - μ * y₁) ^ q + (1 - wstar) * (1 + μ - μ * b) ^ q := by
    dsimp only [B]; unfold mixB; rw [hsplit_any (fun x => (1 + μ - μ * x) ^ q), h1mwstar]
    dsimp only [wstar]; ring
  have hC_star : C = wstar * y₁ ^ p + (1 - wstar) * b ^ p := by
    dsimp only [C]; unfold mixC; rw [hsplit_any (fun x => x ^ p), h1mwstar]
    dsimp only [wstar]; ring
  exact ⟨y₁, wstar, hy0 j₁, hy1_lt1, hb_gt1, hb_ltm, hwstar_pos, hwstar_le, hmean_star,
    hB_star, hC_star, hall_y1_b, rfl⟩

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
