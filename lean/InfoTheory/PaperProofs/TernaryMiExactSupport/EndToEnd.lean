import InfoTheory.PaperProofs.TernaryMiExactSupport.Certificate
import InfoTheory.PaperProofs.SquareMiExactSupport.EndToEnd

/-!
# Exact MI modulus at `d = 3` on `[0, 1/7]`: end to end

Data processing to `X·1{X=Y}` (`mi_lower`, reused from the square case) plus the coupled
three-letter certificate `ternary_vector_bound` give, for diagonal `P` on `[3]×[3]`,
`I(P) - I(Q) ≤ 2h(ε) - ε` bits whenever `TV(P,Q) ≤ ε ≤ 1/7` (`ternary_mi_upper`).  With
the attainment theorem and the 2-block family this is `miModulus 3 ε = 2h(ε) - ε`
(`ternary_mi_modulus`).
-/

open scoped BigOperators
open Real InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
  InfoTheory.PaperProofs.BinaryMiExactModuli InfoTheory.PaperProofs.SquareMiExact

namespace InfoTheory.PaperProofs.TernaryMiExact

/-- Monotonicity of `2h(δ) - δ log 2` (nats) on `[0, 1/7]`. -/
theorem ternary_mono {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε7 : ε ≤ 1 / 7) :
    2 * (negMulLog δ + negMulLog (1 - δ)) - δ * log 2 ≤
      2 * (negMulLog ε + negMulLog (1 - ε)) - ε * log 2 := by
  rcases (hδ.trans hδε).eq_or_lt with hε0 | hεp
  · have hδ0 : δ = 0 := by linarith
    subst hδ0; rw [← hε0]
  have h1 : 0 < 1 - ε := by linarith
  have g1 := gibbs hδ hεp
  have g2 := gibbs (by linarith : 0 ≤ 1 - δ) h1
  have hlog : 2 * log ε + log 2 ≤ 2 * log (1 - ε) := by
    have hle : 2 * ε ^ 2 ≤ (1 - ε) ^ 2 := by nlinarith
    have := log_le_log (by positivity) hle
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at this
    push_cast at this
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ ε - δ)
  unfold negMulLog at *
  nlinarith

theorem ternary_mi_upper {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / 7) (P Q : ProbDist (Fin 3 × Fin 3))
    (hdiag : ∀ x t, x ≠ t → P.pmf (x, t) = 0) (htv : tvDistance P Q ≤ ε) :
    mutualInfo P - mutualInfo Q ≤ 2 * binaryEntropy ε - ε := by
  have hlog : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have hεk1 : ε < 1 := by linarith
  -- target in nats
  have htarget : log 2 * (2 * binaryEntropy ε - ε) =
      2 * (negMulLog ε + negMulLog (1 - ε)) - ε * log 2 := by
    unfold binaryEntropy
    rw [negPLogP_eq h0, negPLogP_eq (by linarith)]
    field_simp
  suffices hn : log 2 * (mutualInfo P - mutualInfo Q) ≤
      2 * (negMulLog ε + negMulLog (1 - ε)) - ε * log 2 by
    rw [← htarget] at hn
    exact le_of_mul_le_mul_left hn hlog
  set δ := tvDistance P Q with hδdef
  have hδ0 : 0 ≤ δ := by
    rw [hδdef]; unfold tvDistance
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rcases hδ0.eq_or_lt with hδz | hδp
  · have hPQ : P = Q := (tvDistance_eq_zero_iff P Q).mp hδz.symm
    subst hPQ
    have := ternary_mono le_rfl h0 h1
    simp only [sub_self, mul_zero]
    have e : (0 : ℝ) = 2 * (negMulLog 0 + negMulLog (1 - 0)) - 0 * log 2 := by
      simp
    linarith
  -- the decomposition
  set p : Fin 3 → ℝ := fun i => P.pmf (i, i)
  set t : Fin 3 → ℝ := fun i => Q.pmf (i, i)
  set c : Fin 3 → ℝ := fun i => min (p i) (t i)
  set a : Fin 3 → ℝ := fun i => p i - c i
  set b : Fin 3 → ℝ := fun i => t i - c i
  set ρ : Fin 3 → ℝ := fun i => √(Q.fst.pmf i * Q.snd.pmf i)
  set ω : ℝ := 1 - ∑ i, t i
  have hqx : ∀ i, t i ≤ Q.fst.pmf i := fun i =>
    Finset.single_le_sum (f := fun y => Q.pmf (i, y)) (fun y _ => Q.nonneg (i, y))
      (Finset.mem_univ i)
  have hqy : ∀ i, t i ≤ Q.snd.pmf i := fun i =>
    Finset.single_le_sum (f := fun x => Q.pmf (x, i)) (fun x _ => Q.nonneg (x, i))
      (Finset.mem_univ i)
  have hpsum : ∑ i, p i = 1 := by
    have := sum_diag_split P.pmf
    rw [P.sum_one] at this
    have hz : ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2),
        P.pmf q = 0 := Finset.sum_eq_zero fun q hq => by
      rw [Finset.mem_filter] at hq
      exact hdiag q.1 q.2 hq.2
    linarith
  have hcsum : ∑ i, c i = 1 - δ := by
    have := tvDistance_eq_one_sub_sum_min P Q
    rw [sum_diag_split (fun q => min (P.pmf q) (Q.pmf q))] at this
    have hz : ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2),
        min (P.pmf q) (Q.pmf q) = 0 := Finset.sum_eq_zero fun q hq => by
      rw [Finset.mem_filter] at hq
      have : P.pmf q = 0 := hdiag q.1 q.2 hq.2
      rw [this]; exact min_eq_left (Q.nonneg q)
    rw [hz, add_zero] at this
    rw [← hδdef] at this
    change ∑ i, min (P.pmf (i, i)) (Q.pmf (i, i)) = 1 - δ
    linarith
  have htsum_le : ∑ i, t i ≤ 1 := by
    have := sum_diag_split Q.pmf
    rw [Q.sum_one] at this
    have : 0 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2),
        Q.pmf q := Finset.sum_nonneg fun q _ => Q.nonneg q
    linarith
  -- off-diagonal product mass equals 1 - R and is positive when ω > 0
  have hprod1 : ∑ q : Fin 3 × Fin 3, Q.fst.pmf q.1 * Q.snd.pmf q.2 = 1 :=
    (Q.fst.prod Q.snd).sum_one
  have hρsq : ∀ i, ρ i ^ 2 = Q.fst.pmf i * Q.snd.pmf i := fun i =>
    sq_sqrt (mul_nonneg (Q.fst.nonneg i) (Q.snd.nonneg i))
  have hRoff : 1 - ∑ i, ρ i ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2),
        Q.fst.pmf q.1 * Q.snd.pmf q.2 := by
    have := sum_diag_split (fun q : Fin 3 × Fin 3 => Q.fst.pmf q.1 * Q.snd.pmf q.2)
    rw [hprod1] at this
    simp only [hρsq]
    linarith
  have hR : ∑ i, ρ i ^ 2 ≤ 1 := by
    have : 0 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2),
        Q.fst.pmf q.1 * Q.snd.pmf q.2 :=
      Finset.sum_nonneg fun q _ => mul_nonneg (Q.fst.nonneg _) (Q.snd.nonneg _)
    linarith
  have hRω : 0 < ω → ∑ i, ρ i ^ 2 < 1 := by
    intro hω
    have hoff := sum_diag_split Q.pmf
    rw [Q.sum_one] at hoff
    have hpos : 0 < ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2),
        Q.pmf q := by
      change 0 < 1 - ∑ i, Q.pmf (i, i) at hω
      linarith
    obtain ⟨q, hq, hqpos⟩ : ∃ q ∈ Finset.univ.filter
        (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2), (0 : ℝ) < Q.pmf q := by
      by_contra hne
      push Not at hne
      have := Finset.sum_nonpos hne
      linarith
    have hx : 0 < Q.fst.pmf q.1 := lt_of_lt_of_le hqpos
      (Finset.single_le_sum (f := fun y => Q.pmf (q.1, y)) (fun y _ => Q.nonneg (q.1, y))
        (Finset.mem_univ q.2))
    have hy : 0 < Q.snd.pmf q.2 := lt_of_lt_of_le hqpos
      (Finset.single_le_sum (f := fun x => Q.pmf (x, q.2)) (fun x _ => Q.nonneg (x, q.2))
        (Finset.mem_univ q.1))
    have : 0 < ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 => q.1 ≠ q.2),
        Q.fst.pmf q.1 * Q.snd.pmf q.2 :=
      lt_of_lt_of_le (mul_pos hx hy)
        (Finset.single_le_sum (f := fun q : Fin 3 × Fin 3 =>
          Q.fst.pmf q.1 * Q.snd.pmf q.2)
          (fun q _ => mul_nonneg (Q.fst.nonneg _) (Q.snd.nonneg _)) hq)
    linarith
  have hρsum : ∑ i, ρ i ≤ 1 := by
    have hle : ∀ i, ρ i ≤ (Q.fst.pmf i + Q.snd.pmf i) / 2 := by
      intro i
      apply sqrt_le_iff.mpr
      refine ⟨by linarith [Q.fst.nonneg i, Q.snd.nonneg i], ?_⟩
      nlinarith [sq_nonneg (Q.fst.pmf i - Q.snd.pmf i)]
    calc ∑ i, ρ i ≤ ∑ i, (Q.fst.pmf i + Q.snd.pmf i) / 2 := Finset.sum_le_sum fun i _ => hle i
      _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Q.fst.sum_one, Q.snd.sum_one]; norm_num
  have hvec := ternary_vector_bound hδp (le_trans htv h1) c a b ρ
    (fun i => le_min (P.nonneg _) (Q.nonneg _))
    (fun i => sub_nonneg.mpr (min_le_left _ _)) (fun i => sub_nonneg.mpr (min_le_right _ _))
    (fun i => sqrt_nonneg _)
    (fun i => by
      rcases le_total (p i) (t i) with h | h
      · left; simp only [a, c, min_eq_left h, sub_self]
      · right; simp only [b, c, min_eq_right h, sub_self])
    (fun i hi => by
      have ht : 0 < t i := by simpa [c, b] using hi
      exact sqrt_pos.mpr (mul_pos (lt_of_lt_of_le ht (hqx i)) (lt_of_lt_of_le ht (hqy i))))
    hcsum (by simp only [a, Finset.sum_sub_distrib]; rw [hpsum, hcsum]; ring)
    (by simp only [b, Finset.sum_sub_distrib]; rw [hcsum]; ring)
    (by linarith) hρsum hRω hR
  have hca : ∀ i, c i + a i = p i := fun i => by simp only [a]; ring
  have hcb : ∀ i, c i + b i = t i := fun i => by simp only [b]; ring
  simp only [hca, hcb] at hvec
  have hP := mi_diag P hdiag
  have hQ := mi_lower Q
  have hmono := ternary_mono hδp.le htv h1
  rw [mul_sub]
  change _ ≤ _ at hQ
  have e1 : log 2 * mutualInfo P = ∑ i, negMulLog (p i) := hP
  linarith


/-- **Exact MI modulus at `d = 3` on `[0, 1/7]`.**  `M₃(ε) = 2h(ε) - ε` bits. -/
theorem ternary_mi_modulus {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 7) :
    miModulus 3 ε = 2 * binaryEntropy ε - ε := by
  apply le_antisymm
  · obtain ⟨P, Q, ht, hd, hI⟩ := mi_modulus_attained (d := 3) (by norm_num) h0
    rw [← hI]
    exact ternary_mi_upper h0 h1 P Q hd ht
  · obtain ⟨P, Q, hcard, ht, hI⟩ :=
      theorem2_block (k := 2) (m := 1) le_rfl le_rfl h0 (by linarith)
    have hval : ε * log2 ((((2 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = -ε := by
      unfold log2
      have : (((2 : ℕ) : ℝ) - 1) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [this, log_inv]
      have hlog : (0 : ℝ) < log 2 := log_pos (by norm_num)
      field_simp
    rw [hval, ← sub_eq_add_neg] at hI
    rw [← hI]
    refine (le_abs_self _).trans (le_miModulus (by norm_num) ?_)
    exact ⟨_, _, inferInstance, inferInstance, P, Q, by rw [min_self, hcard], ht.le, rfl⟩

end InfoTheory.PaperProofs.TernaryMiExact
