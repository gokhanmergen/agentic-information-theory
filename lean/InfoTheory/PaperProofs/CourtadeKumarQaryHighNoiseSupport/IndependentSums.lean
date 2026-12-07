import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Hypercontractivity

open scoped BigOperators

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

noncomputable def coordSum {q n : ℕ} (b : Fin n → Fin q → ℝ) (x : Fin n → Fin q) :=
  ∑ i, b i (x i)

noncomputable def totalVariance {q n : ℕ} (b : Fin n → Fin q → ℝ) :=
  ∑ i, avg (fun a => (b i a)^2)

private theorem totalVariance_nonneg {q n : ℕ} (b : Fin n → Fin q → ℝ) :
    0 ≤ totalVariance b :=
  Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => sq_nonneg _

private theorem coordSum_cons {q n : ℕ} (b : Fin (n + 1) → Fin q → ℝ)
    (a : Fin q) (x : Fin n → Fin q) :
    coordSum b (Fin.cons a x) = b 0 a + coordSum (fun i => b i.succ) x := by
  simp [coordSum, Fin.sum_univ_succ]

private theorem totalVariance_cons {q n : ℕ} (b : Fin (n + 1) → Fin q → ℝ) :
    totalVariance b = avg (fun a => (b 0 a)^2) + totalVariance (fun i => b i.succ) := by
  simp [totalVariance, Fin.sum_univ_succ]

theorem coordSum_moments {q : ℕ} [Nonempty (Fin q)] :
    ∀ {n : ℕ} (b : Fin n → Fin q → ℝ) (hb : ∀ i, avg (b i) = 0)
      (hbounded : ∀ i a, |b i a| ≤ 1),
    avg (coordSum b) = 0 ∧
      avg (fun x => coordSum b x ^ 2) = totalVariance b ∧
      avg (fun x => coordSum b x ^ 4) ≤ 3 * (totalVariance b)^2 + totalVariance b := by
  intro n
  induction n with
  | zero =>
    intro b _ _
    change avg (fun x => coordSum b x) = 0 ∧ _
    simp [coordSum, totalVariance, avg_const]
  | succ n ih =>
    intro b hb hbounded
    let R := coordSum (fun i : Fin n => b i.succ)
    let V := totalVariance (fun i : Fin n => b i.succ)
    let v := avg (fun a => b 0 a ^ 2)
    obtain ⟨hR₁, hR₂, hR₄⟩ := ih (fun i => b i.succ) (fun i => hb i.succ) (fun i => hbounded i.succ)
    change avg R = 0 at hR₁
    change avg (fun x => (R x)^2) = V at hR₂
    change avg (fun x => (R x)^4) ≤ 3 * V^2 + V at hR₄
    have hv : 0 ≤ v := avg_nonneg fun _ => sq_nonneg _
    have hb0 := hb (0 : Fin (n+1))
    have hV : totalVariance b = v + V := totalVariance_cons b
    have hmean : avg (coordSum b) = 0 := by
      rw [avg_cons]
      simp only [coordSum_cons, ← show R = coordSum (fun i => b i.succ) from rfl, avg_add, avg_const,
        hR₁, add_zero, hb0]
    refine ⟨hmean, ?_, ?_⟩
    · rw [avg_cons, hV]
      simp only [coordSum_cons, ← show R = coordSum (fun i => b i.succ) from rfl,
        show ∀ a x, (b 0 a + R x)^2 = (b 0 a)^2 + (2 * b 0 a) * R x + (R x)^2
          from fun _ _ => by ring, avg_add, avg_const, avg_mul_left, hR₁, hR₂, mul_zero, add_zero,
        avg_add, avg_const]
      rfl
    · rw [avg_cons, hV]
      simp only [coordSum_cons, ← show R = coordSum (fun i => b i.succ) from rfl,
        show ∀ a x, (b 0 a + R x)^4 = (b 0 a)^4 + (4 * (b 0 a)^3) * R x +
          (6 * (b 0 a)^2) * (R x)^2 + (4 * b 0 a) * (R x)^3 + (R x)^4
          from fun _ _ => by ring, avg_add, avg_const, avg_mul_left, hR₁, hR₂, mul_zero, add_zero]
      have h4 : avg (fun a => (b 0 a)^4) ≤ v := by
        apply avg_mono
        intro a
        have hh := pow_le_pow_left₀ (abs_nonneg _) (hbounded 0 a) 2
        simp only [sq_abs, one_pow] at hh
        nlinarith only [mul_nonneg (sq_nonneg (b 0 a)) (sub_nonneg.mpr hh)]
      have hcross (a : Fin q) : 6 * (b 0 a)^2 * V = (6 * V) * (b 0 a)^2 := by ring
      have hodd (a : Fin q) :
          4 * b 0 a * avg (fun x => R x^3) = (4 * avg (fun x => R x^3)) * b 0 a := by ring
      simp only [hcross, hodd, avg_add, avg_mul_left, avg_const, hb0, mul_zero, add_zero]
      change avg (fun a => (b 0 a)^4) + 6 * V * v + avg (fun x => R x^4) ≤ _
      nlinarith only [h4, hR₄, sq_nonneg v]

private noncomputable def prob {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] : ℝ :=
  avg (fun x => if P x then 1 else 0)

private theorem prob_of_le {A : Type*} [Fintype A] {P Q : A → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  apply avg_mono
  intro x
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases hq : Q x <;> simp [hp, hq]

private theorem prob_ge_one_le {A : Type*} [Fintype A] [Nonempty A] (R : A → ℝ)
    (hmean : avg R = 0) (hvar : avg (fun x => R x ^ 2) ≤ 1 / 4) :
    prob (fun x => 1 ≤ R x) ≤ 1 / 5 := by
  have hP : (25 / 16 : ℝ) * prob (fun x => 1 ≤ R x) ≤ avg (fun x => (R x + 1 / 4)^2) := by
    rw [prob, ← avg_mul_left]
    apply avg_mono
    intro x
    by_cases h : 1 ≤ R x
    · simp only [h, ite_true, mul_one]
      nlinarith only [mul_nonneg (show 0 ≤ R x - 1 by linarith)
        (show 0 ≤ R x + 3 / 2 by linarith)]
    · simp only [h, ite_false, mul_zero]
      positivity
  have hR : avg (fun x => (R x + 1 / 4)^2) ≤ 5 / 16 := by
    simp_rw [show ∀ x, (R x + 1 / 4)^2 = (R x)^2 + (1 / 2) * R x + 1 / 16
      from fun _ => by ring, avg_add, avg_mul_left, hmean, mul_zero, add_zero, avg_const]
    linarith
  linarith

private noncomputable def excess (u : ℝ) : ℝ := (u + 1)^2 * max (u - 5) 0

private theorem excess_after_crossing {A : Type*} [Fintype A] [Nonempty A]
    {a : ℝ} (ha : a ≤ 6) (R : A → ℝ) (hvar : avg (fun x => R x^2) ≤ 1/4)
    (h4 : avg (fun x => R x^4) ≤ 1/2) :
    avg (fun x => excess (a + R x)) ≤ 100 := by
  have hpoint (x : A) : excess (a + R x) ≤ 81 + 47 * (R x)^2 + (R x)^4 := by
    unfold excess
    by_cases hx : a + R x ≤ 5
    · rw [max_eq_right (sub_nonpos.mpr hx), mul_zero]
      positivity
    · have hx' : 5 < a + R x := lt_of_not_ge hx
      have hR := le_abs_self (R x)
      have hle : a + R x + 1 ≤ 7 + |R x| := by linarith
      have hle' : a + R x - 5 ≤ 1 + |R x| := by linarith
      have hU := abs_nonneg (R x)
      rw [max_eq_left (sub_nonneg.mpr hx'.le)]
      have hh := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ a + R x + 1) hle 2)
        hle' (by linarith) (by positivity)
      have hpoly : (7 + |R x|)^2 * (1 + |R x|) ≤
          81 + 47 * |R x|^2 + |R x|^4 := by
        nlinarith only [sq_nonneg (|R x| - 1), sq_nonneg (|R x|^2 - |R x|), pow_nonneg hU 4]
      refine hh.trans (hpoly.trans_eq ?_)
      rw [show |R x|^4 = (|R x|^2)^2 by ring, sq_abs, ← pow_mul]
  have h := avg_mono hpoint
  simp_rw [avg_add, avg_const, avg_mul_left] at h
  linarith only [h, hvar, h4]

private theorem prob_below_four {A : Type*} [Fintype A] [Nonempty A]
    {a : ℝ} (ha : 5 < a) (R : A → ℝ) (hm : avg R = 0)
    (hv : avg (fun x => R x^2) ≤ 1/4) : 4 / 5 ≤ prob (fun x => 4 < a + R x) := by
  have hmean : avg (fun x => -R x) = 0 := by
    rw [show (fun x => -R x) = (fun x => (-1 : ℝ) * R x) from funext fun _ => by ring,
      avg_mul_left, hm, mul_zero]
  have hR := prob_ge_one_le (fun x => -R x) hmean (by simpa only [neg_sq] using hv)
  have hbad : prob (fun x => a + R x ≤ 4) ≤ prob (fun x => 1 ≤ -R x) :=
    prob_of_le (fun x hx => by linarith)
  have hsum : prob (fun x => a + R x ≤ 4) + prob (fun x => 4 < a + R x) = 1 := by
    rw [prob, prob, ← avg_add]
    have hh (x : A) : ((if a + R x ≤ 4 then 1 else 0) : ℝ) +
        (if 4 < a + R x then 1 else 0) = 1 := by
      by_cases h : a + R x ≤ 4 <;> simp [h, not_lt.mpr, lt_of_not_ge]
    simp_rw [hh, avg_const]
  linarith only [hR, hbad, hsum]

/-- Finite first-crossing comparison at level five, expressed by existence
of the crossing probability. At a crossing the overshoot is at most one. -/
private theorem excess_crossing {q : ℕ} [Nonempty (Fin q)] :
    ∀ {n : ℕ} (b : Fin n → Fin q → ℝ) (hb : ∀ i, avg (b i) = 0)
      (hbounded : ∀ i a, |b i a| ≤ 1) (hvariance : totalVariance b ≤ 1 / 4)
      (a : ℝ) (ha : a ≤ 5), ∃ c : ℝ, 0 ≤ c ∧
        avg (fun x => excess (a + coordSum b x)) ≤ 100 * c ∧
        4 / 5 * c ≤ prob (fun x => 4 < a + coordSum b x) := by
  intro n
  induction n with
  | zero =>
    intro b _ _ _ a ha
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp [coordSum, excess, max_eq_right (sub_nonpos.mpr ha), avg_const]
    · simp only [mul_zero, prob]
      exact avg_nonneg fun _ => by split_ifs <;> norm_num
  | succ n ih =>
    intro b hb hbounded hv a ha
    let R := coordSum (fun i : Fin n => b i.succ)
    let V := totalVariance (fun i : Fin n => b i.succ)
    have hv' : V ≤ 1 / 4 := by
      rw [totalVariance_cons b] at hv
      have hh : 0 ≤ avg (fun x => (b 0 x)^2) := avg_nonneg fun _ => sq_nonneg _
      exact (le_add_of_nonneg_left hh).trans hv
    obtain ⟨hm₁, hm₂, hm₄⟩ := coordSum_moments (fun i : Fin n => b i.succ)
      (fun i => hb i.succ) (fun i => hbounded i.succ)
    change avg R = 0 at hm₁
    change avg (fun x => (R x)^2) = V at hm₂
    change avg (fun x => (R x)^4) ≤ 3 * V^2 + V at hm₄
    have hV : 0 ≤ V := totalVariance_nonneg _
    have hV4 : 3 * V^2 + V ≤ 1 / 2 := by
      have h := pow_le_pow_left₀ hV hv' 2
      linarith
    have hexists (u : Fin q) : ∃ c : ℝ, 0 ≤ c ∧
        avg (fun x => excess ((a + b 0 u) + R x)) ≤ 100 * c ∧
        4 / 5 * c ≤ prob (fun x => 4 < (a + b 0 u) + R x) := by
      by_cases h : a + b 0 u ≤ 5
      · exact ih _ (fun i => hb i.succ) (fun i => hbounded i.succ) hv' _ h
      · refine ⟨1, zero_le_one, ?_, ?_⟩
        · rw [mul_one]
          have hle : a + b 0 u ≤ 6 := by
            linarith only [ha, (le_abs_self (b 0 u)).trans (hbounded 0 u)]
          exact excess_after_crossing hle R (hm₂ ▸ hv') (hm₄.trans hV4)
        · simpa only [mul_one] using prob_below_four (lt_of_not_ge h) R hm₁ (hm₂ ▸ hv')
    classical
    choose c hc hc₁ hc₂ using hexists
    refine ⟨avg c, avg_nonneg hc, ?_, ?_⟩
    · rw [avg_cons, ← avg_mul_left]
      apply avg_mono
      intro u
      simpa only [coordSum_cons, ← add_assoc, ← show R = coordSum (fun i => b i.succ) from rfl]
        using hc₁ u
    · rw [prob, avg_cons, ← avg_mul_left]
      apply avg_mono
      intro u
      simpa only [prob, coordSum_cons, ← add_assoc,
        ← show R = coordSum (fun i => b i.succ) from rfl] using hc₂ u

/-- Third moment of the residual from a bounded variable to a sum of centered,
independent, bounded one-coordinate terms. -/
theorem residual_third_moment {q n : ℕ} [Nonempty (Fin q)]
    (b : Fin n → Fin q → ℝ) (hb : ∀ i, avg (b i) = 0)
    (hbnd : ∀ i a, |b i a| ≤ 1) (hv : totalVariance b ≤ 1 / 4)
    (W : (Fin n → Fin q) → ℝ) (hW : ∀ x, |W x| ≤ 1) :
    avg (fun x => |W x - coordSum b x|^3) ≤ 20 * avg (fun x => (W x - coordSum b x)^2) := by
  let S := coordSum b
  let J := fun x => W x - S x
  have hans (x : Fin n → Fin q) : coordSum (fun i a => -b i a) x = -S x := by
    simp [coordSum, S, Finset.sum_neg_distrib]
  have hbneg (i : Fin n) : avg (fun a => -b i a) = 0 := by
    rw [show (fun x => -b i x) = (fun x => (-1 : ℝ) * b i x) from funext fun _ => by ring,
      avg_mul_left, hb, mul_zero]
  have hbndneg (i : Fin n) (a : Fin q) : |-b i a| ≤ 1 := by simpa using hbnd i a
  have hvneg : totalVariance (fun i a => -b i a) ≤ 1 / 4 := by simpa [totalVariance] using hv
  obtain ⟨c, _, hc₁, hc₂⟩ := excess_crossing b hb hbnd hv 0 (by norm_num)
  obtain ⟨d, _, hd₁, hd₂⟩ :=
    excess_crossing (fun i a => -b i a) hbneg hbndneg hvneg 0 (by norm_num)
  simp only [zero_add, hans] at hc₁ hc₂ hd₁ hd₂
  have hpoint (x : Fin n → Fin q) : |J x|^3 ≤
      6 * (J x)^2 + excess (S x) + excess (-S x) := by
    have habs : |J x| ≤ 1 + |S x| := by
      dsimp [J]
      exact (abs_sub _ _).trans (add_le_add_left (hW x) _)
    have hnon (y : ℝ) : 0 ≤ excess y := mul_nonneg (sq_nonneg _) (le_max_right _ _)
    by_cases hsmall : |J x| ≤ 6
    · nlinarith only [mul_nonneg (sq_nonneg |J x|) (sub_nonneg.mpr hsmall),
        sq_abs (J x), hnon (S x), hnon (-S x)]
    have hS' : 5 < |S x| := by linarith [lt_of_not_ge hsmall]
    have hE : excess (S x) + excess (-S x) = (|S x| + 1)^2 * (|S x| - 5) := by
      rcases le_or_gt 0 (S x) with h | h
      · rw [abs_of_nonneg h] at hS' ⊢
        simp only [excess, max_eq_left (by linarith : 0 ≤ S x - 5),
          max_eq_right (by linarith : -S x - 5 ≤ 0), mul_zero, add_zero]
      · rw [abs_of_neg h] at hS' ⊢
        simp only [excess, max_eq_left (by linarith : 0 ≤ -S x - 5),
          max_eq_right (by linarith : S x - 5 ≤ 0), mul_zero, zero_add]
    rw [add_assoc, hE]
    have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) habs 2)
      (show |J x| - 6 ≤ |S x| - 5 by linarith) (by linarith [lt_of_not_ge hsmall])
      (sq_nonneg (1 + |S x|))
    calc
      |J x|^3 = 6 * (J x)^2 + |J x|^2 * (|J x| - 6) := by rw [← sq_abs (J x)]; ring
      _ ≤ _ := by rw [add_comm (|S x|) 1]; exact add_le_add_right hh _
  have htail : 9 * (prob (fun x => 4 < S x) + prob (fun x => 4 < -S x)) ≤
      avg (fun x => (J x)^2) := by
    rw [prob, prob, ← avg_add, ← avg_mul_left]
    apply avg_mono
    intro x
    have hw := abs_le.mp (hW x)
    by_cases h : 4 < S x
    · have hn : ¬ 4 < -S x := by linarith
      simp only [h, hn, ite_true, ite_false, add_zero, mul_one]
      dsimp [J]
      nlinarith only [mul_nonneg (show 0 ≤ S x - W x - 3 by linarith)
        (show 0 ≤ S x - W x + 3 by linarith)]
    · by_cases hn : 4 < -S x
      · simp only [h, hn, ite_true, ite_false, zero_add, mul_one]
        dsimp [J]
        nlinarith only [mul_nonneg (show 0 ≤ W x - S x - 3 by linarith)
          (show 0 ≤ W x - S x + 3 by linarith)]
      · simp [h, hn, sq_nonneg]
  have h := avg_mono hpoint
  simp_rw [avg_add, avg_mul_left] at h
  have hj : 0 ≤ avg (fun x => (J x)^2) := avg_nonneg fun _ => sq_nonneg _
  change avg (fun x => |J x|^3) ≤ 20 * avg (fun x => (J x)^2)
  linarith only [h, htail, hc₁, hc₂, hd₁, hd₂, hj]

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
