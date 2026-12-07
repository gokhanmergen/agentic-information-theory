import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Credits

/-! Arithmetic sign checks on the coefficients of the analytic Shannon certificate. -/

namespace InfoTheory.PaperProofs.CodedCachingAnalyticT1

private theorem half_pow_antitone {i j : ℕ} (h : i ≤ j) :
    (1/2 : ℝ)^j ≤ (1/2)^i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [pow_succ]
    have hn : 0 ≤ (1/2 : ℝ)^j := by positivity
    linarith

private theorem half_pow_quadratic (b : ℕ) (hb : 5 ≤ b) :
    (b : ℝ)*(b+1)*(1/2 : ℝ)^(b-1) ≤ 2 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have hb₀ : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    have hp : 0 ≤ (1/2 : ℝ)^(b-1) := by positivity
    have h := mul_le_mul_of_nonneg_right (show (b+1 : ℝ)*(b+2) ≤ 2*b*(b+1) by
      nlinarith [mul_nonneg (show 0 ≤ (b : ℝ)+1 by positivity) (sub_nonneg.mpr hb₀)]) hp
    push_cast
    have hpw : (1/2 : ℝ)^b = (1/2)^(b-1)*(1/2) := by
      calc
        _ = (1/2 : ℝ)^(b-1+1) := by congr 1; omega
        _ = _ := pow_succ ..
    rw [hpw]
    nlinarith only [h, ih]

private theorem rawCredit_increment (N u : ℕ) :
    rawCredit N (u+1) - rawCredit N u =
      (u+1 : ℝ)*((1/2 : ℝ)^(u+1)*((N : ℝ)-u+3)-2) := by
  simp only [rawCredit, Nat.cast_add, Nat.cast_one, pow_succ (1/2 : ℝ) u]
  ring

private theorem totalCredit_nonneg_sub (N b u : ℕ) (hb : 5 ≤ b) (hN : b+2 < N)
    (hu : 1 ≤ u) (hub : u ≤ b) (he : edge N b ≤ 0) (hstart : delta N b ≤ rawCredit N 1) :
    delta N b ≤ totalCredit N b u := by
  have hlast : delta N b ≤ totalCredit N b b := by
    have h := totalCredit_end N b (by omega)
    nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (b : ℝ)+1 by positivity) he]
  rcases hub.eq_or_lt with rfl | hub
  · exact hlast
  · simp only [totalCredit, ite_eq_right hub.ne]
    have hbefore : totalCredit N b b ≤ rawCredit N (b-1) := by
      have hβ : beta (b+1) ≤ (1 : ℝ)/2 := by
        unfold beta
        simpa using half_pow_antitone (show 1 ≤ b+1-2 by omega)
      have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (b : ℝ) by positivity)
        (show -2+3*beta (b+1) ≤ 0 by linarith)
      simp only [totalCredit, eq_self, ite_true]
      linarith
    let step (i : ℕ) := (1/2 : ℝ)^(i+1)*((N : ℝ)-i+3)-2
    have decrease {i j : ℕ} (hij : i ≤ j) (hj : j ≤ b) : step j ≤ step i := by
      have hn : (j : ℝ) ≤ N := by exact_mod_cast (show j ≤ N by omega)
      have hi : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hpow := half_pow_antitone (show i+1 ≤ j+1 by omega)
      unfold step
      apply sub_le_sub_right
      exact mul_le_mul hpow (by linarith) (by linarith) (by positivity)
    by_cases hp : ∀ j, 1 ≤ j → j < u → 0 ≤ step j
    · refine hstart.trans ?_
      induction u, hu using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have h := ih (by omega) (by omega) (fun i hi hj' => hp i hi (by omega))
        have hd := rawCredit_increment N j
        have hs := mul_nonneg (show 0 ≤ (j : ℝ)+1 by positivity) (hp j hj (by omega))
        change 0 ≤ (j+1 : ℝ)*((1/2 : ℝ)^(j+1)*((N : ℝ)-j+3)-2) at hs
        linarith
    · push Not at hp
      obtain ⟨j, hj, hju, hneg⟩ := hp
      refine (hlast.trans hbefore).trans ?_
      have hm : ∀ t, u ≤ t → t ≤ b-1 → rawCredit N t ≤ rawCredit N u := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => intro _; rfl
        | succ t ht ih =>
          intro ht'
          have h := rawCredit_increment N t
          have hs := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (t : ℝ)+1 by positivity)
            ((decrease (show j ≤ t by omega) (show t ≤ b by omega)).trans hneg.le)
          change (t+1 : ℝ)*((1/2 : ℝ)^(t+1)*((N : ℝ)-t+3)-2) ≤ 0 at hs
          linarith [ih (by omega)]
      exact hm (b-1) (by omega) le_rfl

theorem creditSigns_general {N b : ℕ} (hb : 5 ≤ b)
    (hNl : (b+1 : ℝ)^2 ≤ 2*N) (hNu : (N : ℝ) ≤ (b+2 : ℝ)*(b+1)/2) :
    b+2 < N ∧ CreditSigns N b := by
  have hbR : (5 : ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (b : ℝ)+2 < N := by nlinarith [sq_nonneg ((b : ℝ)-5)]
  have hn : b+2 < N := by exact_mod_cast hnR
  have hN3 : 3*(b+1 : ℝ) ≤ N := by
    nlinarith [mul_nonneg (show 0 ≤ (b : ℝ)-5 by linarith) (show 0 ≤ (b : ℝ)+1 by positivity)]
  have hpow := half_pow_quadratic b hb
  have hβ : beta (b+1) = (1/2 : ℝ)^(b-1) := by
    unfold beta
    congr 1
  have hβ₀ : 0 ≤ beta (b+1) := by rw [hβ]; positivity
  rw [← hβ] at hpow
  have hbβ : (b+2 : ℝ)*beta (b+1) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right
      (show 2*(b+2 : ℝ) ≤ (b : ℝ)*(b+1) by nlinarith [sq_nonneg ((b : ℝ)-5)]) hβ₀
    linarith
  have hd : 0 ≤ delta N b := by unfold delta; nlinarith only [hNl, hbβ]
  have he : edge N b ≤ 0 := by
    have h := mul_le_mul_of_nonneg_right
      (show (N : ℝ)-b-1 ≤ (b : ℝ)*(b+1)/2 by nlinarith only [hNu]) hβ₀
    unfold edge
    nlinarith only [h, hpow]
  have hstart : delta N b ≤ rawCredit N 1 := by
    rw [rawCredit_one, delta]
    nlinarith only [hNu, mul_nonneg (show 0 ≤ (b : ℝ)+2 by positivity) hβ₀,
      sq_nonneg ((b : ℝ)-5), hbR]
  refine ⟨hn, hd, he, ?_, ?_⟩
  · intro u hu hub
    exact div_nonneg (sub_nonneg.mpr (totalCredit_nonneg_sub N b u hb hn hu hub he hstart))
      (Nat.cast_nonneg u)
  · intro u hu hub
    have hprev : u-1 ≠ b := by omega
    have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
    have hu₀ : (0 : ℝ) < u := by linarith
    have hp : (u : ℝ)-1 ≠ 0 := by linarith
    have hcancel : ((u : ℝ)-1)/u * credit N b (u-1) =
        (rawCredit N (u-1) - delta N b)/u := by
      simp only [credit, totalCredit, ite_eq_right hprev,
        Nat.cast_sub (show 1 ≤ u by omega), Nat.cast_one]
      field_simp
    unfold negativeWeight
    rw [hcancel]
    by_cases hu' : u ≤ 3
    · interval_cases u
      · rw [rawCredit_one]
        norm_num [beta]
        linarith
      · norm_num [rawCredit, beta]
        linarith
    · have hu₄ : (4 : ℝ) ≤ u := by exact_mod_cast (show 4 ≤ u by omega)
      have hNu' : (u : ℝ) ≤ b := by exact_mod_cast hub
      have hRaw : rawCredit N (u-1) ≤ 2*N := by
        have hnn : 0 ≤ (1/2 : ℝ)^(u-1) := by positivity
        simp only [rawCredit, Nat.cast_sub (show 1 ≤ u by omega), Nat.cast_one]
        have hprod := mul_nonneg (show 0 ≤ (N : ℝ)-u+1 by linarith)
          (show 0 ≤ (u : ℝ)-1 by linarith)
        have ht : ((u : ℝ)-1)^2-2-(N : ℝ)*((u : ℝ)-1+2) ≤ 0 := by nlinarith
        have hj := mul_nonpos_of_nonpos_of_nonneg ht hnn
        nlinarith only [hj, hu₄, sq_nonneg ((u : ℝ)-4)]
      have hfrac : (rawCredit N (u-1)-delta N b)/(u : ℝ) ≤ (N : ℝ)/2 := by
        apply (div_le_iff₀ hu₀).2
        nlinarith [mul_nonneg (show 0 ≤ (u : ℝ)-4 by linarith) (show 0 ≤ (N : ℝ) by positivity)]
      have hβu : beta u ≤ (1 : ℝ)/4 := by
        unfold beta
        simpa [show (2 : ℝ)^2 = 4 by norm_num] using half_pow_antitone (show 2 ≤ u-2 by omega)
      have hβs : beta (u+1) = beta u/2 := by
        unfold beta
        rw [show u+1-2 = u-2+1 by omega, pow_succ]
        ring
      have hnon : 0 ≤ 1-beta u := by linarith
      have hβu₀ : 0 ≤ beta u := by unfold beta; positivity
      have hNu'' : (2 : ℝ)*N/3 ≤ (N : ℝ)-u-1 := by linarith
      have h₁ := mul_nonneg hnon (show 0 ≤ (N : ℝ)-u-(2*N/3) by linarith)
      have h₂ := mul_nonneg hβu₀ (show 0 ≤ (N : ℝ)-u-1-(2*N/3) by linarith)
      have h₃ := mul_nonneg (show 0 ≤ 1-beta u/2-(7:ℝ)/8 by linarith)
        (show 0 ≤ (2 : ℝ)*N/3 by positivity)
      rw [hβs]
      nlinarith only [hfrac, h₁, h₂, h₃, Nat.cast_nonneg (α := ℝ) N]

theorem creditSigns_five_four : CreditSigns 5 2 := by
  constructor
  · norm_num [delta, beta]
  · norm_num [edge, beta]
  · intro u hu hbu
    interval_cases u
    all_goals norm_num [credit, totalCredit, rawCredit, delta, beta]
  · intro u hu hbu
    interval_cases u
    norm_num [negativeWeight, credit, totalCredit, rawCredit, delta, beta]

theorem creditSigns_thirteen_six : CreditSigns 13 4 := by
  constructor
  · norm_num [delta, beta]
  · norm_num [edge, beta]
  · intro u hu hbu
    interval_cases u
    all_goals norm_num [credit, totalCredit, rawCredit, delta, beta]
  · intro u hu hbu
    interval_cases u
    all_goals norm_num [negativeWeight, credit, totalCredit, rawCredit, delta, beta]

end InfoTheory.PaperProofs.CodedCachingAnalyticT1
