import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Pentagon

open InfoTheory InfoTheory.Known
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*}

private theorem pentagon_alpha_pos (G : SimpleGraph V) [Fintype V] [Nonempty V] (k : ℕ) :
    0 < (indepNumber (strongPower G k) : ℝ) := by
  exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber (strongPower G k))

/-- The per-block bound used in the proof of Theorem 6. -/
theorem pentagon_block_bound (k : ℕ) (hk : 0 < k) :
    (indepNumber (strongPower pentagon k) : ℝ) ≤ 2 ^ k * (5 / 4) ^ (k - 1) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 2 ≤ Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  by_cases h1 : k = 1
  · subst k
    have h : indepNumber (strongPower pentagon 1) ≤ indepNumber pentagon := by
      refine indepNumber_le_of_injective (fun x : Fin 1 → Pentagon => x 0) ?_ ?_
      · intro x y he
        funext i
        rwa [show i = 0 from Subsingleton.elim _ _]
      · intro x y hadj
        exact ⟨fun he => hadj.ne (congrFun he 0), fun i =>
          Or.inr (by rwa [show i = 0 from Subsingleton.elim _ _])⟩
    rw [indepNumber_cycle5] at h
    simpa using (show (indepNumber (strongPower pentagon 1) : ℝ) ≤ 2 by exact_mod_cast h)
  have hα := indepNumber_strongPower_rpow_le_shannonCapacity pentagon hk
  rw [shannonCapacity_cycle5] at hα
  have hα' := Real.rpow_le_rpow (by positivity) hα (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  rw [← Real.rpow_mul (by positivity : 0 ≤ (indepNumber (strongPower pentagon k) : ℝ)),
    one_div_mul_cancel (by exact_mod_cast hk.ne'), Real.rpow_one, Real.rpow_natCast] at hα'
  have habs : (Real.sqrt 5 / 2) ^ 2 = (5 / 4 : ℝ) := by
    rw [div_pow, hs]
    norm_num
  calc
    _ ≤ (Real.sqrt 5) ^ k := hα'
    _ = 2 ^ k * (Real.sqrt 5 / 2) ^ k := by rw [← mul_pow]; congr 1; ring
    _ ≤ 2 ^ k * (Real.sqrt 5 / 2) ^ (2 * (k - 1)) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
    _ = _ := by rw [pow_mul, habs]

private theorem alpha_two_log (k : ℕ) (hk : 0 < k) :
    Real.log (indepNumber (strongPower twoPentagons k) : ℝ) =
      (k : ℝ) * Real.log 5 + -Real.log (5 / 4) := by
  rw [theorem4_indepNumber _ hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
    Real.log_div (by norm_num) (by norm_num)]
  ring

private theorem alpha_one_log (k : ℕ) (hk : 0 < k) :
    Real.log (indepNumber (strongPower pentagon k) : ℝ) ≤
      (k : ℝ) * (Real.log 2 + Real.log (5 / 4)) + -Real.log (5 / 4) := by
  have h := Real.log_le_log (pentagon_alpha_pos pentagon k) (pentagon_block_bound k hk)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h
  linarith

private theorem sum_affine {M : ℕ} (a : Fin M → ℝ) (u v : ℝ) :
    (∑ i, a i / (i.val + 1 : ℝ) * ((i.val + 1 : ℝ) * u + v)) =
      (∑ i, a i) * u + (∑ i, a i / (i.val + 1 : ℝ)) * v := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- Theorem 6(b). The two finite distributions are indexed by positive sizes
`i.val + 1` and `j.val + 1`. Any finitely supported distributions extend by zero
to this representation. -/
theorem theorem6b {M N : ℕ} (a : Fin M → ℝ) (b : Fin N → ℝ)
    (_ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (has : ∑ i : Fin M, a i = 1) (hbs : ∑ j : Fin N, b j = 1)
    (hbudget : 1 ≤ (∑ i : Fin M, a i / (i.val + 1 : ℝ)) + (∑ j : Fin N, b j / (j.val + 1 : ℝ))) :
    (∏ i : Fin M, (indepNumber (strongPower twoPentagons (i.val + 1)) : ℝ) ^
      (a i / (i.val + 1 : ℝ))) *
      (∏ j : Fin N, (indepNumber (strongPower pentagon (j.val + 1)) : ℝ) ^
        (b j / (j.val + 1 : ℝ))) ≤ 10 ∧ (10 : ℝ) < 5 * Real.sqrt 5 := by
  constructor
  · have hA (i : Fin M) : 0 < (indepNumber (strongPower twoPentagons (i.val + 1)) : ℝ) :=
      pentagon_alpha_pos twoPentagons _
    have hB (j : Fin N) : 0 < (indepNumber (strongPower pentagon (j.val + 1)) : ℝ) :=
      pentagon_alpha_pos pentagon _
    have hprodA : 0 < ∏ i : Fin M, (indepNumber (strongPower twoPentagons (i.val + 1)) : ℝ) ^
        (a i / (i.val + 1 : ℝ)) :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hA i) _
    have hprodB : 0 < ∏ j : Fin N, (indepNumber (strongPower pentagon (j.val + 1)) : ℝ) ^
        (b j / (j.val + 1 : ℝ)) :=
      Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hB j) _
    apply (Real.log_le_log_iff (mul_pos hprodA hprodB) (by norm_num)).mp
    rw [Real.log_mul hprodA.ne' hprodB.ne',
      Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hA i) _).ne'),
      Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hB j) _).ne')]
    have hSA :
        (∑ i : Fin M, Real.log ((indepNumber (strongPower twoPentagons (i.val + 1)) : ℝ) ^
          (a i / (i.val + 1 : ℝ)))) =
        Real.log 5 + (∑ i : Fin M, a i / (i.val + 1 : ℝ)) * -Real.log (5 / 4) := by
      calc
        _ = ∑ i : Fin M, a i / (i.val + 1 : ℝ) *
            ((i.val + 1 : ℝ) * Real.log 5 + -Real.log (5 / 4)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Real.log_rpow (hA i), alpha_two_log _ (Nat.succ_pos _)]
          simp
        _ = _ := by rw [sum_affine, has, one_mul]
    have hSB :
        (∑ j : Fin N, Real.log ((indepNumber (strongPower pentagon (j.val + 1)) : ℝ) ^
          (b j / (j.val + 1 : ℝ)))) ≤
        (Real.log 2 + Real.log (5 / 4)) + (∑ j : Fin N, b j / (j.val + 1 : ℝ)) * -Real.log (5 / 4) := by
      have hsum := sum_affine b (Real.log 2 + Real.log (5 / 4)) (-Real.log (5 / 4))
      rw [hbs, one_mul] at hsum
      rw [← hsum]
      apply Finset.sum_le_sum
      intro j _
      rw [Real.log_rpow (hB j)]
      exact mul_le_mul_of_nonneg_left (by simpa using alpha_one_log (j.val + 1) (Nat.succ_pos _))
        (div_nonneg (hb j) (by positivity))
    rw [hSA, show (10 : ℝ) = 5 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hC := mul_le_mul_of_nonneg_right hbudget (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))
    linarith
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg (5 : ℝ)]

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
