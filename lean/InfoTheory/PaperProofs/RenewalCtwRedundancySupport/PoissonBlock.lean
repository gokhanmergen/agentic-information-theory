import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CountCode
import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-! Apply binwise Poisson domination to a fixed-length ordered sample. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators ENNReal Nat

/-- A polynomial lower bound on the Poisson conditioning probability at its mean. -/
theorem poissonMass_at_mean_ge {n : ℕ} (hn : 0 < n) :
    Real.exp (-(Real.log n + 1)) ≤ poissonMass n n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by positivity
  have h := Real.sum_log_le hn'
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at h
  rw [← Real.exp_log (show 0 < poissonMass n n by unfold poissonMass; positivity)]
  apply Real.exp_le_exp.mpr
  rw [poissonMass, Real.log_mul (Real.exp_ne_zero _) (by positivity : (n : ℝ) ^ n / (n ! : ℝ) ≠ 0),
    Real.log_exp, Real.log_div (by positivity : (n : ℝ) ^ n ≠ 0)
      (by positivity : (n ! : ℝ) ≠ 0), Real.log_pow]
  linarith

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

private theorem poisson_product_histogram {n : ℕ} (z : Fin n → α) (p : α → ℝ)
    (hp : ∑ a, p a = 1) :
    ∏ a, poissonMass ((n : ℝ) * p a) (histogram z a) =
      poissonMass n n * (Nat.multinomial Finset.univ (fun a => (histogram z a : ℕ)) : ℝ) *
        ∏ i, p (z i) := by
  have hs := histogram_sum z
  have hf : (∏ i : α, ((histogram z i : ℕ)! : ℝ)) *
      (Nat.multinomial Finset.univ (fun a => (histogram z a : ℕ)) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast (Nat.multinomial_spec Finset.univ (fun a => (histogram z a : ℕ))).trans
      (congrArg Nat.factorial hs)
  have he : ∑ a, -((n : ℝ) * p a) = -(n : ℝ) := by
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, hp, mul_one]
  simp only [poissonMass, Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Real.exp_sum, he, mul_pow]
  rw [Finset.prod_pow_eq_pow_sum, hs, histogram_prod z p]
  rw [← hf]
  have hm : (Nat.multinomial Finset.univ (fun a => (histogram z a : ℕ)) : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.multinomial_pos _ _).ne'
  field_simp

/-- The normalized geometric count code dominates the ordered i.i.d. law with
the sum of the bin tilt costs and a logarithmic Poisson conditioning term. -/
theorem orderedCountLaw_domination [Nonempty α] {n : ℕ} (hn : 0 < n)
    (bin : α → ι) (mean size tilt : ι → ℝ) (ht : ∀ j, 1 < tilt j)
    (p : α → ℝ) (hp : ∑ a, p a = 1) (hp0 : ∀ a, 0 ≤ p a)
    (hm : ∀ j, ∑ a : α with bin a = j, (n : ℝ) * p a ≤ mean j)
    (hs : ∀ j, ((Finset.univ.filter fun a : α => bin a = j).card : ℝ) ≤ size j)
    (z : Fin n → α) :
    ENNReal.ofReal (∏ i, p (z i)) ≤
      ENNReal.ofReal (Real.exp ((∑ j, tiltCost (mean j) (size j) (tilt j)) + Real.log n + 1)) *
        orderedCountLaw n (tilt ∘ bin) (fun a => ht (bin a)) z := by
  let H := ∑ j, tiltCost (mean j) (size j) (tilt j)
  let mult : ℝ := Nat.multinomial Finset.univ (fun a => (histogram z a : ℕ))
  let G := ∏ a, geometricMass (tilt (bin a)) (histogram z a)
  have hb : (∏ a, poissonMass ((n : ℝ) * p a) (histogram z a)) ≤ Real.exp H * G := by
    rw [← Finset.prod_fiberwise Finset.univ bin]
    have hf (j : ι) := poisson_bin_domination (Finset.univ.filter fun a : α => bin a = j)
      (fun a => (n : ℝ) * p a) (fun a => (histogram z a : ℕ))
      (fun a _ => mul_nonneg (Nat.cast_nonneg _) (hp0 a)) (hm j) (hs j) (ht j)
    refine (Finset.prod_le_prod₀ (fun j _ => Finset.prod_nonneg fun a _ => ?_)
      (fun j _ => hf j)).trans_eq ?_
    · unfold poissonMass
      have := hp0 a
      positivity
    · rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 1
      unfold G
      rw [← Finset.prod_fiberwise Finset.univ bin]
      apply Finset.prod_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
  rw [poisson_product_histogram z p hp] at hb
  have hmult : 0 < mult := by dsimp [mult]; exact_mod_cast Nat.multinomial_pos _ _
  have hmass : 0 ≤ ∏ i, p (z i) := Finset.prod_nonneg (fun i _ => hp0 (z i))
  have he := (mul_le_mul_of_nonneg_right (poissonMass_at_mean_ge hn)
    (show 0 ≤ mult * ∏ i, p (z i) from mul_nonneg hmult.le hmass)).trans
    (by simpa only [mul_assoc] using hb)
  have hdom : (∏ i, p (z i)) ≤ Real.exp (H + Real.log n + 1) *
      orderedCountWeight (tilt ∘ bin) z := by
    have hP : 0 < Real.exp (-(Real.log n + 1)) := Real.exp_pos _
    have hh := (mul_le_mul_of_nonneg_left he (inv_pos.mpr hP).le)
    rw [← mul_assoc, inv_mul_cancel₀ hP.ne', one_mul, ← mul_assoc, ← Real.exp_neg, neg_neg,
      ← Real.exp_add] at hh
    change _ ≤ Real.exp _ * (G / mult)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hmult).2
    rw [mul_comm (∏ i, p (z i))]
    simpa only [show Real.log n + 1 + H = H + Real.log n + 1 by ring] using hh
  refine (ENNReal.ofReal_le_ofReal hdom).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  exact orderedCountWeight_le_law (fun a => ht (bin a)) z

end InfoTheory.PaperProofs.RenewalCtwRedundancy
