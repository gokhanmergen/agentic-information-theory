module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConverseScale
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

private theorem exp_neg_div_sixteen_le (x : ℝ) (hx : 0 < x) :
    Real.exp (-x/16) ≤ 1024/x^2 := by
  have he := Real.add_one_le_exp (x/32)
  have hlin : x/32 ≤ Real.exp (x/32) := by linarith only [he]
  have hs := pow_le_pow_left₀ (show 0 ≤ x/32 by positivity) hlin 2
  have hExp : Real.exp (x/32)^2 = Real.exp (x/16) := by
    rw [pow_two,← Real.exp_add]
    congr 1 <;> ring
  rw [hExp] at hs
  rw [show -x/16 = -(x/16) by ring,Real.exp_neg,← one_div]
  have hmul : x^2 ≤ 1024*Real.exp (x/16) := by
    have h := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1024)
    convert h using 1 <;> ring
  exact (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hx)).mpr (by simpa [one_mul] using hmul)

/-- Reversing the decreasing threshold sequence yields a summable
upper bound on the combined conditional failure probabilities. -/
theorem epoch_failures_sum_le (B C : ℝ) (hB : 0 < B) (hC : 0 ≤ C)
    (x failure : ℕ → ℝ) (K : ℕ)
    (hx : ∀ k < K, 2^k*B ≤ x k)
    (hf : ∀ k < K, failure k ≤ 3/(x k)^2 + C*Real.exp (-x k/16)) :
    ∑ k ∈ Finset.range K, failure k ≤ (4/3:ℝ)*(3+1024*C)/B^2 := by
  let D := (3+1024*C)/B^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hTerm (k : ℕ) (hk : k < K) : failure k ≤ D*(1/4:ℝ)^k := by
    have hPos : 0 < x k := (mul_pos (pow_pos (by norm_num) k) hB).trans_le (hx k hk)
    have he := mul_le_mul_of_nonneg_left (exp_neg_div_sixteen_le (x k) hPos) hC
    have ht : failure k ≤ (3+1024*C)/(x k)^2 := by
      refine (hf k hk).trans ((add_le_add le_rfl he).trans_eq ?_)
      ring
    have hSquare := pow_le_pow_left₀ (show 0 ≤ 2^k*B by positivity) (hx k hk) 2
    calc
      _ ≤ (3+1024*C)/((2^k*B)^2) :=
        ht.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hSquare)
      _ = _ := by
        rw [mul_pow,← pow_mul, Nat.mul_comm k 2, pow_mul]
        norm_num only [div_pow,one_pow]
        dsimp only [D]
        field_simp [hB.ne']
  calc
    _ ≤ ∑ k ∈ Finset.range K, D*(1/4:ℝ)^k :=
      Finset.sum_le_sum fun k hk => hTerm k (Finset.mem_range.mp hk)
    _ = D*(∑ k ∈ Finset.range K, (1/4:ℝ)^k) := (Finset.mul_sum _ _ _).symm
    _ ≤ D*(4/3:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hD
      have ht : (0 : ℝ) < 1-1/4 := by norm_num
      have hPow : 0 ≤ (1/4:ℝ)^K := by positivity
      have hGeom := geom_sum_mul_neg (1/4:ℝ) K
      have hBound : (∑ k ∈ Finset.range K, (1/4:ℝ)^k) * (1-1/4) ≤ 1 := by linarith
      have hFinal := (le_div_iff₀ ht).mpr hBound
      convert hFinal using 1 <;> norm_num
    _ = _ := by dsimp [D]; ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
