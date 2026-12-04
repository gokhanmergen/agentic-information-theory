import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpikyCovariance

/-! Closed forms for the coordinates, sum, norm, and box amplitude of
the exact kernel direction of the spiky covariance. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ}

private theorem spikyVector_zero_sq : (spikyVector n 0)^2=1/2 := by
  simp only [spikyVector,Fin.cases_zero,div_pow,one_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]

private theorem spikyVector_succ_sq (i : Fin n) : (spikyVector n i.succ)^2=1/(2*n) := by
  simp only [spikyVector,Fin.cases_succ,div_pow,one_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*n)]

private theorem spikyKernelVector_sq (hn : 0 < n) (i : Fin (n+1)) :
    (spikyKernelVector n i)^2 = (1-(spikyVector n i)^2)*(spikyVector n i)^2 := by
  rw [spikyKernelVector,mul_pow,Real.sq_sqrt (spikyComplement_diag_pos hn i).le]
  simp only [spikyComplement,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.vecMulVec_apply,pow_two]

private theorem spikyKernelVector_nonneg (i : Fin (n+1)) : 0 ≤ spikyKernelVector n i := by
  unfold spikyKernelVector
  apply mul_nonneg (Real.sqrt_nonneg _)
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [spikyVector,Fin.cases_zero,Fin.cases_succ] <;> positivity

/-- The exceptional coordinate of the physical kernel vector. -/
theorem spikyKernelVector_zero (hn : 0 < n) : spikyKernelVector n 0=1/2 := by
  have h := spikyKernelVector_sq hn 0
  rw [spikyVector_zero_sq] at h
  have hp := spikyKernelVector_nonneg (0 : Fin (n+1))
  nlinarith

/-- The remaining coordinates of the physical kernel vector. -/
theorem spikyKernelVector_succ (hn : 0 < n) (i : Fin n) :
    spikyKernelVector n i.succ = Real.sqrt (2*n-1)/(2*n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hr : (0:ℝ) ≤ 2*n-1 := by linarith
  have h := spikyKernelVector_sq hn i.succ
  rw [spikyVector_succ_sq] at h
  have hv : (Real.sqrt (2*n-1)/(2*n))^2 = (1-1/(2*n))*(1/(2*n)) := by
    rw [div_pow,Real.sq_sqrt hr]
    field_simp
  have hp := spikyKernelVector_nonneg i.succ
  have hq : 0 ≤ Real.sqrt (2*n-1)/(2*n) := by positivity
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans hv.symm)).elim id (fun he => by linarith)

/-- The total coupling of the actual kernel vector to the uniform signal. -/
theorem spikyKernelVector_sum (hn : 0 < n) :
    (∑ i, spikyKernelVector n i) = (1+Real.sqrt (2*n-1))/2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [Fin.sum_univ_succ,spikyKernelVector_zero hn,spikyKernelVector_succ hn,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

/-- The exact squared Euclidean norm of the actual kernel vector. -/
theorem spikyKernelVector_dot_self (hn : 0 < n) :
    spikyKernelVector n ⬝ᵥ spikyKernelVector n = (3*n-1)/(4*n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hr : (0:ℝ) ≤ 2*n-1 := by linarith
  simp only [dotProduct,Fin.sum_univ_succ,spikyKernelVector_zero hn,spikyKernelVector_succ hn,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← pow_two,div_pow,Real.sq_sqrt hr]
  field_simp
  ring

private theorem spikyKernelVector_abs_le (hn : 0 < n) (i : Fin (n+1)) :
    |spikyKernelVector n i| ≤ 1/2 := by
  rw [abs_of_nonneg (spikyKernelVector_nonneg i)]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [spikyKernelVector_zero hn]
  · rw [spikyKernelVector_succ hn]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hroot : Real.sqrt (2*n-1) ≤ n := (Real.sqrt_le_iff).2 ⟨by positivity,by nlinarith [sq_nonneg ((n:ℝ)-1)]⟩
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2*n)).2 (by linarith)

/-- The physical kernel line has the exact box optimum claimed for the
spiky covariance. -/
theorem spikyCovariance_box_isGreatest (hn : 0 < n) :
    IsGreatest {v : ℝ | ∃ w : Fin (n+1) → ℝ, (∀ i, |w i| ≤ 1) ∧
      (spikyCovariance n).mulVec w=0 ∧ v=∑ i, w i} (1+Real.sqrt (2*n-1)) := by
  let u := spikyKernelVector n
  have hsum : (∑ i, u i) = (1+Real.sqrt (2*n-1))/2 := spikyKernelVector_sum hn
  have hsum_nonneg : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ => spikyKernelVector_nonneg i)
  constructor
  · refine ⟨(2:ℝ) • u,?_,(spikyCovariance_kernel_iff hn _).2 ⟨2,rfl⟩,?_⟩
    · intro i
      simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith [spikyKernelVector_abs_le hn i]
    · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hsum]
      ring
  · rintro _ ⟨w,hw,hker,rfl⟩
    obtain ⟨c,rfl⟩ := (spikyCovariance_kernel_iff hn w).1 hker
    have hc := hw 0
    rw [Pi.smul_apply,smul_eq_mul,spikyKernelVector_zero hn] at hc
    have hce : c ≤ 2 := by linarith [(abs_le.mp hc).2]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_right hce hsum_nonneg
    change c*(∑ i, u i) ≤ 1+Real.sqrt (2*n-1)
    rw [hsum] at h ⊢
    linarith

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
