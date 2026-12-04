import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpinGaussianBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The product probe state used by the tagged code realizes every
weight vector in the unit box. -/

open scoped BigOperators InnerProductSpace

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ} {K : Type} [Fintype K]

private def spinSign (b : Bool) : ℝ := if b then 1 else -1

private def spinSiteWeight (w : ℝ) (b : Bool) : ℝ := (1+spinSign b*w)/2

/-- Product computational-basis probabilities of the code's probe vector. -/
def spinProductWeight (w : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ∏ i, spinSiteWeight (w i) (s i)

private theorem sum_spinSiteWeight (w : ℝ) : ∑ b, spinSiteWeight w b = 1 := by
  simp [Fintype.sum_bool, spinSiteWeight, spinSign]
  ring

private theorem sum_spinSign_spinSiteWeight (w : ℝ) :
    ∑ b, spinSiteWeight w b * spinSign b = w := by
  simp [Fintype.sum_bool, spinSiteWeight, spinSign]
  ring

/-- The product weights are normalized, including deterministic
boundary coordinates. -/
theorem sum_spinProductWeight (w : Fin n → ℝ) : ∑ s, spinProductWeight w s = 1 := by
  unfold spinProductWeight
  rw [← Fintype.prod_sum]
  simp only [sum_spinSiteWeight, Finset.prod_const_one]

theorem spinProductWeight_nonneg (w : Fin n → ℝ) (hw : ∀ i, |w i| ≤ 1) (s : Fin n → Bool) :
    0 ≤ spinProductWeight w s := by
  unfold spinProductWeight
  apply Finset.prod_nonneg
  intro i _
  obtain ⟨hl,hr⟩ := abs_le.mp (hw i)
  unfold spinSiteWeight spinSign
  cases s i <;> simp <;> linarith

private theorem spinProductWeight_factor (w : Fin n → ℝ) (f : Fin n → Bool → ℝ) :
    ∑ s, spinProductWeight w s * ∏ i, f i (s i) =
      ∏ i, ∑ b, spinSiteWeight (w i) b * f i b := by
  unfold spinProductWeight
  simp only [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

private theorem spinProductWeight_coordinate (w : Fin n → ℝ) (j : Fin n) :
    ∑ s, spinProductWeight w s * spinSign (s j) = w j := by
  let f (i : Fin n) (b : Bool) := if i=j then spinSign b else 1
  have hs (s : Fin n → Bool) : ∏ i, f i (s i) = spinSign (s j) := by
    rw [Finset.prod_eq_single j]
    · simp [f]
    · intro i _ hi
      simp [f,hi]
    · simp
  simp only [← hs, spinProductWeight_factor]
  rw [Finset.prod_eq_single j]
  · simp only [f, if_pos, sum_spinSign_spinSiteWeight]
  · intro i _ hi
    simp only [f, if_neg hi, mul_one, sum_spinSiteWeight]
  · simp

/-- Every local Z expectation equals the prescribed box weight. The
normalization is the same as the diagonal signal operator. -/
theorem spinProductWeight_mean_signal (w g : Fin n → ℝ) :
    ∑ s, spinProductWeight w s * spinLinear g s = ∑ i, g i * w i := by
  change (∑ s, spinProductWeight w s * ∑ i, spinSign (s i) * g i) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∑ s, spinProductWeight w s * (spinSign (s i) * g i)) =
      (∑ s, spinProductWeight w s * spinSign (s i)) * g i by
    simp only [Finset.sum_mul, mul_assoc]]
  rw [spinProductWeight_coordinate, mul_comm]

/-- The normalized code probe, represented in any ordering of the
computational basis. -/
def spinProductProbe {d : ℕ} (e : Fin d ≃ (Fin n → Bool)) (w : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun s => (Real.sqrt (spinProductWeight w (e s)) : ℂ))

theorem spinProductProbe_probability {d : ℕ} (e : Fin d ≃ (Fin n → Bool)) (w : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) (s : Fin d) :
    Complex.normSq (spinProductProbe e w s) = spinProductWeight w (e s) := by
  change Complex.normSq (Real.sqrt (spinProductWeight w (e s)) : ℂ) = _
  rw [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (spinProductWeight_nonneg w hw (e s))]

theorem spinProductProbe_norm {d : ℕ} (e : Fin d ≃ (Fin n → Bool)) (w : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) : ‖spinProductProbe e w‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  simp only [← Complex.normSq_eq_norm_sq, spinProductProbe_probability e w hw]
  rw [e.sum_comp]
  exact sum_spinProductWeight w

/-- The tagged code's projected Hamiltonian coefficient is exactly gᵀw. -/
theorem spinProductProbe_projectedSignal {d : ℕ} (e : Fin d ≃ (Fin n → Bool)) (w g : Fin n → ℝ)
    (hw : ∀ i, |w i| ≤ 1) :
    ∑ s, Complex.normSq (spinProductProbe e w s) * spinGaussianSignal e g s = ∑ i, g i * w i := by
  simp only [spinProductProbe_probability e w hw, spinGaussianSignal]
  change (∑ s, (fun v => spinProductWeight w v * spinLinear g v) (e s)) = _
  exact (e.sum_comp (fun v => spinProductWeight w v * spinLinear g v)).trans
    (spinProductWeight_mean_signal w g)

/-- The projected jump coefficients are √γ Aᵀw for the same code. -/
theorem spinProductProbe_projectedJump {d : ℕ} (e : Fin d ≃ (Fin n → Bool)) (w : Fin n → ℝ)
    (γ : ℝ) (A : Matrix (Fin n) K ℝ) (hw : ∀ i, |w i| ≤ 1) (k : K) :
    ∑ s, Complex.normSq (spinProductProbe e w s) * spinGaussianJumps e γ A k s =
      Real.sqrt γ * ∑ i, A i k * w i := by
  change (∑ s, Complex.normSq (spinProductProbe e w s) *
    spinGaussianSignal e (fun i => Real.sqrt γ * A i k) s) = _
  rw [spinProductProbe_projectedSignal e w _ hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- At a saturated site only the sign-compatible physical bit can
appear in the product code. -/
private theorem spinProductWeight_zero_of_saturated_mismatch (w : Fin n → ℝ) (s : Fin n → Bool)
    (i : Fin n) (h : w i = -(spinSign (s i))) : spinProductWeight w s = 0 := by
  unfold spinProductWeight
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  unfold spinSiteWeight
  rw [h]
  cases s i <;> norm_num [spinSign]

/-- Two strings of nonzero product weight differing at a saturated
site would require incompatible deterministic bits there. -/
theorem spinProductWeight_saturated_agree (w : Fin n → ℝ) (s t : Fin n → Bool)
    (i : Fin n) (h : |w i| = 1) (hs : spinProductWeight w s ≠ 0) (ht : spinProductWeight w t ≠ 0) :
    s i = t i := by
  have hcases : w i = 1 ∨ w i = -1 := by
    by_cases hn : 0 ≤ w i
    · exact Or.inl ((abs_of_nonneg hn).symm.trans h)
    · right
      have H := (abs_of_neg (lt_of_not_ge hn)).symm.trans h
      linarith
  have h₁ : w i ≠ -spinSign (s i) := fun he =>
    hs (spinProductWeight_zero_of_saturated_mismatch w s i he)
  have h₂ : w i ≠ -spinSign (t i) := fun he =>
    ht (spinProductWeight_zero_of_saturated_mismatch w t i he)
  rcases hcases with he|he <;> cases hs' : s i <;> cases ht' : t i <;>
    simp [spinSign,hs',ht',he] at h₁ h₂ ⊢

/-- At a vertex of the box, the product law is exactly the point mass
at the signed computational word. -/
theorem spinProductWeight_eq_indicator_of_saturated (w : Fin n → ℝ)
    (hw : ∀ i, |w i| = 1) (s : Fin n → Bool) :
    spinProductWeight w s = if s = (fun i => decide (0 ≤ w i)) then 1 else 0 := by
  classical
  let u : Fin n → Bool := fun i => decide (0 ≤ w i)
  have hcases (i : Fin n) : w i = 1 ∨ w i = -1 := by
    by_cases h : 0 ≤ w i
    · exact Or.inl ((abs_of_nonneg h).symm.trans (hw i))
    · right
      have hh := (abs_of_neg (lt_of_not_ge h)).symm.trans (hw i)
      linarith
  have hu : spinProductWeight w u = 1 := by
    unfold spinProductWeight
    apply Finset.prod_eq_one
    intro i _
    rcases hcases i with h | h <;> norm_num [u,h,spinSiteWeight,spinSign]
  by_cases he : s=u
  · simpa [he,u] using hu
  · have hz : spinProductWeight w s = 0 := by
      by_contra hs
      apply he
      funext i
      exact spinProductWeight_saturated_agree w s u i (hw i) hs (by rw [hu]; norm_num)
    exact hz.trans (ite_eq_right (show s ≠ (fun i => decide (0 ≤ w i)) from he)).symm

/-- Flipping every physical bit is equivalent to negating the box
weight in the product probability. -/
theorem spinProductWeight_neg (w : Fin n → ℝ) (s : Fin n → Bool) :
    spinProductWeight (-w) s = spinProductWeight w (fun i => !(s i)) := by
  unfold spinProductWeight
  apply Finset.prod_congr rfl
  intro i _
  cases hbit : s i <;> simp [spinSiteWeight,spinSign,hbit]


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
