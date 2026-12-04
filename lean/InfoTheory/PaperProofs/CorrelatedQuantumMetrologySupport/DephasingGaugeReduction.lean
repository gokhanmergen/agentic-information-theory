import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.GaussianOperatorMoments
import Mathlib.Tactic.NormNum

/-! The odd/even reduction of the continuous-time diagonal channel-extension
objective. It holds for the Hermitian matrix gauge with all its entries free. -/

open ContinuousLinearMap
open scoped BigOperators Matrix InnerProductSpace

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section
variable {S K : Type*} [Fintype S] [Nonempty S] [Fintype K]

private theorem diagonal_entry_norm_le (x : S → ℂ) (s : S) :
    ‖x s‖ ≤ ‖diagonalProbeMultiplier x‖ := by
  classical
  let v : EuclideanSpace ℂ S := EuclideanSpace.single s 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have h : ‖x s‖ ≤ ‖diagonalProbeMultiplier x v‖ := by
    have hh := PiLp.norm_apply_le (diagonalProbeMultiplier x v) s
    simpa [diagonalProbeMultiplier_apply, v, PiLp.single_apply] using hh
  exact h.trans (by simpa only [hv, mul_one] using (diagonalProbeMultiplier x).le_opNorm v)

private theorem diagonal_norm_le (x : S → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ s, ‖x s‖ ≤ a) : ‖diagonalProbeMultiplier x‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  simp only [EuclideanSpace.norm_sq_eq, diagonalProbeMultiplier_apply, norm_mul, mul_pow,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (h s) 2) (sq_nonneg _)

private theorem norm_diag_const (x : ℂ) :
    ‖diagonalProbeMultiplier (fun _ : S => x)‖ = ‖x‖ := by
  apply le_antisymm (diagonal_norm_le _ _ (norm_nonneg _) fun _ => le_rfl)
  exact diagonal_entry_norm_le (fun _ : S => x) (Classical.choice ‹Nonempty S›)

/-- Diagonal entries of the first continuous-time channel-extension
operator in the manuscript. -/
def fullDephasingGram (J : K → S → ℝ) (α : K → ℂ) (η : Matrix K K ℂ) (s : S) : ℝ :=
  ∑ k, ‖α k + ∑ l, η k l * (J l s : ℂ)‖^2

/-- Diagonal entries of the Hermitian connection for a full matrix gauge.
The first sum is odd under a spin flip and the second sum is even. -/
def fullDephasingConnection (h : S → ℝ) (J : K → S → ℝ)
    (h₀ : ℝ) (α : K → ℂ) (η : Matrix K K ℂ) (s : S) : ℂ :=
  (↑(h s + ∑ k, 2 * (α k).re * J k s) : ℂ) +
    ((h₀ : ℂ) + ∑ k, ∑ l, η k l * (J k s : ℂ) * (J l s : ℂ))

/-- The full channel-extension objective before reducing the matrix gauge. -/
def fullDiagonalGaugeObjective (t : ℝ) (h : S → ℝ) (J : K → S → ℝ)
    (h₀ : ℝ) (α : K → ℂ) (η : Matrix K K ℂ) : ℝ :=
  4 * (Real.sqrt (t * ‖diagonalProbeMultiplier (fun s => (fullDephasingGram J α η s : ℂ))‖) +
    t * ‖diagonalProbeMultiplier (fullDephasingConnection h J h₀ α η)‖)^2

/-- The gauge objective after discarding even and imaginary directions. -/
def reducedDiagonalGaugeObjective (t : ℝ) (h : S → ℝ) (J : K → S → ℝ) (a : K → ℝ) : ℝ :=
    (Real.sqrt (t * ∑ k, (a k)^2) +
      2 * t * ‖diagonalProbeMultiplier (fun s => (gaugedSignal h J a s : ℂ))‖)^2

private theorem sq_abs_le_average (z u : ℂ) :
    z.re^2 ≤ (‖z + u‖^2 + ‖z - u‖^2) / 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg z.im, sq_nonneg u.re, sq_nonneg u.im]

private theorem diagonalGram_reduction (J : K → S → ℝ) (α : K → ℂ) (η : Matrix K K ℂ)
    (flip : S → S) (hJ : ∀ k s, J k (flip s) = -J k s) :
    ∑ k, (α k).re^2 ≤
      ‖diagonalProbeMultiplier (fun s => (fullDephasingGram J α η s : ℂ))‖ := by
  let s := Classical.choice ‹Nonempty S›
  let M := ‖diagonalProbeMultiplier (fun s => (fullDephasingGram J α η s : ℂ))‖
  have hnorm (q : S) : fullDephasingGram J α η q ≤ M := by
    have hn : 0 ≤ fullDephasingGram J α η q := by unfold fullDephasingGram; positivity
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn, M] using
      diagonal_entry_norm_le (fun x => (fullDephasingGram J α η x : ℂ)) q
  have hflip (k : K) : (∑ l, η k l * (J l (flip s) : ℂ)) =
      -(∑ l, η k l * (J l s : ℂ)) := by
    simp [hJ, Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ k, (‖α k + ∑ l, η k l * (J l s : ℂ)‖^2 +
      ‖α k - ∑ l, η k l * (J l s : ℂ)‖^2) / 2 :=
      Finset.sum_le_sum fun k _ => sq_abs_le_average _ _
    _ = (fullDephasingGram J α η s + fullDephasingGram J α η (flip s)) / 2 := by
      simp_rw [fullDephasingGram, hflip, ← sub_eq_add_neg, ← Finset.sum_add_distrib,
        Finset.sum_div]
    _ ≤ _ := by linarith [hnorm s, hnorm (flip s)]

private theorem diagonalConnection_reduction (h : S → ℝ) (J : K → S → ℝ)
    (h₀ : ℝ) (α : K → ℂ) (η : Matrix K K ℂ)
    (flip : S → S) (hh : ∀ s, h (flip s) = -h s) (hJ : ∀ k s, J k (flip s) = -J k s) :
    ‖diagonalProbeMultiplier (fun s => (gaugedSignal h J (fun k => -2 * (α k).re) s : ℂ))‖ ≤
      ‖diagonalProbeMultiplier (fullDephasingConnection h J h₀ α η)‖ := by
  let B := fullDephasingConnection h J h₀ α η
  apply diagonal_norm_le _ _ (norm_nonneg _)
  intro s
  have hdiff : B s - B (flip s) =
      (2 : ℂ) * (gaugedSignal h J (fun k => -2 * (α k).re) s : ℂ) := by
    unfold B fullDephasingConnection gaugedSignal
    simp only [hh, hJ, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]
    push_cast
    ring
  have hB := norm_sub_le (B s) (B (flip s))
  rw [hdiff, norm_mul, Complex.norm_two] at hB
  have h₁ := diagonal_entry_norm_le B s
  have h₂ := diagonal_entry_norm_le B (flip s)
  linarith

/-- Every full gauge dominates its reduced real odd gauge, using the
exact objective of the manuscript. -/
theorem fullDiagonalGauge_dominates_reduced (t : ℝ) (ht : 0 ≤ t) (h : S → ℝ) (J : K → S → ℝ)
    (h₀ : ℝ) (α : K → ℂ) (η : Matrix K K ℂ) (flip : S → S)
    (hh : ∀ s, h (flip s) = -h s) (hJ : ∀ k s, J k (flip s) = -J k s) :
    reducedDiagonalGaugeObjective t h J (fun k => -2 * (α k).re) ≤
      fullDiagonalGaugeObjective t h J h₀ α η := by
  rw [reducedDiagonalGaugeObjective, fullDiagonalGaugeObjective]
  have hsquare : (∑ k, (-2 * (α k).re)^2) = 4 * ∑ k, (α k).re^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsqrt : Real.sqrt (t * (4 * ∑ k, (α k).re^2)) =
      2 * Real.sqrt (t * ∑ k, (α k).re^2) := by
    rw [show t * (4 * ∑ k, (α k).re^2) = 4 * (t * ∑ k, (α k).re^2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      convert (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) using 1 <;> norm_num
    rw [h4]
  rw [hsquare, hsqrt]
  have hA := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (diagonalGram_reduction J α η flip hJ) ht)
  have hB := mul_le_mul_of_nonneg_left (diagonalConnection_reduction h J h₀ α η flip hh hJ) ht
  have hleft : 0 ≤ Real.sqrt (t * ∑ k, (α k).re^2) + t *
      ‖diagonalProbeMultiplier (fun s => (gaugedSignal h J (fun k => -2 * (α k).re) s : ℂ))‖ := by
    positivity
  have hs := pow_le_pow_left₀ hleft (add_le_add hA hB) 2
  nlinarith only [hs]

/-- The reduced gauge exactly realizes the same objective inside the full
gauge's allowed Hermitian family. -/
theorem reducedDiagonalGauge_realized (t : ℝ) (h : S → ℝ) (J : K → S → ℝ) (a : K → ℝ) :
    fullDiagonalGaugeObjective t h J 0 (fun k => (-(a k)/2 : ℝ)) 0 =
      reducedDiagonalGaugeObjective t h J a := by
  have hA (s : S) : fullDephasingGram J (fun k => (-(a k)/2 : ℝ)) 0 s =
      (∑ k, (a k)^2) / 4 := by
    unfold fullDephasingGram
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    ring
  have hB (s : S) : fullDephasingConnection h J 0 (fun k => (-(a k)/2 : ℝ)) 0 s =
      (gaugedSignal h J a s : ℂ) := by
    unfold fullDephasingConnection gaugedSignal
    simp only [Complex.ofReal_re, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      Complex.ofReal_zero, add_zero]
    have hsum : (∑ k, 2 * (-(a k)/2) * J k s) = -(∑ k, a k * J k s) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, sub_eq_add_neg]
  unfold fullDiagonalGaugeObjective reducedDiagonalGaugeObjective
  have hAf : (fun s => (fullDephasingGram J (fun k => (-(a k)/2 : ℝ)) 0 s : ℂ)) =
      (fun _ => (↑((∑ k, (a k)^2) / 4) : ℂ)) := by
    funext s
    rw [hA]
  have hBf := funext hB
  rw [hAf, hBf]
  rw [norm_diag_const, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [show t * ((∑ k, (a k)^2) / 4) = (1/4) * (t * ∑ k, (a k)^2) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
  have hhalf : Real.sqrt (1/4 : ℝ) = 1/2 := by
    convert (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)) using 1 <;> norm_num
  rw [hhalf]
  ring

/-- Exact equality of the full Hermitian-gauge infimum and the reduced
real-gauge infimum, before invoking the independent convex duality step. -/
theorem diagonalGauge_infimum_eq (t : ℝ) (ht : 0 ≤ t) (h : S → ℝ) (J : K → S → ℝ)
    (flip : S → S) (hh : ∀ s, h (flip s) = -h s) (hJ : ∀ k s, J k (flip s) = -J k s) :
    sInf {r : ℝ | ∃ (h₀ : ℝ) (α : K → ℂ) (η : Matrix K K ℂ),
      η.IsHermitian ∧ r = fullDiagonalGaugeObjective t h J h₀ α η} =
      sInf (Set.range (reducedDiagonalGaugeObjective t h J)) := by
  let F := {r : ℝ | ∃ (h₀ : ℝ) (α : K → ℂ) (η : Matrix K K ℂ),
      η.IsHermitian ∧ r = fullDiagonalGaugeObjective t h J h₀ α η}
  let A := Set.range (reducedDiagonalGaugeObjective t h J)
  change sInf F = sInf A
  have hF : F.Nonempty := ⟨_, 0, 0, 0, Matrix.isHermitian_zero, rfl⟩
  have hA : A.Nonempty := ⟨_, 0, rfl⟩
  have lbF : BddBelow F := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h₀, α, η, _, rfl⟩
    unfold fullDiagonalGaugeObjective
    positivity
  have lbA : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    unfold reducedDiagonalGaugeObjective
    positivity
  apply le_antisymm
  · apply le_csInf hA
    rintro _ ⟨a, rfl⟩
    rw [← reducedDiagonalGauge_realized]
    exact csInf_le lbF ⟨_, _, 0, Matrix.isHermitian_zero, rfl⟩
  · apply le_csInf hF
    rintro _ ⟨h₀, α, η, _, rfl⟩
    exact (csInf_le lbA ⟨_, rfl⟩).trans (fullDiagonalGauge_dominates_reduced t ht h J h₀ α η flip hh hJ)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
