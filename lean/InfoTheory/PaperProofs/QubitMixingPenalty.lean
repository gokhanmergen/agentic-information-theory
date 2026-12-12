import InfoTheory.Bridge.Quantum
import InfoTheory.PaperProofs.QubitMixingPenaltySupport.SpectralEntropy

/-!
# Entropy penalty for a density matrix with a dominant pure component

The von Neumann entropy of a density matrix bounds its overlap deficit with
a dominant pure component. The proof uses the largest eigenvalue and the purity.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QubitMixingPenalty

private theorem traceSpectralLeft {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (B : Matrix (Fin d) (Fin d) ℂ) :
    (A * B).trace.re = ∑ i, hA.eigenvalues i *
      (((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * B *
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) i i).re := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.diagonal_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose,
    Function.comp_def]

private theorem purity_eq_sum_sq {d : ℕ} (ρ : DensityMatrix d) :
    (ρ.mat * ρ.mat).trace.re = ∑ i, (eigenvalues_probDist ρ).pmf i ^ 2 := by
  let h := ρ.posSemidef.isHermitian
  rw [traceSpectralLeft h]
  have hd := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at hd
  rw [hd]
  simp [eigenvalues_probDist, pow_two]

private theorem overlap_bounds {d : ℕ} (ρ σ : DensityMatrix d) {m : ℝ}
    (hm : ∀ i, (eigenvalues_probDist ρ).pmf i ≤ m) :
    0 ≤ (ρ.mat * σ.mat).trace.re ∧ (ρ.mat * σ.mat).trace.re ≤ m := by
  let h := ρ.posSemidef.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := h.eigenvectorUnitary
  let B := Uᴴ * σ.mat * U
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hB : B.PosSemidef := σ.posSemidef.conjTranspose_mul_mul_same U
  have htr : B.trace = 1 := by
    rw [show B = Uᴴ * σ.mat * U from rfl, Matrix.trace_mul_cycle, hU,
      Matrix.one_mul, σ.trace_one]
  have hdiag (i : Fin d) : 0 ≤ (B i i).re :=
    (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  have hsum : ∑ i, (B i i).re = 1 := by
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using congrArg Complex.re htr
  rw [traceSpectralLeft h]
  change 0 ≤ ∑ i, (eigenvalues_probDist ρ).pmf i * (B i i).re ∧
    (∑ i, (eigenvalues_probDist ρ).pmf i * (B i i).re) ≤ m
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg ((eigenvalues_probDist ρ).nonneg i)
    (hdiag i)), ?_⟩
  calc
    _ ≤ ∑ i, m * (B i i).re :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hm i) (hdiag i))
    _ = m := by rw [← Finset.mul_sum, hsum, mul_one]

private theorem purity_le_one {d : ℕ} (ρ : DensityMatrix d) :
    (ρ.mat * ρ.mat).trace.re ≤ 1 :=
  (overlap_bounds ρ ρ (pmf_le_one (eigenvalues_probDist ρ))).2

private theorem trace_real_smul {d : ℕ} (x : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (((x : ℂ) • A).trace).re = x * A.trace.re := by
  simp [Matrix.trace_smul, Complex.mul_re]

/-- If `τ = a P + (1-a) ω` with `P` pure, `a ≥ 1-u`, and `0 < u ≤ 1/4`,
the entropy in bits is at least `(1 - Re tr(P τ)) log₂(1/u)`. -/
theorem vonNeumannEntropy_ge_overlap_deficit {d : ℕ} (τ ω : DensityMatrix d)
    (ψ : Fin d → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    {a u : ℝ} (hu : 0 < u) (huq : u ≤ 1 / 4) (ha : 1 - u ≤ a) (ha1 : a ≤ 1)
    (hmix : τ.mat = (a : ℂ) • (pureState ψ hψ).mat + ((1 - a : ℝ) : ℂ) • ω.mat) :
    (1 - ((pureState ψ hψ).mat * τ.mat).trace.re) * log2 (1 / u) ≤ vonNeumannEntropy τ := by
  let P := pureState ψ hψ
  let p := eigenvalues_probDist τ
  let θ := 1 - (P.mat * τ.mat).trace.re
  have hmixP : τ.mat = (a : ℂ) • P.mat + ((1 - a : ℝ) : ℂ) • ω.mat := hmix
  have hP : P.mat * P.mat = P.mat := pureState_mul_self ψ hψ
  have hn : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra h
    have hsum := p.sum_one
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ p.pmf hn
  have hjmax (i : Fin d) : p.pmf i ≤ p.pmf j := hj i (Finset.mem_univ _)
  have hovmax : (P.mat * τ.mat).trace.re ≤ p.pmf j := by
    rw [Matrix.trace_mul_comm]
    exact (overlap_bounds τ P hjmax).2
  have hθ : 0 ≤ θ := by
    dsimp [θ]
    linarith [pmf_le_one p j]
  have hover : (P.mat * τ.mat).trace.re = a + (1 - a) * (P.mat * ω.mat).trace.re := by
    rw [hmixP, mul_add, Matrix.mul_smul, Matrix.mul_smul, hP, Matrix.trace_add, Complex.add_re,
      trace_real_smul, trace_real_smul, P.trace_one, Complex.one_re, mul_one]
  have hθu : θ ≤ u := by
    have hw := (overlap_bounds P ω (pmf_le_one (eigenvalues_probDist P))).1
    have hmul := mul_nonneg (sub_nonneg.mpr ha1) hw
    dsimp [θ]
    linarith
  have hpurity :
      (τ.mat * τ.mat).trace.re = a ^ 2 + 2 * a * (1 - a) * (P.mat * ω.mat).trace.re +
        (1 - a) ^ 2 * (ω.mat * ω.mat).trace.re := by
    rw [hmixP]
    simp only [add_mul, mul_add, smul_mul_smul_comm, hP, Matrix.trace_add, Complex.add_re,
      ← Complex.ofReal_mul, trace_real_smul, P.trace_one, Complex.one_re, mul_one]
    rw [Matrix.trace_mul_comm ω.mat P.mat]
    ring
  have hlower : (1 - u) * θ ≤ 1 - p.pmf j := by
    have h1 : 2 * a * θ ≤ 1 - (τ.mat * τ.mat).trace.re := by
      have h := mul_le_mul_of_nonneg_left (purity_le_one ω) (sq_nonneg (1 - a))
      dsimp [θ]
      rw [hover, hpurity]
      nlinarith
    have h2 : p.pmf j ^ 2 ≤ (τ.mat * τ.mat).trace.re := by
      rw [purity_eq_sum_sq]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (p.pmf i)) (Finset.mem_univ j)
    have h3 : (1 - u) * θ ≤ a * θ := mul_le_mul_of_nonneg_right ha hθ
    nlinarith [sq_nonneg (1 - p.pmf j)]
  exact entropy_of_small_tail p.pmf j p.nonneg p.sum_one hu huq hθ
    (by dsimp [θ] at hθu; linarith) hlower

end InfoTheory.PaperProofs.QubitMixingPenalty

run_cmd do
  let result := ``InfoTheory.PaperProofs.QubitMixingPenalty.vonNeumannEntropy_ge_overlap_deficit
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
