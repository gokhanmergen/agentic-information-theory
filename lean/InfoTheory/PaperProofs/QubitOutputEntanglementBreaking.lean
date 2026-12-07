import InfoTheory.Core.Quantum

/-!
# Qubit-output channels with small adjoint Pauli observables are measure-and-prepare

For a channel `N : M_d → M_2` (Core Kraus form) write `A_j = N†(σ_j)` for its adjoint Pauli
observables.  If `-R·1 ≤ A_j ≤ R·1` for `j = 1,2,3` (which holds whenever every output Bloch
vector has length at most `R`) and `0 < R ≤ 1/3`, then `N` equals the explicit
measure-and-prepare map

  `N(ρ) = ∑_{j,s} Tr(ρ E_{j,s}) · ρ_{j,s}`,
  `E_{j,s} = (1/6)(1 + s A_j / R)`,  `ρ_{j,s} = (1/2)(1 + 3 R s σ_j)`,

with positive semidefinite effects summing to the identity and density-matrix preparations.
Hence `N` is entanglement breaking in every input dimension.
-/

open Matrix
open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QubitOutputEntanglementBreaking

/-- The Pauli matrices `σ_x, σ_y, σ_z`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- Sign of a measurement outcome. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

/-- Adjoint Pauli observable `N†(σ_j) = ∑_a K_aᴴ σ_j K_a`. -/
def adjPauli {d : ℕ} (N : QuantumChannel d 2) (j : Fin 3) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ a : Fin N.numKraus, (N.kraus a)ᴴ * pauli j * N.kraus a

/-- Measurement effect `E_{j,s} = (1/6)(1 + s A_j / R)`. -/
noncomputable def effect {d : ℕ} (N : QuantumChannel d 2) (R : ℝ) (j : Fin 3) (s : Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 / 6 : ℂ) • (1 + ((sgn s / R : ℝ) : ℂ) • adjPauli N j)

/-- Prepared qubit state `ρ_{j,s} = (1/2)(1 + 3 R s σ_j)`. -/
noncomputable def prep (R : ℝ) (j : Fin 3) (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ((3 * R * sgn s : ℝ) : ℂ) • pauli j)

theorem pauli_expansion (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X = (1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ j : Fin 3, (X * pauli j).trace • pauli j) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three, pauli, Matrix.mul_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem trace_applyMat {d : ℕ} (N : QuantumChannel d 2) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (N.applyMat ρ).trace = ρ.trace := by
  unfold QuantumChannel.applyMat
  rw [Matrix.trace_sum]
  have h : ∀ a, (N.kraus a * ρ * (N.kraus a)ᴴ).trace = (ρ * ((N.kraus a)ᴴ * N.kraus a)).trace := by
    intro a
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp_rw [h, ← Matrix.trace_sum, ← Matrix.mul_sum, N.tracePreserving, Matrix.mul_one]

theorem trace_applyMat_mul_pauli {d : ℕ} (N : QuantumChannel d 2)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (j : Fin 3) :
    (N.applyMat ρ * pauli j).trace = (ρ * adjPauli N j).trace := by
  unfold QuantumChannel.applyMat adjPauli
  rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The channel acts as the explicit measure-and-prepare map (any `R ≠ 0`). -/
theorem applyMat_eq_measurePrepare {d : ℕ} (N : QuantumChannel d 2) {R : ℝ} (hR : R ≠ 0)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    N.applyMat ρ = ∑ j : Fin 3, ∑ s : Bool, (ρ * effect N R j s).trace • prep R j s := by
  conv_lhs => rw [pauli_expansion (N.applyMat ρ)]
  simp_rw [trace_applyMat, trace_applyMat_mul_pauli]
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  simp only [effect, prep, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, sgn, ite_true,
    Bool.false_eq_true, ite_false, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_add, Fin.sum_univ_three, smul_eq_mul]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- The effects sum to the identity. -/
theorem sum_effect {d : ℕ} (N : QuantumChannel d 2) (R : ℝ) :
    ∑ j : Fin 3, ∑ s : Bool, effect N R j s = 1 := by
  ext i k
  simp only [effect, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, sgn, ite_true,
    Bool.false_eq_true, ite_false, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  push_cast
  ring

theorem effect_posSemidef {d : ℕ} (N : QuantumChannel d 2) {R : ℝ} (hR : 0 < R) (j : Fin 3)
    (hplus : ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + adjPauli N j).PosSemidef)
    (hminus : ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - adjPauli N j).PosSemidef)
    (s : Bool) : (effect N R j s).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((1 / (6 * R) : ℝ) : ℂ) := by
    exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (6 * R))
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  cases s
  · have : effect N R j false = ((1 / (6 * R) : ℝ) : ℂ) •
        ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - adjPauli N j) := by
      ext i k
      simp only [effect, sgn, Bool.false_eq_true, ite_false, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [this]; exact hminus.smul hc
  · have : effect N R j true = ((1 / (6 * R) : ℝ) : ℂ) •
        ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + adjPauli N j) := by
      ext i k
      simp only [effect, sgn, ite_true, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [this]; exact hplus.smul hc

/-- Rank-one projector `(1 + s σ_j)/2`. -/
noncomputable def proj (j : Fin 3) (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ((sgn s : ℝ) : ℂ) • pauli j)

theorem proj_posSemidef (j : Fin 3) (s : Bool) : (proj j s).PosSemidef := by
  have h : proj j s = (proj j s)ᴴ * proj j s := by
    ext a b
    fin_cases j <;> cases s <;> fin_cases a <;> fin_cases b <;>
      simp [proj, pauli, sgn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring_nf
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem prep_eq_mix (R : ℝ) (j : Fin 3) (s : Bool) :
    prep R j s = (((1 + 3 * R * sgn s) / 2 : ℝ) : ℂ) • proj j true +
      (((1 - 3 * R * sgn s) / 2 : ℝ) : ℂ) • proj j false := by
  ext a b
  simp only [prep, proj, sgn, ite_true, Bool.false_eq_true, ite_false, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem prep_posSemidef {R : ℝ} (hR0 : 0 ≤ R) (hR : 3 * R ≤ 1) (j : Fin 3) (s : Bool) :
    (prep R j s).PosSemidef := by
  have hs : sgn s = 1 ∨ sgn s = -1 := by cases s <;> simp [sgn]
  have h1 : (0 : ℂ) ≤ (((1 + 3 * R * sgn s) / 2 : ℝ) : ℂ) := by
    have : (0 : ℝ) ≤ (1 + 3 * R * sgn s) / 2 := by rcases hs with h | h <;> rw [h] <;> linarith
    exact_mod_cast this
  have h2 : (0 : ℂ) ≤ (((1 - 3 * R * sgn s) / 2 : ℝ) : ℂ) := by
    have : (0 : ℝ) ≤ (1 - 3 * R * sgn s) / 2 := by rcases hs with h | h <;> rw [h] <;> linarith
    exact_mod_cast this
  rw [prep_eq_mix]
  exact ((proj_posSemidef j true).smul h1).add ((proj_posSemidef j false).smul h2)

theorem prep_trace (R : ℝ) (j : Fin 3) (s : Bool) : (prep R j s).trace = 1 := by
  fin_cases j <;>
    simp [prep, pauli, Matrix.trace, Fin.sum_univ_two] <;> ring

/-- **Main theorem.** A qubit-output channel whose adjoint Pauli observables satisfy
`-R·1 ≤ N†(σ_j) ≤ R·1` with `0 < R ≤ 1/3` is the measure-and-prepare map with PSD effects
`E_{j,s}` summing to `1` and density-matrix preparations `ρ_{j,s}`; hence it is entanglement
breaking. -/
theorem measurePrepare_of_small_adjPauli {d : ℕ} (N : QuantumChannel d 2) {R : ℝ}
    (hR : 0 < R) (hR3 : 3 * R ≤ 1)
    (hplus : ∀ j, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + adjPauli N j).PosSemidef)
    (hminus : ∀ j, ((R : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - adjPauli N j).PosSemidef) :
    (∀ j s, (effect N R j s).PosSemidef) ∧
    (∑ j : Fin 3, ∑ s : Bool, effect N R j s = 1) ∧
    (∀ j s, (prep R j s).PosSemidef ∧ (prep R j s).trace = 1) ∧
    (∀ ρ : Matrix (Fin d) (Fin d) ℂ,
      N.applyMat ρ = ∑ j : Fin 3, ∑ s : Bool, (ρ * effect N R j s).trace • prep R j s) :=
  ⟨fun j s => effect_posSemidef N hR j (hplus j) (hminus j) s, sum_effect N R,
    fun j s => ⟨prep_posSemidef hR.le hR3 j s, prep_trace R j s⟩,
    applyMat_eq_measurePrepare N hR.ne'⟩

run_cmd do
  for result in #[``measurePrepare_of_small_adjPauli, ``applyMat_eq_measurePrepare,
      ``pauli_expansion] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.QubitOutputEntanglementBreaking
