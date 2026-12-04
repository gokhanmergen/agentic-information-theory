import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedSpinMoments
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SpinProductCode

/-! The one-body odd diagonal sector of spatially correlated Pauli jumps.
The diagonal projection retains exactly the Z jumps and the same-site
part of the mixed X–Y products in the Lindblad span. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {n : ℕ}

/-- The three Pauli axes in the physical model. -/
inductive SpinAxis where
  | x | y | z
  deriving DecidableEq

private def axisHasFlip : SpinAxis → Bool
  | .x | .y => true
  | .z => false

private def axisTransition (a : SpinAxis) (i : Fin n) (s : LogicalBits n) : LogicalBits n :=
  if axisHasFlip a then logicalSpinFlip i s else s

private def axisPhase (a : SpinAxis) (i : Fin n) (s : LogicalBits n) : ℂ :=
  match a with
  | .x => 1
  | .y => Complex.I * logicalSpinSign (s i)
  | .z => logicalSpinSign (s i)

/-- A local Pauli operator on the physical spin register. -/
def spinPauli (a : SpinAxis) (i : Fin n) : LogicalOperator n :=
  Matrix.of fun s t => if s = axisTransition a i t then axisPhase a i t else 0

@[simp] theorem spinPauli_x (i : Fin n) : spinPauli .x i = logicalPauliX i := rfl

@[simp] theorem spinPauli_y (i : Fin n) : spinPauli .y i = logicalPauliY i := rfl

theorem spinPauli_z (i : Fin n) :
    spinPauli .z i = Matrix.diagonal (fun s => (logicalSpinSign (s i) : ℂ)) := by
  classical
  ext s t
  by_cases h : s=t <;> simp [spinPauli,axisTransition,axisHasFlip,axisPhase,Matrix.diagonal_apply,h]

/-- A correlated jump accepts the physical coefficient vector
`√γ * A[:,k]` with the rate already included. -/
def spinPauliJump (a : SpinAxis) (v : Fin n → ℝ) : LogicalOperator n :=
  ∑ i, (v i : ℂ) • spinPauli a i

private theorem flip_at (i : Fin n) (s : LogicalBits n) : logicalSpinFlip i s i = !(s i) := by
  simp [logicalSpinFlip]

private theorem flip_away (i j : Fin n) (s : LogicalBits n) (h : j ≠ i) :
    logicalSpinFlip i s j = s j := by
  simp [logicalSpinFlip,Function.update_of_ne h]

private theorem flip_not_self (i : Fin n) (s : LogicalBits n) : s ≠ logicalSpinFlip i s := by
  intro he
  have H := congrFun he i
  rw [flip_at] at H
  cases hbit : s i <;> simp [hbit] at H

private theorem flip_flip_self (i : Fin n) (s : LogicalBits n) : logicalSpinFlip i (logicalSpinFlip i s) = s := by
  ext j
  by_cases hj : j=i
  · subst j; simp only [flip_at,Bool.not_not]
  · rw [flip_away i j _ hj,flip_away i j _ hj]

private theorem flip_flip_not_self (i j : Fin n) (s : LogicalBits n) (h : i ≠ j) :
    s ≠ logicalSpinFlip i (logicalSpinFlip j s) := by
  intro he
  have H := congrFun he i
  rw [flip_at,flip_away j i _ h] at H
  cases hbit : s i <;> simp [hbit] at H

private theorem entry_spinPauli_mul (a b : SpinAxis) (i j : Fin n) (s t : LogicalBits n) :
    (spinPauli a i * spinPauli b j) s t =
      if s = axisTransition a i (axisTransition b j t) then
        axisPhase a i (axisTransition b j t) * axisPhase b j t else 0 := by
  classical
  rw [Matrix.mul_apply,Finset.sum_eq_single (axisTransition b j t)]
  · by_cases hs : s = axisTransition a i (axisTransition b j t) <;> simp [spinPauli,hs]
  · intro k _ hk; simp [spinPauli,hk]
  · simp

/-- The complex linear projection taking the odd part of an operator's
diagonal under global spin reflection. -/
def oddSpinDiagonal : LogicalOperator n →ₗ[ℂ] (LogicalBits n → ℂ) where
  toFun O s := (O s s - O (fun i => !(s i)) (fun i => !(s i)))/2
  map_add' _ _ := by ext s; simp only [Matrix.add_apply,Pi.add_apply]; ring
  map_smul' _ _ := by ext s; simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem reflectedSign (b : Bool) :
    (logicalSpinSign (!b) : ℂ) = -(logicalSpinSign b : ℂ) := by cases b <;> simp [logicalSpinSign]

private theorem sign_product_self (b : Bool) :
    (logicalSpinSign b : ℂ) * (logicalSpinSign b : ℂ) = 1 := by cases b <;> simp [logicalSpinSign]

@[simp] theorem oddSpinDiagonal_one :
    oddSpinDiagonal (1 : LogicalOperator n) = 0 := by
  ext s; simp [oddSpinDiagonal, Matrix.one_apply]

/-- Only longitudinal single jumps survive the odd diagonal projection. -/
theorem oddSpinDiagonal_pauli (a : SpinAxis) (i : Fin n) (s : LogicalBits n) :
    oddSpinDiagonal (spinPauli a i) s = if a = .z then (logicalSpinSign (s i) : ℂ) else 0 := by
  classical
  cases a <;> change (spinPauli _ i s s - spinPauli _ i (fun j => !(s j)) (fun j => !(s j)))/2 = _
  · simp [spinPauli,axisTransition,axisHasFlip,flip_not_self]
  · simp [spinPauli,axisTransition,axisHasFlip,flip_not_self]
  · simp [spinPauli,axisTransition,axisHasFlip,axisPhase,reflectedSign]

/-- Among two-site Pauli products, only coincident X–Y and Y–X
survive, with opposite signs. -/
theorem oddSpinDiagonal_pauli_mul (a b : SpinAxis) (i j : Fin n) (s : LogicalBits n) :
    oddSpinDiagonal (spinPauli a i * spinPauli b j) s =
      if i=j then
        if a=.x ∧ b=.y then Complex.I * logicalSpinSign (s i) else
          if a=.y ∧ b=.x then -Complex.I * logicalSpinSign (s i) else 0
      else 0 := by
  classical
  change (((spinPauli a i * spinPauli b j) s s) -
    (spinPauli a i * spinPauli b j) (fun k => !(s k)) (fun k => !(s k)))/2 = _
  rw [entry_spinPauli_mul,entry_spinPauli_mul]
  by_cases h : i=j
  · subst j
    cases a <;> cases b <;>
      simp [axisTransition,axisHasFlip,axisPhase,flip_flip_self,flip_not_self,
        reflectedSign,flip_at,sign_product_self] <;> ring
  · cases a <;> cases b <;>
      simp [axisTransition,axisHasFlip,axisPhase,flip_flip_not_self,flip_not_self,reflectedSign,h] <;> ring

/-- The odd diagonal of the mixed commutator is twice the mixed
one-body term. In fact the entire commutator has this diagonal form. -/
theorem spinPauli_xy_commutator (i j : Fin n) :
    spinPauli .x i * spinPauli .y j - spinPauli .y j * spinPauli .x i =
      if i=j then (2*Complex.I) • spinPauli .z i else 0 := by
  classical
  have hc (s : LogicalBits n) (h : i ≠ j) :
      logicalSpinFlip i (logicalSpinFlip j s) = logicalSpinFlip j (logicalSpinFlip i s) := by
    ext k
    by_cases hi : k=i
    · subst k; rw [flip_at,flip_away j i _ h,flip_away j i _ h,flip_at]
    · by_cases hj : k=j
      · subst k; rw [flip_away i j _ hi,flip_at,flip_at,flip_away i j _ hi]
      · rw [flip_away i k _ hi,flip_away j k _ hj,flip_away j k _ hj,flip_away i k _ hi]
  ext s t
  rw [Matrix.sub_apply,entry_spinPauli_mul,entry_spinPauli_mul]
  by_cases hij : i=j
  · subst j
    by_cases hst : s=t
    · subst s
      simp [axisTransition,axisHasFlip,axisPhase,flip_flip_self,flip_at,reflectedSign,
        spinPauli,Matrix.smul_apply]
      ring
    · simp [axisTransition,axisHasFlip,axisPhase,flip_flip_self,hst,spinPauli]
  · simp [axisTransition,axisHasFlip,axisPhase,flip_away i j _ (Ne.symm hij),hc t hij,hij]

/-- Spatial columns of the on-site part of mixed jump products. -/
def mixedPauliColumn (u v : Fin n → ℝ) : Fin n → ℝ := u*v

/-- Diagonal spin eigenvalues represented over the complex field. -/
def complexSpinLinear : (Fin n → ℂ) →ₗ[ℂ] (LogicalBits n → ℂ) where
  toFun g s := ∑ i, g i * (logicalSpinSign (s i) : ℂ)
  map_add' _ _ := by
    ext s
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,Finset.mul_sum,mul_assoc]

private def complexColumn (g : Fin n → ℝ) : Fin n → ℂ := fun i => g i

theorem oddSpinDiagonal_pauliJump (a : SpinAxis) (v : Fin n → ℝ) :
    oddSpinDiagonal (spinPauliJump a v) =
      if a=.z then complexSpinLinear (complexColumn v) else 0 := by
  classical
  ext s
  simp only [spinPauliJump,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    oddSpinDiagonal_pauli,smul_eq_mul]
  cases a <;> simp [complexSpinLinear,complexColumn]

/-- A mixed two-axis product contributes just the componentwise product
of its two physical jump columns, with the Pauli phase. -/
theorem oddSpinDiagonal_pauliJump_mul (a b : SpinAxis) (u v : Fin n → ℝ) :
    oddSpinDiagonal (spinPauliJump a u * spinPauliJump b v) =
      if a=.x ∧ b=.y then Complex.I • complexSpinLinear (complexColumn (mixedPauliColumn u v)) else
      if a=.y ∧ b=.x then (-Complex.I) • complexSpinLinear (complexColumn (mixedPauliColumn u v)) else 0 := by
  classical
  ext s
  simp only [spinPauliJump,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,oddSpinDiagonal_pauli_mul]
  let phase (i : Fin n) : ℂ :=
    if a=.x ∧ b=.y then Complex.I * logicalSpinSign (s i) else
      if a=.y ∧ b=.x then -Complex.I * logicalSpinSign (s i) else 0
  have hi (j : Fin n) : (∑ i : Fin n, (u i:ℂ) * (if i=j then phase i else 0)) =
      (u j:ℂ) * phase j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  change (∑ j : Fin n, (v j:ℂ)*(∑ i : Fin n, (u i:ℂ)*(if i=j then phase i else 0))) = _
  simp only [hi]
  cases a <;> cases b <;>
    simp [complexSpinLinear,complexColumn,mixedPauliColumn,Finset.mul_sum,phase] <;>
    (apply Finset.sum_congr rfl; intro i _; ring)

/-- The mixed commutator as a full operator, including its
off-diagonal cancellation. -/
theorem spinPauliJump_xy_commutator (u v : Fin n → ℝ) :
    spinPauliJump .x u * spinPauliJump .y v - spinPauliJump .y v * spinPauliJump .x u =
      (2*Complex.I) • spinPauliJump .z (mixedPauliColumn u v) := by
  classical
  simp only [spinPauliJump,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => (v j:ℂ) • (u i:ℂ) • (spinPauli .x i * spinPauli .y j))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  have hterm (j : Fin n) :
      (v j:ℂ) • (u i:ℂ) • (spinPauli .x i * spinPauli .y j) -
        (u i:ℂ) • (v j:ℂ) • (spinPauli .y j * spinPauli .x i) =
        (u i:ℂ) • (v j:ℂ) • (if i=j then (2*Complex.I) • spinPauli .z i else 0) := by
    rw [smul_comm (v j:ℂ) (u i:ℂ), ← smul_sub, ← smul_sub, spinPauli_xy_commutator]
  simp only [hterm]
  rw [Finset.sum_eq_single i]
  · simp [mixedPauliColumn,smul_smul]
    congr 1
    ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp


/-- Every local physical Pauli is Hermitian in the computational basis
used by the moment and compression formulas. -/
theorem spinPauli_isHermitian (a : SpinAxis) (i : Fin n) : (spinPauli a i).IsHermitian := by
  classical
  have hflip (s t : LogicalBits n) : t=logicalSpinFlip i s ↔ s=logicalSpinFlip i t := by
    constructor <;> intro H <;> rw [H,flip_flip_self]
  apply Matrix.IsHermitian.ext
  intro s t
  cases a
  · simp [spinPauli,axisTransition,axisHasFlip,axisPhase,hflip t s]
  · by_cases h : s=logicalSpinFlip i t
    · have hr := (hflip s t).2 h
      have hs : (logicalSpinSign (s i):ℂ) = -(logicalSpinSign (t i):ℂ) := by
        rw [h,flip_at,reflectedSign]
      change star (if t=logicalSpinFlip i s then Complex.I*logicalSpinSign (s i) else 0) =
        (if s=logicalSpinFlip i t then Complex.I*logicalSpinSign (t i) else 0)
      rw [if_pos hr,if_pos h,hs]
      simp [Complex.star_def]
    · have hr : ¬ t=logicalSpinFlip i s := fun H => h ((hflip s t).1 H)
      simp [spinPauli,axisTransition,axisHasFlip,axisPhase,h,hr]
  · by_cases h : s=t
    · subst t
      simp [spinPauli,axisTransition,axisHasFlip,axisPhase,Complex.star_def]
    · simp [spinPauli,axisTransition,axisHasFlip,axisPhase,h,Ne.symm h]

/-- Rate-scaled sums of physical Pauli factors are Hermitian, for any
coefficient vector and including a vanishing physical rate. -/
theorem spinPauliJump_isHermitian (a : SpinAxis) (v : Fin n → ℝ) :
    (spinPauliJump a v).IsHermitian := by
  change (spinPauliJump a v)ᴴ = spinPauliJump a v
  simp only [spinPauliJump,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  rw [(spinPauli_isHermitian a i).eq]

/-- Transverse jumps have no diagonal entries. -/
theorem spinPauliJump_transverse_diag (a : SpinAxis) (ha : a ≠ .z)
    (v : Fin n → ℝ) (s : LogicalBits n) : spinPauliJump a v s s = 0 := by
  cases a <;> simp [spinPauliJump,spinPauli,axisTransition,axisHasFlip,flip_not_self] at ha ⊢

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
