import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryMemory
import Mathlib.Analysis.Matrix.Order

/-! Scheduling independent equal-duration interrogation blocks with
finite retained memory. -/

open InfoTheory
open scoped Matrix Kronecker ComplexOrder MatrixOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d a b : ℕ} {K : Type} [Fintype K]

/-- Reordering the noiseless ancilla basis commutes with the physical
probe interaction, including all off-diagonal ancilla blocks. -/
theorem diagonalDephasingWithAncilla_reindex
    (u : Fin a ≃ Fin b) (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (ρ : Matrix (Fin (a*d)) (Fin (a*d)) ℂ) :
    let e := finProdFinEquiv.symm.trans ((Equiv.prodCongr u (Equiv.refl (Fin d))).trans finProdFinEquiv)
    diagonalDephasingWithAncilla h J ω τ (Matrix.reindex e e ρ) =
      Matrix.reindex e e (diagonalDephasingWithAncilla h J ω τ ρ) := by
  dsimp only
  let e : Fin (a*d) ≃ Fin (b*d) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr u (Equiv.refl (Fin d))).trans finProdFinEquiv)
  have he (r : Fin a) (i : Fin d) : e (stinespringBlockIndex r i) = stinespringBlockIndex (u r) i := by
    simp [e,stinespringBlockIndex]
  change diagonalDephasingWithAncilla h J ω τ (Matrix.reindex e e ρ) =
    Matrix.reindex e e (diagonalDephasingWithAncilla h J ω τ ρ)
  ext x y
  obtain ⟨⟨r,i⟩,rfl⟩ := (finProdFinEquiv.trans e).surjective x
  obtain ⟨⟨s,j⟩,rfl⟩ := (finProdFinEquiv.trans e).surjective y
  change diagonalDephasingWithAncilla h J ω τ (Matrix.reindex e e ρ)
    (e (stinespringBlockIndex r i)) (e (stinespringBlockIndex s j)) =
      Matrix.reindex e e (diagonalDephasingWithAncilla h J ω τ ρ)
        (e (stinespringBlockIndex r i)) (e (stinespringBlockIndex s j))
  rw [he r i,he s j,diagonalDephasingWithAncilla_apply,← he r i,← he s j]
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,diagonalDephasingWithAncilla_apply]

private theorem posSemidef_tensor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (ρ ⊗ₖ σ).PosSemidef := by
  let p := CFC.sqrt ρ
  let q := CFC.sqrt σ
  have hp : pᴴ = p := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hq : qᴴ = q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hpp : pᴴ*p = ρ := by rw [hp]; exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hqq : qᴴ*q = σ := by rw [hq]; exact CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  rw [← hpp,← hqq,Matrix.mul_kronecker_mul,← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self (p ⊗ₖ q)

private def tensorDensityReindex {l m n : ℕ} (ρ : DensityMatrix l) (σ : DensityMatrix m)
    (e : Fin l × Fin m ≃ Fin n) : DensityMatrix n where
  mat := Matrix.reindex e e (ρ.mat ⊗ₖ σ.mat)
  posSemidef := (Matrix.posSemidef_submatrix_equiv e.symm).2 (posSemidef_tensor ρ.posSemidef σ.posSemidef)
  trace_one := by
    let f (i : Fin l × Fin m) := (ρ.mat ⊗ₖ σ.mat) i i
    change (∑ i, f (e.symm i)) = 1
    rw [e.symm.sum_comp f]
    change (ρ.mat ⊗ₖ σ.mat).trace = _
    rw [Matrix.trace_kronecker,ρ.trace_one,σ.trace_one,one_mul]

/-- The controlled physical matrix recurrence with a specified initial matrix. -/
def controlledMatrix {r : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (C : ℕ → QuantumChannel (r*d) (r*d)) (ρ : Matrix (Fin (r*d)) (Fin (r*d)) ℂ) :
    ℕ → Matrix (Fin (r*d)) (Fin (r*d)) ℂ
  | 0 => ρ
  | m+1 => (C m).applyMat (diagonalDephasingWithAncilla h J ω τ (controlledMatrix h J ω τ C ρ m))

theorem controlledMatrix_eq {r : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (C : ℕ → QuantumChannel (r*d) (r*d)) (ρ : DensityMatrix (r*d)) (m : ℕ) :
    controlledMatrix h J ω τ C ρ.mat m = diagonalControlledOutput h J ω τ C ρ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [controlledMatrix,diagonalControlledOutput,ih]

theorem controlledMatrix_congr {r : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (C D : ℕ → QuantumChannel (r*d) (r*d)) (ρ : Matrix (Fin (r*d)) (Fin (r*d)) ℂ) (m : ℕ)
    (hC : ∀ j, j < m → C j = D j) :
    controlledMatrix h J ω τ C ρ m = controlledMatrix h J ω τ D ρ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [controlledMatrix,controlledMatrix,hC m (by omega),ih (fun j hj => hC j (by omega))]

theorem controlledMatrix_append {r : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (C : ℕ → QuantumChannel (r*d) (r*d)) (ρ : Matrix (Fin (r*d)) (Fin (r*d)) ℂ) (m n : ℕ) :
    controlledMatrix h J ω τ C ρ (m+n) =
      controlledMatrix h J ω τ (fun j => C (m+j)) (controlledMatrix h J ω τ C ρ m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,controlledMatrix,controlledMatrix,ih]

private theorem controlledMatrix_lastControl {r : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (C : ℕ → QuantumChannel (r*d) (r*d)) (B : QuantumChannel (r*d) (r*d))
    (ρ : Matrix (Fin (r*d)) (Fin (r*d)) ℂ) (m : ℕ) (hm : 0 < m) :
    controlledMatrix h J ω τ (fun j => if j = m-1 then composeFixedChannel B (C j) else C j) ρ m =
      B.applyMat (controlledMatrix h J ω τ C ρ m) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+1 := ⟨m-1,by omega⟩
  rw [controlledMatrix,controlledMatrix]
  simp only [Nat.add_sub_cancel, if_pos,composeFixedChannel_apply]
  rw [controlledMatrix_congr h J ω τ _ C ρ n]
  intro j hj
  simp [show j ≠ n by omega]

private theorem controlledMatrix_reindex {r s : ℕ} (u : Fin r ≃ Fin s)
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (C : ℕ → QuantumChannel (r*d) (r*d))
    (ρ : Matrix (Fin (r*d)) (Fin (r*d)) ℂ) (m : ℕ) :
    let e := finProdFinEquiv.symm.trans ((Equiv.prodCongr u (Equiv.refl (Fin d))).trans finProdFinEquiv)
    controlledMatrix h J ω τ (fun j => reindexFixedChannel (C j) e e) (Matrix.reindex e e ρ) m =
      Matrix.reindex e e (controlledMatrix h J ω τ C ρ m) := by
  dsimp only
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [controlledMatrix,controlledMatrix,ih,diagonalDephasingWithAncilla_reindex u,reindexFixedChannel_apply]

/-- With spectators in an independent state, the full repeated controlled
channel makes exactly the selected subsystem follow its own schedule. -/
private theorem controlledMatrix_spectators {k r : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (C : ℕ → QuantumChannel (r*d) (r*d)) (S : Matrix (Fin k) (Fin k) ℂ)
    (ρ : Matrix (Fin (r*d)) (Fin (r*d)) ℂ) (m : ℕ) :
    let e := nestAncillaEquiv k r d
    controlledMatrix h J ω τ (fun j => physicalControlWithSpectators k (C j))
        (Matrix.reindex e e (S ⊗ₖ ρ)) m =
      Matrix.reindex e e (S ⊗ₖ controlledMatrix h J ω τ C ρ m) := by
  dsimp only
  induction m with
  | zero => rfl
  | succ m ih => rw [controlledMatrix,controlledMatrix,ih,diagonalDephasingWithAncilla_apply_product,
      physicalControlWithSpectators_apply_product]

private theorem productReindex_swap {ι κ Θ : Type*} (e : ι × κ ≃ Θ) (f : κ × ι ≃ Θ)
    (ρ : Matrix ι ι ℂ) (σ : Matrix κ κ ℂ) :
    Matrix.reindex ((e.symm.trans (Equiv.prodComm _ _)).trans f)
      ((e.symm.trans (Equiv.prodComm _ _)).trans f) (Matrix.reindex e e (ρ ⊗ₖ σ)) =
      Matrix.reindex f f (σ ⊗ₖ ρ) := by
  ext i j
  simp [Matrix.reindex_apply,Matrix.kronecker_apply,mul_comm]


private def serialAncillaEquiv (a b d : ℕ) : Fin ((a*d)*b) ≃ Fin ((b*d)*a) :=
  finCongr (by ac_rfl)

private def serialRetainedEquiv (a b d : ℕ) : Fin (((a*d)*b)*d) ≃ Fin (((b*d)*a)*d) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (serialAncillaEquiv a b d) (Equiv.refl (Fin d))).trans finProdFinEquiv)

private def registerScheduleFirst (a b d : ℕ) : Fin (b*d) × Fin (a*d) ≃ Fin (((b*d)*a)*d) :=
  nestAncillaEquiv (b*d) a d

private def registerScheduleSecond (a b d : ℕ) : Fin (a*d) × Fin (b*d) ≃ Fin (((b*d)*a)*d) :=
  (nestAncillaEquiv (a*d) b d).trans (serialRetainedEquiv a b d)

private def registerScheduleSwap (a b d : ℕ) : Fin (((b*d)*a)*d) ≃ Fin (((b*d)*a)*d) :=
  ((registerScheduleFirst a b d).symm.trans (Equiv.prodComm _ _)).trans (registerScheduleSecond a b d)

private def registerSecondControl (a b d : ℕ) (C : QuantumChannel (b*d) (b*d)) :
    QuantumChannel (((b*d)*a)*d) (((b*d)*a)*d) :=
  reindexFixedChannel (physicalControlWithSpectators (a*d) C) (serialRetainedEquiv a b d)
    (serialRetainedEquiv a b d)

private theorem registerSecondControl_id (a b d : ℕ) :
    registerSecondControl a b d (Bridge.idQuantumChannel (b*d)) = Bridge.idQuantumChannel (((b*d)*a)*d) := by
  have h₁ : physicalControlWithSpectators (a*d) (Bridge.idQuantumChannel (b*d)) =
      Bridge.idQuantumChannel (((a*d)*b)*d) := by
    classical
    have hEq : ∀ (e : Fin ((a*d)*(b*d)) ≃ Fin (((a*d)*b)*d)),
        Matrix.reindex e e (1 : Matrix (Fin ((a*d)*(b*d))) _ ℂ) = 1 :=
      fun e => (Matrix.reindexRingEquiv ℂ e).map_one
    change reindexFixedChannel (controlWithSpectators _ _) _ _ = _
    unfold reindexFixedChannel controlWithSpectators Bridge.idQuantumChannel
    congr 1
    funext k
    change Matrix.reindex (nestAncillaFinEquiv (a*d) b d) (nestAncillaFinEquiv (a*d) b d)
      (Matrix.reindex (finProdFinEquiv (m := a*d) (n := b*d)) finProdFinEquiv
        ((1 : Matrix (Fin (a*d)) _ ℂ) ⊗ₖ (1 : Matrix (Fin (b*d)) _ ℂ))) = 1
    rw [Matrix.one_kronecker_one]
    rw [show Matrix.reindex (finProdFinEquiv (m := a*d) (n := b*d)) finProdFinEquiv
      (1 : Matrix (Fin (a*d) × Fin (b*d)) _ ℂ) = 1 from (Matrix.reindexRingEquiv ℂ finProdFinEquiv).map_one,
      hEq]
  unfold registerSecondControl
  rw [h₁]
  have hEq : reindexFixedChannel (Bridge.idQuantumChannel (((a*d)*b)*d))
      (serialRetainedEquiv a b d) (serialRetainedEquiv a b d) = Bridge.idQuantumChannel (((b*d)*a)*d) := by
    unfold reindexFixedChannel Bridge.idQuantumChannel
    congr 1
    funext k
    exact (Matrix.reindexRingEquiv ℂ (serialRetainedEquiv a b d)).map_one
  exact hEq

private theorem controlledMatrix_second {a b : ℕ} (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (C : ℕ → QuantumChannel (b*d) (b*d)) (P : Matrix (Fin (a*d)) (Fin (a*d)) ℂ)
    (Q : Matrix (Fin (b*d)) (Fin (b*d)) ℂ) (m : ℕ) :
    controlledMatrix h J ω τ (fun j => registerSecondControl a b d (C j))
      (Matrix.reindex (registerScheduleSecond a b d) (registerScheduleSecond a b d) (P ⊗ₖ Q)) m =
      Matrix.reindex (registerScheduleSecond a b d) (registerScheduleSecond a b d)
        (P ⊗ₖ controlledMatrix h J ω τ C Q m) := by
  let g := nestAncillaEquiv (a*d) b d
  let e := serialRetainedEquiv a b d
  have hR (M : Matrix (Fin (a*d) × Fin (b*d)) _ ℂ) :
      Matrix.reindex (registerScheduleSecond a b d) (registerScheduleSecond a b d) M =
        Matrix.reindex e e (Matrix.reindex g g M) := rfl
  rw [hR]
  calc
    _ = Matrix.reindex e e (controlledMatrix h J ω τ
        (fun j => physicalControlWithSpectators (a*d) (C j)) (Matrix.reindex g g (P ⊗ₖ Q)) m) :=
      controlledMatrix_reindex (serialAncillaEquiv a b d) h J ω τ _ _ m
    _ = _ := by rw [controlledMatrix_spectators]; exact (hR _).symm

/-- Two finite schedules with the same subdivision time can be run
sequentially on one physical probe. The first output is kept in memory
while the second evolves. The last control of the combined schedule is
identity if the last control of the second schedule is identity. -/
theorem exists_serial_dephasing_schedule (h : Fin d → ℝ) (J : K → Fin d → ℝ) (τ : ℝ)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (C : ℕ → QuantumChannel (a*d) (a*d)) (D : ℕ → QuantumChannel (b*d) (b*d))
    (ρ : DensityMatrix (a*d)) (σ : DensityMatrix (b*d))
    (hD : D (n-1) = Bridge.idQuantumChannel (b*d)) :
    ∃ (E : ℕ → QuantumChannel (((b*d)*a)*d) (((b*d)*a)*d))
      (ι : DensityMatrix (((b*d)*a)*d)) (f : Fin (a*d) × Fin (b*d) ≃ Fin (((b*d)*a)*d)),
      E (m+n-1) = Bridge.idQuantumChannel (((b*d)*a)*d) ∧
      ∀ ω, diagonalControlledOutput h J ω τ E ι (m+n) = Matrix.reindex f f
        (diagonalControlledOutput h J ω τ C ρ m ⊗ₖ diagonalControlledOutput h J ω τ D σ n) := by
  let e := registerScheduleFirst a b d
  let f := registerScheduleSecond a b d
  let ι := tensorDensityReindex σ ρ e
  let sw := permutationFixedChannel (registerScheduleSwap a b d)
  let A (j : ℕ) := physicalControlWithSpectators (b*d) (C j)
  let A' (j : ℕ) := if j=m-1 then composeFixedChannel sw (A j) else A j
  let B (j : ℕ) := registerSecondControl a b d (D j)
  let E (j : ℕ) := if j < m then A' j else B (j-m)
  refine ⟨E,ι,f,?_,?_⟩
  · dsimp only [E, B]
    rw [if_neg (by omega : ¬m+n-1 < m), show m+n-1-m = n-1 by omega, hD]
    exact registerSecondControl_id a b d
  intro ω
  simp only [← controlledMatrix_eq]
  rw [controlledMatrix_append]
  have hE : controlledMatrix h J ω τ E ι.mat m = controlledMatrix h J ω τ A' ι.mat m :=
    controlledMatrix_congr h J ω τ E A' ι.mat m (fun j hj => if_pos hj)
  rw [hE]
  have hA' : controlledMatrix h J ω τ A' ι.mat m = sw.applyMat (controlledMatrix h J ω τ A ι.mat m) :=
    controlledMatrix_lastControl h J ω τ A sw ι.mat m hm
  rw [hA']
  have hA : controlledMatrix h J ω τ A ι.mat m =
      Matrix.reindex e e (σ.mat ⊗ₖ controlledMatrix h J ω τ C ρ.mat m) :=
    controlledMatrix_spectators h J ω τ C σ.mat ρ.mat m
  rw [hA]
  have hsw : sw.applyMat (Matrix.reindex e e (σ.mat ⊗ₖ controlledMatrix h J ω τ C ρ.mat m)) =
      Matrix.reindex f f (controlledMatrix h J ω τ C ρ.mat m ⊗ₖ σ.mat) := by
    dsimp only [sw]
    rw [permutationFixedChannel_apply]
    exact productReindex_swap e f σ.mat _
  rw [hsw]
  rw [controlledMatrix_congr h J ω τ _ B _ n (fun j _ => by simp [E])]
  exact controlledMatrix_second h J ω τ D _ _ n


/-- The retained physical density at each step of a fixed schedule. -/
def controlledDensity (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (hτ : 0 ≤ τ)
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) : ℕ → DensityMatrix (a*d)
  | 0 => ρ
  | m+1 => Bridge.applyDensity (C m)
      (diagonalDephasingDensityWithAncilla h J ω τ hτ (controlledDensity h J ω τ hτ C ρ m))

theorem controlledDensity_mat
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (hτ : 0 ≤ τ)
    (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d)) (m : ℕ) :
    (controlledDensity h J ω τ hτ C ρ m).mat = diagonalControlledOutput h J ω τ C ρ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [controlledDensity,Bridge.applyDensity,diagonalDephasingDensityWithAncilla_mat,
      ih,diagonalControlledOutput]

private theorem trace_derivative_eq_zero {l : ℕ} (ρ : ℝ → DensityMatrix l) (ω : ℝ)
    (T : Matrix (Fin l) (Fin l) ℂ) (hT : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (T i j) ω) :
    T.trace = 0 := by
  have hD : HasDerivAt (fun s => (ρ s).mat.trace) T.trace ω :=
    HasDerivAt.fun_sum (fun i _ => hT i i)
  simp only [(ρ _).trace_one] at hD
  exact hD.unique (hasDerivAt_const _ (1:ℂ))

private def equalStepInformationWitness (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (m : ℕ) (v : ℝ) : Prop :=
  ∃ (a : ℕ) (C : ℕ → QuantumChannel (a*d) (a*d)) (ρ : DensityMatrix (a*d))
    (B L : Matrix (Fin (a*d)) (Fin (a*d)) ℂ),
    C (m-1) = Bridge.idQuantumChannel (a*d) ∧
    let output := fun s => diagonalControlledOutput h J s τ C ρ m
    (∀ i j, HasDerivAt (fun s => output s i j) (B i j) ω) ∧
    IsSLD (output ω) B L ∧ v = sldInformation (output ω) L

private theorem equalStepInformationWitness_add (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (hτ : 0 ≤ τ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (u v : ℝ)
    (hu : equalStepInformationWitness h J ω τ m u) (hv : equalStepInformationWitness h J ω τ n v) :
    equalStepInformationWitness h J ω τ (m+n) (u+v) := by
  obtain ⟨a,C,ρ,P,L,_,hP,hL,hu⟩ := hu
  obtain ⟨b,D,σ,Q,M,hD,hQ,hM,hv⟩ := hv
  obtain ⟨E,ι,f,hE,hF⟩ := exists_serial_dephasing_schedule h J τ m n hm hn C D ρ σ hD
  let ρpath := fun s => diagonalControlledOutput h J s τ C ρ m
  let σpath := fun s => diagonalControlledOutput h J s τ D σ n
  let T := Matrix.reindex f f (P ⊗ₖ (σpath ω) + (ρpath ω) ⊗ₖ Q)
  let U := Matrix.reindex f f (L ⊗ₖ 1 + 1 ⊗ₖ M)
  refine ⟨(b*d)*a,E,ι,T,U,hE,?_,?_,?_⟩
  · intro i j
    simp only [hF,T,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.add_apply,Matrix.kronecker_apply]
    exact (hP (f.symm i).1 (f.symm j).1).mul (hQ (f.symm i).2 (f.symm j).2)
  · change IsSLD (diagonalControlledOutput h J ω τ E ι (m+n)) T U
    rw [hF]
    exact isSLD_physical_reindex f _ _ _ (product_is_sld hL hM)
  · change u+v = sldInformation (diagonalControlledOutput h J ω τ E ι (m+n)) U
    simp only [hF,U,sldInformation_physical_reindex,hu,hv]
    have trρ : (ρpath ω).trace = 1 := by
      dsimp only [ρpath]
      rw [← controlledDensity_mat h J ω τ hτ C ρ m]; exact (controlledDensity h J ω τ hτ C ρ m).trace_one
    have trσ : (σpath ω).trace = 1 := by
      dsimp only [σpath]
      rw [← controlledDensity_mat h J ω τ hτ D σ n]; exact (controlledDensity h J ω τ hτ D σ n).trace_one
    have trP := trace_derivative_eq_zero (fun s => controlledDensity h J s τ hτ C ρ m) ω P
      (by simpa only [controlledDensity_mat] using hP)
    have trQ := trace_derivative_eq_zero (fun s => controlledDensity h J s τ hτ D σ n) ω Q
      (by simpa only [controlledDensity_mat] using hQ)
    exact (product_sld_information hL hM trρ trσ trP trQ).symm

private theorem equalStepInformationWitness_nsmul (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (hτ : 0 ≤ τ) (m b : ℕ) (hm : 0 < m) (hb : 0 < b) (v : ℝ)
    (hv : equalStepInformationWitness h J ω τ m v) :
    equalStepInformationWitness h J ω τ (b*m) (b*v) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k; simpa only [zero_add,Nat.one_mul,Nat.cast_one,one_mul] using hv
    · simpa only [Nat.add_mul,Nat.one_mul,Nat.cast_succ,add_mul,one_mul] using
        equalStepInformationWitness_add h J ω τ hτ (k*m) m (Nat.mul_pos (Nat.pos_of_ne_zero hk) hm) hm
          _ v (ih (Nat.pos_of_ne_zero hk)) hv

/-- Repeating any positive-duration protocol b times is exactly
admissible at b times the duration, with b times the information. -/
theorem dephasingAdaptiveInformationValues_mul_mem (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω t : ℝ) (ht : 0 ≤ t) (b : ℕ) (hb : 0 < b) (v : ℝ)
    (hv : v ∈ dephasingAdaptiveInformationValues h J ω (t/b)) :
    (b:ℝ)*v ∈ dephasingAdaptiveInformationValues h J ω t := by
  obtain ⟨a,m,hm,C,ρ,B,L,hC,hB,hL,hv⟩ := hv
  have hτ : 0 ≤ (t/b)/m := by positivity
  have hw : equalStepInformationWitness h J ω ((t/b)/m) m v := ⟨a,C,ρ,B,L,hC,hB,hL,hv⟩
  have H := equalStepInformationWitness_nsmul h J ω _ hτ m b hm hb v hw
  rw [div_div,← Nat.cast_mul] at H
  obtain ⟨a,E,ι,T,U,hE,hT,hU,hI⟩ := H
  exact ⟨a,b*m,Nat.mul_pos hb hm,E,ι,T,U,hE,hT,hU,hI⟩


/-- In a nonempty probe Hilbert space the operational information set is
nonempty, even without intermediate control. -/
theorem dephasingAdaptiveInformationValues_nonempty (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω t : ℝ) (ht : 0 ≤ t) (hd : 0 < d) : (dephasingAdaptiveInformationValues h J ω t).Nonempty := by
  classical
  let s : Fin (1*d) := ⟨0,by simpa using hd⟩
  let ψ : Fin (1*d) → ℂ := Pi.single s 1
  have hψ : ∑ i, ‖ψ i‖^2 = 1 := by
    simp [ψ,Pi.single_apply,apply_ite norm]
  let ρ := Bridge.pureState ψ hψ
  let C : ℕ → QuantumChannel (1*d) (1*d) := fun _ => Bridge.idQuantumChannel (1*d)
  have hτ : 0 ≤ t/(1:ℕ) := by positivity
  obtain ⟨B,hB,⟨L,hL⟩,_⟩ := diagonalControlledOutput_information_le h J (t/(1:ℕ)) ω hτ 0 C ρ 1
  exact ⟨_,1,1,by omega,C,ρ,B,L,rfl,hB,hL,rfl⟩

/-- The optimum over finite protocols obeys operational repetition at an
integer number of equal-duration independent blocks. -/
theorem dephasingAdaptiveInformation_sup_mul_le (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (ω t : ℝ) (ht : 0 ≤ t) (hd : 0 < d) (b : ℕ) (hb : 0 < b) :
    (b:ℝ)*sSup (dephasingAdaptiveInformationValues h J ω (t/b)) ≤
      sSup (dephasingAdaptiveInformationValues h J ω t) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [mul_comm (b:ℝ), ← le_div_iff₀ hb']
  apply csSup_le (dephasingAdaptiveInformationValues_nonempty h J ω (t/b) (by positivity) hd)
  intro v hv
  apply (le_div_iff₀ hb').2
  rw [mul_comm]
  exact le_csSup (dephasingAdaptiveInformationValues_bddAbove h J ω t ht)
    (dephasingAdaptiveInformationValues_mul_mem h J ω t ht b hb v hv)


end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
