import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryState
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDProduct
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Fixed controls and dephasing act independently of retained spectator
memory. This uses the actual ancilla-first numbering of the controlled model. -/

open InfoTheory
open scoped Matrix Kronecker

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d e a b : ℕ} {K : Type} [Fintype K]

private theorem reindex_mul_product {ι κ υ : Type*} [Fintype κ] {ι' κ' υ' : Type*}
    [Fintype κ'] (g : ι ≃ ι') (f : κ ≃ κ') (h : υ ≃ υ')
    (M : Matrix ι κ ℂ) (N : Matrix κ υ ℂ) :
    Matrix.reindex g f M * Matrix.reindex f h N = Matrix.reindex g h (M*N) := by
  simpa only [Matrix.reindex_apply] using (Matrix.submatrix_mul_equiv M N g.symm f.symm h.symm)

private theorem reindex_finset_sum {ι κ ι' κ' α : Type*} {s : Finset α}
    (g : ι ≃ ι') (f : κ ≃ κ') (A : α → Matrix ι κ ℂ) :
    (∑ i ∈ s, Matrix.reindex g f (A i)) = Matrix.reindex g f (∑ i ∈ s, A i) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.sum_apply]

private theorem memory_product_sum {ι κ υ ω α : Type*} {s : Finset α}
    (A : Matrix ι κ ℂ) (B : α → Matrix υ ω ℂ) :
    (∑ k ∈ s, A ⊗ₖ B k) = A ⊗ₖ (∑ k ∈ s, B k) := by
  ext i j
  simp [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]


/-- Simultaneous changes of input and output basis numbering preserve a
finite Kraus channel and its trace-preserving identity. -/
def reindexFixedChannel {d' e' : ℕ} (N : QuantumChannel d e)
    (u : Fin d ≃ Fin d') (v : Fin e ≃ Fin e') : QuantumChannel d' e' where
  numKraus := N.numKraus
  kraus := fun k => Matrix.reindex v u (N.kraus k)
  tracePreserving := by
    simp only [Matrix.conjTranspose_reindex, reindex_mul_product, reindex_finset_sum, N.tracePreserving]
    exact (Matrix.reindexRingEquiv ℂ u).map_one

/-- Relabelled channels act on relabelled input matrices exactly. -/
theorem reindexFixedChannel_apply {d' e' : ℕ} (N : QuantumChannel d e)
    (u : Fin d ≃ Fin d') (v : Fin e ≃ Fin e') (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (reindexFixedChannel N u v).applyMat (Matrix.reindex u u ρ) =
      Matrix.reindex v v (N.applyMat ρ) := by
  simp only [QuantumChannel.applyMat,reindexFixedChannel,Matrix.conjTranspose_reindex,
    reindex_mul_product,reindex_finset_sum]
  rfl

/-- A fixed finite Kraus control acting on the selected subsystem and as
identity on every spectator memory coordinate. -/
def controlWithSpectators (a : ℕ) (N : QuantumChannel d e) : QuantumChannel (a*d) (a*e) where
  numKraus := N.numKraus
  kraus := fun k => Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ N.kraus k)
  tracePreserving := by
    simp only [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      reindex_mul_product, ← Matrix.mul_kronecker_mul, Matrix.one_mul, reindex_finset_sum,
      memory_product_sum, N.tracePreserving, Matrix.one_kronecker_one]
    exact (Matrix.reindexRingEquiv ℂ finProdFinEquiv).map_one

/-- The spectator extension of a physical control has exactly the expected
action on independent memory and selected-system inputs. -/
theorem controlWithSpectators_apply_product (N : QuantumChannel d e)
    (P : Matrix (Fin a) (Fin a) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) :
    (controlWithSpectators a N).applyMat (Matrix.reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ Q)) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (P ⊗ₖ N.applyMat Q) := by
  simp only [controlWithSpectators, QuantumChannel.applyMat, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, reindex_mul_product,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, reindex_finset_sum, memory_product_sum]
  rfl


/-- A fixed Kraus control acts on every spectator matrix block as the
same selected-system channel, also for entangled spectator inputs. -/
theorem controlWithSpectators_apply_blocks (N : QuantumChannel d e)
    (ρ : Matrix (Fin (a*d)) (Fin (a*d)) ℂ) (r s : Fin a) (i j : Fin e) :
    (controlWithSpectators a N).applyMat ρ (stinespringBlockIndex r i) (stinespringBlockIndex s j) =
      N.applyMat (ρ.submatrix (stinespringBlockIndex r) (stinespringBlockIndex s)) i j := by
  classical
  simp only [controlWithSpectators, QuantumChannel.applyMat, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rw [← (finProdFinEquiv (m := a) (n := d)).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro b _
    rw [← (finProdFinEquiv (m := a) (n := d)).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp [Matrix.reindex_apply,Matrix.kronecker_apply,stinespringBlockIndex,Matrix.one_apply]
    · intro c _ hc
      simp [Matrix.reindex_apply,Matrix.kronecker_apply,stinespringBlockIndex,Matrix.one_apply,Ne.symm hc]
    · simp
  · intro c _ hc
    simp [Matrix.reindex_apply,Matrix.kronecker_apply,stinespringBlockIndex,Matrix.one_apply,Ne.symm hc]
  · simp

/-- Group the spectators and the selected tag into the noiseless ancilla. -/
def nestAncillaEquiv (a b d : ℕ) : Fin a × Fin (b*d) ≃ Fin ((a*b)*d) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm).trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)


/-- The natural-number regrouping of the selected tag with spectator
memory agrees with the physical ancilla-first basis equivalence. -/
def nestAncillaFinEquiv (a b d : ℕ) : Fin (a*(b*d)) ≃ Fin ((a*b)*d) :=
  finProdFinEquiv.symm.trans (nestAncillaEquiv a b d)

/-- A control on the selected probe and its tag, with the remaining
memory held fixed in the physical ancillary register. -/
def physicalControlWithSpectators (a : ℕ) (N : QuantumChannel (b*d) (b*d)) :
    QuantumChannel ((a*b)*d) ((a*b)*d) :=
  reindexFixedChannel (controlWithSpectators a N) (nestAncillaFinEquiv a b d)
    (nestAncillaFinEquiv a b d)

/-- The spectator and selected probe-tag states remain independent under
the physical control. -/
theorem physicalControlWithSpectators_apply_product (N : QuantumChannel (b*d) (b*d))
    (P : Matrix (Fin a) (Fin a) ℂ) (Q : Matrix (Fin (b*d)) (Fin (b*d)) ℂ) :
    (physicalControlWithSpectators a N).applyMat
      (Matrix.reindex (nestAncillaEquiv a b d) (nestAncillaEquiv a b d) (P ⊗ₖ Q)) =
        Matrix.reindex (nestAncillaEquiv a b d) (nestAncillaEquiv a b d) (P ⊗ₖ N.applyMat Q) := by
  have he (R : Matrix (Fin a × Fin (b*d)) (Fin a × Fin (b*d)) ℂ) :
      Matrix.reindex (nestAncillaFinEquiv a b d) (nestAncillaFinEquiv a b d)
        (Matrix.reindex finProdFinEquiv finProdFinEquiv R) =
        Matrix.reindex (nestAncillaEquiv a b d) (nestAncillaEquiv a b d) R := by
    ext i j
    simp [Matrix.reindex_apply,nestAncillaFinEquiv]
  rw [← he, physicalControlWithSpectators, reindexFixedChannel_apply, controlWithSpectators_apply_product, he]

/-- A dephasing interaction leaves all spectator memory factors unchanged,
including their off-diagonal entries. The tagged probe remains the selected
subsystem in the actual ancilla-first indexing. -/
theorem diagonalDephasingWithAncilla_apply_product (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (P : Matrix (Fin a) (Fin a) ℂ) (Q : Matrix (Fin (b*d)) (Fin (b*d)) ℂ) :
    diagonalDephasingWithAncilla (a := a*b) h J ω τ
      (Matrix.reindex (nestAncillaEquiv a b d) (nestAncillaEquiv a b d) (P ⊗ₖ Q)) =
      Matrix.reindex (nestAncillaEquiv a b d) (nestAncillaEquiv a b d)
        (P ⊗ₖ diagonalDephasingWithAncilla h J ω τ Q) := by
  ext x y
  obtain ⟨⟨r,i⟩,rfl⟩ := (finProdFinEquiv (m := a*b) (n := d)).surjective x
  obtain ⟨⟨s,j⟩,rfl⟩ := (finProdFinEquiv (m := a*b) (n := d)).surjective y
  obtain ⟨⟨rb,ri⟩,rfl⟩ := (finProdFinEquiv (m := a) (n := b)).surjective r
  obtain ⟨⟨sb,si⟩,rfl⟩ := (finProdFinEquiv (m := a) (n := b)).surjective s
  have he (m : Fin a) (n : Fin b) (k : Fin d) :
      nestAncillaEquiv a b d (m, stinespringBlockIndex n k) =
        stinespringBlockIndex (finProdFinEquiv (m,n)) k := by
    simp [nestAncillaEquiv, stinespringBlockIndex]
  change diagonalDephasingWithAncilla h J ω τ
    (Matrix.reindex (nestAncillaEquiv a b d) (nestAncillaEquiv a b d) (P ⊗ₖ Q))
    (stinespringBlockIndex (finProdFinEquiv (rb,ri)) i)
    (stinespringBlockIndex (finProdFinEquiv (sb,si)) j) = _
  have hr : (nestAncillaEquiv a b d).symm (finProdFinEquiv (finProdFinEquiv (rb,ri),i)) =
      (rb,stinespringBlockIndex ri i) := by
    apply (nestAncillaEquiv a b d).injective
    rw [Equiv.apply_symm_apply,he]
    rfl
  have hs : (nestAncillaEquiv a b d).symm (finProdFinEquiv (finProdFinEquiv (sb,si),j)) =
      (sb,stinespringBlockIndex si j) := by
    apply (nestAncillaEquiv a b d).injective
    rw [Equiv.apply_symm_apply,he]
    rfl
  rw [diagonalDephasingWithAncilla_apply, ← he rb ri i, ← he sb si j]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hr, hs,
    Matrix.kronecker_apply, diagonalDephasingWithAncilla_apply]
  ring


/-- Composition of fixed Kraus controls. Both controls can be applied
within one inter-interrogation interval. -/
def composeFixedChannel (P : QuantumChannel e b) (Q : QuantumChannel d e) : QuantumChannel d b where
  numKraus := Q.numKraus * P.numKraus
  kraus := fun k =>
    let (i,j) := finProdFinEquiv.symm k
    P.kraus j * Q.kraus i
  tracePreserving := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
    calc
      _ = ∑ i, (Q.kraus i)ᴴ * (∑ j, (P.kraus j)ᴴ * P.kraus j) * Q.kraus i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by rw [P.tracePreserving]; simpa only [Matrix.mul_one] using Q.tracePreserving

/-- The composed control applies the two channels in their physical order. -/
theorem composeFixedChannel_apply (P : QuantumChannel e b) (Q : QuantumChannel d e)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (composeFixedChannel P Q).applyMat ρ = P.applyMat (Q.applyMat ρ) := by
  unfold QuantumChannel.applyMat
  change (∑ k, (P.kraus (finProdFinEquiv.symm k).2 * Q.kraus (finProdFinEquiv.symm k).1) * ρ *
    (P.kraus (finProdFinEquiv.symm k).2 * Q.kraus (finProdFinEquiv.symm k).1)ᴴ) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_assoc]

private def permutationControlKraus (s : Fin d ≃ Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.reindex s (Equiv.refl _) 1

/-- The noiseless swap or relabelling of any two finite probe-memory
basis registers is a valid fixed Kraus control. -/
def permutationFixedChannel (s : Fin d ≃ Fin d) : QuantumChannel d d where
  numKraus := 1
  kraus := fun _ => permutationControlKraus s
  tracePreserving := by
    simp only [Fin.sum_univ_one, permutationControlKraus, Matrix.conjTranspose_reindex,
      Matrix.conjTranspose_one, reindex_mul_product, one_mul]
    rfl

/-- A permutation control acts by simultaneous row and column relabelling. -/
theorem permutationFixedChannel_apply (s : Fin d ≃ Fin d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (permutationFixedChannel s).applyMat ρ = Matrix.reindex s s ρ := by
  change (∑ _ : Fin 1, permutationControlKraus s * ρ * (permutationControlKraus s)ᴴ) = _
  simp only [Fin.sum_univ_one, permutationControlKraus, Matrix.conjTranspose_reindex,
    Matrix.conjTranspose_one]
  have hr : ρ = Matrix.reindex (Equiv.refl (Fin d)) (Equiv.refl (Fin d)) ρ := rfl
  nth_rw 1 [hr]
  rw [reindex_mul_product, reindex_mul_product, one_mul, mul_one]

private theorem trace_physical_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι ≃ κ) (M : Matrix ι ι ℂ) : (Matrix.reindex r r M).trace = M.trace := by
  change (∑ i, M (r.symm i) (r.symm i)) = (∑ j, M j j)
  exact r.symm.sum_comp fun j => M j j

/-- SLDs survive an exact change of basis numbering. -/
theorem isSLD_physical_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι ≃ κ) (ρ A L : Matrix ι ι ℂ) (h : IsSLD ρ A L) :
    IsSLD (Matrix.reindex r r ρ) (Matrix.reindex r r A) (Matrix.reindex r r L) := by
  refine ⟨?_,?_⟩
  · have he := h.1.eq
    change (Matrix.reindex r r L)ᴴ = Matrix.reindex r r L
    rw [Matrix.conjTranspose_reindex,he]
  · rw [h.2,reindex_mul_product,reindex_mul_product]
    rfl

/-- SLD information is exactly invariant under a change of basis numbering. -/
theorem sldInformation_physical_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι ≃ κ) (ρ L : Matrix ι ι ℂ) :
    sldInformation (Matrix.reindex r r ρ) (Matrix.reindex r r L) = sldInformation ρ L := by
  simp only [sldInformation,reindex_mul_product,trace_physical_reindex]

local notation "Register(" d "," m ")" => Matrix (Fin (d^m)) (Fin (d^m)) ℂ

private def registerStepEquiv (d m : ℕ) : Fin (d^m) × Fin d ≃ Fin (d^(m+1)) :=
  finProdFinEquiv.trans (finCongr (Nat.pow_succ d m).symm)

/-- Tensor powers with the ancillary register on the left and the most
recent interaction on the right. -/
def repeatedPhysicalMatrix (ρ : Matrix (Fin d) (Fin d) ℂ) : (m : ℕ) → Register(d,m)
  | 0 => 1
  | m+1 => Matrix.reindex (registerStepEquiv d m) (registerStepEquiv d m) (repeatedPhysicalMatrix ρ m ⊗ₖ ρ)

/-- The product-rule tangent of the repeated density matrix. -/
def repeatedPhysicalTangent (ρ A : Matrix (Fin d) (Fin d) ℂ) : (m : ℕ) → Register(d,m)
  | 0 => 0
  | m+1 => Matrix.reindex (registerStepEquiv d m) (registerStepEquiv d m)
      (repeatedPhysicalTangent ρ A m ⊗ₖ ρ + repeatedPhysicalMatrix ρ m ⊗ₖ A)

private def repeatedPhysicalSLD (L : Matrix (Fin d) (Fin d) ℂ) : (m : ℕ) → Register(d,m)
  | 0 => 0
  | m+1 => Matrix.reindex (registerStepEquiv d m) (registerStepEquiv d m)
      (repeatedPhysicalSLD L m ⊗ₖ 1 + 1 ⊗ₖ L)

private theorem repeatedPhysicalMatrix_trace (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.trace = 1) (m : ℕ) :
    (repeatedPhysicalMatrix ρ m).trace = 1 := by
  induction m with
  | zero => change Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1; simp [Matrix.trace]
  | succ m ih => rw [repeatedPhysicalMatrix, trace_physical_reindex, Matrix.trace_kronecker, hρ, ih, mul_one]

private theorem repeatedPhysicalTangent_trace (ρ A : Matrix (Fin d) (Fin d) ℂ) (hA : A.trace = 0) (m : ℕ) :
    (repeatedPhysicalTangent ρ A m).trace = 0 := by
  induction m with
  | zero => exact Matrix.trace_zero (Fin (d^0)) ℂ
  | succ m ih => rw [repeatedPhysicalTangent, trace_physical_reindex, Matrix.trace_add, Matrix.trace_kronecker,
      Matrix.trace_kronecker, hA, ih, zero_mul, mul_zero, add_zero]

/-- The full finite output of m independent copies has exactly m times
one-copy QFI, including rank-deficient outputs. -/
theorem repeatedPhysicalInformation (ρ A L : Matrix (Fin d) (Fin d) ℂ) (hL : IsSLD ρ A L)
    (hρ : ρ.trace = 1) (hA : A.trace = 0) (m : ℕ) :
    ∃ U, IsSLD (repeatedPhysicalMatrix ρ m) (repeatedPhysicalTangent ρ A m) U ∧
      sldInformation (repeatedPhysicalMatrix ρ m) U = m * sldInformation ρ L := by
  refine ⟨repeatedPhysicalSLD L m,?_⟩
  induction m with
  | zero =>
    change IsSLD (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ∧
      sldInformation (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 = (0 : ℕ) * sldInformation ρ L
    simp [IsSLD,sldInformation,Matrix.IsHermitian]
  | succ m ih =>
    constructor
    · exact isSLD_physical_reindex (registerStepEquiv d m) _ _ _ (product_is_sld ih.1 hL)
    · simp only [repeatedPhysicalMatrix,repeatedPhysicalSLD,sldInformation_physical_reindex]
      rw [product_sld_information ih.1 hL (repeatedPhysicalMatrix_trace ρ hρ m) hρ
        (repeatedPhysicalTangent_trace ρ A hA m) hA, ih.2, Nat.cast_succ, add_mul, one_mul]

/-- Products of retained output paths differentiate entrywise by the
ordinary product rule. -/
theorem repeatedPhysicalMatrix_hasDerivAt (ρ : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i j, HasDerivAt (fun s => ρ s i j) (A i j) ω) (m : ℕ) (i j : Fin (d^m)) :
    HasDerivAt (fun s => repeatedPhysicalMatrix (ρ s) m i j)
      (repeatedPhysicalTangent (ρ ω) A m i j) ω := by
  induction m with
  | zero => exact hasDerivAt_const _ _
  | succ m ih =>
    rcases (registerStepEquiv d m).surjective i with ⟨⟨a,b⟩,rfl⟩
    rcases (registerStepEquiv d m).surjective j with ⟨⟨c,d⟩,rfl⟩
    simp only [repeatedPhysicalMatrix,repeatedPhysicalTangent,Matrix.reindex_apply,Matrix.submatrix_apply,
      Equiv.symm_apply_apply,Matrix.add_apply,Matrix.kronecker_apply]
    exact (ih a c).mul (hA b d)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
