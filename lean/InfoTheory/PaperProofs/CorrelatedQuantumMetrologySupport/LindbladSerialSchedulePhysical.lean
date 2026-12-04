import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladSerialScheduleTensor
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladNumbering
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladEulerZeroGaugeLimit

/-! Exact register scheduling on one physical probe with finite retained memory. -/

open InfoTheory ContinuousLinearMap
open scoped BigOperators ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {P A R U K : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [Fintype K]
variable {a r d : ℕ}

local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℂ

private theorem serialReindex_trans {I J O : Type*} (e : I ≃ J) (f : J ≃ O) (X : Matrix I I ℂ) :
    Matrix.reindex (e.trans f) (e.trans f) X = Matrix.reindex f f (Matrix.reindex e e X) := by
  rfl

private theorem serialReindex_prod {I J O Q : Type*} (e : I ≃ J) (f : O ≃ Q)
    (X : Matrix I I ℂ) (Y : Matrix O O ℂ) :
    Matrix.reindex (e.prodCongr f) (e.prodCongr f) (X ⊗ₖ Y) =
      Matrix.reindex e e X ⊗ₖ Matrix.reindex f f Y := by
  rfl

private theorem serialReindex_swap {I J O Q : Type*} (e : I × J ≃ O) (f : J × I ≃ Q)
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    Matrix.reindex (e.symm.trans ((Equiv.prodComm _ _).trans f))
      (e.symm.trans ((Equiv.prodComm _ _).trans f)) (Matrix.reindex e e (X ⊗ₖ Y)) =
      Matrix.reindex f f (Y ⊗ₖ X) := by
  ext i j
  simp [Matrix.reindex_apply, mul_comm]

private def serialProbeSplit (u : U ≃ A × R) : P × U ≃ (P × A) × R :=
  ((Equiv.refl P).prodCongr u).trans (Equiv.prodAssoc P A R).symm

private def serialFactorNumbering (u : U ≃ A × R) (e : P × U ≃ Fin d)
    (ea : P × A ≃ Fin a) (er : R ≃ Fin r) : Fin a × Fin r ≃ Fin d :=
  (ea.symm.prodCongr er.symm).trans ((serialProbeSplit u).symm.trans e)

omit [Fintype P] [DecidableEq P] [Fintype A] [Fintype R] [Fintype U] in
private theorem serialProbeSplit_ancilla (u : U ≃ A × R) (H : Matrix P P ℂ) :
    Matrix.reindex (serialProbeSplit u) (serialProbeSplit u) (withNoiselessAncilla H) =
      (withNoiselessAncilla (A := A) H) ⊗ₖ (1 : Matrix R R ℂ) := by
  ext ⟨⟨i,b⟩,s⟩ ⟨⟨j,c⟩,q⟩
  by_cases hbc : b = c <;> by_cases hsq : s = q <;>
    simp [serialProbeSplit, Matrix.reindex_apply, withNoiselessAncilla, show u.symm (b,s) = u.symm (c,q) ↔
        b = c ∧ s = q by simp, hbc, hsq]

private theorem serialFactorNumbering_ancilla (u : U ≃ A × R) (e : P × U ≃ Fin d)
    (ea : P × A ≃ Fin a) (er : R ≃ Fin r) (H : Matrix P P ℂ) :
    Matrix.reindex e e (withNoiselessAncilla H) =
      Matrix.reindex (serialFactorNumbering u e ea er) (serialFactorNumbering u e ea er)
        (Matrix.reindex ea ea (withNoiselessAncilla H) ⊗ₖ (1 : Mat[r])) := by
  let g := serialProbeSplit (P := P) u
  let p := ea.prodCongr er
  let f := serialFactorNumbering u e ea er
  have he : (g.trans p).trans f = e := by
    apply Equiv.ext
    intro i
    change e (g.symm (p.symm (p (g i)))) = e i
    simp only [Equiv.symm_apply_apply]
  have h1 : Matrix.reindex er er (1 : Matrix R R ℂ) = 1 :=
    (Matrix.reindexRingEquiv ℂ er).map_one
  calc
    Matrix.reindex e e (withNoiselessAncilla H) =
        Matrix.reindex ((g.trans p).trans f) ((g.trans p).trans f)
          (withNoiselessAncilla H) :=
      congrArg (fun k => Matrix.reindex k k (withNoiselessAncilla H)) he.symm
    _ = _ := by
      rw [serialReindex_trans, serialReindex_trans, serialProbeSplit_ancilla, serialReindex_prod, h1]

private theorem serialEvolution_apply (H : Matrix P P ℂ) (J : K → Matrix P P ℂ)
    (u : U ≃ A × R) (e : P × U ≃ Fin d) (ea : P × A ≃ Fin a) (er : R ≃ Fin r)
    (ω τ : ℝ) (x : Mat[a]) (z : Mat[r]) :
    let f := serialFactorNumbering u e ea er
    numberedLindbladEvolution (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k))
      e ω τ (Matrix.reindex f f (x ⊗ₖ z)) =
      Matrix.reindex f f
        (numberedLindbladEvolution (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k))
          ea ω τ x ⊗ₖ z) := by
  dsimp only
  let f := serialFactorNumbering u e ea er
  rw [numberedLindbladEvolution_eq_reindexed, numberedLindbladEvolution_eq_reindexed,
    serialFactorNumbering_ancilla u e ea er H]
  simp only [serialFactorNumbering_ancilla u e ea er]
  rw [← matrixLindbladEvolution_reindex _ _ f]
  simp only [matrixOperatorCompression_apply, matrixReindexCLM_apply]
  have hback : Matrix.reindex f.symm f.symm (Matrix.reindex f f (x ⊗ₖ z)) = x ⊗ₖ z := by
    ext i j
    simp [Matrix.reindex_apply]
  rw [hback, matrixLindbladEvolution_kronecker_spectator]

private def serialControl (f : Fin a × Fin r ≃ Fin d) (C : QuantumChannel a a) : QuantumChannel d d :=
  let u := (finProdFinEquiv (m := r) (n := a)).symm.trans ((Equiv.prodComm _ _).trans f)
  reindexFixedChannel (controlWithSpectators r C) u u

private theorem serialControl_apply (f : Fin a × Fin r ≃ Fin d) (C : QuantumChannel a a)
    (x : Mat[a]) (z : Mat[r]) :
    (serialControl f C).applyMat (Matrix.reindex f f (x ⊗ₖ z)) =
      Matrix.reindex f f (C.applyMat x ⊗ₖ z) := by
  let p := finProdFinEquiv (m := r) (n := a)
  let u := p.symm.trans ((Equiv.prodComm _ _).trans f)
  have hswap (y : Mat[a]) : Matrix.reindex u u (Matrix.reindex p p (z ⊗ₖ y)) =
      Matrix.reindex f f (y ⊗ₖ z) :=
    serialReindex_swap p f z y
  change (reindexFixedChannel (controlWithSpectators r C) u u).applyMat _ = _
  rw [← hswap x, reindexFixedChannel_apply, controlWithSpectators_apply_product, hswap]

private theorem serialControl_id (f : Fin a × Fin r ≃ Fin d) :
    serialControl f (Bridge.idQuantumChannel a) = Bridge.idQuantumChannel d := by
  unfold serialControl reindexFixedChannel controlWithSpectators Bridge.idQuantumChannel
  dsimp only
  congr 1
  funext k
  rw [Matrix.one_kronecker_one]
  rw [show Matrix.reindex (finProdFinEquiv (m := r) (n := a)) finProdFinEquiv
    (1 : Matrix (Fin r × Fin a) _ ℂ) = 1 from (Matrix.reindexRingEquiv ℂ finProdFinEquiv).map_one]
  exact (Matrix.reindexRingEquiv ℂ
    ((finProdFinEquiv (m := r) (n := a)).symm.trans ((Equiv.prodComm _ _).trans f))).map_one

private lemma serialControlled_succ (T : Mat[d] →L[ℝ] Mat[d])
    (C : ℕ → QuantumChannel d d) (x : Mat[d]) (m : ℕ) :
    lindbladLinearControlledOutput T C x (m+1) =
      (C m).applyMat (T (lindbladLinearControlledOutput T C x m)) :=
  quantumChannelCLM_apply _ _

private lemma serialControlled_eq (H : Matrix U U ℂ) (J : K → Matrix U U ℂ)
    (e : U ≃ Fin d) (ω τ : ℝ) (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d) (m : ℕ) :
    lindbladLinearControlledOutput (numberedLindbladEvolution H J e ω τ) C ρ.mat m =
      lindbladControlledOutput H J e ω τ C ρ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [serialControlled_succ, lindbladControlledOutput, ih]

private lemma serialControlled_congr (T : Mat[d] →L[ℝ] Mat[d])
    (C D : ℕ → QuantumChannel d d) (x : Mat[d]) (m : ℕ) (h : ∀ j, j < m → C j = D j) :
    lindbladLinearControlledOutput T C x m = lindbladLinearControlledOutput T D x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [serialControlled_succ, serialControlled_succ, h m (by omega), ih (fun j hj => h j (by omega))]

private lemma serialControlled_append (T : Mat[d] →L[ℝ] Mat[d])
    (C : ℕ → QuantumChannel d d) (x : Mat[d]) (m n : ℕ) :
    lindbladLinearControlledOutput T C x (m+n) =
      lindbladLinearControlledOutput T (fun j => C (m+j))
        (lindbladLinearControlledOutput T C x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, serialControlled_succ, serialControlled_succ, ih]

private lemma serialControlled_last (T : Mat[d] →L[ℝ] Mat[d])
    (C : ℕ → QuantumChannel d d) (B : QuantumChannel d d) (x : Mat[d]) (m : ℕ) (hm : 0 < m) :
    lindbladLinearControlledOutput T (fun j => if j = m-1 then composeFixedChannel B (C j) else C j) x m =
      B.applyMat (lindbladLinearControlledOutput T C x m) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+1 := ⟨m-1, by omega⟩
  rw [serialControlled_succ, serialControlled_succ]
  simp only [Nat.add_sub_cancel, ite_eq_left, composeFixedChannel_apply]
  rw [serialControlled_congr T _ C x k]
  intro j hj
  simp [show j ≠ k by omega]

private lemma serialControlled_spectator (H : Matrix P P ℂ) (J : K → Matrix P P ℂ)
    (u : U ≃ A × R) (e : P × U ≃ Fin d) (ea : P × A ≃ Fin a) (er : R ≃ Fin r)
    (ω τ : ℝ) (x : Mat[a]) (z : Mat[r]) (C : ℕ → QuantumChannel a a) (m : ℕ) :
    let f := serialFactorNumbering u e ea er
    let T := numberedLindbladEvolution (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k)) e ω τ
    let T₁ := numberedLindbladEvolution (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k)) ea ω τ
    lindbladLinearControlledOutput T (fun j => serialControl f (C j))
        (Matrix.reindex f f (x ⊗ₖ z)) m =
      Matrix.reindex f f (lindbladLinearControlledOutput T₁ C x m ⊗ₖ z) := by
  dsimp only
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [serialControlled_succ, serialControlled_succ, ih, serialEvolution_apply H J u e ea er,
      serialControl_apply]

private def serialTensorDensity {b : ℕ} (ρ : DensityMatrix a) (σ : DensityMatrix b)
    (f : Fin a × Fin b ≃ Fin d) : DensityMatrix d where
  mat := Matrix.reindex f f (ρ.mat ⊗ₖ σ.mat)
  posSemidef :=
    (Matrix.posSemidef_submatrix_equiv f.symm).2 (ρ.posSemidef.kronecker σ.posSemidef)
  trace_one := by
    let g (i : Fin a × Fin b) := (ρ.mat ⊗ₖ σ.mat) i i
    change (∑ i, g (f.symm i)) = 1
    rw [f.symm.sum_comp g]
    change (ρ.mat ⊗ₖ σ.mat).trace = _
    rw [Matrix.trace_kronecker, ρ.trace_one, σ.trace_one, one_mul]

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Two equal-step Lindblad schedules can use the same physical probe in
succession. A fixed permutation stores the first output in noiseless memory
while the second register evolves. The final controlled state is their tensor
product up to the fixed choice of basis. -/
theorem exists_serial_lindblad_schedule {b : ℕ}
    (H : Matrix P P ℂ) (J : K → Matrix P P ℂ) (τ : ℝ)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ea : P × A ≃ Fin a) (eb : P × B ≃ Fin b)
    (C : ℕ → QuantumChannel a a) (D : ℕ → QuantumChannel b b)
    (ρ : DensityMatrix a) (σ : DensityMatrix b)
    (hD : D (n-1) = Bridge.idQuantumChannel b) :
    letI : DecidableEq (A × (Fin (Fintype.card P) × B)) := Classical.decEq _
    ∃ (e : P × (A × (Fin (Fintype.card P) × B)) ≃ Fin (a*b))
      (E : ℕ → QuantumChannel (a*b) (a*b)) (ι : DensityMatrix (a*b))
      (f : Fin b × Fin a ≃ Fin (a*b)),
      E (m+n-1) = Bridge.idQuantumChannel (a*b) ∧
      ∀ ω, lindbladControlledOutput (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k))
        e ω τ E ι (m+n) =
        Matrix.reindex f f
          (lindbladControlledOutput (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k))
            eb ω τ D σ n ⊗ₖ
          lindbladControlledOutput (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k))
            ea ω τ C ρ m) := by
  letI : DecidableEq (A × (Fin (Fintype.card P) × B)) := Classical.decEq _
  let ep := Fintype.equivFin P
  let u := (Equiv.refl A).prodCongr (ep.symm.prodCongr (Equiv.refl B))
  let v : A × (Fin (Fintype.card P) × B) ≃ B × (P × A) :=
    { toFun := fun p => (p.2.2, ep.symm p.2.1, p.1)
      invFun := fun p => (p.2.2, ep p.2.1, p.1)
      left_inv := by rintro ⟨a,p,b⟩; simp
      right_inv := by rintro ⟨b,p,a⟩; simp }
  let e := (serialProbeSplit (P := P) u).trans ((ea.prodCongr eb).trans finProdFinEquiv)
  let p := serialFactorNumbering u e ea eb
  let f := serialFactorNumbering v e eb ea
  let ι := serialTensorDensity ρ σ p
  let sw := permutationFixedChannel ((p.symm.trans (Equiv.prodComm _ _)).trans f)
  let C₁ (j : ℕ) := serialControl p (C j)
  let C₂ (j : ℕ) := serialControl f (D j)
  let C₁' (j : ℕ) := if j = m-1 then composeFixedChannel sw (C₁ j) else C₁ j
  let E (j : ℕ) := if j < m then C₁' j else C₂ (j-m)
  refine ⟨e, E, ι, f, ?_, ?_⟩
  · dsimp only [E, C₂]
    rw [ite_eq_right (by omega : ¬ m+n-1 < m), show m+n-1-m = n-1 by omega, hD, serialControl_id]
  intro ω
  simp only [← serialControlled_eq]
  let T := numberedLindbladEvolution (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k)) e ω τ
  let T₁ := numberedLindbladEvolution (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k)) ea ω τ
  let T₂ := numberedLindbladEvolution (withNoiselessAncilla H) (fun k => withNoiselessAncilla (J k)) eb ω τ
  change lindbladLinearControlledOutput T E ι.mat (m+n) =
    Matrix.reindex f f (lindbladLinearControlledOutput T₂ D σ.mat n ⊗ₖ
      lindbladLinearControlledOutput T₁ C ρ.mat m)
  rw [serialControlled_append]
  rw [serialControlled_congr T E C₁' ι.mat m (fun j hj => ite_eq_left hj),
    serialControlled_last T C₁ sw ι.mat m hm]
  have h₁ : lindbladLinearControlledOutput T C₁ ι.mat m =
      Matrix.reindex p p (lindbladLinearControlledOutput T₁ C ρ.mat m ⊗ₖ σ.mat) :=
    serialControlled_spectator H J u e ea eb ω τ ρ.mat σ.mat C m
  rw [h₁]
  have hs : sw.applyMat (Matrix.reindex p p
        (lindbladLinearControlledOutput T₁ C ρ.mat m ⊗ₖ σ.mat)) =
      Matrix.reindex f f (σ.mat ⊗ₖ lindbladLinearControlledOutput T₁ C ρ.mat m) := by
    dsimp only [sw]
    rw [permutationFixedChannel_apply]
    exact serialReindex_swap p f _ _
  rw [hs, serialControlled_congr T _ C₂ _ n (fun j _ => by simp [E])]
  exact serialControlled_spectator H J v e eb ea ω τ σ.mat _ D n

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.exists_serial_lindblad_schedule] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
