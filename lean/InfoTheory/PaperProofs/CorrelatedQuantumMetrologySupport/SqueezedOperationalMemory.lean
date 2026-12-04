import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedMemoryLimit
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLDLimit
import Mathlib.Data.List.OfFn

/-! Operational transfer of the squeezed-memory variational objectives
to the exact physical adaptive protocol. -/

open InfoTheory Filter
open scoped Topology Matrix BigOperators InnerProductSpace ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d m : ℕ} {K : Type} [Fintype K]

local notation "Probe" => EuclideanSpace ℂ (Fin d)

private def density_reindexed {ι : Type*} [Fintype ι] {size : ℕ} (R : ι ≃ Fin size)
    (ρ : Matrix ι ι ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) : DensityMatrix size where
  mat := Matrix.reindex R R ρ
  posSemidef := (Matrix.posSemidef_submatrix_equiv R.symm).2 hp
  trace_one := calc
    _ = ρ.trace := R.symm.sum_comp (fun i => ρ i i)
    _ = 1 := ht

private theorem memory_initial_mat (hm : 0 < m) (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖=1)
    (ρ : LogicalOperator m) (hp : ρ.PosSemidef) (ht : ρ.trace=1) (i : Fin m) :
    let a := logicalMemorySpectatorCount m
    let R := logicalMemoryIndex hm
    let q := logicalSlotLayout hm i
    (Bridge.applyDensity (reflectionMemoryEncoder a e u hu)
      (density_reindexed (R.trans q) ρ hp ht)).mat =
    encodeReflectionMemorySlot e u hu q (Matrix.reindex R R ρ) := rfl

private theorem exists_logicalMemory_information_upper_witness (hm : 0 < m)
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖=1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω t : ℝ) (ht : 0 < t) (ρ : LogicalOperator m) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (r : ℕ) :
    let output := finiteProtectedMemoryMatrix (fun v => Complex.normSq (u v)) h J (t/m) (r+1) ρ
    (output ω).PosSemidef ∧ ∃ L, IsSLD (output ω) (Matrix.of fun i j => deriv (fun s => output s i j) ω) L ∧
      sldInformation (output ω) L ≤ sSup (dephasingAdaptiveInformationValues h J ω t) := by
  dsimp only
  let a := logicalMemorySpectatorCount m
  let R := logicalMemoryIndex hm
  let S := List.ofFn (id : Fin m → Fin m)
  have hSn : S ≠ [] := by intro hh; have H := congrArg List.length hh; simp [S] at H; omega
  obtain ⟨i,is,hi⟩ := List.exists_cons_of_ne_nil hSn
  let qs := is.map (logicalSlotLayout hm)
  let q := logicalSlotLayout hm i
  let qend := (q::qs).getLast (by simp)
  let C := reflectionMemorySchedule a e u hu r (q::qs)
  let ι := Bridge.applyDensity (reflectionMemoryEncoder a e u hu) (density_reindexed (R.trans q) ρ hρ htrace)
  let τ := (t/m)/(r+1:ℕ)
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have htotal : τ = t/(m*(r+1) : ℕ) := by simp only [τ,Nat.cast_mul,div_div]
  have hlen : (q::qs).length = m := by
    have H := congrArg List.length hi
    simpa [S,q,qs] using H.symm
  have hlast : C (m*(r+1)-1) = Bridge.idQuantumChannel ((a*2)*d) := by
    simpa only [C,hlen] using reflectionMemorySchedule_final e u hu r q qs
  let path := fun w => controlledDensity h J w τ hτ C ι (m*(r+1))
  let N := composeFixedChannel (permutationFixedChannel qend.symm) (reflectionMemoryDecoder a e u hu)
  let output := finiteProtectedMemoryMatrix (fun v => Complex.normSq (u v)) h J (t/m) (r+1) ρ
  have he (w : ℝ) : N.applyMat (path w).mat = Matrix.reindex R R (output w) := by
    unfold N
    rw [composeFixedChannel_apply,permutationFixedChannel_apply]
    change decodeReflectionMemorySlot e u hu qend (path w).mat = _
    rw [show (path w).mat = diagonalControlledOutput h J w τ C ι (m*(r+1)) from controlledDensity_mat h J w τ hτ C ι _]
    rw [← controlledMatrix_eq]
    have H := reflectionMemorySchedule_apply_logical hm e u hu h J hh hJ w τ r ρ i is
    dsimp only at H
    simp only [List.map_cons] at H
    have hh' : (i::is).map (logicalSlotLayout hm) = q::qs := rfl
    ext x y
    obtain ⟨x,rfl⟩ := R.surjective x
    obtain ⟨y,rfl⟩ := R.surjective y
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,output,finiteProtectedMemoryMatrix,Matrix.of_apply]
    have hn := congrArg (fun l : ℕ => l*(r+1)) hlen.symm
    rw [hn]
    have hι : ι.mat = encodeReflectionMemorySlot e u hu q (Matrix.reindex R R ρ) :=
      memory_initial_mat hm e u hu ρ hρ htrace i
    rw [hι]
    convert H x y using 1
    let f (j : Fin m) := finiteMemorySlotFactor (fun v => Complex.normSq (u v)) h J (t/m) (r+1)
      (logicalTagIndex (x j)) (logicalTagIndex (y j)) w
    change ρ x y * (∏ j, f j) = ρ x y * ((i::is).map f).prod
    rw [← hi,show S = List.ofFn (id : Fin m → Fin m) by rfl,← List.ofFn_comp',List.prod_ofFn]
    rfl
  obtain ⟨A,hA,⟨L,hL⟩,_⟩ := diagonalControlledOutput_information_le h J τ ω hτ 0 C ι (m*(r+1))
  have hdiff : ∀ i j, HasDerivAt (fun w => (path w).mat i j) (A i j) ω := by
    simpa only [path,controlledDensity_mat] using hA
  obtain ⟨L',L'',hL',hL'',hle⟩ := sld_information_le_of_kraus_density_path N path ω A hdiff
  have hbound : sldInformation (path ω).mat L' ≤ sSup (dephasingAdaptiveInformationValues h J ω t) := by
    apply le_csSup (dephasingAdaptiveInformationValues_bddAbove h J ω t ht.le)
    refine ⟨a*2,m*(r+1),Nat.mul_pos hm (by omega),C,ι,A,L',hlast,?_,?_,?_⟩
    · simpa only [← htotal] using hA
    · simpa only [← htotal,path,controlledDensity_mat] using hL'
    · change sldInformation (path ω).mat L' =
        sldInformation (diagonalControlledOutput h J ω (t/(m*(r+1):ℕ)) C ι (m*(r+1))) L'
      rw [show (path ω).mat = diagonalControlledOutput h J ω τ C ι (m*(r+1)) from
        controlledDensity_mat h J ω τ hτ C ι _,htotal]
  let B := Matrix.of fun x y => deriv (fun w => output w x y) ω
  have hB : N.applyMat A = Matrix.reindex R R B := by
    ext x y
    have H := kraus_density_path_hasDerivAt N path ω A hdiff x y
    simp_rw [he,Matrix.reindex_apply,Matrix.submatrix_apply] at H
    exact H.deriv.symm
  have hP : (output ω).PosSemidef := by
    apply (Matrix.posSemidef_submatrix_equiv R.symm).1
    change (Matrix.reindex R R (output ω)).PosSemidef
    rw [← he]
    exact (Bridge.applyDensity N (path ω)).posSemidef
  let U := Matrix.reindex R.symm R.symm L''
  refine ⟨hP,U,?_,?_⟩
  · rw [he,hB] at hL''
    have hh' := isSLD_physical_reindex R.symm _ _ _ hL''
    simpa [Matrix.reindex_apply,Matrix.submatrix_submatrix,B,U] using hh'
  · rw [he] at hle
    have hLinfo := sldInformation_physical_reindex R.symm (Matrix.reindex R R (output ω)) L''
    have hh' : Matrix.reindex R.symm R.symm (Matrix.reindex R R (output ω)) = output ω := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hh'] at hLinfo
    rw [hLinfo]
    exact hle.trans hbound

/-- The limiting Hermitian trial observable is operationally dominated
by the exact finite-protocol QFI optimum. -/
theorem squeezedMemoryObjective_le_adaptiveSup (hm : 0 < m)
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖=1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω t : ℝ) (ht : 0 < t) (ρ : LogicalOperator m) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (X : LogicalOperator m) (hX : X.IsHermitian) :
    let Ω := ∑ s, Complex.normSq (u s)*h s
    let Γ := ∑ k, (∑ s, Complex.normSq (u s)*J k s)^2
    let output := logicalMemoryFrequencyPath Ω Γ (t/m)
    sldObjective (output ω ρ) (Matrix.of fun i j => deriv (fun w => output w ρ i j) ω) X ≤
      sSup (dephasingAdaptiveInformationValues h J ω t) := by
  dsimp only
  let p := fun v => Complex.normSq (u v)
  let τ := t/m
  let Ω := ∑ s, p s*h s
  let Γ := ∑ k, (∑ s, p s*J k s)^2
  let output := fun w => logicalMemoryFrequencyPath Ω Γ τ w ρ
  let finite (r : ℕ) := finiteProtectedMemoryMatrix p h J τ (r+1) ρ
  have hp : ∑ s, p s=1 := by
    simp only [p,Complex.normSq_eq_norm_sq,← EuclideanSpace.norm_sq_eq,hu,one_pow]
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hval (i j : LogicalBits m) : Tendsto (fun r => finite r ω i j) atTop (𝓝 (output ω i j)) := by
    have H := ((finiteProtectedMemoryMatrix_tendsto p h J τ ω hp hτ ρ i j).1).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,finite,output,limitProtectedMemoryMatrix_eq_logical] using H
  have hder (i j : LogicalBits m) : Tendsto (fun r => deriv (fun w => finite r w i j) ω) atTop
      (𝓝 (deriv (fun w => output w i j) ω)) := by
    have H := ((finiteProtectedMemoryMatrix_tendsto p h J τ ω hp hτ ρ i j).2).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def,finite,output,limitProtectedMemoryMatrix_eq_logical] using H
  exact sldObjective_le_of_pointwise_limit (fun r => finite r ω)
    (fun r => Matrix.of fun i j => deriv (fun w => finite r w i j) ω)
    (output ω) _ X hX hval hder _ (Eventually.of_forall fun r =>
      exists_logicalMemory_information_upper_witness hm e u hu h J hh hJ ω t ht ρ hρ htrace r)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
