import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladSerialSchedulePhysical
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladPhysicalStates
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.LindbladOperationalBounds

/-! Independent repetitions of the actual equal-step Lindblad protocol. -/

open InfoTheory
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {P K : Type*} [Fintype P] [DecidableEq P] [Fintype K]

omit [Fintype P] [DecidableEq P] in
private theorem serialAncilla_hermitian {A : Type*} [DecidableEq A]
    {H : Matrix P P ℂ} (hH : H.IsHermitian) :
    (withNoiselessAncilla (A := A) H).IsHermitian := by
  change (withNoiselessAncilla (A := A) H)ᴴ = withNoiselessAncilla H
  ext ⟨i,a⟩ ⟨j,b⟩
  have hij := congrArg (fun M : Matrix P P ℂ => M i j) hH.eq
  by_cases hab : a = b
  · subst b
    simpa [withNoiselessAncilla, Matrix.conjTranspose_apply] using hij
  · simp [withNoiselessAncilla, Matrix.conjTranspose_apply, hab, Ne.symm hab]

private theorem serialTrace_deriv {d : ℕ} (ρ : ℝ → DensityMatrix d) (ω : ℝ)
    (T : Matrix (Fin d) (Fin d) ℂ)
    (hT : ∀ i j, HasDerivAt (fun s => (ρ s).mat i j) (T i j) ω) :
    T.trace = 0 := by
  have hD : HasDerivAt (fun s => (ρ s).mat.trace) T.trace ω :=
    HasDerivAt.fun_sum (fun i _ => hT i i)
  simp only [(ρ _).trace_one] at hD
  exact hD.unique (hasDerivAt_const _ (1 : ℂ))

private def equalStepLindbladWitness (H : Matrix P P ℂ) (J : K → Matrix P P ℂ)
    (ω τ : ℝ) (m : ℕ) (v : ℝ) : Prop :=
  ∃ (A : Type) (fA : Fintype A) (d : ℕ),
    letI := fA
    letI : DecidableEq A := Classical.decEq A
    ∃ (e : P × A ≃ Fin d) (C : ℕ → QuantumChannel d d) (ρ : DensityMatrix d)
      (B L : Matrix (Fin d) (Fin d) ℂ),
      let output := fun s => lindbladControlledOutput (withNoiselessAncilla H)
        (fun k => withNoiselessAncilla (J k)) e s τ C ρ m
      C (m-1) = Bridge.idQuantumChannel d ∧
      (∀ i j, HasDerivAt (fun s => output s i j) (B i j) ω) ∧
      IsSLD (output ω) B L ∧ v = sldInformation (output ω) L

private theorem equalStepLindbladWitness_add (H : Matrix P P ℂ) (hH : H.IsHermitian)
    (J : K → Matrix P P ℂ) (ω τ : ℝ) (hτ : 0 ≤ τ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (u v : ℝ) (hu : equalStepLindbladWitness H J ω τ m u)
    (hv : equalStepLindbladWitness H J ω τ n v) :
    equalStepLindbladWitness H J ω τ (m+n) (u+v) := by
  classical
  obtain ⟨A,fA,a,ea,C,ρ,P₁,L,_,hP,hL,hu⟩ := hu
  obtain ⟨B,fB,b,eb,D,σ,Q,M,hD,hQ,hM,hv⟩ := hv
  letI := fA
  letI := fB
  letI : DecidableEq A := Classical.decEq A
  letI : DecidableEq B := Classical.decEq B
  obtain ⟨e,E,ι,f,hE,hF⟩ := exists_serial_lindblad_schedule H J τ m n hm hn ea eb C D ρ σ hD
  let ρpath := fun s => lindbladControlledOutput (withNoiselessAncilla H)
    (fun k => withNoiselessAncilla (J k)) ea s τ C ρ m
  let σpath := fun s => lindbladControlledOutput (withNoiselessAncilla H)
    (fun k => withNoiselessAncilla (J k)) eb s τ D σ n
  let T := Matrix.reindex f f (Q ⊗ₖ (ρpath ω) + (σpath ω) ⊗ₖ P₁)
  let U := Matrix.reindex f f (M ⊗ₖ 1 + 1 ⊗ₖ L)
  refine ⟨A × (Fin (Fintype.card P) × B), inferInstance, a*b, e, E, ι, T, U, hE, ?_, ?_, ?_⟩
  · intro i j
    simp only [hF,T,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.add_apply]
    exact (hQ (f.symm i).1 (f.symm j).1).mul (hP (f.symm i).2 (f.symm j).2)
  · simp only [hF]
    exact isSLD_physical_reindex f _ _ _ (product_is_sld hM hL)
  · simp only [hF,U,sldInformation_physical_reindex,hu,hv]
    let ρdens (w : ℝ) := lindbladControlledDensity (withNoiselessAncilla H) (serialAncilla_hermitian hH)
      (fun k => withNoiselessAncilla (J k)) ea w τ hτ C ρ m
    let σdens (w : ℝ) := lindbladControlledDensity (withNoiselessAncilla H) (serialAncilla_hermitian hH)
      (fun k => withNoiselessAncilla (J k)) eb w τ hτ D σ n
    have hρ (w : ℝ) : (ρdens w).mat = ρpath w := lindbladControlledDensity_mat _ _ _ _ _ _ _ _ _ _
    have hσ (w : ℝ) : (σdens w).mat = σpath w := lindbladControlledDensity_mat _ _ _ _ _ _ _ _ _ _
    have trρ : (ρpath ω).trace = 1 := hρ ω ▸ (ρdens ω).trace_one
    have trσ : (σpath ω).trace = 1 := hσ ω ▸ (σdens ω).trace_one
    have trP := serialTrace_deriv ρdens ω P₁ (by simpa only [hρ] using hP)
    have trQ := serialTrace_deriv σdens ω Q (by simpa only [hσ] using hQ)
    exact (add_comm _ _).trans (product_sld_information hM hL trσ trρ trQ trP).symm

private theorem equalStepLindbladWitness_nsmul (H : Matrix P P ℂ) (hH : H.IsHermitian)
    (J : K → Matrix P P ℂ) (ω τ : ℝ) (hτ : 0 ≤ τ) (m b : ℕ)
    (hm : 0 < m) (hb : 0 < b) (v : ℝ) (hv : equalStepLindbladWitness H J ω τ m v) :
    equalStepLindbladWitness H J ω τ (b*m) (b*v) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simpa only [zero_add,Nat.one_mul,Nat.cast_one,one_mul] using hv
    · simpa only [Nat.add_mul,Nat.one_mul,Nat.cast_succ,add_mul,one_mul] using
        equalStepLindbladWitness_add H hH J ω τ hτ (k*m) m (Nat.mul_pos (Nat.pos_of_ne_zero hk) hm) hm
          _ v (ih (Nat.pos_of_ne_zero hk)) hv

/-- Serial repetition realizes an integer multiple of any attainable
information value using the same physical probe and finite retained memory. -/
theorem lindbladAdaptiveInformationValues_mul_mem (H : Matrix P P ℂ) (hH : H.IsHermitian)
    (J : K → Matrix P P ℂ) (ω t : ℝ) (ht : 0 ≤ t) (b : ℕ) (hb : 0 < b) (v : ℝ)
    (hv : v ∈ lindbladAdaptiveInformationValues H J ω (t/b)) :
    (b : ℝ)*v ∈ lindbladAdaptiveInformationValues H J ω t := by
  obtain ⟨A,fA,d,m,hm,e,C,ρ,B,L,hC,hB,hL,hv⟩ := hv
  have hτ : 0 ≤ (t/b)/m := by positivity
  have hw : equalStepLindbladWitness H J ω ((t/b)/m) m v := ⟨A,fA,d,e,C,ρ,B,L,hC,hB,hL,hv⟩
  have H' := equalStepLindbladWitness_nsmul H hH J ω _ hτ m b hm hb v hw
  rw [div_div,← Nat.cast_mul] at H'
  obtain ⟨A',fA',d',E,C',ρ',T,U,hC',hT,hU,hI⟩ := H'
  exact ⟨A',fA',d',b*m,Nat.mul_pos hb hm,E,C',ρ',T,U,hC',hT,hU,hI⟩

/-- Any finite nonempty probe admits an exact controlled protocol whose
symmetric logarithmic derivative exists at the frequency of interest. -/
theorem lindbladAdaptiveInformationValues_nonempty [Nonempty P]
    (H : Matrix P P ℂ) (hH : H.IsHermitian) (J : K → Matrix P P ℂ)
    (ω t : ℝ) (ht : 0 ≤ t) : (lindbladAdaptiveInformationValues H J ω t).Nonempty := by
  classical
  letI : DecidableEq (PUnit : Type) := Classical.decEq _
  let d := Fintype.card P
  let e : P × PUnit ≃ Fin d := (Equiv.prodPUnit P).trans (Fintype.equivFin P)
  let i₀ := e (Classical.choice (inferInstance : Nonempty P), PUnit.unit)
  let ψ : Fin d → ℂ := Pi.single i₀ 1
  have hψ : ∑ i, ‖ψ i‖ ^ 2 = 1 := by
    simp [ψ,Pi.single_apply,apply_ite norm]
  let ρ := Bridge.pureState ψ hψ
  let C : ℕ → QuantumChannel d d := fun _ => Bridge.idQuantumChannel d
  let H' := withNoiselessAncilla (A := PUnit) H
  let J' k := withNoiselessAncilla (A := PUnit) (J k)
  let τ := t/(1 : ℕ)
  have hτ : 0 ≤ τ := by simpa [τ] using ht
  let out (w : ℝ) := lindbladControlledOutput H' J' e w τ C ρ 1
  let state (w : ℝ) := lindbladControlledDensity H' (serialAncilla_hermitian hH) J' e w τ hτ C ρ 1
  have hstate (w : ℝ) : (state w).mat = out w := lindbladControlledDensity_mat _ _ _ _ _ _ _ _ _ _
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of (fun i j => deriv (fun w => out w i j) ω)
  have hB (i j) : HasDerivAt (fun w => out w i j) (B i j) ω :=
    ((matrixEntryCLM i j).differentiableAt.comp ω
      (lindbladControlledOutput_differentiableAt H' J' e ω τ C ρ 1)).hasDerivAt
  obtain ⟨L,hL⟩ := exists_sld_of_density_derivative state ω (A := B) (by simpa only [hstate] using hB)
  refine ⟨sldInformation (out ω) L, (PUnit : Type), inferInstance, d, 1, by omega,
    e, C, ρ, B, L, rfl, hB, ?_, rfl⟩
  simpa only [hstate] using hL

/-- The optimum over finite adaptive protocols is superadditive along
integer repeats of any fixed-duration equal-step schedule. -/
theorem lindbladAdaptiveInformation_sup_mul_le [Nonempty P]
    (H : Matrix P P ℂ) (hH : H.IsHermitian) (J : K → Matrix P P ℂ)
    (ω t : ℝ) (ht : 0 ≤ t) (b : ℕ) (hb : 0 < b) :
    (b : ℝ)*sSup (lindbladAdaptiveInformationValues H J ω (t/b)) ≤
      sSup (lindbladAdaptiveInformationValues H J ω t) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [mul_comm (b : ℝ), ← le_div_iff₀ hb']
  apply csSup_le (lindbladAdaptiveInformationValues_nonempty H hH J ω (t/b) (by positivity))
  intro v hv
  apply (le_div_iff₀ hb').2
  rw [mul_comm]
  exact le_csSup (lindbladAdaptiveInformationValues_bddAbove H hH J ω t ht)
    (lindbladAdaptiveInformationValues_mul_mem H hH J ω t ht b hb v hv)

end

end InfoTheory.PaperProofs.CorrelatedQuantumMetrology

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladAdaptiveInformationValues_mul_mem,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladAdaptiveInformationValues_nonempty,
      ``InfoTheory.PaperProofs.CorrelatedQuantumMetrology.lindbladAdaptiveInformation_sup_mul_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
