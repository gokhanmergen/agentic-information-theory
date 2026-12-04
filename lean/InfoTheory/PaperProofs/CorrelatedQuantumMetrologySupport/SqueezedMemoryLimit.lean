import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedPhysicalMemory
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! State and frequency-tangent convergence of the finite protected
memory product as the number of recovery slices per slot grows. -/

open Filter
open scoped Topology BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [Fintype K]

private theorem recoveredLimitVisibility_hasDerivAt (Ω Γ τ ω : ℝ) :
    HasDerivAt (recoveredLimitVisibility Ω Γ τ)
      ((τ:ℂ)*recoveredLimitVisibility Ω Γ τ ω*(-2*Complex.I*(Ω:ℂ))) ω := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 ω := (hasDerivAt_id ω).ofReal_comp
  have hd := (((h.mul_const (-2*Complex.I*(Ω:ℂ)*(τ:ℂ))).sub_const (2*(Γ:ℂ)*(τ:ℂ))).cexp)
  have he (s : ℝ) : (s:ℂ)*(-2*Complex.I*(Ω:ℂ)*(τ:ℂ)) - 2*(Γ:ℂ)*(τ:ℂ) =
      (τ:ℂ)*(-2*Complex.I*(s:ℂ)*(Ω:ℂ)-2*(Γ:ℂ)) := by ring
  simp_rw [he] at hd
  simp only [one_mul] at hd
  unfold recoveredLimitVisibility
  convert hd using 1
  ring

/-- The finite recovered one-slot coherence factor at a tagged pair. -/
def finiteMemorySlotFactor (p h : S → ℝ) (J : K → S → ℝ) (τ : ℝ)
    (n : ℕ) (i j : Fin 2) (ω : ℝ) : ℂ :=
  recoveryTagMultiplier (recoveredCoherence p h J ω (τ/n)) i j ^ n

/-- The limiting recovered one-slot coherence factor. -/
def limitMemorySlotFactor (Ω Γ τ : ℝ) (i j : Fin 2) (ω : ℝ) : ℂ :=
  recoveryTagMultiplier (recoveredLimitVisibility Ω Γ τ ω) i j

private theorem finiteMemorySlotFactor_differentiableAt (p h : S → ℝ) (J : K → S → ℝ) (τ ω : ℝ)
    (n : ℕ) (i j : Fin 2) : DifferentiableAt ℝ (finiteMemorySlotFactor p h J τ n i j) ω := by
  have hh := recoveredCoherence_hasDerivAt_frequency p h J ω (τ/n)
  by_cases h₁ : i=j
  · have he : finiteMemorySlotFactor p h J τ n i j = fun _ => (1:ℂ) := by
      funext v; simp [finiteMemorySlotFactor,recoveryTagMultiplier,h₁]
    rw [he]
    exact differentiableAt_const _
  · by_cases h₂ : i=0
    · have he : finiteMemorySlotFactor p h J τ n i j = fun v => recoveredCoherence p h J v (τ/n)^n := by
        funext v; simp only [finiteMemorySlotFactor,recoveryTagMultiplier,if_neg h₁,if_pos h₂]
      rw [he]
      exact (hh.pow n).differentiableAt
    · have he : finiteMemorySlotFactor p h J τ n i j = fun v => star (recoveredCoherence p h J v (τ/n))^n := by
        funext v; simp only [finiteMemorySlotFactor,recoveryTagMultiplier,if_neg h₁,if_neg h₂]
      rw [he]
      exact (hh.star.pow n).differentiableAt

private theorem limitMemorySlotFactor_differentiableAt (Ω Γ τ ω : ℝ) (i j : Fin 2) :
    DifferentiableAt ℝ (limitMemorySlotFactor Ω Γ τ i j) ω := by
  have hh := recoveredLimitVisibility_hasDerivAt Ω Γ τ ω
  by_cases h₁ : i=j
  · have he : limitMemorySlotFactor Ω Γ τ i j = fun _ => (1:ℂ) := by
      funext v; simp [limitMemorySlotFactor,recoveryTagMultiplier,h₁]
    rw [he]
    exact differentiableAt_const _
  · by_cases h₂ : i=0
    · have he : limitMemorySlotFactor Ω Γ τ i j = recoveredLimitVisibility Ω Γ τ := by
        funext v; simp only [limitMemorySlotFactor,recoveryTagMultiplier,if_neg h₁,if_pos h₂]
      rw [he]
      exact hh.differentiableAt
    · have he : limitMemorySlotFactor Ω Γ τ i j = fun v => star (recoveredLimitVisibility Ω Γ τ v) := by
        funext v; simp only [limitMemorySlotFactor,recoveryTagMultiplier,if_neg h₁,if_neg h₂]
      rw [he]
      exact hh.star.differentiableAt

/-- A selected slot's finite factor converges together with its exact
frequency derivative, including both conjugate off-diagonal entries. -/
theorem finiteMemorySlotFactor_tendsto
    (p h : S → ℝ) (J : K → S → ℝ) (τ ω : ℝ) (hp : ∑ s, p s = 1) (ht : 0 < τ)
    (i j : Fin 2) :
    let Ω := ∑ s, p s*h s
    let Γ := ∑ k, (∑ s, p s*J k s)^2
    Tendsto (fun n => finiteMemorySlotFactor p h J τ n i j ω) atTop
      (𝓝 (limitMemorySlotFactor Ω Γ τ i j ω)) ∧
    Tendsto (fun n => deriv (finiteMemorySlotFactor p h J τ n i j) ω) atTop
      (𝓝 (deriv (limitMemorySlotFactor Ω Γ τ i j) ω)) := by
  dsimp only
  let Ω := ∑ s, p s*h s
  let Γ := ∑ k, (∑ s, p s*J k s)^2
  let f (n : ℕ) := fun ω => recoveredCoherence p h J ω (τ/n)^n
  let g := recoveredLimitVisibility Ω Γ τ
  have h₁ : Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := recoveredCoherence_power_limit p h J ω τ hp ht
  have h₂ : Tendsto (fun n => deriv (f n) ω) atTop (𝓝 (deriv g ω)) := by
    have hg := recoveredLimitVisibility_hasDerivAt Ω Γ τ ω
    rw [show deriv g ω = (τ:ℂ)*g ω*(-2*Complex.I*(Ω:ℂ)) from hg.deriv]
    exact recoveredCoherence_derivative_power_limit p h J ω τ hp ht

  change Tendsto (fun n => finiteMemorySlotFactor p h J τ n i j ω) atTop
      (𝓝 (limitMemorySlotFactor Ω Γ τ i j ω)) ∧
    Tendsto (fun n => deriv (finiteMemorySlotFactor p h J τ n i j) ω) atTop
      (𝓝 (deriv (limitMemorySlotFactor Ω Γ τ i j) ω))
  by_cases h₀ : i=j
  · have hf (n : ℕ) : finiteMemorySlotFactor p h J τ n i j = fun _ => (1:ℂ) := by
      funext v; simp [finiteMemorySlotFactor,recoveryTagMultiplier,h₀]
    have hg : limitMemorySlotFactor Ω Γ τ i j = fun _ => (1:ℂ) := by
      funext v; simp [limitMemorySlotFactor,recoveryTagMultiplier,h₀]
    simp_rw [hf,hg,deriv_const]
    exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  by_cases hi : i=0
  · have hf (n : ℕ) : finiteMemorySlotFactor p h J τ n i j = f n := by
      funext v; simp only [finiteMemorySlotFactor,recoveryTagMultiplier,if_neg h₀,if_pos hi,f]
    have hg : limitMemorySlotFactor Ω Γ τ i j = g := by
      funext v; simp only [limitMemorySlotFactor,recoveryTagMultiplier,if_neg h₀,if_pos hi,g]
    simp_rw [hf,hg]
    exact ⟨h₁,h₂⟩
  · have hf (n : ℕ) : finiteMemorySlotFactor p h J τ n i j = fun v => star (f n v) := by
      funext v; simp only [finiteMemorySlotFactor,recoveryTagMultiplier,if_neg h₀,if_neg hi,f,star_pow]
    have hg : limitMemorySlotFactor Ω Γ τ i j = fun v => star (g v) := by
      funext v; simp only [limitMemorySlotFactor,recoveryTagMultiplier,if_neg h₀,if_neg hi,g]
    have hs (n : ℕ) : deriv (fun v => star (f n v)) ω = star (deriv (f n) ω) := by
      have hd := ((recoveredCoherence_hasDerivAt_frequency p h J ω (τ/n)).pow n)
      rw [show deriv (f n) ω = _ from hd.deriv]
      exact hd.star.deriv
    have he : deriv (fun v => star (g v)) ω = star (deriv g ω) := by
      have hd := recoveredLimitVisibility_hasDerivAt Ω Γ τ ω
      rw [show deriv g ω = _ from hd.deriv]
      exact hd.star.deriv
    simp_rw [hf,hg,hs,he]
    exact ⟨continuous_star.continuousAt.tendsto.comp h₁,continuous_star.continuousAt.tendsto.comp h₂⟩

variable {m : ℕ}

/-- Exact finite logical output for n recovery slices on each memory
slot. This representation keeps the initial coherences of the full
memory state. -/
def finiteProtectedMemoryMatrix (p h : S → ℝ) (J : K → S → ℝ) (τ : ℝ) (n : ℕ)
    (ρ : LogicalOperator m) (ω : ℝ) : LogicalOperator m :=
  Matrix.of fun x y => ρ x y * ∏ i : Fin m,
    finiteMemorySlotFactor p h J τ n (logicalTagIndex (x i)) (logicalTagIndex (y i)) ω

/-- The product of the limiting one-qubit coherence factors, acting on
an arbitrary initial logical memory. -/
def limitProtectedMemoryMatrix (Ω Γ τ : ℝ) (ρ : LogicalOperator m) (ω : ℝ) : LogicalOperator m :=
  Matrix.of fun x y => ρ x y * ∏ i : Fin m,
    limitMemorySlotFactor Ω Γ τ (logicalTagIndex (x i)) (logicalTagIndex (y i)) ω

/-- The finite protected memory converges entrywise in both state and
frequency tangent to the product of the limiting one-slot factors. -/
theorem finiteProtectedMemoryMatrix_tendsto (p h : S → ℝ) (J : K → S → ℝ)
    (τ ω : ℝ) (hp : ∑ s, p s=1) (ht : 0 < τ) (ρ : LogicalOperator m) (x y : LogicalBits m) :
    let Ω := ∑ s, p s*h s
    let Γ := ∑ k, (∑ s, p s*J k s)^2
    Tendsto (fun n => finiteProtectedMemoryMatrix p h J τ n ρ ω x y) atTop
      (𝓝 (limitProtectedMemoryMatrix Ω Γ τ ρ ω x y)) ∧
    Tendsto (fun n => deriv (fun w => finiteProtectedMemoryMatrix p h J τ n ρ w x y) ω) atTop
      (𝓝 (deriv (fun w => limitProtectedMemoryMatrix Ω Γ τ ρ w x y) ω)) := by
  dsimp only
  let Ω := ∑ s, p s*h s
  let Γ := ∑ k, (∑ s, p s*J k s)^2
  let f (n : ℕ) (i : Fin m) := finiteMemorySlotFactor p h J τ n (logicalTagIndex (x i)) (logicalTagIndex (y i))
  let g (i : Fin m) := limitMemorySlotFactor Ω Γ τ (logicalTagIndex (x i)) (logicalTagIndex (y i))
  have hvalue (i : Fin m) : Tendsto (fun n => f n i ω) atTop (𝓝 (g i ω)) :=
    (finiteMemorySlotFactor_tendsto p h J τ ω hp ht (logicalTagIndex (x i)) (logicalTagIndex (y i))).1
  have hder (i : Fin m) : Tendsto (fun n => deriv (f n i) ω) atTop (𝓝 (deriv (g i) ω)) :=
    (finiteMemorySlotFactor_tendsto p h J τ ω hp ht (logicalTagIndex (x i)) (logicalTagIndex (y i))).2
  constructor
  · exact (tendsto_finsetProd Finset.univ (fun i _ => hvalue i)).const_mul (ρ x y)
  · classical
    have hfd (n : ℕ) : deriv (fun w => finiteProtectedMemoryMatrix p h J τ n ρ w x y) ω =
        ρ x y * ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, f n j ω) * deriv (f n i) ω := by
      have H := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ =>
        (finiteMemorySlotFactor_differentiableAt p h J τ ω n (logicalTagIndex (x i)) (logicalTagIndex (y i))).hasDerivAt)
      simpa only [Algebra.smul_def,Algebra.algebraMap_self,RingHom.id_apply,finiteProtectedMemoryMatrix,Matrix.of_apply,f]
        using (H.const_mul (ρ x y)).deriv
    have hgd : deriv (fun w => limitProtectedMemoryMatrix Ω Γ τ ρ w x y) ω =
        ρ x y * ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, g j ω) * deriv (g i) ω := by
      have H := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ =>
        (limitMemorySlotFactor_differentiableAt Ω Γ τ ω (logicalTagIndex (x i)) (logicalTagIndex (y i))).hasDerivAt)
      simpa only [Algebra.smul_def,Algebra.algebraMap_self,RingHom.id_apply,limitProtectedMemoryMatrix,Matrix.of_apply,g]
        using (H.const_mul (ρ x y)).deriv
    change Tendsto (fun n => deriv (fun w => finiteProtectedMemoryMatrix p h J τ n ρ w x y) ω) atTop
      (𝓝 (deriv (fun w => limitProtectedMemoryMatrix Ω Γ τ ρ w x y) ω))
    simp_rw [hfd,hgd]
    exact (tendsto_finsetSum Finset.univ (fun i _ =>
      (tendsto_finsetProd (Finset.univ.erase i) (fun j _ => hvalue j)).mul (hder i))).const_mul (ρ x y)

private theorem limitMemorySlotFactor_exp (Ω Γ τ ω : ℝ) (b c : Bool) :
    limitMemorySlotFactor Ω Γ τ (logicalTagIndex b) (logicalTagIndex c) ω =
      Complex.exp ((ω : ℂ)*(-Complex.I*((τ*Ω*(logicalSpinSign b-logicalSpinSign c):ℝ):ℂ))) *
        ((Real.exp (-2*Γ*τ):ℝ):ℂ)^(if b=c then 0 else 1) := by
  have h₂ : (starRingEnd ℂ) 2 = 2 := star_ofNat 2
  cases b <;> cases c <;>
    simp [limitMemorySlotFactor,recoveryTagMultiplier,logicalTagIndex_apply,
      recoveredLimitVisibility,logicalSpinSign,Complex.star_def,← Complex.exp_conj,← Complex.exp_add,h₂] <;>
    congr 1 <;> push_cast <;> ring

/-- In the original bit basis the limiting protected product equals
the logical dephasing and phase-rotation path used by the checked spin
moments. -/
theorem limitProtectedMemoryMatrix_eq_logical (Ω Γ τ ω : ℝ) (ρ : LogicalOperator m) :
    limitProtectedMemoryMatrix Ω Γ τ ρ ω = logicalMemoryFrequencyPath Ω Γ τ ω ρ := by
  ext x y
  simp only [limitProtectedMemoryMatrix,logicalMemoryFrequencyPath,logicalMemoryDecay,Matrix.of_apply,
    limitMemorySlotFactor_exp,Finset.prod_mul_distrib,← Complex.exp_sum]
  have hpow : (∏ i : Fin m, ((Real.exp (-2*Γ*τ):ℝ):ℂ)^(if x i=y i then 0 else 1)) =
      ((Real.exp (-2*Γ*τ):ℝ):ℂ)^logicalDisagreement x y := by
    rw [Finset.prod_pow_eq_pow_sum]
    apply congrArg (fun n : ℕ => ((Real.exp (-2*Γ*τ):ℝ):ℂ)^n)
    rw [logicalDisagreement,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : x i=y i <;> simp [he]
  rw [hpow]
  have hs : (∑ i : Fin m, (ω:ℂ)*(-Complex.I*((τ*Ω*(logicalSpinSign (x i)-logicalSpinSign (y i)):ℝ):ℂ))) =
      (ω:ℂ)*(-Complex.I*((τ*Ω*(logicalMagnetization x-logicalMagnetization y):ℝ):ℂ)) := by
    simp only [logicalMagnetization,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_sum,
      ← mul_assoc,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [hs]
  ring

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
