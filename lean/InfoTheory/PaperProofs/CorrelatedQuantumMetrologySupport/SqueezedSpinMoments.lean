import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RaisedCosine
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SLD
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite collective spin observables in the logical computational
basis. Local dephasing attenuates each transition according to the
number of distinct qubit coordinates that it changes. -/

open Filter
open scoped BigOperators Matrix Topology ComplexOrder

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {m : ℕ}

abbrev LogicalBits (m : ℕ) := Fin m → Bool
abbrev LogicalOperator (m : ℕ) := Matrix (LogicalBits m) (LogicalBits m) ℂ

/-- The local Z eigenvalue in the logical computational basis. -/
def logicalSpinSign (b : Bool) : ℝ := if b then 1 else -1

def logicalSpinFlip (i : Fin m) (s : LogicalBits m) : LogicalBits m := Function.update s i (!(s i))

private theorem logicalSpinFlip_apply (i j : Fin m) (s : LogicalBits m) :
    logicalSpinFlip i s j = if j=i then !(s j) else s j := by
  by_cases h : j=i
  · subst j; simp [logicalSpinFlip]
  · simp [logicalSpinFlip,Function.update_of_ne h,h]

private theorem logicalSpinFlip_involutive (i : Fin m) : Function.Involutive (logicalSpinFlip i) := by
  intro s
  funext j
  by_cases h : j=i <;> simp [logicalSpinFlip_apply,h]

private theorem logicalSpinSign_neg (b : Bool) : logicalSpinSign (!b) = -logicalSpinSign b := by
  cases b <;> simp [logicalSpinSign]

private theorem logicalSpinSign_sq (b : Bool) : logicalSpinSign b ^ 2 = 1 := by
  cases b <;> simp [logicalSpinSign]

/-- Disagreement count of two logical computational strings. -/
def logicalDisagreement (x y : LogicalBits m) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

private theorem logicalDisagreement_flip (s : LogicalBits m) (i : Fin m) :
    logicalDisagreement s (logicalSpinFlip i s) = 1 := by
  unfold logicalDisagreement
  have h : (Finset.univ.filter fun j => s j ≠ logicalSpinFlip i s j) = {i} := by
    ext j
    by_cases h : j=i
    · subst j; cases hs : s i <;> simp [logicalSpinFlip_apply,hs]
    · simp [logicalSpinFlip_apply,h]
  rw [h,Finset.card_singleton]

private theorem logicalDisagreement_two_flips (s : LogicalBits m) (i j : Fin m) (hij : i ≠ j) :
    logicalDisagreement s (logicalSpinFlip i (logicalSpinFlip j s)) = 2 := by
  unfold logicalDisagreement
  have h : (Finset.univ.filter fun k => s k ≠ logicalSpinFlip i (logicalSpinFlip j s) k) = {i,j} := by
    ext k
    by_cases hi : k=i
    · subst k; cases hs : s i <;> simp [logicalSpinFlip_apply,hij,hs]
    · by_cases hj : k=j
      · subst k; cases hs : s j <;> simp [logicalSpinFlip_apply,hi,hs]
      · simp [logicalSpinFlip_apply,hi,hj]
  rw [h,Finset.card_pair hij]

/-- Collective Z eigenvalue before the spin-coupling factor. -/
def logicalMagnetization (s : LogicalBits m) : ℝ := ∑ i, logicalSpinSign (s i)

private theorem logicalMagnetization_flip (s : LogicalBits m) (i : Fin m) :
    logicalMagnetization s - logicalMagnetization (logicalSpinFlip i s) = 2*logicalSpinSign (s i) := by
  unfold logicalMagnetization
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [logicalSpinFlip_apply,if_pos rfl,logicalSpinSign_neg]
    ring
  · intro j _ hj; simp [logicalSpinFlip_apply,hj]
  · simp

/-- The Pauli X transition on a chosen memory factor. -/
def logicalPauliX (i : Fin m) : LogicalOperator m :=
  Matrix.of fun x y => if x=logicalSpinFlip i y then 1 else 0

/-- The Pauli Y transition with phases matching the chosen Z ordering. -/
def logicalPauliY (i : Fin m) : LogicalOperator m :=
  Matrix.of fun x y => if x=logicalSpinFlip i y then Complex.I * (logicalSpinSign (y i) : ℂ) else 0

private theorem logicalPauliY_product_apply (i j : Fin m) (x y : LogicalBits m) :
    (logicalPauliY i * logicalPauliY j) x y =
      if x=logicalSpinFlip i (logicalSpinFlip j y) then
        -(logicalSpinSign ((logicalSpinFlip j y) i) * logicalSpinSign (y j) : ℝ) else 0 := by
  classical
  rw [Matrix.mul_apply,Finset.sum_eq_single (logicalSpinFlip j y)]
  · by_cases h : x = logicalSpinFlip i (logicalSpinFlip j y)
    · simp [logicalPauliY,h, mul_mul_mul_comm, Complex.I_mul_I]
    · simp [logicalPauliY,h]
  · intro u _ hu; simp [logicalPauliY,hu]
  · simp

/-- The on-site Pauli square equals identity, also when surrounding
memory is present. -/
theorem logicalPauliY_mul_self (i : Fin m) : logicalPauliY i * logicalPauliY i = 1 := by
  ext x y
  rw [logicalPauliY_product_apply,logicalSpinFlip_involutive i y, Matrix.one_apply]
  by_cases h : x=y
  · rw [if_pos h,if_pos h,logicalSpinFlip_apply,if_pos rfl,logicalSpinSign_neg,neg_mul,neg_neg,← pow_two,
      logicalSpinSign_sq,Complex.ofReal_one]
  · simp [h]

/-- Collective spin observables, with the factor 1/2 used in the paper. -/
def logicalJx : LogicalOperator m := (1/2:ℂ) • ∑ i, logicalPauliX i

def logicalJy : LogicalOperator m := (1/2:ℂ) • ∑ i, logicalPauliY i

/-- Computational-basis dephasing of each memory factor by the same
visibility parameter, prior to frequency rotation. -/
def logicalMemoryDecay (η : ℝ) (ρ : LogicalOperator m) : LogicalOperator m :=
  Matrix.of fun x y => (η : ℂ) ^ logicalDisagreement x y * ρ x y

private theorem trace_decay_supported (η : ℝ) (ρ O : LogicalOperator m) (r : ℕ)
    (h : ∀ x y, O y x ≠ 0 → logicalDisagreement x y = r) :
    (logicalMemoryDecay η ρ * O).trace = (η : ℂ)^r * (ρ*O).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum,logicalMemoryDecay,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hzero : O y x = 0
  · simp [hzero]
  · rw [h x y hzero, mul_assoc]

private theorem logicalDisagreement_self (s : LogicalBits m) : logicalDisagreement s s = 0 := by
  simp [logicalDisagreement]

/-- Each one-body Y mean is attenuated by exactly one visibility factor. -/
theorem logicalMemoryDecay_trace_PauliY (η : ℝ) (ρ : LogicalOperator m) (i : Fin m) :
    (logicalMemoryDecay η ρ * logicalPauliY i).trace = (η:ℂ)*(ρ*logicalPauliY i).trace := by
  have h := trace_decay_supported η ρ (logicalPauliY i) 1 (by
    intro x y h
    have he : y = logicalSpinFlip i x := by
      by_contra! hn; exact h (by simp [logicalPauliY,hn])
    rw [he,logicalDisagreement_flip])
  simpa only [pow_one] using h

/-- Distinct two-body Y moments are attenuated by the square of the
visibility. The one-site square instead remains identity. -/
theorem logicalMemoryDecay_trace_PauliY_PauliY (η : ℝ) (ρ : LogicalOperator m)
    (i j : Fin m) (hij : i ≠ j) :
    (logicalMemoryDecay η ρ * (logicalPauliY i * logicalPauliY j)).trace =
      (η:ℂ)^2*(ρ*(logicalPauliY i * logicalPauliY j)).trace := by
  apply trace_decay_supported
  intro x y h
  have he : y = logicalSpinFlip i (logicalSpinFlip j x) := by
    by_contra! hn; exact h (by rw [logicalPauliY_product_apply,if_neg hn,Complex.ofReal_zero])
  rw [he,logicalDisagreement_two_flips _ _ _ hij]

/-- The full collective Y mean of the dephased memory. -/
theorem logicalMemoryDecay_trace_Jy (η : ℝ) (ρ : LogicalOperator m) :
    (logicalMemoryDecay η ρ * logicalJy).trace = (η:ℂ)*(ρ*logicalJy).trace := by
  rw [logicalJy]
  simp only [Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sum,Matrix.trace_sum,smul_eq_mul,
    logicalMemoryDecay_trace_PauliY,Finset.mul_sum]
  ring_nf

@[simp] theorem logicalMemoryDecay_trace (η : ℝ) (ρ : LogicalOperator m) :
    (logicalMemoryDecay η ρ).trace = ρ.trace := by
  simp only [Matrix.trace,Matrix.diag,logicalMemoryDecay,Matrix.of_apply,logicalDisagreement_self,pow_zero,one_mul]

private theorem trace_logicalJy_sq_sum (ρ : LogicalOperator m) :
    (ρ * (logicalJy*logicalJy)).trace = (1/4:ℂ) *
      ∑ i, ∑ j, (ρ*(logicalPauliY i*logicalPauliY j)).trace := by
  unfold logicalJy
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.trace_sum,smul_eq_mul]
  rw [← Finset.mul_sum]
  have hcomm : (∑ j : Fin m, ∑ i : Fin m, (ρ * (logicalPauliY i * logicalPauliY j)).trace) =
      (∑ i : Fin m, ∑ j : Fin m, (ρ * (logicalPauliY i * logicalPauliY j)).trace) := Finset.sum_comm
  rw [hcomm]
  ring

/-- At zero frequency, the exact collective Y second moment consists of
quadratically attenuated two-body contributions and the unchanged site
squares. -/
theorem logicalMemoryDecay_trace_Jy_sq (η : ℝ) (ρ : LogicalOperator m) :
    (logicalMemoryDecay η ρ * (logicalJy*logicalJy)).trace =
      (η:ℂ)^2*(ρ*(logicalJy*logicalJy)).trace + (1-(η:ℂ)^2)*(m:ℂ)/4*ρ.trace := by
  rw [trace_logicalJy_sq_sum,trace_logicalJy_sq_sum]
  have h (i j : Fin m) :
      (logicalMemoryDecay η ρ * (logicalPauliY i*logicalPauliY j)).trace =
        (η:ℂ)^2*(ρ*(logicalPauliY i*logicalPauliY j)).trace +
          if i=j then (1-(η:ℂ)^2)*ρ.trace else 0 := by
    by_cases hij : i=j
    · subst j
      rw [logicalPauliY_mul_self,Matrix.mul_one,Matrix.mul_one,logicalMemoryDecay_trace,if_pos rfl]
      ring
    · rw [logicalMemoryDecay_trace_PauliY_PauliY _ _ _ _ hij,if_neg hij,add_zero]
  simp_rw [h,Finset.sum_add_distrib,← Finset.mul_sum]
  simp
  ring

/-- The independently dephasing memory path in one rotating logical
frame. Each slot spends time τ on the same noiseless swap and recovery
protocol. -/
def logicalMemoryFrequencyPath (Ω Γ τ ω : ℝ) (ρ : LogicalOperator m) : LogicalOperator m :=
  Matrix.of fun x y =>
    Complex.exp ((ω:ℂ) * (-Complex.I * ((τ*Ω*(logicalMagnetization x-logicalMagnetization y) : ℝ) : ℂ))) *
      logicalMemoryDecay (Real.exp (-2*Γ*τ)) ρ x y

/-- Exact first derivative of the logical memory path at the operating point. -/
def logicalMemoryFrequencyTangent (Ω Γ τ : ℝ) (ρ : LogicalOperator m) : LogicalOperator m :=
  Matrix.of fun x y => (-Complex.I * ((τ*Ω*(logicalMagnetization x-logicalMagnetization y) : ℝ) : ℂ)) *
    logicalMemoryDecay (Real.exp (-2*Γ*τ)) ρ x y

/-- The exact entrywise derivative at the rotating-frame operating
point. -/
theorem logicalMemoryFrequencyPath_hasDerivAt (Ω Γ τ : ℝ) (ρ : LogicalOperator m) (x y : LogicalBits m) :
    HasDerivAt (fun ω => logicalMemoryFrequencyPath Ω Γ τ ω ρ x y)
      (logicalMemoryFrequencyTangent Ω Γ τ ρ x y) 0 := by
  have h : HasDerivAt (fun ω : ℝ => (ω:ℂ)) 1 0 := (hasDerivAt_id (0:ℝ)).ofReal_comp
  simpa only [logicalMemoryFrequencyPath,logicalMemoryFrequencyTangent,Matrix.of_apply,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,one_mul] using (((h.mul_const
      (-Complex.I * ((τ*Ω*(logicalMagnetization x-logicalMagnetization y) : ℝ) : ℂ))).cexp).mul_const
      (logicalMemoryDecay (Real.exp (-2*Γ*τ)) ρ x y))

private theorem trace_tangent_local_PauliY (Ω Γ τ : ℝ) (ρ : LogicalOperator m) (i : Fin m) :
    (logicalMemoryFrequencyTangent Ω Γ τ ρ * logicalPauliY i).trace =
      (2*τ*Ω*Real.exp (-2*Γ*τ):ℝ)*(ρ*logicalPauliX i).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y = logicalSpinFlip i x
  · subst y
    simp only [logicalMemoryFrequencyTangent,Matrix.of_apply,logicalPauliY,logicalPauliX,if_pos rfl,
      logicalMemoryDecay,logicalDisagreement_flip,pow_one,logicalMagnetization_flip,mul_one]
    have hx : ((logicalSpinSign (x i):ℝ):ℂ)^2 = 1 := by
      rw [← Complex.ofReal_pow,logicalSpinSign_sq,Complex.ofReal_one]
    generalize Real.exp (-2*Γ*τ) = η
    push_cast
    calc
      _ = (2:ℂ)*(τ:ℂ)*(Ω:ℂ)*(η:ℂ) * ρ x (logicalSpinFlip i x) *
          ((logicalSpinSign (x i):ℝ):ℂ)^2 * (-(Complex.I*Complex.I)) := by ring
      _ = _ := by simp only [Complex.I_mul_I, neg_neg, hx, mul_one]
  · simp [logicalPauliY,logicalPauliX,h]

/-- The trace response of the tangent equals the collective X mean. -/
theorem logicalMemoryFrequencyTangent_trace_Jy (Ω Γ τ : ℝ) (ρ : LogicalOperator m) :
    (logicalMemoryFrequencyTangent Ω Γ τ ρ * logicalJy).trace =
      ((2*τ*Ω*Real.exp (-2*Γ*τ):ℝ):ℂ)*(ρ*logicalJx).trace := by
  rw [logicalJy,logicalJx]
  simp only [Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sum,Matrix.trace_sum,smul_eq_mul,
    trace_tangent_local_PauliY]
  rw [← Finset.mul_sum]
  ring

/-- Frequency differentiation of the collective Y expectation gives the
corresponding collective X mean times the exact time, signal and
visibility factors. -/
theorem logicalMemoryFrequencyPath_trace_Jy_hasDerivAt (Ω Γ τ : ℝ) (ρ : LogicalOperator m) :
    HasDerivAt (fun ω : ℝ => (logicalMemoryFrequencyPath Ω Γ τ ω ρ * logicalJy).trace)
      (((2*τ*Ω*Real.exp (-2*Γ*τ):ℝ):ℂ)*(ρ*logicalJx).trace) 0 := by
  have h : HasDerivAt (fun ω : ℝ => (logicalMemoryFrequencyPath Ω Γ τ ω ρ * logicalJy).trace)
      ((logicalMemoryFrequencyTangent Ω Γ τ ρ * logicalJy).trace) 0 := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    apply HasDerivAt.fun_sum
    intro x _
    apply HasDerivAt.fun_sum
    intro y _
    exact (logicalMemoryFrequencyPath_hasDerivAt Ω Γ τ ρ x y).mul_const _
  rwa [logicalMemoryFrequencyTangent_trace_Jy] at h

private theorem logicalPauliY_isHermitian (i : Fin m) : (logicalPauliY i).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply,logicalPauliY,Matrix.of_apply]
  by_cases h : y = logicalSpinFlip i x
  · have hx : x = logicalSpinFlip i y := by rw [h,logicalSpinFlip_involutive]
    rw [if_pos h,if_pos hx,h,logicalSpinFlip_apply,if_pos rfl,logicalSpinSign_neg]
    simp [Complex.star_def]
  · have hx : x ≠ logicalSpinFlip i y := by
      intro hx
      apply h
      rw [hx,logicalSpinFlip_involutive]
    simp [h,hx]

/-- The finite collective Y observable is Hermitian. -/
theorem logicalJy_isHermitian : (logicalJy (m := m)).IsHermitian := by
  change (logicalJy (m := m))ᴴ = _
  simp only [logicalJy,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,star_div₀,star_one,
    star_ofNat,(logicalPauliY_isHermitian _).eq]

/-- The finite spin-squeezing information bound with its exact visibility
and variance factors, for any memory state at the rotating-frame point. -/
theorem logicalMemory_spin_information_lower (Ω Γ τ : ℝ) (ρ : LogicalOperator m)
    (hρ : ρ.trace = 1) (L : LogicalOperator m)
    (hP : (logicalMemoryDecay (Real.exp (-2*Γ*τ)) ρ).PosSemidef)
    (hL : IsSLD (logicalMemoryDecay (Real.exp (-2*Γ*τ)) ρ) (logicalMemoryFrequencyTangent Ω Γ τ ρ) L)
    (hvar : let η := Real.exp (-2*Γ*τ)
      0 < η^2*(ρ*(logicalJy*logicalJy)).trace.re + (1-η^2)*m/4) :
    let η := Real.exp (-2*Γ*τ)
    (2*τ*Ω*η*(ρ*logicalJx).trace.re)^2 /
      (η^2*(ρ*(logicalJy*logicalJy)).trace.re + (1-η^2)*m/4) ≤
      sldInformation (logicalMemoryDecay η ρ) L := by
  let η := Real.exp (-2*Γ*τ)
  have hmoment := congrArg Complex.re (logicalMemoryDecay_trace_Jy_sq η ρ)
  have he : (1-(η:ℂ)^2)*(m:ℂ)/4 = (((1-η^2)*(m:ℝ)/4 : ℝ):ℂ) := by
    push_cast
    ring
  have hmoment' : sldInformation (logicalMemoryDecay η ρ) logicalJy =
      η^2*(ρ*(logicalJy*logicalJy)).trace.re + (1-η^2)*m/4 := by
    simp only [hρ,mul_one,he] at hmoment
    unfold sldInformation
    simpa only [← Complex.ofReal_pow,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using hmoment
  have hresp : (logicalMemoryFrequencyTangent Ω Γ τ ρ * logicalJy).trace.re =
      (2*τ*Ω*η)*(ρ*logicalJx).trace.re := by
    rw [logicalMemoryFrequencyTangent_trace_Jy,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hL' := sld_error_propagation_centered hP hL logicalJy_isHermitian (by rw [hmoment']; exact hvar)
  rw [hmoment',hresp] at hL'
  exact hL'

/-- The independent dephasing variance increment converges to its exact
continuous-time coefficient at every real value of the scaled noise. -/
theorem squeezedMemory_variance_increment_limit (x : ℝ) :
    Tendsto (fun k : ℕ => (k:ℝ)*(Real.exp (x/k)-1)) atTop (𝓝 x) := by
  have hstep : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)),?_⟩
    filter_upwards [eventually_ne_atTop (0:ℕ)] with k hk
    exact inv_ne_zero (by exact_mod_cast hk)
  have hder : HasDerivAt (fun t : ℝ => Real.exp (x*t)) x 0 := by
    simpa only [id_eq,mul_one,mul_zero,Real.exp_zero,one_mul] using
      (((hasDerivAt_id (0:ℝ)).const_mul x).exp)
  apply (hder.tendsto_slope_zero.comp hstep).congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with k hk
  simp only [Function.comp_def,inv_inv,smul_eq_mul,zero_add,mul_zero,Real.exp_zero,div_eq_mul_inv]

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
