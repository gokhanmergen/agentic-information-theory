import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.BigOperators.Fin

/-! Scalar coherence of the tagged recovery. The reflected branch fixes
the code vector and changes sign on its orthogonal complement. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S K : Type*} [Fintype S] [Fintype K]

private def weightedPair (p : S → ℝ) (f : S → S → ℂ) : ℂ :=
  2 * (∑ s, ∑ u, (p s : ℂ) * (p u : ℂ) * f s u) - ∑ s, (p s : ℂ) * f s s

/-- The complex generator coefficient between opposite tag branches. -/
def recoveryPairRate (h : S → ℝ) (J : K → S → ℝ) (ω : ℝ) (s u : S) : ℂ :=
  -Complex.I * (ω : ℂ) * ((h s : ℂ) + (h u : ℂ)) -
    ((∑ k, (J k s + J k u)^2 : ℝ) : ℂ) / 2

/-- Logical coherence after the diagonal physical step and reflection
readout. The diagonal contribution is subtracted exactly once. -/
def recoveredCoherence (p h : S → ℝ) (J : K → S → ℝ) (ω τ : ℝ) : ℂ :=
  weightedPair p (fun s u => Complex.exp ((τ : ℂ) * recoveryPairRate h J ω s u))

theorem recoveredCoherence_formula (p h : S → ℝ) (J : K → S → ℝ) (ω τ : ℝ) :
    recoveredCoherence p h J ω τ =
      2 * (∑ s, ∑ u, (p s : ℂ) * (p u : ℂ) *
        Complex.exp ((τ : ℂ) * recoveryPairRate h J ω s u)) -
      ∑ s, (p s : ℂ) * Complex.exp ((τ : ℂ) * recoveryPairRate h J ω s s) := rfl

private theorem weightedPair_one (p : S → ℝ) (hp : ∑ s, p s = 1) :
    weightedPair p (fun _ _ => 1) = 1 := by
  have hc : ∑ s, (p s : ℂ) = 1 := by exact_mod_cast hp
  unfold weightedPair
  simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, hc]
  norm_num

/-- Before any elapsed time the recovery leaves logical coherence unchanged. -/
theorem recoveredCoherence_zero (p h : S → ℝ) (J : K → S → ℝ) (ω : ℝ)
    (hp : ∑ s, p s = 1) : recoveredCoherence p h J ω 0 = 1 := by
  simpa only [recoveredCoherence, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using
    weightedPair_one p hp

private theorem weightedPair_add (p : S → ℝ) (f g : S → S → ℂ) :
    weightedPair p (fun s u => f s u + g s u) = weightedPair p f + weightedPair p g := by
  unfold weightedPair
  simp only [mul_add, Finset.sum_add_distrib]
  ring

private theorem weightedPair_neg (p : S → ℝ) (f : S → S → ℂ) :
    weightedPair p (fun s u => -f s u) = -weightedPair p f := by
  unfold weightedPair
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

private theorem weightedPair_sub (p : S → ℝ) (f g : S → S → ℂ) :
    weightedPair p (fun s u => f s u - g s u) = weightedPair p f - weightedPair p g := by
  simp only [sub_eq_add_neg, weightedPair_add, weightedPair_neg]

private theorem weightedPair_mul_left (p : S → ℝ) (z : ℂ) (f : S → S → ℂ) :
    weightedPair p (fun s u => z * f s u) = z * weightedPair p f := by
  unfold weightedPair
  rw [mul_sub]
  have h₁ : (∑ s, ∑ u, (p s : ℂ) * (p u : ℂ) * (z * f s u)) =
      z * (∑ s, ∑ u, (p s : ℂ) * (p u : ℂ) * f s u) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro u _
    ring
  have h₂ : (∑ s, (p s : ℂ) * (z * f s s)) = z * ∑ s, (p s : ℂ) * f s s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [h₁,h₂]
  ring

private theorem weightedPair_sum (p : S → ℝ) (f : K → S → S → ℂ) :
    weightedPair p (fun s u => ∑ k, f k s u) = ∑ k, weightedPair p (f k) := by
  classical
  let a := (Finset.univ : Finset K)
  change weightedPair p (fun s u => ∑ k ∈ a, f k s u) = ∑ k ∈ a, weightedPair p (f k)
  induction a using Finset.induction_on with
  | empty => simp [weightedPair]
  | @insert k a hk ih => simp only [Finset.sum_insert hk, weightedPair_add, ih]

private theorem weightedPair_left (p : S → ℝ) (hp : ∑ s, p s = 1) (f : S → ℂ) :
    weightedPair p (fun s _ => f s) = ∑ s, (p s : ℂ) * f s := by
  have hc : ∑ s, (p s : ℂ) = 1 := by exact_mod_cast hp
  have h (s : S) : (∑ u, (p s : ℂ) * (p u : ℂ) * f s) = (p s : ℂ) * f s := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_one]
  unfold weightedPair
  simp_rw [h]
  ring

private theorem weightedPair_right (p : S → ℝ) (hp : ∑ s, p s = 1) (f : S → ℂ) :
    weightedPair p (fun _ u => f u) = ∑ s, (p s : ℂ) * f s := by
  have hc : ∑ s, (p s : ℂ) = 1 := by exact_mod_cast hp
  have he (u : S) : (∑ s, (p s : ℂ) * (p u : ℂ) * f u) = (p u : ℂ) * f u := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hc, one_mul]
  unfold weightedPair
  rw [Finset.sum_comm]
  simp_rw [he]
  ring

private theorem weightedPair_mul (p : S → ℝ) (f g : S → ℂ) :
    weightedPair p (fun s u => f s * g u) =
      2 * (∑ s, (p s : ℂ) * f s) * (∑ u, (p u : ℂ) * g u) -
        ∑ s, (p s : ℂ) * (f s * g s) := by
  have h : (∑ s, ∑ u, (p s : ℂ) * (p u : ℂ) * (f s * g u)) =
      (∑ s, (p s : ℂ) * f s) * (∑ u, (p u : ℂ) * g u) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  unfold weightedPair
  rw [h, mul_assoc]

private theorem weightedPair_square (p : S → ℝ) (hp : ∑ s, p s = 1) (f : S → ℂ) :
    weightedPair p (fun s u => (f s + f u)^2) = 4 * (∑ s, (p s : ℂ) * f s)^2 := by
  have h (s u : S) : (f s + f u)^2 = (f s)^2 + 2 * (f s * f u) + (f u)^2 := by ring
  simp only [h, weightedPair_add, weightedPair_mul_left, weightedPair_left p hp, weightedPair_right p hp,
    weightedPair_mul]
  simp only [pow_two]
  ring

/-- The decoded first-order generator. The individual jump second
moments cancel, leaving precisely the squares of the jump means. -/
theorem weightedPair_recoveryPairRate (p h : S → ℝ) (J : K → S → ℝ) (ω : ℝ)
    (hp : ∑ s, p s = 1) :
    weightedPair p (recoveryPairRate h J ω) =
      -2 * Complex.I * (ω : ℂ) * ((∑ s, p s * h s : ℝ) : ℂ) -
      2 * ((∑ k, (∑ s, p s * J k s)^2 : ℝ) : ℂ) := by
  unfold recoveryPairRate
  push_cast
  simp only [div_eq_mul_inv]
  simp_rw [mul_comm _ ((2:ℂ)⁻¹)]
  rw [weightedPair_sub, weightedPair_mul_left, weightedPair_mul_left]
  simp only [weightedPair_add, weightedPair_left p hp, weightedPair_right p hp, weightedPair_sum,
    weightedPair_square p hp, ← Finset.mul_sum]
  ring

private theorem hasDerivAt_weightedPair (p : S → ℝ) (f : ℝ → S → S → ℂ)
    (f' : S → S → ℂ) (x : ℝ)
    (hf : ∀ s u, HasDerivAt (fun t => f t s u) (f' s u) x) :
    HasDerivAt (fun t => weightedPair p (f t)) (weightedPair p f') x := by
  unfold weightedPair
  apply HasDerivAt.sub
  · apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro s _
    apply HasDerivAt.fun_sum
    intro u _
    exact (hf s u).const_mul _
  · apply HasDerivAt.fun_sum
    intro s _
    exact (hf s s).const_mul _

/-- The derivative at zero elapsed time gives the logical Lindblad
dephasing coefficient with the exact projected signal and noise. -/
theorem recoveredCoherence_hasDerivAt_zero (p h : S → ℝ) (J : K → S → ℝ) (ω : ℝ)
    (hp : ∑ s, p s = 1) :
    HasDerivAt (recoveredCoherence p h J ω)
      (-2 * Complex.I * (ω : ℂ) * ((∑ s, p s * h s : ℝ) : ℂ) -
      2 * ((∑ k, (∑ s, p s * J k s)^2 : ℝ) : ℂ)) 0 := by
  rw [← weightedPair_recoveryPairRate p h J ω hp]
  apply hasDerivAt_weightedPair
  intro s u
  have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).ofReal_comp
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one] using
    (h₁.mul_const (recoveryPairRate h J ω s u)).cexp

private theorem tendsto_recovery_step (t : ℝ) (ht : 0 < t) :
    Tendsto (fun m : ℕ => t / (m : ℝ)) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul t
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using h
  · filter_upwards [eventually_ne_atTop (0:ℕ)] with m hm
    exact (div_ne_zero ht.ne' (by exact_mod_cast hm))

/-- A unit-initial scalar evolution with one-step time derivative z
converges after equal subdivisions to the exponential with generator z. -/
theorem scalar_recovery_power_limit (f : ℝ → ℂ) (z : ℂ) (hf : HasDerivAt f z 0) (h0 : f 0 = 1)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun m : ℕ => f (t / m)^m) atTop (𝓝 (Complex.exp ((t : ℂ)*z))) := by
  have ht₀ := tendsto_recovery_step t ht
  have hs := (hf.tendsto_slope_zero.comp ht₀).const_mul (t : ℂ)
  have hn : Tendsto (fun m : ℕ => (m : ℂ) * (f (t/m)-1)) atTop (𝓝 ((t : ℂ)*z)) := by
    apply hs.congr'
    filter_upwards [eventually_ne_atTop (0:ℕ)] with m hm
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [Function.comp_def, zero_add, h0, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div,
      Complex.ofReal_natCast]
    field_simp
  simpa only [add_sub_cancel] using Complex.tendsto_one_add_pow_exp_of_tendsto hn

/-- The reflection recovery converges to exact single-qubit logical
dephasing at any fixed operating frequency. -/
theorem recoveredCoherence_power_limit (p h : S → ℝ) (J : K → S → ℝ) (ω t : ℝ)
    (hp : ∑ s, p s = 1) (ht : 0 < t) :
    Tendsto (fun m : ℕ => recoveredCoherence p h J ω (t/m)^m) atTop
      (𝓝 (Complex.exp ((t : ℂ) *
        (-2 * Complex.I * (ω : ℂ) * ((∑ s, p s * h s : ℝ) : ℂ) -
          2 * ((∑ k, (∑ s, p s * J k s)^2 : ℝ) : ℂ))))) :=
  scalar_recovery_power_limit _ _ (recoveredCoherence_hasDerivAt_zero p h J ω hp)
    (recoveredCoherence_zero p h J ω hp) t ht

private def frequencyPairFactor (h : S → ℝ) (s u : S) : ℂ :=
  -Complex.I * ((h s : ℂ) + (h u : ℂ))

private def recoveryFrequencyFactor (p h : S → ℝ) (J : K → S → ℝ) (ω τ : ℝ) : ℂ :=
  weightedPair p (fun s u =>
    Complex.exp ((τ : ℂ) * recoveryPairRate h J ω s u) * frequencyPairFactor h s u)

private theorem recoveryFrequencyFactor_zero (p h : S → ℝ) (J : K → S → ℝ) (ω : ℝ)
    (hp : ∑ s, p s = 1) :
    recoveryFrequencyFactor p h J ω 0 =
      -2 * Complex.I * ((∑ s, p s * h s : ℝ) : ℂ) := by
  unfold recoveryFrequencyFactor frequencyPairFactor
  push_cast
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, weightedPair_mul_left,
    weightedPair_add, weightedPair_left p hp, weightedPair_right p hp]
  ring

private theorem recoveryFrequencyFactor_continuous (p h : S → ℝ) (J : K → S → ℝ) (ω : ℝ) :
    Continuous (recoveryFrequencyFactor p h J ω) := by
  have hc (s u : S) : Continuous (fun τ : ℝ =>
      Complex.exp ((τ : ℂ) * recoveryPairRate h J ω s u) * frequencyPairFactor h s u) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const _)).mul_const _
  unfold recoveryFrequencyFactor weightedPair
  refine ((continuous_finsetSum _ (fun s _ => continuous_finsetSum _ (fun u _ =>
    (hc s u).const_mul ((p s : ℂ) * (p u : ℂ))))).const_mul (2:ℂ)).sub ?_
  exact continuous_finsetSum _ (fun s _ => (hc s s).const_mul (p s : ℂ))

set_option maxHeartbeats 700000 in
private theorem recoveredCoherence_hasDerivAt_frequency (p h : S → ℝ) (J : K → S → ℝ) (ω τ : ℝ) :
    HasDerivAt (fun u => recoveredCoherence p h J u τ)
      ((τ : ℂ) * recoveryFrequencyFactor p h J ω τ) ω := by
  unfold recoveredCoherence recoveryFrequencyFactor
  rw [← weightedPair_mul_left]
  apply hasDerivAt_weightedPair
  intro s u
  have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ω := (hasDerivAt_id ω).ofReal_comp
  have hr : HasDerivAt (fun t => recoveryPairRate h J t s u) (frequencyPairFactor h s u) ω := by
    unfold recoveryPairRate frequencyPairFactor
    simpa only [mul_one] using ((h₁.const_mul (-Complex.I)).mul_const
      ((h s : ℂ) + (h u : ℂ))).sub_const ((↑(∑ k, (J k s + J k u)^2) : ℂ) / 2)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using (hr.const_mul (τ : ℂ)).cexp

/-- The repeated logical channel and its derivative converge at every
operating frequency, with the manuscript's projected signal mean and
sum of squares of the projected jump means. -/
theorem recoveredCoherence_derivative_power_limit (p h : S → ℝ) (J : K → S → ℝ) (ω t : ℝ)
    (hp : ∑ s, p s = 1) (ht : 0 < t) :
    let L := Complex.exp ((t : ℂ) *
        (-2 * Complex.I * (ω : ℂ) * ((∑ s, p s * h s : ℝ) : ℂ) -
          2 * ((∑ k, (∑ s, p s * J k s)^2 : ℝ) : ℂ)))
    Tendsto (fun m : ℕ => deriv (fun u => recoveredCoherence p h J u (t/m)^m) ω) atTop
      (𝓝 ((t : ℂ) * L * (-2 * Complex.I * ((∑ s, p s * h s : ℝ) : ℂ)))) := by
  let L := Complex.exp ((t : ℂ) *
      (-2 * Complex.I * (ω : ℂ) * ((∑ s, p s * h s : ℝ) : ℂ) -
        2 * ((∑ k, (∑ s, p s * J k s)^2 : ℝ) : ℂ)))
  let c (m : ℕ) := recoveredCoherence p h J ω (t/m)
  have ht₀ : Tendsto (fun m : ℕ => t / (m : ℝ)) atTop (𝓝 0) :=
    (tendsto_recovery_step t ht).mono_right nhdsWithin_le_nhds
  have hc : Tendsto c atTop (𝓝 1) := by
    have hh := (recoveredCoherence_hasDerivAt_zero p h J ω hp).continuousAt.tendsto.comp ht₀
    simpa only [recoveredCoherence_zero p h J ω hp, c, Function.comp_def] using hh
  have hpw : Tendsto (fun m => c m ^ m) atTop (𝓝 L) :=
    recoveredCoherence_power_limit p h J ω t hp ht
  have he : Tendsto (fun m => c m ^ (m-1)) atTop (𝓝 L) := by
    have h := hpw.div hc (one_ne_zero' ℂ)
    rw [div_one] at h
    apply h.congr'
    have h₁ := hc.eventually (eventually_ne_nhds (one_ne_zero' ℂ))
    filter_upwards [eventually_ne_atTop (0:ℕ),h₁] with m hm hcm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    change c n.succ ^ n.succ / c n.succ = c n.succ ^ n
    rw [pow_succ, mul_div_cancel_right₀ _ hcm]
  have hfreq :=
    (recoveryFrequencyFactor_continuous p h J ω).continuousAt.tendsto.comp ht₀
  rw [recoveryFrequencyFactor_zero p h J ω hp] at hfreq
  have hfinal := (he.const_mul (t : ℂ)).mul hfreq
  apply hfinal.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with m hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hd := (recoveredCoherence_hasDerivAt_frequency p h J ω (t/m)).pow m
  change HasDerivAt (fun u => recoveredCoherence p h J u (t/m)^m) _ ω at hd
  rw [hd.deriv]
  change _ * _ * _ = (m : ℂ) * c m^(m-1) *
    (((t/m : ℝ) : ℂ) * recoveryFrequencyFactor p h J ω (t/m))
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp
  rfl

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
