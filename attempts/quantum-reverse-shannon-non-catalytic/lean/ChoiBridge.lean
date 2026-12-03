import InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic
import InfoTheory.Known.Certificates.QuantumCapacitySingleLetter

/-! A local bridge from the Choi-state argument to the frozen channel cost. -/

open scoped BigOperators Matrix
open InfoTheory InfoTheory.Problems.QuantumReverseShannonNonCatalytic
open InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic
  (pureMat_posSemidef pureMat_trace partialTraceB_posSemidef partialTraceB_trace
    channelEntanglementCost_le_one_letter)
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter (matEntropy_le_log2_of_state)

namespace QuantumCostChoiBridge

/-- The unnormalized-in-blocklength formation objective appearing in the frozen infimum. -/
noncomputable def blockEF (N : QuantumChannel 2 2) (n : ℕ) : ℝ :=
  sSup {e : ℝ | ∃ ρ : DensityMatrix (2 ^ n * 2 ^ n),
    e = entanglementOfFormation (idTensorPowerApply (2 ^ n) N n ρ.mat)}

theorem powerApply_one (N : QuantumChannel 2 2) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    idTensorPowerApply 2 N 1 ρ = idTensorChannelApply 2 N ρ := by
  classical
  unfold idTensorPowerApply idTensorChannelApply
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N.numKraus)) _ _ ?_
  intro s
  have h : kronPowerMat 1 (fun i => N.kraus (s i)) = N.kraus (s 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kronPowerMat, kronMat]
  simp [h]

theorem blockEF_one (N : QuantumChannel 2 2) : blockEF N 1 = channelEF N := by
  unfold blockEF channelEF
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ, congrArg (@entanglementOfFormation 2 2) (powerApply_one N ρ.mat)⟩
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ, congrArg (@entanglementOfFormation 2 2) (powerApply_one N ρ.mat).symm⟩

theorem cost_le_one_letter (N : QuantumChannel 2 2) :
    channelEntanglementCost N ≤ channelEF N := by
  have h := channelEntanglementCost_le_one_letter N
  change channelEntanglementCost N ≤ blockEF N 1 / (1 : ℝ) at h
  simpa only [blockEF_one, div_one] using h

/-- A chosen Choi input is a valid witness for the block supremum. The two analytic
    inequalities are passed as hypotheses, so this theorem does not import additivity. -/
theorem equality_of_block_lower (N : QuantumChannel 2 2) {e : ℝ}
    (upper : channelEF N ≤ e)
    (lower : ∀ n : ℕ, 0 < n → (n : ℝ) * e ≤ blockEF N n) :
    channelEntanglementCost N = channelEF N := by
  apply le_antisymm (cost_le_one_letter N)
  apply le_trans upper
  unfold channelEntanglementCost
  apply le_csInf
  · exact ⟨blockEF N 1 / 1, 1, Nat.one_pos, rfl⟩
  · rintro r ⟨n, hn, rfl⟩
    change e ≤ blockEF N n / (n : ℝ)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (le_div_iff₀ hn').2 (by simpa [mul_comm] using lower n hn)

/-- Every decomposition value is bounded by the entropy of the maximally
mixed state on the first party. The bound therefore controls the block suprema. -/
theorem formation_le_log2 {a b : ℕ} (ha : 0 < a)
    (σ : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) :
    entanglementOfFormation σ ≤ log2 a := by
  unfold entanglementOfFormation
  let vals : Set ℝ := {r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m))
    (ψ : Fin m → Fin (a * b) → ℂ), (∀ k, ∑ i, ‖ψ k i‖ ^ 2 = 1) ∧
    (σ = ∑ k : Fin m, (P.pmf k : ℂ) • Matrix.of (fun i j => ψ k i * star (ψ k j))) ∧
    r = ∑ k : Fin m, P.pmf k *
      matEntropy (@partialTraceB a b (Matrix.of (fun i j => ψ k i * star (ψ k j))))}
  change sInf vals ≤ log2 a
  by_cases h : vals.Nonempty
  · obtain ⟨r, hr⟩ := h
    apply le_trans (csInf_le ?_ hr)
    · obtain ⟨m, P, ψ, hψ, -, rfl⟩ := hr
      calc
        _ ≤ ∑ k : Fin m, P.pmf k * log2 a := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg k)
          exact matEntropy_le_log2_of_state
            (partialTraceB_posSemidef (pureMat_posSemidef (ψ k)))
            (by rw [partialTraceB_trace, pureMat_trace _ (hψ k)])
        _ = log2 a := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    · refine ⟨0, ?_⟩
      rintro r ⟨m, P, ψ, hψ, -, rfl⟩
      refine Finset.sum_nonneg fun k _ => mul_nonneg (P.nonneg k) ?_
      apply InfoTheory.Known.Certificates.ClassicalCapacityAdditivityThreshold.matEntropy_nonneg_of_state
        (partialTraceB_posSemidef (pureMat_posSemidef (ψ k)))
      rw [partialTraceB_trace, pureMat_trace _ (hψ k)]
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) (Real.log_nonneg (by norm_num))

noncomputable def bellAmp (d : ℕ) (i : Fin (d * d)) : ℂ :=
  if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2
  then ((Real.sqrt (d : ℝ))⁻¹ : ℝ) else 0

theorem bellAmp_normalized (d : ℕ) (hd : 0 < d) :
    ∑ i, ‖bellAmp d i‖ ^ 2 = 1 := by
  classical
  rw [← (finProdFinEquiv (m := d) (n := d)).sum_comp]
  simp only [bellAmp, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hcoeff : ‖(((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (d : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by positivity)]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, if i = j then (d : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · simpa only [ite_eq_left h] using hcoeff
      · simp [h]
    _ = 1 := by simp [mul_inv_cancel₀ hd']

/-- A Bell input in the exact reference/input ordering of the frozen block objective. -/
noncomputable def bellInput (d : ℕ) (hd : 0 < d) : DensityMatrix (d * d) where
  mat := Matrix.of fun i j => bellAmp d i * star (bellAmp d j)
  posSemidef := pureMat_posSemidef (bellAmp d)
  trace_one := pureMat_trace (bellAmp d) (bellAmp_normalized d hd)

noncomputable def choiBlock (N : QuantumChannel 2 2) (n : ℕ) :
    Matrix (Fin (2 ^ n * 2 ^ n)) (Fin (2 ^ n * 2 ^ n)) ℂ :=
  idTensorPowerApply (2 ^ n) N n (bellInput (2 ^ n) (by positivity)).mat

/-- At one use this is the normalized Choi matrix viewed as the image of
the Bell input under the single-use channel action. -/
theorem choiBlock_one (N : QuantumChannel 2 2) :
    choiBlock N 1 = idTensorChannelApply 2 N (bellInput 2 (by decide)).mat :=
  powerApply_one N _

theorem choiBlock_formation_le (N : QuantumChannel 2 2) (n : ℕ) :
    entanglementOfFormation (choiBlock N n) ≤ blockEF N n := by
  unfold blockEF
  apply le_csSup
  · refine ⟨log2 ((2 ^ n : ℕ) : ℝ), ?_⟩
    rintro r ⟨ρ, rfl⟩
    exact @formation_le_log2 (2 ^ n) (2 ^ n) (by positivity)
      (idTensorPowerApply (2 ^ n) N n ρ.mat)
  · exact ⟨bellInput (2 ^ n) (by positivity), rfl⟩

/-- The two remaining external state inequalities imply the exact frozen proposition. -/
theorem statement_of_choi_inequalities
    (hmax : ∀ N : QuantumChannel 2 2, channelEF N ≤ entanglementOfFormation (choiBlock N 1))
    (hadd : ∀ (N : QuantumChannel 2 2) (n : ℕ), 0 < n →
      (n : ℝ) * entanglementOfFormation (choiBlock N 1) ≤ entanglementOfFormation (choiBlock N n)) :
    InfoTheory.Problems.QuantumReverseShannonNonCatalytic.Statement := by
  intro N
  exact equality_of_block_lower N (hmax N)
    (fun n hn => (hadd N n hn).trans (choiBlock_formation_le N n))

#print axioms powerApply_one
#print axioms blockEF_one
#print axioms equality_of_block_lower
#print axioms statement_of_choi_inequalities

end QuantumCostChoiBridge
