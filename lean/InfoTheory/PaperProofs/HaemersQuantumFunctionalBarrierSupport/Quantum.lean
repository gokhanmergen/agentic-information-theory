import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Asymptotic
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.LocalMaps

/-! Collapse of the optimized quantum-functional rate from the stated CVZ interface. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (haemersMinrank)
open InfoTheory Filter
open scoped BigOperators Topology Classical

/-- Orient each unordered bipartition by putting leg zero on its first side. -/
abbrev Bipartition (d : ℕ) := {s : Finset (Fin (d + 2)) // 0 ∈ s ∧ s ≠ Finset.univ}

structure QuantumWeights (d : ℕ) where
  weight : Bipartition d → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  normalized : ∑ s, weight s = 1

noncomputable def firstWeight (d : ℕ) : QuantumWeights d := by
  classical
  let first : Bipartition d := ⟨{0}, by
    refine ⟨by simp, ?_⟩
    intro he
    have hm : Fin.succ (0 : Fin (d + 1)) ∈ ({0} : Finset (Fin (d + 2))) := by
      rw [he]; exact Finset.mem_univ _
    simp at hm⟩
  exact ⟨fun s => if s = first then 1 else 0, fun s => by split <;> positivity, by simp⟩

/-- The three properties used from the upper quantum functionals of
Christandl–Vrana–Zuiddam (J. Amer. Math. Soc. 36 (2023), Lemma 3.17 and Theorem 5.3).
The first-leg flattening property concerns the weight concentrated on that leg. -/
structure CVZUpper (d : ℕ) where
  eval : QuantumWeights d → {V : Type} → [Fintype V] → Tensor (d + 2) V ℂ → ℝ
  monotone : ∀ (θ : QuantumWeights d) {V W : Type} [Fintype V] [Fintype W]
    (L : Fin (d + 2) → W → V → ℂ) (T : Tensor (d + 2) V ℂ),
    eval θ (localMap L T) ≤ eval θ T
  flattening : ∀ {V : Type} [Fintype V] (M : Matrix V V ℂ),
    eval (firstWeight d) (matrixLift d M) ≤
      ((firstFlattening d (matrixLift d M)).rank : ℝ)
  asymptoticPartitionRank : ∀ (θ : QuantumWeights d) {V : Type} [Fintype V]
    (T : Tensor (d + 2) V ℂ),
    limsup (rankRoot (fun _ => partitionRank) T) atTop ≤ eval θ T

theorem cvz_leastRate_lower {d : ℕ} (Q : CVZUpper d)
    (θ : QuantumWeights d) {V : Type} [Fintype V]
    {G : SimpleGraph V} {T : Tensor (d + 2) V ℂ} (hT : CliqueFits G T) :
    minrankRate ℂ G ≤ Q.eval θ T :=
  (minrankRate_le_partition_liminf hT).trans
    ((partition_liminf_le_limsup T).trans (Q.asymptoticPartitionRank θ T))

noncomputable def quantumFittingValue {d : ℕ} (Q : CVZUpper d)
    {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {v | ∃ θ T, CliqueFits G T ∧ Q.eval θ T = v}

theorem quantumFittingValue_bounds {d : ℕ} (Q : CVZUpper d)
    {V : Type} [Fintype V] (G : SimpleGraph V) :
    minrankRate ℂ G ≤ quantumFittingValue Q G ∧
      quantumFittingValue Q G ≤ haemersMinrank ℂ G := by
  obtain ⟨M, hM, hr⟩ := matrixFits_minrank (F := ℂ) G
  let S := {v | ∃ θ T, CliqueFits G T ∧ Q.eval θ T = v}
  have hmem : Q.eval (firstWeight d) (matrixLift d M) ∈ S :=
    ⟨_, _, cliqueFits_matrixLift hM d, rfl⟩
  have hl (v : ℝ) (hv : v ∈ S) : minrankRate ℂ G ≤ v := by
    obtain ⟨θ, T, hT, rfl⟩ := hv
    exact cvz_leastRate_lower Q θ hT
  exact ⟨le_csInf ⟨_, hmem⟩ hl, (csInf_le ⟨_, hl⟩ hmem).trans
    (by simpa [matrixLift_flattening_rank, hr] using Q.flattening M)⟩

theorem tendsto_quantumFittingValue {d : ℕ} (Q : CVZUpper d)
    {V : Type} [Fintype V] (G : SimpleGraph V) :
    Tendsto (fun k : ℕ => quantumFittingValue Q (strongPower G k) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (minrankRate ℂ G)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_minrankRate G) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have h := (quantumFittingValue_bounds Q (strongPower G k)).1
    rw [minrankRate_strongPower G hk] at h
    have hs := Real.rpow_le_rpow (pow_nonneg (minrankRate_nonneg G) k) h
      (by positivity : 0 ≤ (k : ℝ)⁻¹)
    rwa [← Real.rpow_natCast_mul (minrankRate_nonneg G), mul_inv_cancel₀ (by positivity),
      Real.rpow_one] at hs
  · exact Eventually.of_forall fun k =>
      Real.rpow_le_rpow ((minrankRate_nonneg _).trans (quantumFittingValue_bounds Q _).1)
        (quantumFittingValue_bounds Q _).2 (by positivity)

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
