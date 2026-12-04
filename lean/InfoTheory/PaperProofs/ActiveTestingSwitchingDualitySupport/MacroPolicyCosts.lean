module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroStoppedMoments

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Sampling plus the preceding transition, with the starting action
used as the predecessor of sample zero. -/
def stepCost {A : Type*} (s : A → ℝ) (w : A → A → ℝ) (a : A) (act : ℕ → A) (n : ℕ) : ℝ :=
  s (act n) + w (if n = 0 then a else act (n-1)) (act n)

/-- Total cost of a finite part of an action stream. -/
def actionCost {A : Type*} (s : A → ℝ) (w : A → A → ℝ) (a : A) (act : ℕ → A)
    (length : ℕ) : ℝ :=
  ∑ n ∈ Finset.range length, stepCost s w a act n

/-- A switch out of the first run is charged exactly once. The tail starts
with its current action as predecessor, so its sample zero has zero
transition cost. The statement also covers stopping before any sample
and stopping without switching. -/
theorem actionCost_split_initial {A : Type*} (s : A → ℝ) (w : A → A → ℝ)
    (hdiag : ∀ b, w b b = 0) (a : A) (act : ℕ → A) {k n : ℕ} (hkn : k ≤ n)
    (hconstant : ∀ j < k, act j = a) :
    actionCost s w a act n =
      (k : ℝ)*s a +
        if k < n then w a (act k) + actionCost s w (act k) (fun j => act (k+j)) (n-k)
        else 0 := by
  have hkcost : actionCost s w a act k = (k:ℝ)*s a := by
    unfold actionCost
    rw [Finset.sum_congr rfl (g := fun _ => s a)]
    · simp [nsmul_eq_mul]
    · intro i hi
      have hj := Finset.mem_range.mp hi
      have hact := hconstant i hj
      by_cases hzero : i = 0
      · subst i; simp [stepCost, hact, hdiag]
      · rw [stepCost, ite_eq_right hzero, hact, hconstant (i-1) (by omega), hdiag, add_zero]
  by_cases hlt : k < n
  · have hn : k + (n-k) = n := Nat.add_sub_of_le hkn
    have hsplit : actionCost s w a act n =
        actionCost s w a act k + ∑ j ∈ Finset.range (n-k), stepCost s w a act (k+j) := by
      unfold actionCost
      conv_lhs => rw [← hn, Finset.sum_range_add]
    rw [hsplit, hkcost, ite_eq_left hlt]
    congr 1
    have hzero : 0 ∈ Finset.range (n-k) := Finset.mem_range.mpr (by omega)
    have hsum : (∑ j ∈ Finset.range (n-k), stepCost s w a act (k+j)) =
        ∑ j ∈ Finset.range (n-k), (stepCost s w (act k) (fun i => act (k+i)) j +
          if j = 0 then w a (act k) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 0
      · subst j
        have hprev : (if k = 0 then a else act (k-1)) = a := by
          by_cases hk : k = 0
          · simp [hk]
          · rw [ite_eq_right hk, hconstant (k-1) (by omega)]
        change s (act (k+0)) + w (if k+0 = 0 then a else act (k+0-1)) (act (k+0)) = _
        simp [stepCost, hprev, hdiag]
      · have hidx : k+j-1 = k+(j-1) := by omega
        simp [stepCost, hj, hidx]
    have hPenalty : (∑ j ∈ Finset.range (n-k), if j = 0 then w a (act k) else 0) =
        w a (act k) := by
      rw [Finset.sum_eq_single_of_mem 0 hzero (fun j _ hj => ite_eq_right hj)]
      simp
    rw [hsum, Finset.sum_add_distrib, hPenalty]
    exact add_comm _ _
  · have hEq : n = k := by omega
    subst n
    simp [hkcost]

namespace CausalTrace

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A]

/-- The hypothesis-independent cost of the actual stopped action stream. -/
def policyCost (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (s : A → ℝ) (w : A → A → ℝ) (a : A) (τ : Ω → ℕ) (ω : Ω) : ℝ :=
  actionCost s w a (fun n => policy.next n (tr.atTime n ω)) (τ ω)

/-- Apply the exact first-run cost decomposition to a causal stopped history. -/
theorem policyCost_initialRunExit (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (s : A → ℝ) (w : A → A → ℝ)
    (hdiag : ∀ b, w b b = 0) (a : A) (τ : Ω → ℕ) (ω : Ω) :
    let σ := tr.initialRunExit policy τ a ω
    let act := fun n => policy.next n (tr.atTime n ω)
    tr.policyCost policy s w a τ ω =
      (σ : ℝ)*s a +
        if σ < τ ω then w a (act σ) +
          actionCost s w (act σ) (fun j => act (σ+j)) (τ ω-σ)
        else 0 :=
  actionCost_split_initial s w hdiag a _ (tr.initialRunExit_le_stop policy τ a ω)
    (fun _ hj => tr.initialRunExit_next_eq policy τ a ω hj)

/-- A weighted bound on the actual cost gives the sample-count moment
budget for each hypothesis. The individual cost expectations are finite
by integrability, so the real-valued budget cannot hide an infinite cost. -/
theorem expected_policy_duration_le {I : Type*} [Fintype I]
    (tr : CausalTrace Ω R Y) (policy : CausalPolicy R Y A)
    (s : A → ℝ) (w : A → A → ℝ) (a : A) (τ : Ω → ℕ) (hτ : Measurable τ)
    (prior : I → ℝ) (μ : I → Measure Ω)
    {smin πmin B L : ℝ} (hs : 0 < smin) (hπ : 0 < πmin)
    (hs_le : ∀ b, smin ≤ s b) (hw : ∀ b c, 0 ≤ w b c)
    (hπ_le : ∀ i, πmin ≤ prior i) (hL : 0 < L)
    (hCost : ∀ i, Integrable (tr.policyCost policy s w a τ) (μ i))
    (hB : ∑ i, prior i * (∫ ω, tr.policyCost policy s w a τ ω ∂μ i)/L ≤ B)
    (i : I) :
    Integrable (fun ω => (τ ω : ℝ)) (μ i) ∧
      (∫ ω, (τ ω : ℝ) ∂μ i) ≤ B*L/(πmin*smin) := by
  classical
  have hpoint (ω : Ω) : (τ ω : ℝ) * smin ≤ tr.policyCost policy s w a τ ω := by
    unfold policyCost actionCost
    have h := Finset.sum_le_sum (s := Finset.range (τ ω))
      (f := fun _ => smin) (g := stepCost s w a (fun n => policy.next n (tr.atTime n ω)))
      (fun n _ => le_add_of_le_of_nonneg (hs_le _) (hw _ _))
    simpa [nsmul_eq_mul] using h
  have hcountMeas : Measurable (fun ω => (τ ω : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hτ
  have hcountI : Integrable (fun ω => (τ ω : ℝ)) (μ i) := by
    refine ((hCost i).div_const smin).mono' hcountMeas.aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (le_div_iff₀ hs).mpr (hpoint ω)
  have hnonneg k : 0 ≤ ∫ ω, tr.policyCost policy s w a τ ω ∂μ k :=
    integral_nonneg fun ω => (mul_nonneg (Nat.cast_nonneg _) hs.le).trans (hpoint ω)
  have hweighted := (Finset.single_le_sum
    (f := fun k => prior k * (∫ ω, tr.policyCost policy s w a τ ω ∂μ k)/L)
    (fun k _ => div_nonneg (mul_nonneg (hπ.le.trans (hπ_le k)) (hnonneg k)) hL.le)
    (Finset.mem_univ i)).trans hB
  have hCostBound := (div_le_iff₀ hL).mp hweighted
  have hMean := integral_mono (hcountI.mul_const smin) (hCost i) hpoint
  rw [integral_mul_const] at hMean
  refine ⟨hcountI,(le_div_iff₀ (mul_pos hπ hs)).mpr ?_⟩
  calc
    _ = πmin*((∫ ω, (τ ω : ℝ) ∂μ i)*smin) := by ring
    _ ≤ πmin*(∫ ω, tr.policyCost policy s w a τ ω ∂μ i) :=
      mul_le_mul_of_nonneg_left hMean hπ.le
    _ ≤ prior i*(∫ ω, tr.policyCost policy s w a τ ω ∂μ i) :=
      mul_le_mul_of_nonneg_right (hπ_le i) (hnonneg i)
    _ ≤ _ := hCostBound

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
