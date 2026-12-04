module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixLateAbortMoment
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixCleanupExpectationSpending
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FirstTrigger
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

noncomputable section

universe u

variable {Ω A : Type*} {R Y : Type u} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace R] [MeasurableSpace Y]

/-- An event known at a random stage entry remains predictable at every
sample between the stage entry and its predictable exit. -/
theorem stageEntryEvent_predictable_inside (tr : CausalTrace Ω R Y)
    {E : Set Ω} {start finish : Ω → ℕ}
    (hEntry : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | start ω = n}))
    (hExit : ∀ n, MeasurableSet[tr.historySigma n] {ω | finish ω = n})
    (n : ℕ) :
    MeasurableSet[tr.historySigma n] (E ∩ {ω | start ω ≤ n ∧ n < finish ω}) := by
  have he : E ∩ {ω | start ω ≤ n ∧ n < finish ω} =
      (⋃ k : Fin (n+1), E ∩ {ω | start ω = k.val}) ∩ {ω | n < finish ω} := by
    ext ω
    simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hE, hStart, hStop⟩
      exact ⟨⟨⟨start ω, Nat.lt_succ_of_le hStart⟩, hE, rfl⟩, hStop⟩
    · rintro ⟨⟨k,hE,hStart⟩, hStop⟩
      exact ⟨hE, hStart.symm ▸ Nat.le_of_lt_succ k.isLt, hStop⟩
  rw [he]
  have hUnion : MeasurableSet[tr.historySigma n] (⋃ k : Fin (n+1), E ∩ {ω | start ω = k.val}) :=
    @MeasurableSet.iUnion Ω _ (tr.historySigma n) _ _ fun (k : Fin (n+1)) =>
      tr.historyFiltration.mono (Nat.le_of_lt_succ k.isLt) _ (hEntry k.val)
  refine hUnion.inter ?_
  simpa only [Set.compl_ofPred, not_le] using (tr.measurableSet_time_le_of_slices hExit n).compl

/-- The squared score increments accumulated in a capped predictable
interval have integral at most the cap times the single-step second
moment times the probability of the entry event. -/
theorem staged_interval_squared_reward_lintegral_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ^ 2 ∂P a) ≤ B)
    {E : Set Ω} (hEm : MeasurableSet E) {start finish : Ω → ℕ}
    (hLive : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | start ω ≤ n ∧ n < finish ω}))
    (N : ℕ) (hCap : ∀ ω ∈ E, finish ω-start ω ≤ N) :
    (∫⁻ ω in E, ∑ n ∈ Finset.Ico (start ω) (finish ω), ‖tr.sampledReward policy Z n ω‖ₑ ^ 2 ∂μ) ≤
      B*(N:ℝ≥0∞)*μ E := by
  let G (n : ℕ) := E ∩ {ω | start ω ≤ n ∧ n < finish ω}
  let W (a : A) (y : Y) := (Z a y)^2
  have hW : Measurable (Function.uncurry W) := hZ.pow_const 2
  have hNorm (z : ℝ) : ‖z^2‖ₑ = ‖z‖ₑ^2 := by
    rw [Real.eNorm_eq_ofReal_abs,abs_pow,ENNReal.ofReal_pow (abs_nonneg _),Real.eNorm_eq_ofReal_abs]
  have hWMom (a : A) : (∫⁻ y, ‖W a y‖ₑ ∂P a) ≤ B := by
    simpa only [W,hNorm] using hMom a
  have hsum (f : ℕ → Ω → ℝ≥0∞) (ω : Ω) :
      (∑' n : ℕ, (G n).indicator (f n) ω) =
        E.indicator (fun ω => ∑ n ∈ Finset.Ico (start ω) (finish ω), f n ω) ω := by
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, tsum_eq_sum (s := Finset.Ico (start ω) (finish ω))]
      · exact Finset.sum_congr rfl fun n hn =>
          indicator_of_mem (show ω ∈ G n from ⟨hω, Finset.mem_Ico.mp hn⟩) _
      · intro n hn
        apply indicator_of_notMem
        intro h
        change ω ∈ E ∧ (start ω ≤ n ∧ n < finish ω) at h
        exact hn (Finset.mem_Ico.mpr h.2)
    · have hz (n : ℕ) : (G n).indicator (f n) ω = 0 :=
        indicator_of_notMem (fun h : ω ∈ G n => hω h.1) _
      simp only [indicator_of_notMem hω, hz, tsum_zero]
  have hOcc : (∫⁻ ω, ∑' n : ℕ, (G n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) ≤
      (N:ℝ≥0∞)*μ E := by
    simp_rw [hsum]
    rw [lintegral_indicator hEm, ← setLIntegral_const]
    apply setLIntegral_mono' hEm
    intro ω hω
    simpa only [Finset.sum_const, Nat.card_Ico, nsmul_one] using
      (show ((finish ω-start ω:ℕ):ℝ≥0∞) ≤ (N:ℝ≥0∞) from Nat.cast_le.mpr (hCap ω hω))
  have h := tr.selectedAbsoluteReward_lintegral_le_expected_occupancy policy P hLaw hW hB hWMom
    (E := G) hLive
  unfold selectedAbsoluteReward at h
  simp_rw [hsum] at h
  rw [lintegral_indicator hEm] at h
  have hsample (n : ℕ) (ω : Ω) :
      ‖tr.sampledReward policy W n ω‖ₑ = ‖tr.sampledReward policy Z n ω‖ₑ ^ 2 := hNorm _
  simp_rw [hsample] at h
  have hOcc' := hOcc
  simp_rw [hsum] at hOcc'
  exact h.trans (by rw [mul_assoc]; gcongr)

/-- A bounded stage entry and a deterministic sample cap give a conditional
second-moment bound for the actual exit score, without treating the
stopping event as independent of the observations. -/
theorem staged_exit_square_lintegral_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ^ 2 ∂P a) ≤ B)
    {E : Set Ω} (hEm : MeasurableSet E) {start finish : Ω → ℕ}
    (hLive : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | start ω ≤ n ∧ n < finish ω}))
    (N : ℕ) (hCap : ∀ ω ∈ E, finish ω-start ω ≤ N)
    {x y : Ω → ℝ} {u : ℝ} (hu : 0 ≤ u) (hx : ∀ ω ∈ E, |x ω| ≤ u)
    (hScore : ∀ ω ∈ E, y ω = x ω +
      ∑ n ∈ Finset.Ico (start ω) (finish ω), tr.sampledReward policy Z n ω) :
    (∫⁻ ω in E, ‖y ω‖ₑ^2 ∂μ) ≤
      (2*ENNReal.ofReal (u^2) + 2*(N:ℝ≥0∞)^2*B)*μ E := by
  let V (ω : Ω) := ∑ n ∈ Finset.Ico (start ω) (finish ω), ‖tr.sampledReward policy Z n ω‖ₑ ^ 2
  have hPoint (ω : Ω) (hω : ω ∈ E) : ‖y ω‖ₑ ^ 2 ≤
      2*ENNReal.ofReal (u^2) + (2*(N:ℝ≥0∞))*V ω := by
    let s := Finset.Ico (start ω) (finish ω)
    let z (n : ℕ) := |tr.sampledReward policy Z n ω|
    have hz (n : ℕ) : 0 ≤ z n := abs_nonneg _
    have hsum : |y ω| ≤ u + ∑ n ∈ s, z n := by
      rw [hScore ω hω]
      exact (abs_add_le (x ω) (∑ n ∈ s, tr.sampledReward policy Z n ω)).trans
        (add_le_add (hx ω hω) (Finset.abs_sum_le_sum_abs _ _))
    have ht : (∑ n ∈ s,z n)^2 ≤ (s.card:ℝ)*∑ n ∈ s,(z n)^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) z
    have hCard : (s.card:ℝ) ≤ N := by
      have hCardNat : s.card ≤ N := by simpa only [s,Nat.card_Ico] using hCap ω hω
      exact_mod_cast hCardNat
    have hQ : (∑ n ∈ s, z n)^2 ≤ N*(∑ n ∈ s,(z n)^2) :=
      ht.trans (mul_le_mul_of_nonneg_right hCard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hR : |y ω|^2 ≤ 2*u^2 + (2*(N:ℝ))*(∑ n ∈ s,(z n)^2) := calc
      _ ≤ (u + ∑ n ∈ s,z n)^2 := pow_le_pow_left₀ (abs_nonneg _) hsum 2
      _ ≤ 2*u^2 + 2*(∑ n ∈ s,z n)^2 := by nlinarith [sq_nonneg (u - ∑ n ∈ s,z n)]
      _ ≤ _ := by linarith only [hQ]
    have hEN := ENNReal.ofReal_le_ofReal hR
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_pow (abs_nonneg _)] at hEN
    simpa only [V,z,s, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast] using hEN
  have hSpend := tr.staged_interval_squared_reward_lintegral_le policy P hLaw hZ hB hMom
    hEm hLive N hCap
  calc
    _ ≤ ∫⁻ ω in E, 2*ENNReal.ofReal (u^2)+(2*(N:ℝ≥0∞))*V ω ∂μ := setLIntegral_mono' hEm hPoint
    _ = (2*ENNReal.ofReal (u^2))*μ E + (2*(N:ℝ≥0∞))*(∫⁻ ω in E, V ω ∂μ) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N))]
    _ ≤ (2*ENNReal.ofReal (u^2))*μ E + (2*(N:ℝ≥0∞))*(B*(N:ℝ≥0∞)*μ E) := by gcongr
    _ = _ := by simp only [add_mul,pow_two]; ac_rfl

/-- Conditional expected exit-score charge on a late-abort event. The
exponent and entry probability are retained when the sample cap is at
most a constant times the stage entry scale. -/
theorem staged_lateAbort_exit_charge_le (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : A → Y → ℝ} (hZ : Measurable (Function.uncurry Z)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hMom : ∀ a, (∫⁻ y, ‖Z a y‖ₑ ^ 2 ∂P a) ≤ B)
    {E F : Set Ω} (hEm : MeasurableSet E) (hFm : MeasurableSet F) (hFE : F ⊆ E)
    {start finish : Ω → ℕ}
    (hLive : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | start ω ≤ n ∧ n < finish ω}))
    (N : ℕ) (hCap : ∀ ω ∈ E, finish ω-start ω ≤ N)
    {x y : Ω → ℝ} (hy : Measurable y) {u k : ℝ} (hu : 0 < u)
    (hN : (N:ℝ) ≤ k*u) (hx : ∀ ω ∈ E, |x ω| ≤ u)
    (hScore : ∀ ω ∈ E, y ω = x ω +
      ∑ n ∈ Finset.Ico (start ω) (finish ω), tr.sampledReward policy Z n ω)
    (D : ℝ≥0∞) (hRare : μ F ≤ D*ENNReal.ofReal ((u^12)⁻¹)*μ E) :
    (∫⁻ ω in F, ‖y ω‖ₑ ∂μ) ≤
      (2 + 2*ENNReal.ofReal (k^2)*B + D)*ENNReal.ofReal ((u^5)⁻¹)*μ E := by
  have hs := tr.staged_exit_square_lintegral_le policy P hLaw hZ hB hMom hEm hLive N hCap hu.le hx hScore
  have hNN : (N:ℝ≥0∞)^2 ≤ ENNReal.ofReal (k^2)*ENNReal.ofReal (u^2) := by
    have hh := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2)
    simpa only [mul_pow, ENNReal.ofReal_mul (sq_nonneg k), ENNReal.ofReal_pow (Nat.cast_nonneg N),
      ENNReal.ofReal_natCast] using hh
  have hSquare : (∫⁻ ω in E, ‖y ω‖ₑ^2 ∂μ) ≤
      (2+2*ENNReal.ofReal (k^2)*B)*ENNReal.ofReal (u^2)*μ E := hs.trans (by
    simp only [add_mul]
    have hScale : 2*(N:ℝ≥0∞)^2*B ≤ 2*ENNReal.ofReal (k^2)*B*ENNReal.ofReal (u^2) := calc
      _ ≤ 2*(ENNReal.ofReal (k^2)*ENNReal.ofReal (u^2))*B := by gcongr
      _ = _ := by ac_rfl
    gcongr)
  exact lateAbort_lintegral_le_of_square_bound μ hFm hFE hy.eNorm hu _ D hSquare hRare


/-- Sum the conditional late-abort charge over a finite family of
coordinates with uniform increment and entry bounds. -/
theorem staged_lateAbort_exit_sum_charge_le {C : Type*} (I : Finset C) (tr : CausalTrace Ω R Y)
    (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hLaw : tr.HasCausalLaw μ policy P)
    {Z : C → A → Y → ℝ} (hZ : ∀ c ∈ I, Measurable (Function.uncurry (Z c)))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hMom : ∀ c ∈ I, ∀ a, (∫⁻ y, ‖Z c a y‖ₑ ^ 2 ∂P a) ≤ B)
    {E F : Set Ω} (hEm : MeasurableSet E) (hFm : MeasurableSet F) (hFE : F ⊆ E)
    {start finish : Ω → ℕ}
    (hLive : ∀ n, MeasurableSet[tr.historySigma n] (E ∩ {ω | start ω ≤ n ∧ n < finish ω}))
    (N : ℕ) (hCap : ∀ ω ∈ E, finish ω-start ω ≤ N)
    {x y : C → Ω → ℝ} (hy : ∀ c ∈ I, Measurable (y c)) {u k : ℝ} (hu : 0 < u)
    (hN : (N:ℝ) ≤ k*u) (hx : ∀ c ∈ I, ∀ ω ∈ E, |x c ω| ≤ u)
    (hScore : ∀ c ∈ I, ∀ ω ∈ E, y c ω = x c ω +
      ∑ n ∈ Finset.Ico (start ω) (finish ω), tr.sampledReward policy (Z c) n ω)
    (D : ℝ≥0∞) (hRare : μ F ≤ D*ENNReal.ofReal ((u^12)⁻¹)*μ E) :
    (∫⁻ ω in F, ∑ c ∈ I, ‖y c ω‖ₑ ∂μ) ≤
      (I.card:ℝ≥0∞)*(2 + 2*ENNReal.ofReal (k^2)*B + D)*ENNReal.ofReal ((u^5)⁻¹)*μ E := by
  rw [lintegral_finsetSum _ (fun c hc => (hy c hc).eNorm)]
  calc
    _ ≤ ∑ _c ∈ I, (2 + 2*ENNReal.ofReal (k^2)*B + D)*ENNReal.ofReal ((u^5)⁻¹)*μ E := by
      apply Finset.sum_le_sum
      intro c hc
      exact tr.staged_lateAbort_exit_charge_le policy P hLaw (hZ c hc) hB (hMom c hc)
        hEm hFm hFE hLive N hCap (hy c hc) hu hN (hx c hc) (hScore c hc) D hRare
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]


end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace

open Lean Elab Command

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.stageEntryEvent_predictable_inside,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.staged_interval_squared_reward_lintegral_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.staged_exit_square_lintegral_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.staged_lateAbort_exit_charge_le,
      ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalTrace.staged_lateAbort_exit_sum_charge_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
