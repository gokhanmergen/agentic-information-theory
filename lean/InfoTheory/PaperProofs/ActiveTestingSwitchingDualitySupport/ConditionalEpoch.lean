module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CausalTrace
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

universe u

namespace CausalHistory

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]

/-- Drop the last `k` samples of a history whose first `n` samples are retained. -/
def truncate (n : ℕ) : (k : ℕ) → CausalHistory R Y (n+k) → CausalHistory R Y n
  | 0 => id
  | k+1 => fun x => truncate n k x.1

theorem measurable_prefix (n : ℕ) : ∀ k, Measurable (truncate (R := R) (Y := Y) n k)
  | 0 => measurable_id
  | k+1 => (measurable_prefix n k).comp measurable_fst

end CausalHistory

namespace CausalPolicy

noncomputable section

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]

/-- Advance one step by retaining the current history and appending one
new observation sampled at the selected action. -/
def advanceKernel (policy : CausalPolicy R Y A) (P : Kernel A Y) (n : ℕ) :
    Kernel (CausalHistory R Y n) (CausalHistory R Y (n+1)) :=
  Kernel.id ×ₖ P.comap (policy.next n) (policy.next_measurable n)

instance (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P] (n : ℕ) :
    IsMarkovKernel (policy.advanceKernel P n) := by
  exact Kernel.IsMarkovKernel.prod (Kernel.id : Kernel (CausalHistory R Y n) (CausalHistory R Y n))
    (P.comap (policy.next n) (policy.next_measurable n))

/-- The kernel giving the extended history after `k` more samples,
starting from any fixed history of length `n`. -/
def restartKernel (policy : CausalPolicy R Y A) (P : Kernel A Y) (n : ℕ) :
    (k : ℕ) → Kernel (CausalHistory R Y n) (CausalHistory R Y (n+k))
  | 0 => Kernel.id
  | k+1 => policy.advanceKernel P (n+k) ∘ₖ restartKernel policy P n k

instance instIsMarkovKernelRestartKernel (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n : ℕ) : ∀ k, IsMarkovKernel (policy.restartKernel P n k)
  | 0 => inferInstanceAs (IsMarkovKernel Kernel.id)
  | k+1 => by
      let := instIsMarkovKernelRestartKernel policy P n k
      change IsMarkovKernel (policy.advanceKernel P (n+k) ∘ₖ policy.restartKernel P n k)
      infer_instance

/-- Every measurable predicate on the input history has the same law
on the retained prefix of the restarted trajectory. -/
theorem restartKernel_map_prefix (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n : ℕ) : ∀ k,
    (policy.restartKernel P n k).map (CausalHistory.truncate n k) = Kernel.id
  | 0 => Kernel.map_id _
  | k+1 => by
      let κ := policy.restartKernel P n k
      let η : Kernel (CausalHistory R Y (n+k)) (CausalHistory R Y (n+k) × Y) :=
        policy.advanceKernel P (n+k)
      change (η ∘ₖ κ).map (CausalHistory.truncate n k ∘ Prod.fst) = Kernel.id
      have hη : η.fst = Kernel.id := Kernel.fst_prod _ _
      rw [Kernel.map_comp_right _ measurable_fst (CausalHistory.measurable_prefix n k),
        Kernel.map_comp, ← Kernel.fst_eq, hη, Kernel.id_comp]
      exact restartKernel_map_prefix policy P n k

end

end CausalPolicy

namespace CausalTrace

noncomputable section

variable {Ω A : Type*} {R Y : Type u} [mΩ : MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A]

/-- The retained prefix of an observed history is its realized earlier history. -/
theorem prefix_atTime (trace : CausalTrace Ω R Y) (n : ℕ) :
    ∀ k ω, CausalHistory.truncate n k (trace.atTime (n+k) ω) = trace.atTime n ω
  | 0, _ => rfl
  | k+1, ω => by
      change CausalHistory.truncate n k (trace.atTime (n+k+1) ω).1 = _
      rw [trace.coherent]
      exact prefix_atTime trace n k ω

/-- The measured future-history law is the restarted observation kernel
averaged over the actual history at the restart time. -/
theorem HasCausalLaw.map_atTime_restart {trace : CausalTrace Ω R Y} {μ : Measure Ω}
    {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : trace.HasCausalLaw μ policy P) (n : ℕ) : ∀ k,
    μ.map (trace.atTime (n+k)) = policy.restartKernel P n k ∘ₘ μ.map (trace.atTime n)
  | 0 => Measure.id_comp.symm
  | k+1 => by
      change μ.map (trace.atTime (n+k+1)) =
        (policy.advanceKernel P (n+k) ∘ₖ policy.restartKernel P n k) ∘ₘ μ.map (trace.atTime n)
      have : IsProbabilityMeasure (μ.map (trace.atTime (n+k))) := by
        rw [h.map_atTime (n+k)]
        infer_instance
      rw [h.step_law (n+k), Measure.compProd_eq_comp_prod, ← Measure.comp_assoc,
        ← map_atTime_restart h n k]
      rfl

private theorem restartKernel_ae_mem_prefix (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n k : ℕ) (x : CausalHistory R Y n)
    {S : Set (CausalHistory R Y n)} (hS : MeasurableSet S) :
    ∀ᵐ y ∂policy.restartKernel P n k x, CausalHistory.truncate n k y ∈ S ↔ x ∈ S := by
  have heq {T : Set (CausalHistory R Y n)} (hT : MeasurableSet T) :
      policy.restartKernel P n k x (CausalHistory.truncate n k ⁻¹' T) = Measure.dirac x T := by
    rw [← Kernel.map_apply' _ (CausalHistory.measurable_prefix n k) _ hT,
      policy.restartKernel_map_prefix P n k, Kernel.id_apply]
  by_cases hx : x ∈ S
  · have hz : policy.restartKernel P n k x ((CausalHistory.truncate n k ⁻¹' S)ᶜ) = 0 := by
      rw [← Set.preimage_compl, heq hS.compl, Measure.dirac_apply' _ hS.compl]
      simp [hx]
    have hae : ∀ᵐ y ∂policy.restartKernel P n k x, CausalHistory.truncate n k y ∈ S :=
      ae_iff.mpr hz
    exact hae.mono fun _ hy => iff_of_true hy hx
  · have hz : policy.restartKernel P n k x (CausalHistory.truncate n k ⁻¹' S) = 0 := by
      rw [heq hS, Measure.dirac_apply' _ hS]
      simp [hx]
    have hae : ∀ᵐ y ∂policy.restartKernel P n k x, CausalHistory.truncate n k y ∉ S :=
      ae_iff.mpr (by simpa only [not_not, Set.preimage] using hz)
    exact hae.mono fun _ hy => iff_of_false hy hx

/-- Conditional kernel formula on any event determined by the current
history. The observation and randomization spaces may be arbitrary
measurable spaces. -/
theorem HasCausalLaw.setLIntegral_restart {trace : CausalTrace Ω R Y} {μ : Measure Ω}
    {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : trace.HasCausalLaw μ policy P) (n k : ℕ) {E : Set Ω}
    (hE : MeasurableSet[trace.historySigma n] E)
    {f : CausalHistory R Y (n+k) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in E, f (trace.atTime (n+k) ω) ∂μ =
      ∫⁻ ω in E, ∫⁻ y, f y ∂policy.restartKernel P n k (trace.atTime n ω) ∂μ := by
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
  let T := CausalHistory.truncate (R := R) (Y := Y) n k ⁻¹' S
  have hT : MeasurableSet T := (CausalHistory.measurable_prefix n k) hS
  have hEq : (trace.atTime n ⁻¹' S) = trace.atTime (n+k) ⁻¹' T := by
    ext ω
    simp [T, trace.prefix_atTime]
  calc
    _ = ∫⁻ y, T.indicator f y ∂μ.map (trace.atTime (n+k)) := by
      rw [hEq, lintegral_indicator hT, setLIntegral_map hT hf (trace.measurable_atTime _)]
    _ = ∫⁻ x, ∫⁻ y, T.indicator f y ∂policy.restartKernel P n k x ∂μ.map (trace.atTime n) := by
      rw [h.map_atTime_restart n k]
      apply Measure.lintegral_bind (policy.restartKernel P n k).aemeasurable
      exact (hf.indicator hT).aemeasurable
    _ = ∫⁻ x, S.indicator (fun a => ∫⁻ y, f y ∂policy.restartKernel P n k a) x ∂
        μ.map (trace.atTime n) := by
      apply lintegral_congr
      intro x
      have hae := restartKernel_ae_mem_prefix policy P n k x hS
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        apply lintegral_congr_ae
        filter_upwards [hae] with y hy
        exact Set.indicator_of_mem (show y ∈ T from hy.mpr hx) f
      · rw [Set.indicator_of_notMem hx]
        calc
          _ = ∫⁻ _y : CausalHistory R Y (n+k), (0 : ℝ≥0∞) ∂policy.restartKernel P n k x := by
            apply lintegral_congr_ae
            filter_upwards [hae] with y hy
            exact Set.indicator_of_notMem (show y ∉ T from fun hy' => hx (hy.mp hy')) f
          _ = 0 := lintegral_zero
    _ = _ := by
      rw [lintegral_indicator hS,
        setLIntegral_map hS (hf.lintegral_kernel) (trace.measurable_atTime n)]

/-- Restricting the law to an entry-history event commutes with applying
its future-history kernel. -/
theorem HasCausalLaw.map_atTime_restart_on {trace : CausalTrace Ω R Y} {μ : Measure Ω}
    {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : trace.HasCausalLaw μ policy P) (n k : ℕ) {E : Set Ω}
    (hE : MeasurableSet[trace.historySigma n] E) :
    (μ.restrict E).map (trace.atTime (n+k)) =
      policy.restartKernel P n k ∘ₘ (μ.restrict E).map (trace.atTime n) := by
  ext S hS
  let f : CausalHistory R Y (n+k) → ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  have hp := h.setLIntegral_restart n k hE hf
  rw [Measure.map_apply (trace.measurable_atTime (n+k)) hS,
    Measure.bind_apply hS (policy.restartKernel P n k).aemeasurable,
    lintegral_map ((policy.restartKernel P n k).measurable_coe hS) (trace.measurable_atTime n)]
  rw [← lintegral_indicator_one ((trace.measurable_atTime (n+k)) hS)]
  convert hp using 1
  · congr 1
  · apply lintegral_congr
    intro ω
    exact (lintegral_indicator_one hS).symm

/-- The same conditional formula holds at a history-measurable random
entry time. Each slice may carry a different function of the future history. -/
theorem HasCausalLaw.setLIntegral_stopped_restart {trace : CausalTrace Ω R Y} {μ : Measure Ω}
    {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : trace.HasCausalLaw μ policy P) (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n})) (k : ℕ)
    (f : (n : ℕ) → CausalHistory R Y (n+k) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    ∫⁻ ω in E, f (τ ω) (trace.atTime (τ ω+k) ω) ∂μ =
      ∫⁻ ω in E, ∫⁻ y, f (τ ω) y ∂policy.restartKernel P (τ ω) k (trace.atTime (τ ω) ω) ∂μ := by
  let S (n : ℕ) := E ∩ {ω | τ ω = n}
  have hS (n : ℕ) : MeasurableSet (S n) := trace.historySigma_le n _ (hE n)
  have hdis : Pairwise (Disjoint on S) := by
    intro n j hne
    exact Set.disjoint_left.mpr (fun _ hn hj => hne (hn.2.symm.trans hj.2))
  have hcover : (⋃ n, S n) = E := by
    ext ω
    simp [S]
  rw [← hcover, lintegral_iUnion hS hdis, lintegral_iUnion hS hdis]
  apply tsum_congr
  intro n
  calc
    _ = ∫⁻ ω in S n, f n (trace.atTime (n+k) ω) ∂μ :=
      setLIntegral_congr_fun (hS n) (fun ω hω => by rw [hω.2])
    _ = ∫⁻ ω in S n, ∫⁻ y, f n y ∂policy.restartKernel P n k (trace.atTime n ω) ∂μ :=
      h.setLIntegral_restart n k (hE n) (hf n)
    _ = _ := setLIntegral_congr_fun (hS n) (fun ω hω => by rw [hω.2])

end

end CausalTrace

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
