module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ScheduledDecision

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A]

variable (p : CausalPolicy R Y A)

/-- The half-likelihood test for a fresh batch ignores all observations
before its entry time, even if earlier actions depended on them. -/
def batchScore (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] (n : ℕ) :
    (k : ℕ) → CausalHistory R Y (n+k) → ℝ
  | 0, _ => 0
  | k+1, x => batchScore P Q n k x.1 + actionLogRatio P Q (p.next (n+k) x.1) x.2

theorem measurable_batchScore (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q] (n : ℕ) :
    ∀ k, Measurable (p.batchScore P Q n k)
  | 0 => measurable_const
  | k+1 => ((measurable_batchScore P Q n k).comp measurable_fst).add
      ((measurable_actionLogRatio P Q).comp
        (((p.next_measurable _).comp measurable_fst).prodMk measurable_snd))

/-- Finite histories that used the specified schedule only during the
fresh batch. Earlier observations and decisions are unrestricted. -/
def followedBatch (n : ℕ) (act : ℕ → A) : (k : ℕ) → Set (CausalHistory R Y (n+k))
  | 0 => Set.univ
  | k+1 => (followedBatch n act k ∩ p.next (n+k) ⁻¹' {act k}) ×ˢ Set.univ

theorem measurableSet_followedBatch (n : ℕ) (act : ℕ → A) :
    ∀ k, MeasurableSet (p.followedBatch n act k)
  | 0 => MeasurableSet.univ
  | k+1 => ((measurableSet_followedBatch n act k).inter
      (p.next_measurable _ (measurableSet_singleton _))).prod MeasurableSet.univ

/-- Restricting to paths following the planned fresh batch yields at
most the product of its affinities, for any adaptive choices before
or outside that batch. -/
theorem historyLaw_batch_affinity_le (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (n : ℕ) (act : ℕ → A) (k : ℕ) :
    ∫⁻ x in p.followedBatch n act k, ENNReal.ofReal
      (Real.exp (-p.batchScore P Q n k x/2)) ∂p.historyLaw P (n+k) ≤
        ∏ j ∈ Finset.range k, halfAffinity P Q (act j) := by
  induction k with
  | zero => simp [followedBatch,batchScore]
  | succ k ih =>
    let E := p.followedBatch n act k ∩ p.next (n+k) ⁻¹' {act k}
    have hE : MeasurableSet E := (p.measurableSet_followedBatch n act k).inter
      (p.next_measurable _ (measurableSet_singleton _))
    let F (x : CausalHistory R Y (n+k)) :=
      ENNReal.ofReal (Real.exp (-p.batchScore P Q n k x/2))
    let G y := ENNReal.ofReal (Real.exp (-actionLogRatio P Q (act k) y/2))
    have hFm : Measurable F :=
      ((p.measurable_batchScore P Q n k).neg.div_const 2).exp.ennreal_ofReal
    have hGm : Measurable G :=
      (((measurable_actionLogRatio P Q).comp
        (measurable_const.prodMk measurable_id)).neg.div_const 2).exp.ennreal_ofReal
    let K := P.comap (p.next (n+k)) (p.next_measurable _)
    let μ := p.historyLaw P (n+k)
    change ∫⁻ z in E ×ˢ (Set.univ : Set Y), ENNReal.ofReal
      (Real.exp (-p.batchScore P Q n (k+1) z/2)) ∂(μ ⊗ₘ K) ≤ _
    rw [restrict_compProd_left _ _ hE]
    calc
      _ = ∫⁻ z : CausalHistory R Y (n+k) × Y, F z.1 * G z.2 ∂(μ.restrict E ⊗ₘ K) := by
        apply lintegral_congr_ae
        have hmem : ∀ᵐ z ∂(μ.restrict E ⊗ₘ K), z.1 ∈ E := by
          rw [← restrict_compProd_left _ _ hE]
          exact (ae_restrict_mem (hE.prod MeasurableSet.univ)).mono fun _ hz => hz.1
        filter_upwards [hmem] with z hz
        have ha : p.next (n+k) z.1 = act k := hz.2
        change ENNReal.ofReal (Real.exp (-(p.batchScore P Q n k z.1 +
          actionLogRatio P Q (p.next (n+k) z.1) z.2)/2)) = F z.1 * G z.2
        rw [ha]
        rw [show -(p.batchScore P Q n k z.1 + actionLogRatio P Q (act k) z.2)/2 =
            -p.batchScore P Q n k z.1/2 + -actionLogRatio P Q (act k) z.2/2 by ring,
          Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ = (∫⁻ x in E, F x ∂μ) * halfAffinity P Q (act k) := by
        have hMul : Measurable (fun z : CausalHistory R Y (n+k) × Y => F z.1 * G z.2) :=
          (hFm.comp measurable_fst).mul (hGm.comp measurable_snd)
        rw [Measure.lintegral_compProd hMul]
        rw [← lintegral_mul_const _ hFm]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hE] with x hx
        have ha : p.next (n+k) x = act k := hx.2
        rw [show K x = P (act k) by simp [K,ha],lintegral_const_mul _ hGm]
        rfl
      _ ≤ _ := by
        rw [Finset.prod_range_succ]
        have hle : (∫⁻ x in E, F x ∂μ) ≤ ∏ j ∈ Finset.range k, halfAffinity P Q (act j) :=
          (lintegral_mono_set Set.inter_subset_left).trans ih
        gcongr

/-- A wrong sign among histories executing the fresh batch costs at
most the same product as a fully deterministic experiment. -/
theorem historyLaw_batch_sign_error_le (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (n : ℕ) (act : ℕ → A) (k : ℕ) :
    p.historyLaw P (n+k) (p.followedBatch n act k ∩ {x | p.batchScore P Q n k x ≤ 0}) ≤
        ∏ j ∈ Finset.range k, halfAffinity P Q (act j) := by
  let E := p.followedBatch n act k ∩ {x | p.batchScore P Q n k x ≤ 0}
  have hE : MeasurableSet E := (p.measurableSet_followedBatch n act k).inter
    (measurableSet_le (p.measurable_batchScore P Q n k) measurable_const)
  calc
    _ = ∫⁻ x, E.indicator (fun _ => (1:ℝ≥0∞)) x ∂p.historyLaw P (n+k) := by
      rw [lintegral_indicator hE]
      simp [E]
    _ ≤ ∫⁻ x in p.followedBatch n act k, ENNReal.ofReal
        (Real.exp (-p.batchScore P Q n k x/2)) ∂p.historyLaw P (n+k) := by
      rw [← lintegral_indicator (p.measurableSet_followedBatch n act k)]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1,← ENNReal.ofReal_one]
        have hsign : p.batchScore P Q n k x ≤ 0 := hx.2
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    _ ≤ _ := p.historyLaw_batch_affinity_le P Q n act k

theorem batchScore_eq_sub (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (n k : ℕ) (x : CausalHistory R Y (n+k)) :
    p.batchScore P Q n k x =
      p.logLikelihood P Q (n+k) x - p.logLikelihood P Q n (CausalHistory.truncate n k x) := by
  induction k with
  | zero => simp [batchScore,CausalHistory.truncate]
  | succ k ih =>
    change p.batchScore P Q n k x.1 + actionLogRatio P Q (p.next (n+k) x.1) x.2 =
      p.logLikelihood P Q (n+k) x.1 + actionLogRatio P Q (p.next (n+k) x.1) x.2 -
        p.logLikelihood P Q n (CausalHistory.truncate n k x.1)
    rw [ih x.1]
    ring

/-- On a causal trajectory, the fresh score is antisymmetric, since
it is the difference of two complete likelihood scores. -/
theorem batchScore_antisymm_ae {Ω : Type*} [MeasurableSpace Ω] (tr : CausalTrace Ω R Y)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a) {μ : Measure Ω}
    (hLaw : tr.HasCausalLaw μ p P) (n k : ℕ) :
    ∀ᵐ ω ∂μ, p.batchScore P Q n k (tr.atTime (n+k) ω) +
      p.batchScore Q P n k (tr.atTime (n+k) ω) = 0 := by
  have hAnti (m : ℕ) : ∀ᵐ ω ∂μ, p.logLikelihood P Q m (tr.atTime m ω) +
      p.logLikelihood Q P m (tr.atTime m ω) = 0 := by
    have he := p.historyLaw_logLikelihood_antisymm P Q hPQ hQP m
    rw [← hLaw.map_atTime m] at he
    exact ae_of_ae_map (tr.measurable_atTime m).aemeasurable he
  filter_upwards [hAnti n,hAnti (n+k)] with ω h₁ h₂
  rw [p.batchScore_eq_sub,p.batchScore_eq_sub,tr.prefix_atTime]
  linarith only [h₁,h₂]

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
