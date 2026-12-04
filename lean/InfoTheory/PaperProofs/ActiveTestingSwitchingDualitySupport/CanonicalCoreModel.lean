module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedChernoffCoordinates
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CoreEpochRealization
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A R Y : Type u} {Ω : Type*} [Fintype H] [DecidableEq H] [Fintype A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace Ω]

namespace FixedChernoffBasis

variable {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

def coreActions : Finset A := B.core.map ⟨Subtype.val,Subtype.val_injective⟩

theorem mem_coreActions_iff (a : A) :
    a ∈ B.coreActions ↔ ∃ h : a ∈ B.support, (⟨a,h⟩:B.support) ∈ B.core := by
  constructor
  · intro ha
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp ha
    cases b with
    | mk b hb' =>
      change b = a at he
      subst b
      exact ⟨hb',hb⟩
  · rintro ⟨h,hh⟩
    exact Finset.mem_map.mpr ⟨⟨a,h⟩,hh,rfl⟩

theorem coreActions_subset : B.coreActions ⊆ B.support :=
  fun a ha => ((B.mem_coreActions_iff a).mp ha).choose

def fullReward (a c : A) (y : Y) : ℝ :=
  if h : c ∈ B.support then B.reward a ⟨c,h⟩ y else 0

theorem fullReward_of_support (a c : A) (hc : c ∈ B.support) :
    B.fullReward a c = B.reward a ⟨c,hc⟩ := by
  funext y
  simp [fullReward,hc]

theorem fullReward_measurable (a c : A) : Measurable (B.fullReward a c) := by
  by_cases hc : c ∈ B.support
  · rw [B.fullReward_of_support a c hc]
    exact B.reward_measurable ⟨c,hc⟩ a
  · have he : B.fullReward a c = fun _ => 0 := by
      funext y
      simp [fullReward,hc]
    rw [he]
    exact measurable_const

theorem fullReward_mean (a c : A) (ha : a ∈ B.support) (hc : c ∈ B.support) :
    (∫ y, B.fullReward a c y ∂M.law i a) = -(if c=a then 1 else 0) := by
  rw [B.fullReward_of_support a c hc, B.reward_mean ⟨c,hc⟩ ⟨a,ha⟩]
  simp [Subtype.ext_iff]

theorem fullReward_memLp (a c : A) (hc : c ∈ B.support) :
    MemLp (B.fullReward a c) 2 (M.law i a) := by
  rw [B.fullReward_of_support a c hc]
  exact B.reward_memLp ⟨c,hc⟩ a

theorem fullReward_third_moment (a c : A) (hc : c ∈ B.support)
    (hThird : ∀ j : B.active, Integrable (fun y => |B.ratio a j y|^3) (M.law i a)) :
    Integrable (fun y => |B.fullReward a c y|^3) (M.law i a) := by
  let C : B.support := ⟨c,hc⟩
  have hm (j : B.active) : MemLp (B.ratio a j) 3 (M.law i a) := by
    exact (integrable_norm_rpow_iff (B.ratio_measurable a j).aestronglyMeasurable
      (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num : (3:ℝ≥0∞) ≠ ∞)).mp (by
        simpa [Real.norm_eq_abs] using hThird j)
  have hR : MemLp (B.reward a C) 3 (M.law i a) := by
    unfold reward canonicalCoordinateReward
    exact (memLp_finsetSum _ fun j _ => (hm j).const_mul _).neg
  rw [B.fullReward_of_support a c hc]
  simpa [Real.norm_eq_abs] using hR.integrable_norm_pow' (p := 3)

theorem coreActions_every_vertex (a : A) (ha : a ∈ B.coreActions) :
    ∃ c ∈ B.coreActions, c ≠ a ∧ 0 < variance (B.fullReward a c) (M.law i a) := by
  obtain ⟨haS,haC⟩ := (B.mem_coreActions_iff a).mp ha
  obtain ⟨c,hc,hEdge⟩ := peelingCore_every_vertex B.transverseEdge Finset.univ haC
  refine ⟨c.val,(B.mem_coreActions_iff _).mpr ⟨c.property,hc⟩,?_⟩
  rw [B.fullReward_of_support a c.val c.property]
  exact ⟨fun he => hEdge.1 (Subtype.ext he.symm),hEdge.2⟩

theorem fullReward_peeled_zero_ae (a c : A) (ha : a ∈ B.support) (haC : a ∉ B.coreActions)
    (hc : c ∈ B.coreActions) :
    ∀ᵐ y ∂M.law i a, B.fullReward a c y = 0 := by
  obtain ⟨hcS,hcC⟩ := (B.mem_coreActions_iff c).mp hc
  rw [B.fullReward_of_support a c hcS]
  exact B.reward_peeled_zero_ae ⟨a,ha⟩ ⟨c,hcS⟩
    (fun h => haC ((B.mem_coreActions_iff a).mpr ⟨ha,h⟩)) hcC

theorem coordinateHistory_eq_actual (p : CausalPolicy R Y A) (L : ℝ)
    (c : A) (hc : c ∈ B.support) :
    ∀ n (x : CausalHistory R Y n),
      p.coordinateHistory B.fullReward (fun a => L*B.count a) n x c =
        B.coordinate L (fun j => p.logLikelihood (M.law i) (M.law j.val.val) n x) ⟨c,hc⟩ := by
  intro n
  induction n with
  | zero =>
    intro x
    exact (B.coordinate_zero_score L ⟨c,hc⟩).symm
  | succ n ih =>
    intro x
    change p.coordinateHistory B.fullReward (fun a => L*B.count a) n x.1 c +
      B.fullReward (p.next n x.1) c x.2 = _
    rw [ih x.1,B.fullReward_of_support _ _ hc]
    unfold coordinate reward canonicalCoordinateReward ratio
    simp only [CausalPolicy.logLikelihood]
    rw [← sub_eq_add_neg,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring

end FixedChernoffBasis

namespace CausalTrace

/-- A constraint satisfied almost surely by every sampling kernel is
satisfied at all actual adaptively selected observation times. -/
theorem HasCausalLaw.sample_constraint_ae {tr : CausalTrace Ω R Y} {μ : Measure Ω}
    [IsFiniteMeasure μ] {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : tr.HasCausalLaw μ policy P) (E : A × Y → Prop) (hE : MeasurableSet {z | E z})
    (hP : ∀ a, ∀ᵐ y ∂P a, E (a,y)) :
    ∀ᵐ ω ∂μ, ∀ k, E (tr.sampleAction policy k ω,(tr.atTime (k+1) ω).2) := by
  apply ae_all_iff.mpr
  intro k
  let G (z : CausalHistory R Y k × Y) := E (policy.next k z.1,z.2)
  have hG : MeasurableSet {z | G z} :=
    hE.preimage (((policy.next_measurable k).comp measurable_fst).prodMk measurable_snd)
  have hs : ∀ᵐ z ∂μ.map (tr.atTime (k+1)), G z := by
    rw [h.step_law k]
    apply (Measure.ae_compProd_iff hG).mpr
    exact ae_of_all _ fun x => by simpa [Kernel.comap_apply,G] using hP (policy.next k x)
  filter_upwards [ae_of_ae_map (tr.measurable_atTime (k+1)).aemeasurable hs] with ω hω
  simp only [G,tr.coherent] at hω
  exact hω

end CausalTrace

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
