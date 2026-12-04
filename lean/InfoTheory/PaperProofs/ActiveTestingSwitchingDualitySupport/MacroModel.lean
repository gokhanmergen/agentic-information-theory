module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroPolicySplit
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BellmanValue
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.Attainment

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

/-- The statistical experiment and prices used in the macroscopic limit.
Its observation hypotheses encode pairwise identifiability and square
integrability of the action log-likelihoods. -/
structure MacroscopicExperiment (H A Y : Type u) [Fintype H] [MeasurableSpace A]
    [MeasurableSpace Y] where
  law : H → Kernel A Y
  [isMarkov : ∀ h, IsMarkovKernel (law h)]
  absolutelyContinuous : ∀ i j a, law i a ≪ law j a
  distinguishable : ∀ i j, i ≠ j → ∃ a, law i a ≠ law j a
  logRatioL2 : ∀ i j a, MemLp (llr (law i a) (law j a)) 2 (law i a)
  prior : H → ℝ
  priorPositive : ∀ i, 0 < prior i
  priorSum : ∑ i, prior i = 1
  sampling : A → ℝ
  samplingPositive : ∀ a, 0 < sampling a
  transition : A → A → ℝ
  transitionZero : ∀ a, transition a a = 0
  transitionPositive : ∀ a b, a ≠ b → 0 < transition a b
  transitionTriangle : ∀ a b c, transition a c ≤ transition a b + transition b c
  κ : ℝ
  κPositive : 0 < κ

namespace MacroscopicExperiment

variable {H A Y : Type u} [Fintype H] [MeasurableSpace A] [MeasurableSpace Y]
  (M : MacroscopicExperiment H A Y)

instance law_isMarkov (i : H) : IsMarkovKernel (M.law i) := M.isMarkov i

/-- Directed action information in nats. -/
def divergence (a : A) (i j : H) : ℝ := (klDiv (M.law i a) (M.law j a)).toReal

theorem divergence_nonneg (a : A) (i j : H) : 0 ≤ M.divergence a i j :=
  ENNReal.toReal_nonneg

theorem divergence_pos_iff (a : A) (i j : H) :
    0 < M.divergence a i j ↔ M.law i a ≠ M.law j a := by
  have htop : klDiv (M.law i a) (M.law j a) ≠ ⊤ :=
    klDiv_ne_top_iff.mpr ⟨M.absolutelyContinuous i j a,
      (M.logRatioL2 i j a).integrable (by norm_num)⟩
  have he : klDiv (M.law i a) (M.law j a) = 0 ↔ M.law i a = M.law j a := klDiv_eq_zero_iff
  rw [divergence, ENNReal.toReal_pos_iff, lt_top_iff_ne_top, and_iff_left htop, pos_iff_ne_zero]
  exact not_congr he

theorem transition_nonneg (a b : A) : 0 ≤ M.transition a b := by
  by_cases h : a = b
  · subst b
    rw [M.transitionZero]
  · exact (M.transitionPositive a b h).le

/-- The manuscript's price scaled by the logarithmic confidence parameter. -/
def price (L : ℝ) (a b : A) : ℝ := M.κ * M.transition a b * L

theorem price_diagonal (L : ℝ) (a : A) : M.price L a a = 0 := by
  simp [price,M.transitionZero]

theorem price_nonneg {L : ℝ} (hL : 0 ≤ L) (a b : A) : 0 ≤ M.price L a b :=
  mul_nonneg (mul_nonneg M.κPositive.le (M.transition_nonneg a b)) hL

/-- A feasible tree exists for every class and residual requirement at
most one, with no loss of the rivals outside the class. -/
theorem exists_requiredTree [Fintype A] {I : Type*} (hyp : I → H) (a : A)
    (g : I → H → ℝ) (hg : ∀ i j, g i j ≤ 1) :
    Nonempty (RequiredTree hyp M.divergence a g) := by
  obtain ⟨t⟩ := tree_exists_of_identifiability M.divergence a M.divergence_nonneg fun i j h => by
    obtain ⟨b,hb⟩ := M.distinguishable i j h
    exact ⟨b,(M.divergence_pos_iff b i j).mpr hb⟩
  exact ⟨t.restrictRequirements hg⟩

/-- The observed law at the current action partitions a finite class. -/
def lawClasses {I : Type*} (hyp : I → H) (a : A) : Set (Measure Y) :=
  Set.range (fun i => M.law (hyp i) a)

instance lawClasses_fintype {I : Type*} [Fintype I] (hyp : I → H) (a : A) :
    Fintype (M.lawClasses hyp a) :=
  (Set.finite_range (fun i => M.law (hyp i) a)).fintype

def classOf {I : Type*} [Fintype I] (hyp : I → H) (a : A) (i : I) :
    M.lawClasses hyp a :=
  ⟨M.law (hyp i) a, ⟨i,rfl⟩⟩

instance classOf_fiber_fintype {I : Type*} [Fintype I] (hyp : I → H) (a : A)
    (q : M.lawClasses hyp a) : Fintype {i // M.classOf hyp a i = q} :=
  Fintype.ofFinite _

theorem classOf_surjective {I : Type*} [Fintype I] (hyp : I → H) (a : A) :
    Function.Surjective (M.classOf hyp a) := by
  intro q
  obtain ⟨i,hi⟩ := q.property
  exact ⟨i,Subtype.ext hi⟩

theorem classOf_separates {I : Type*} [Fintype I] (hyp : I → H) (a : A) (i j : I)
    (h : M.classOf hyp a i ≠ M.classOf hyp a j) :
    0 < M.divergence a (hyp i) (hyp j) :=
  (M.divergence_pos_iff a (hyp i) (hyp j)).mpr fun h' => h (Subtype.ext h')

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
