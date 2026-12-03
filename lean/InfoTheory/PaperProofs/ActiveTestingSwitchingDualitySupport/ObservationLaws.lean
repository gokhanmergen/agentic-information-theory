module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ExampleTree
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- Cappé, Garivier, Maillard, Munos, and Stoltz, Ann. Statist. 41 (2013),
Example 4, specialized to variance one and expressed in nats. -/
def GaussianKLFormula : Prop :=
  ∀ m n : ℝ, klDiv (gaussianReal m 1) (gaussianReal n 1) =
    ENNReal.ofReal ((m - n) ^ 2 / 2)

/-- Cappé, Garivier, Maillard, Munos, and Stoltz, Ann. Statist. 41 (2013),
Example 5, at shape one. Their means are the reciprocals of the rates used here. -/
def ExponentialKLFormula : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    klDiv (expMeasure a) (expMeasure b) =
      ENNReal.ofReal (b / a - 1 - Real.log (b / a))

def initialObservation (i : Fin 3) : Measure ℝ :=
  gaussianReal (![0, 2, 2] i) 1

def switchedObservation (r : ℝ) (distinguished i : Fin 3) : Measure (ℝ × ℝ) :=
  (expMeasure (if i = 0 then r else 1)).prod
    (expMeasure (if i = distinguished then r else 1))

/-- The actions have different observation spaces. The finite KL array only
uses divergences within a fixed action's observation space. -/
def observationKL (r : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ≥0∞ :=
  ![fun i j => klDiv (initialObservation i) (initialObservation j),
    fun i j => klDiv (switchedObservation r 2 i) (switchedObservation r 2 j),
    fun i j => klDiv (switchedObservation r 1 i) (switchedObservation r 1 j)]

private theorem product_swap_kl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ρ σ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    klDiv (μ.prod ρ) (ν.prod σ) = klDiv (ρ.prod μ) (σ.prod ν) := by
  apply le_antisymm
  · simpa only [Measure.prod_swap] using
      (klDiv_map_le (ρ.prod μ) (σ.prod ν) measurable_swap)
  · simpa only [Measure.prod_swap] using
      (klDiv_map_le (μ.prod ρ) (ν.prod σ) measurable_swap)

private theorem product_kl_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) (ρ σ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    klDiv (μ.prod ρ) (ν.prod σ) = klDiv μ ν + klDiv ρ σ := by
  have h := klDiv_compProd_eq_add μ ν (Kernel.const X ρ) (Kernel.const X σ)
  simp only [Measure.compProd_const] at h
  rw [h, product_swap_kl μ μ ρ σ]
  congr 1
  simpa only [Measure.compProd_const] using
    (klDiv_compProd_left ρ σ (Kernel.const Y μ))

private theorem switched_kl (r : ℝ) (hr : 0 < r) (k i j : Fin 3) :
    klDiv (switchedObservation r k i) (switchedObservation r k j) =
    klDiv (expMeasure (if i = 0 then r else 1)) (expMeasure (if j = 0 then r else 1)) +
    klDiv (expMeasure (if i = k then r else 1)) (expMeasure (if j = k then r else 1)) := by
  have prob (p : Prop) [Decidable p] :
      IsProbabilityMeasure (expMeasure (if p then r else 1)) :=
    isProbabilityMeasure_expMeasure (by split <;> positivity)
  have := prob (i = 0)
  have := prob (j = 0)
  have := prob (i = k)
  have := prob (j = k)
  exact product_kl_add _ _ _ _

/-- The independent observation laws of Proposition 1 give exactly its KL
matrix, using the two explicitly cited marginal formulas. -/
theorem separation_observation_kl (hG : GaussianKLFormula) (hE : ExponentialKLFormula)
    {r : ℝ} (hr : 0 < r) (he : r - 1 - Real.log r = 10)
    (hd : 0 ≤ 1 / r - 1 + Real.log r) :
    ∀ a i j, observationKL r a i j =
      ENNReal.ofReal (separationKL (1 / r - 1 + Real.log r) a i j) := by
  let d := 1 / r - 1 + Real.log r
  have hforward : klDiv (expMeasure 1) (expMeasure r) = ENNReal.ofReal 10 := by
    simpa [he] using hE 1 r (by norm_num) hr
  have hreverse : klDiv (expMeasure r) (expMeasure 1) = ENNReal.ofReal d := by
    simpa [d, Real.log_div one_ne_zero hr.ne', sub_neg_eq_add] using
      hE r 1 hr (by norm_num)
  have hrr : klDiv (expMeasure r) (expMeasure r) = 0 := by
    simpa [hr.ne'] using hE r r hr hr
  have h11 : klDiv (expMeasure 1) (expMeasure 1) = 0 := by
    simpa using hE 1 1 (by norm_num) (by norm_num)
  have hsum : ENNReal.ofReal 10 + ENNReal.ofReal d = ENNReal.ofReal (10 + d) :=
    (ENNReal.ofReal_add (by norm_num) hd).symm
  have hsum' : ENNReal.ofReal d + ENNReal.ofReal 10 = ENNReal.ofReal (10 + d) := by
    rw [add_comm, hsum]
  norm_num at hsum hsum'
  intro a i j
  change observationKL r a i j = ENNReal.ofReal (separationKL d a i j)
  fin_cases a
  · change klDiv (initialObservation i) (initialObservation j) = _
    unfold GaussianKLFormula at hG
    unfold initialObservation
    rw [hG]
    fin_cases i <;> fin_cases j <;> norm_num [separationKL]
  · change klDiv (switchedObservation r 2 i) (switchedObservation r 2 j) = _
    rw [switched_kl r hr]
    fin_cases i <;> fin_cases j <;> norm_num [separationKL, hforward, hreverse, hrr, h11, hsum, hsum']
  · change klDiv (switchedObservation r 1 i) (switchedObservation r 1 j) = _
    rw [switched_kl r hr]
    fin_cases i <;> fin_cases j <;> norm_num [separationKL, hforward, hreverse, hrr, h11, hsum, hsum']

/-- The oracle, Bayesian, deterministic minimax and fair-mixture values for
the actual observation laws. The only external inputs are the two marginal
KL formulas from Cappé et al., Ann. Statist. 41 (2013), Examples 4 and 5. -/
theorem separation_observation_optima (hG : GaussianKLFormula) (hE : ExponentialKLFormula) :
    ∃ r ∈ Set.Icc (13 : ℝ) 14, r - 1 - Real.log r = 10 ∧
      let d := 1 / r - 1 + Real.log r
      let K := fun a i j => (observationKL r a i j).toReal
      K = separationKL d ∧
      (∀ i, IsLeast {z : ℝ | ∃ p : Route, p.Feasible d i ∧ p.cost = z} (oracleCost i)) ∧
      bayesianCost oracleCost = 2 / 5 ∧
      IsLeast (Set.range fun t : AdaptiveTree K 0 => bayesianCost (separationPathCost t)) (29 / 60) ∧
      IsLeast (Set.range fun t : AdaptiveTree K 0 => largestCost (separationPathCost t)) (3 / 5) ∧
      (∃ t₁ t₂ : AdaptiveTree K 0,
        let v := fun i => (separationPathCost t₁ i + separationPathCost t₂ i) / 2
        bayesianCost v = 29 / 60 ∧ largestCost v = 1 / 2) ∧
      29 / 60 - bayesianCost oracleCost = (1 / 4) / 3 ∧
      29 / 60 - bayesianCost oracleCost = 1 / 12 := by
  obtain ⟨r, hr, hroot, hpos, hlt⟩ := separation_exponential_rate
  have hK := separation_observation_kl hG hE (by linarith [hr.1]) hroot hpos.le
  have hM : (fun a i j => (observationKL r a i j).toReal) =
      separationKL (1 / r - 1 + Real.log r) := by
    funext a i j
    rw [hK, ENNReal.toReal_ofReal]
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      norm_num [separationKL] <;> linarith [show 0 < r⁻¹ - 1 + Real.log r by simpa [one_div] using hpos]
  refine ⟨r, hr, hroot, ?_⟩
  dsimp only
  rw [hM]
  obtain ⟨hOracle, hOracleBayes⟩ := separation_oracle_optimum hlt
  obtain ⟨hBayes, hMinimax⟩ := separation_tree_optima hpos hlt
  refine ⟨rfl, hOracle, hOracleBayes, hBayes, hMinimax,
    ⟨separationWitness _ hpos false, separationWitness _ hpos true, separation_fair_mixture hpos⟩, ?_⟩
  rw [hOracleBayes]
  exact separation_exploration_gap

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
