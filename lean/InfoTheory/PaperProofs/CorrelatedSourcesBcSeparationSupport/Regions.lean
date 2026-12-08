import InfoTheory.Problems.CorrelatedSourcesOverBc
import InfoTheory.Known.Operational
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators

/-- Rates in the order common, private to receiver 1, private to receiver 2. -/
abbrev Rates := Fin 3 → ℝ

def rates (r₀ r₁ r₂ : ℝ) : Rates := ![r₀, r₁, r₂]

section Broadcast

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- A deterministic broadcast code for one common and two private messages. -/
structure CommonPrivateCode (W : BroadcastChannel X Y₁ Y₂) (n m₀ m₁ m₂ : ℕ) where
  encode : Fin m₀ × Fin m₁ × Fin m₂ → Fin n → X
  decode₁ : (Fin n → Y₁) → Fin m₀ × Fin m₁
  decode₂ : (Fin n → Y₂) → Fin m₀ × Fin m₂

/-- Conditional joint block error for a particular transmitted message tuple. -/
noncomputable def CommonPrivateCode.errorAt {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ m₂ : ℕ}
    (C : CommonPrivateCode W n m₀ m₁ m₂) (m : Fin m₀ × Fin m₁ × Fin m₂) : ℝ :=
  ∑ y : Fin n → Y₁ × Y₂,
    if C.decode₁ (fun i => (y i).1) = (m.1, m.2.1) ∧
       C.decode₂ (fun i => (y i).2) = (m.1, m.2.2)
    then 0 else (W.power n).trans (C.encode m) y

/-- Joint block error with independent uniform messages. -/
noncomputable def CommonPrivateCode.averageError {W : BroadcastChannel X Y₁ Y₂}
    {n m₀ m₁ m₂ : ℕ} (C : CommonPrivateCode W n m₀ m₁ m₂) : ℝ :=
  (∑ m, C.errorAt m) / (m₀ * m₁ * m₂ : ℕ)

noncomputable def messageCount (n : ℕ) (r : ℝ) : ℕ :=
  max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊

@[simp] theorem messageCount_zero (n : ℕ) : messageCount n 0 = 1 := by
  simp [messageCount]

/-- Achievability of three independent messages at the prescribed rates. -/
def IsCommonPrivateAchievable (W : BroadcastChannel X Y₁ Y₂) (r : Rates) : Prop :=
  (∀ j, 0 ≤ r j) ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    ∃ C : CommonPrivateCode W n
      (messageCount n (r 0)) (messageCount n (r 1)) (messageCount n (r 2)),
      C.averageError ≤ ε

/-- Operational two-receiver capacity region with one common and two private messages. -/
def commonPrivateCapacity (W : BroadcastChannel X Y₁ Y₂) : Set Rates :=
  closure { r | IsCommonPrivateAchievable W r }

theorem zero_mem_commonPrivateCapacity [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    (0 : Rates) ∈ commonPrivateCapacity W := by
  apply subset_closure
  refine ⟨fun _ => le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  change ∃ C : CommonPrivateCode W n (messageCount n 0) (messageCount n 0) (messageCount n 0),
    C.averageError ≤ ε
  rw [messageCount_zero]
  refine ⟨⟨fun _ _ => Classical.arbitrary X, fun _ => (0, 0), fun _ => (0, 0)⟩, ?_⟩
  have h (m : Fin 1 × Fin 1 × Fin 1) : m = (0, 0, 0) := Subsingleton.elim _ _
  simpa [CommonPrivateCode.averageError, CommonPrivateCode.errorAt, h] using hε.le

end Broadcast

section GrayWyner

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Gray–Wyner rates for a single finite auxiliary, with the required source marginal. -/
def grayWynerAuxiliaryRates (P : ProbDist (U × V)) : Set Rates :=
  { r | ∃ (m : ℕ) (Q : ProbDist ((U × V) × Fin m)), Q.fst = P ∧
      mutualInfo Q ≤ r 0 ∧
      condEntropy (Q.map (fun z => (z.1.1, z.2))) ≤ r 1 ∧
      condEntropy (Q.map (fun z => (z.1.2, z.2))) ≤ r 2 }

/-- Closed time sharing of the lossless Gray–Wyner auxiliary rate region. -/
def grayWynerRegion (P : ProbDist (U × V)) : Set Rates :=
  closure (convexHull ℝ (grayWynerAuxiliaryRates P))

/-- The vertices from a constant auxiliary, the first source, and the second source. -/
noncomputable def trivialVertices (P : ProbDist (U × V)) (j : Fin 3) : Rates :=
  ![rates 0 (shannonEntropy P.fst) (shannonEntropy P.snd),
    rates (shannonEntropy P.fst) 0 (shannonEntropy P - shannonEntropy P.fst),
    rates (shannonEntropy P.snd) (shannonEntropy P - shannonEntropy P.snd) 0] j

/-- The upper closure of the convex hull of the three trivial splits. -/
def trivialSplitRegion (P : ProbDist (U × V)) : Set Rates :=
  { r | ∃ w : Rates, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, ∑ j, w j * trivialVertices P j i ≤ r i }

theorem trivialVertex_mem_trivialSplitRegion (P : ProbDist (U × V)) (j : Fin 3) :
    trivialVertices P j ∈ trivialSplitRegion P := by
  refine ⟨fun k => if k = j then 1 else 0, fun k => by by_cases h : k = j <;> simp [h], by simp, ?_⟩
  intro i
  simp [ite_mul]

private theorem closedConvex_mem_of_weighted_le (P : ProbDist (U × V))
    (hv : ∀ j, ∀ r : Rates, trivialVertices P j ≤ r → r ∈ grayWynerAuxiliaryRates P) :
    trivialSplitRegion P ⊆ grayWynerRegion P := by
  rintro r ⟨w, hw, hs, hr⟩
  let d : Rates := fun i => r i - ∑ j, w j * trivialVertices P j i
  let s (j : Fin 3) := trivialVertices P j + d
  have he : (∑ j, w j • s j) = r := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, s, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, d]
    ring
  apply subset_closure
  rw [← he]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs
  intro j _
  apply subset_convexHull ℝ _
  apply hv
  intro i
  exact le_add_of_nonneg_right (sub_nonneg.mpr (hr i))

open InfoTheory.Known.Operational
open InfoTheory.Bridge (map_comp_eq)

private theorem deterministicAuxiliary_mem (P : ProbDist (U × V))
    {m : ℕ} (f : U × V → Fin m) (r : Rates)
    (h₀ : shannonEntropy (P.map f) ≤ r 0)
    (h₁ : shannonEntropy (P.map (fun z => (z.1, f z))) - shannonEntropy (P.map f) ≤ r 1)
    (h₂ : shannonEntropy (P.map (fun z => (z.2, f z))) - shannonEntropy (P.map f) ≤ r 2) :
    r ∈ grayWynerAuxiliaryRates P := by
  let Q := P.map (fun z => (z, f z))
  have hQ : Q = P.map (fun z => (z, f z)) := rfl
  have hfirst : Q.fst = P := by
    rw [← map_fst_eq_fst, hQ, map_comp_eq]
    classical
    apply probDist_eq_of_pmf
    intro x
    simp [ProbDist.map, eq_comm]
  have hlast : Q.snd = P.map f := by
    rw [← map_snd_eq_snd, hQ, map_comp_eq]
    rfl
  have hcond₁ : (Q.map (fun z => (z.1.1, z.2))).snd = P.map f := by
    rw [← map_snd_eq_snd, hQ, map_comp_eq, map_comp_eq]
    rfl
  have hcond₂ : (Q.map (fun z => (z.1.2, z.2))).snd = P.map f := by
    rw [← map_snd_eq_snd, hQ, map_comp_eq, map_comp_eq]
    rfl
  refine ⟨m, Q, hfirst, ?_, ?_, ?_⟩
  · unfold mutualInfo
    rw [hfirst, hlast, hQ, shannonEntropy_map_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    linarith
  · unfold condEntropy
    rw [hcond₁, hQ, map_comp_eq]
    exact h₁
  · unfold condEntropy
    rw [hcond₂, hQ, map_comp_eq]
    exact h₂

private theorem trivialVertices_upper (P : ProbDist (U × V)) (j : Fin 3) (r : Rates)
    (hr : trivialVertices P j ≤ r) : r ∈ grayWynerAuxiliaryRates P := by
  have h₀ := hr 0
  have h₁ := hr 1
  have h₂ := hr 2
  fin_cases j
  · apply deterministicAuxiliary_mem P (fun _ => (0 : Fin 1)) r
    · simpa [shannonEntropy_map_const, trivialVertices, rates] using h₀
    · have he : P.map (fun z => (z.1, (0 : Fin 1))) =
          P.fst.map (fun u => (u, (0 : Fin 1))) := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
      rw [he, shannonEntropy_map_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        shannonEntropy_map_const, sub_zero]
      simpa [trivialVertices, rates] using h₁
    · have he : P.map (fun z => (z.2, (0 : Fin 1))) =
          P.snd.map (fun v => (v, (0 : Fin 1))) := by rw [← map_snd_eq_snd, map_comp_eq]; rfl
      rw [he, shannonEntropy_map_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        shannonEntropy_map_const, sub_zero]
      simpa [trivialVertices, rates] using h₂
  · let e := Fintype.equivFin U
    have haux : shannonEntropy (P.map (fun z => e z.1)) = shannonEntropy P.fst := by
      rw [show (fun z : U × V => e z.1) = e ∘ Prod.fst from rfl, ← map_comp_eq,
        map_fst_eq_fst, shannonEntropy_map_of_injective _ e.injective]
    have hdiag : P.map (fun z => (z.1, e z.1)) = P.fst.map (fun u => (u, e u)) := by
      rw [← map_fst_eq_fst, map_comp_eq]
      rfl
    apply deterministicAuxiliary_mem P (fun z => e z.1) r
    · simpa [haux, trivialVertices, rates] using h₀
    · rw [haux, hdiag, shannonEntropy_map_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        sub_self]
      simpa [trivialVertices, rates] using h₁
    · rw [haux, shannonEntropy_map_of_injective _
        (fun z z' h => Prod.ext (e.injective (Prod.mk.inj h).2) (Prod.mk.inj h).1)]
      simpa [trivialVertices, rates] using h₂
  · let e := Fintype.equivFin V
    have haux : shannonEntropy (P.map (fun z => e z.2)) = shannonEntropy P.snd := by
      rw [show (fun z : U × V => e z.2) = e ∘ Prod.snd from rfl, ← map_comp_eq,
        map_snd_eq_snd, shannonEntropy_map_of_injective _ e.injective]
    have hdiag : P.map (fun z => (z.2, e z.2)) = P.snd.map (fun v => (v, e v)) := by
      rw [← map_snd_eq_snd, map_comp_eq]
      rfl
    apply deterministicAuxiliary_mem P (fun z => e z.2) r
    · simpa [haux, trivialVertices, rates] using h₀
    · rw [haux, shannonEntropy_map_of_injective _
        (fun z z' h => Prod.ext (Prod.mk.inj h).1 (e.injective (Prod.mk.inj h).2))]
      simpa [trivialVertices, rates] using h₁
    · rw [haux, hdiag, shannonEntropy_map_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        sub_self]
      simpa [trivialVertices, rates] using h₂

theorem trivialSplitRegion_subset_grayWynerRegion (P : ProbDist (U × V)) :
    trivialSplitRegion P ⊆ grayWynerRegion P :=
  closedConvex_mem_of_weighted_le P (trivialVertices_upper P)

end GrayWyner

section Separation

variable {U V X Y₁ Y₂ : Type*}
  [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- Feasible source/channel ratios for a given source coding region. -/
def feasibleRatios (S C : Set Rates) : Set ℝ :=
  { ρ | 0 ≤ ρ ∧ ∃ r ∈ S, ρ • r ∈ C }

noncomputable def separationRatio (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  sSup (feasibleRatios (grayWynerRegion P) (commonPrivateCapacity W))

noncomputable def trivialSeparationRatio (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  sSup (feasibleRatios (trivialSplitRegion P) (commonPrivateCapacity W))

end Separation

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
