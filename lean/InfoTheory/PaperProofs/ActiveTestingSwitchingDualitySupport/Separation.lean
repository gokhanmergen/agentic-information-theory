module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- A single path in Proposition 1, aggregated by action. The list records the
destinations of all switches, so it excludes repetitions from staying at one action. -/
structure Route where
  dwell : Fin 3 → ℝ
  switches : List (Fin 3)

/-- Unvisited actions cannot receive positive dwell. The initial action is zero. -/
def Route.Valid (p : Route) : Prop :=
  (∀ a, 0 ≤ p.dwell a) ∧ ∀ a, a ≠ 0 → a ∉ p.switches → p.dwell a = 0

/-- KL divergence indexed by the action, the true hypothesis, and the competitor.
Here `d = 1/r - 1 + log r` for the exponential rate `r` in Proposition 1. -/
def separationKL (d : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 2, 2], ![2, 0, 0], ![2, 0, 0]],
    ![![0, d, 10 + d], ![10, 0, 10], ![10 + d, d, 0]],
    ![![0, 10 + d, d], ![10 + d, 0, d], ![10, 10, 0]]]

def Route.Feasible (p : Route) (d : ℝ) (i : Fin 3) : Prop :=
  p.Valid ∧ ∀ j, j ≠ i → 1 ≤ ∑ a, p.dwell a * separationKL d a i j

def Route.cost (p : Route) : ℝ :=
  (∑ a, p.dwell a) + (p.switches.length : ℝ) / 4

/-- Necessary observational restriction in the example: hypotheses 1 and 2 must take
the same first switch, since their observation laws agree at the initial action. -/
def CompatibleRoutes (d : ℝ) (p : Fin 3 → Route) : Prop :=
  (∀ i, (p i).Feasible d i) ∧ (p 1).switches.head? = (p 2).switches.head? ∧
  (∀ i, (p i).switches.head? ≠ some 0)

private theorem Route.dose_le (p : Route) (h : p.Valid) (K : Fin 3 → ℝ)
    (b : ℝ) (hb : ∀ a, p.dwell a ≠ 0 → K a ≤ b) :
    (∑ a, p.dwell a * K a) ≤ b * ∑ a, p.dwell a := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_comm b]
  by_cases ha : p.dwell a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (hb a ha) (h.1 a)

private theorem cost0_ge (d : ℝ) (hd : d < 2) (p : Route) (h : p.Feasible d 0) :
    1 / 2 ≤ p.cost := by
  rcases p with ⟨x, sw⟩
  unfold Route.cost
  by_cases h₁ : 1 ∈ sw
  · by_cases h₂ : 2 ∈ sw
    · have hn : 2 ≤ sw.length := by
        cases sw with
        | nil => simp at h₁
        | cons a tail =>
          cases tail with
          | nil =>
            simp only [List.mem_singleton] at h₁ h₂
            exact (show (1 : Fin 3) ≠ 2 by decide) (h₁.trans h₂.symm) |>.elim
          | cons b tail => simp
      have hx : 0 ≤ ∑ a, x a := Finset.sum_nonneg fun a _ => h.1.1 a
      have hn' : (2 : ℝ) ≤ (sw.length : ℝ) := by exact_mod_cast hn
      change 1 / 2 ≤ (∑ a, x a) + (sw.length : ℝ) / 4
      linarith
    · have hz : x 2 = 0 := h.1.2 2 (by decide) h₂
      have hbound := (Route.mk x sw).dose_le h.1 (fun a => separationKL d a 0 1) 2 (by
        intro a ha
        fin_cases a
        · norm_num [separationKL]
        · simpa [separationKL] using hd.le
        · exact (ha hz).elim)
      have hreq := h.2 1 (by decide)
      change 1 / 2 ≤ (∑ a, x a) + (sw.length : ℝ) / 4
      have hn : (0 : ℝ) ≤ (sw.length : ℝ) := Nat.cast_nonneg _
      linarith
  · have hz : x 1 = 0 := h.1.2 1 (by decide) h₁
    have hbound := (Route.mk x sw).dose_le h.1 (fun a => separationKL d a 0 2) 2 (by
      intro a ha
      fin_cases a
      · norm_num [separationKL]
      · exact (ha hz).elim
      · simpa [separationKL] using hd.le)
    have hreq := h.2 2 (by decide)
    change 1 / 2 ≤ (∑ a, x a) + (sw.length : ℝ) / 4
    have hn : (0 : ℝ) ≤ (sw.length : ℝ) := Nat.cast_nonneg _
    linarith

private theorem cost_other_ge (d : ℝ) (hd : d < 2) (p : Route)
    (i : Fin 3) (hi : i ≠ 0) (h : p.Feasible d i) : 7 / 20 ≤ p.cost := by
  let j : Fin 3 := if i = 1 then 2 else 1
  have hij : j ≠ i := by fin_cases i <;> simp_all [j]
  have hz : separationKL d 0 i j = 0 := by fin_cases i <;> simp_all [j, separationKL]
  have hreq := h.2 j hij
  have hswitch : 1 ≤ p.switches.length := by
    cases hs : p.switches with
    | nil =>
      have h1 : p.dwell 1 = 0 := h.1.2 1 (by decide) (by simp [hs])
      have h2 : p.dwell 2 = 0 := h.1.2 2 (by decide) (by simp [hs])
      norm_num [Fin.sum_univ_three, h1, h2, hz] at hreq
    | cons b bs => simp
  have hbound := p.dose_le h.1 (fun a => separationKL d a i j) 10 (by
    intro a _
    fin_cases i <;> fin_cases a <;> simp_all [j, separationKL] <;> linarith)
  have hlen : (1 : ℝ) ≤ (p.switches.length : ℝ) := by exact_mod_cast hswitch
  unfold Route.cost
  linarith

private theorem cost_other_after_wrong_first_ge (d : ℝ) (hd : d < 2) (p : Route)
    (i : Fin 3) (hi : i ≠ 0) (h : p.Feasible d i)
    (hfirst : p.switches.head? = some (if i = 1 then 2 else 1)) : 3 / 5 ≤ p.cost := by
  let j : Fin 3 := if i = 1 then 2 else 1
  have hij : j ≠ i := by fin_cases i <;> simp_all [j]
  have hreq := h.2 j hij
  have hten := p.dose_le h.1 (fun a => separationKL d a i j) 10 (by
    intro a _
    fin_cases i <;> fin_cases a <;> simp_all [j, separationKL] <;> linarith)
  cases hs : p.switches with
  | nil => simp [hs] at hfirst
  | cons b bs =>
    have hb : b = j := by simpa [hs, j] using hfirst
    subst b
    by_cases he : bs = []
    · have hzero : p.dwell i = 0 := h.1.2 i hi (by simpa [hs, he] using hij.symm)
      have htwo := p.dose_le h.1 (fun a => separationKL d a i j) 2 (by
        intro a ha
        have hai : a ≠ i := by rintro rfl; exact ha hzero
        fin_cases i <;> fin_cases a <;> simp_all [j, separationKL] <;> linarith)
      simp [Route.cost, hs, he]
      linarith
    · have hlen : (2 : ℝ) ≤ (p.switches.length : ℝ) := by
        exact_mod_cast (show 2 ≤ p.switches.length by
          rw [hs]
          cases bs with
          | nil => contradiction
          | cons b' bs => simp)
      unfold Route.cost
      linarith

/-- Every feasible route costs at least the corresponding full-information oracle value. -/
theorem separation_oracle_lower (d : ℝ) (hd : d < 2) (i : Fin 3) (p : Route)
    (hp : p.Feasible d i) : (if i = 0 then (1 / 2 : ℝ) else 7 / 20) ≤ p.cost := by
  by_cases hi : i = 0
  · subst i
    simpa using cost0_ge d hd p hp
  · simpa [hi] using cost_other_ge d hd p i hi hp

def bayesianCost (v : Fin 3 → ℝ) : ℝ := (∑ i, v i) / 3

def MinimaxBound (v : Fin 3 → ℝ) (r : ℝ) : Prop := ∀ i, v i ≤ r

/-- The lower bounds on Bayesian and deterministic minimax costs for the
aggregated feasible routes. At least one hypothesis observes its weaker sensor first. -/
theorem separation_tree_lower (d : ℝ) (hd : d < 2) (p : Fin 3 → Route)
    (hp : CompatibleRoutes d p) :
    29 / 60 ≤ bayesianCost (fun i => (p i).cost) ∧
    (∀ r, MinimaxBound (fun i => (p i).cost) r → 3 / 5 ≤ r) := by
  have h0 := cost0_ge d hd (p 0) (hp.1 0)
  have h1 := cost_other_ge d hd (p 1) 1 (by decide) (hp.1 1)
  have h2 := cost_other_ge d hd (p 2) 2 (by decide) (hp.1 2)
  have hne : (p 1).switches.head? ≠ none := by
    intro h
    have hnil : (p 1).switches = [] := List.head?_eq_none_iff.mp h
    have hz₁ := (hp.1 1).1.2 1 (by decide) (by simp [hnil])
    have hz₂ := (hp.1 1).1.2 2 (by decide) (by simp [hnil])
    have hreq := (hp.1 1).2 2 (by decide)
    norm_num [Fin.sum_univ_three, hz₁, hz₂, separationKL] at hreq
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
  have hb : (p 2).switches.head? = some a := hp.2.1.symm.trans ha
  have hbad : 3 / 5 ≤ (p 1).cost ∨ 3 / 5 ≤ (p 2).cost := by
    fin_cases a
    · exact (hp.2.2 1 ha).elim
    · exact Or.inr (cost_other_after_wrong_first_ge d hd (p 2) 2 (by decide) (hp.1 2) hb)
    · exact Or.inl (cost_other_after_wrong_first_ge d hd (p 1) 1 (by decide) (hp.1 1) ha)
  constructor
  · rw [bayesianCost, Fin.sum_univ_three]
    rcases hbad with hbad | hbad <;> linarith
  · intro r hr
    rcases hbad with hbad | hbad
    · exact hbad.trans (hr 1)
    · exact hbad.trans (hr 2)

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
