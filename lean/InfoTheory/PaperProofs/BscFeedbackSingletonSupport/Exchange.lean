import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]

/-- `none` is a constant question. A singleton question transmits true only for its label. -/
def mismatch (a : Option α) (y : Bool) (i : α) : ℕ :=
  if decide (a = some i) = y then 0 else 1

def update {R : Type*} [AddMonoidWithOne R] (d : α → R)
    (a : Option α) (y : Bool) : α → R :=
  fun i => d i + (mismatch a y i : R)

def minimum {R : Type*} [LinearOrder R] (d : α → R) : R :=
  (univ.image d).min' (univ_nonempty.image d)

theorem minimum_le {R : Type*} [LinearOrder R] (d : α → R) (i : α) :
    minimum d ≤ d i :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ _))

theorem minimum_attained {R : Type*} [LinearOrder R] (d : α → R) :
    ∃ i, d i = minimum d := by
  obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem (univ.image d) (univ_nonempty.image d))
  exact ⟨i, hi⟩

theorem minimum_eq {R : Type*} [LinearOrder R] {d : α → R} {i : α}
    (hi : ∀ j, d i ≤ d j) : minimum d = d i := by
  obtain ⟨j, hj⟩ := minimum_attained d
  exact le_antisymm (minimum_le d i) (hj ▸ hi j)

private theorem minimum_perm {R : Type*} [LinearOrder R] (d : α → R) (e : α ≃ α) :
    minimum (d ∘ e) = minimum d := by
  obtain ⟨i, hi⟩ := minimum_attained d
  obtain ⟨j, hj⟩ := minimum_attained (d ∘ e)
  exact le_antisymm (by simpa [hi] using minimum_le (d ∘ e) (e.symm i))
    (hj ▸ minimum_le d (e j))

private theorem update_comm {R : Type*} [AddCommMonoidWithOne R] (d : α → R)
    (a b : Option α) (y z : Bool) : update (update d a y) b z = update (update d b z) a y := by
  funext i
  simp only [update, add_right_comm]

private theorem update_perm {R : Type*} [AddMonoidWithOne R] (d : α → R)
    (e : α ≃ α) (a : Option α) (y : Bool) :
    update (d ∘ e) a y = update d (a.map e) y ∘ e := by
  funext i
  cases a <;> simp [update, mismatch, e.injective.eq_iff]

/-- Sum of rewards under the uniform output counting measure, optimized by backward induction. -/
def optimum (reward : ℤ → ℝ) : ℕ → (α → ℤ) → ℝ
  | 0, d => reward (minimum d)
  | n + 1, d => univ.sup' univ_nonempty fun a : Option α =>
      optimum reward n (update d a false) + optimum reward n (update d a true)

private theorem action_le_optimum (reward : ℤ → ℝ) (n : ℕ) (d : α → ℤ) (a : Option α) :
    optimum reward n (update d a false) + optimum reward n (update d a true) ≤
      optimum reward (n + 1) d := by
  rw [optimum]
  exact le_sup' (fun b : Option α =>
    optimum reward n (update d b false) + optimum reward n (update d b true)) (mem_univ a)

private theorem optimum_perm (reward : ℤ → ℝ) (n : ℕ) (d : α → ℤ) (e : α ≃ α) :
    optimum reward n (d ∘ e) = optimum reward n d := by
  induction n generalizing d with
  | zero => rw [optimum, optimum, minimum_perm]
  | succ n ih =>
    simp only [optimum, update_perm, ih]
    apply le_antisymm
    · refine sup'_le _ _ fun a _ => ?_
      exact le_sup' (fun b : Option α =>
        optimum reward n (update d b false) + optimum reward n (update d b true))
        (mem_univ (a.map e))
    · refine sup'_le _ _ fun a _ => ?_
      have h := le_sup' (fun b : Option α =>
        optimum reward n (update d (b.map e) false) +
          optimum reward n (update d (b.map e) true)) (mem_univ (a.map e.symm))
      cases a <;> simpa only [Option.map_none, Option.map_some, Equiv.apply_symm_apply] using h

private theorem min_stays {d : α → ℤ} {i : α} (hi : d i = minimum d)
    {a : Option α} (ha : ∀ j, a = some j → d i < d j) (y : Bool) :
    update d a y i = minimum (update d a y) := by
  symm
  apply minimum_eq
  intro j
  have hij : d i ≤ d j := hi ▸ minimum_le d j
  have hai : a ≠ some i := fun h => (lt_irrefl _ (ha i h))
  by_cases haj : a = some j
  · have h := ha j haj
    cases y <;> simp [update, mismatch, haj] <;> omega
  · simp [update, mismatch, hai, haj, hij]

private theorem action_eq_of_tied (reward : ℤ → ℝ) (n : ℕ)
    {d : α → ℤ} {i j : α} (h : d i = d j) :
    optimum reward n (update d (some i) false) + optimum reward n (update d (some i) true) =
      optimum reward n (update d (some j) false) + optimum reward n (update d (some j) true) := by
  let e := Equiv.swap i j
  have hde : d ∘ e = d := by
    funext k
    obtain rfl | hik := eq_or_ne k i
    · simp [e, h]
    obtain rfl | hjk := eq_or_ne k j
    · simp [e, h]
    simp [e, Equiv.swap_apply_of_ne_of_ne hik hjk]
  have hupdate (y : Bool) : update d (some i) y = update d (some j) y ∘ e := by
    simpa only [hde, Option.map_some, e, Equiv.swap_apply_left] using
      update_perm d e (some i) y
  rw [hupdate false, hupdate true, optimum_perm, optimum_perm]

/-- Integer exchange. Every minimizing label attains the Bellman maximum. -/
theorem optimum_isolate (reward : ℤ → ℝ) (hr : Antitone reward) (n : ℕ)
    (d : α → ℤ) (i : α) (hi : d i = minimum d) :
    optimum reward (n + 1) d =
      optimum reward n (update d (some i) false) + optimum reward n (update d (some i) true) := by
  refine le_antisymm ?_ (action_le_optimum reward n d (some i))
  change (univ.sup' univ_nonempty _) ≤ _
  refine sup'_le _ _ fun a _ => ?_
  have amin : ∀ j, a = some j → d i ≤ d j := fun j _ => hi ▸ minimum_le d j
  by_cases tied : ∃ j, a = some j ∧ d i = d j
  · obtain ⟨j, rfl, h⟩ := tied
    exact (action_eq_of_tied reward n h).ge
  have ha (j : α) (hj : a = some j) : d i < d j :=
    lt_of_le_of_ne (amin j hj) (fun h => tied ⟨j, hj, h⟩)
  cases n with
  | zero =>
    simp only [optimum, ← min_stays hi ha]
    rw [add_comm (reward (minimum (update d (some i) false)))]
    have hai : a ≠ some i := fun h => lt_irrefl _ (ha i h)
    apply add_le_add
    · apply hr
      exact (minimum_le _ i).trans (by simp [update, mismatch, hai])
    · apply hr
      exact (minimum_le _ i).trans (by simp [update, mismatch, hai])
  | succ n =>
    have exchange := fun d i hi => @optimum_isolate reward hr n d i hi
    rw [exchange _ i (min_stays hi ha false), exchange _ i (min_stays hi ha true)]
    simp only [update_comm d a (some i)]
    have h0 := action_le_optimum reward n (update d (some i) false) a
    have h1 := action_le_optimum reward n (update d (some i) true) a
    linarith
termination_by n

/-- Canonically oriented singleton feedback trees. Reversing a question's input bits
can equivalently be represented by interchanging its two output subtrees. -/
inductive SingletonTree (α : Type*) : ℕ → Type _
  | leaf : SingletonTree α 0
  | ask {n : ℕ} (question : Option α) (next : Bool → SingletonTree α n) :
      SingletonTree α (n + 1)

def SingletonTree.value {R : Type*} [LinearOrder R] [AddMonoidWithOne R]
    (reward : R → ℝ) : {n : ℕ} → SingletonTree α n → (α → R) → ℝ
  | _, .leaf, d => reward (minimum d)
  | _, .ask a next, d =>
    value reward (next false) (update d a false) + value reward (next true) (update d a true)

def SingletonTree.greedy {R : Type*} [LinearOrder R] [AddMonoidWithOne R] :
    {n : ℕ} → SingletonTree α n → (α → R) → Prop
  | _, .leaf, _ => True
  | _, .ask a next, d =>
    (∃ i, a = some i ∧ d i = minimum d) ∧
      ∀ y, greedy (next y) (update d a y)

theorem SingletonTree.exists_greedy {R : Type*} [LinearOrder R] [AddMonoidWithOne R]
    (n : ℕ) (d : α → R) : ∃ T : SingletonTree α n, T.greedy d := by
  classical
  induction n generalizing d with
  | zero => exact ⟨.leaf, trivial⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := minimum_attained d
    choose T hT using fun y : Bool => ih (update d (some i) y)
    exact ⟨.ask (some i) T, ⟨i, rfl, hi⟩, hT⟩

private theorem SingletonTree.value_le_optimum (reward : ℤ → ℝ)
    {n : ℕ} (T : SingletonTree α n) (d : α → ℤ) : T.value reward d ≤ optimum reward n d := by
  induction T generalizing d with
  | leaf => rfl
  | ask a next ih =>
    exact (add_le_add (ih false _) (ih true _)).trans (action_le_optimum reward _ d a)

private theorem SingletonTree.value_eq_optimum (reward : ℤ → ℝ) (hr : Antitone reward)
    {n : ℕ} (T : SingletonTree α n) (d : α → ℤ) (h : T.greedy d) :
    T.value reward d = optimum reward n d := by
  induction T generalizing d with
  | leaf => rfl
  | ask a next ih =>
    obtain ⟨⟨i, rfl, hi⟩, hnext⟩ := h
    rw [SingletonTree.value, optimum_isolate reward hr _ d i hi, ih false _ (hnext false),
      ih true _ (hnext true)]

private noncomputable def roundScores (cutoff : ℝ) (d : α → ℝ) : α → ℤ :=
  fun i => ⌈d i - cutoff⌉

private theorem roundScores_update (t : ℝ) (d : α → ℝ) (a : Option α) (y : Bool) :
    roundScores t (update d a y) = update (roundScores t d) a y := by
  funext i
  simp only [roundScores, update]
  rw [add_sub_right_comm]
  exact Int.ceil_add_natCast _ _

private theorem minimum_roundScores (t : ℝ) (d : α → ℝ) :
    minimum (roundScores t d) = ⌈minimum d - t⌉ := by
  obtain ⟨i, hi⟩ := minimum_attained d
  rw [← hi]
  exact minimum_eq fun j => Int.ceil_mono (sub_le_sub_right (hi ▸ minimum_le d j) t)

private theorem SingletonTree.greedy_round {n : ℕ} (T : SingletonTree α n)
    (t : ℝ) (d : α → ℝ) (h : T.greedy d) : T.greedy (roundScores t d) := by
  induction T generalizing d with
  | leaf => trivial
  | ask a next ih =>
    obtain ⟨⟨i, rfl, hi⟩, hnext⟩ := h
    refine ⟨⟨i, rfl, ?_⟩, fun y => ?_⟩
    · simp [roundScores, minimum_roundScores, hi]
    · rw [← roundScores_update]
      exact ih y _ (hnext y)

noncomputable def cutoffReward {R : Type*} [LinearOrder R] (t x : R) : ℝ :=
  if x ≤ t then 1 else 0

private theorem cutoffReward_antitone {R : Type*} [LinearOrder R] (t : R) :
    Antitone (cutoffReward t) := by
  intro x y h
  by_cases hy : y ≤ t
  · simp [cutoffReward, hy, h.trans hy]
  · simp [cutoffReward, hy]
    split <;> norm_num

private theorem SingletonTree.cutoff_round {n : ℕ} (T : SingletonTree α n) (t : ℝ)
    (d : α → ℝ) : T.value (cutoffReward t) d =
      T.value (cutoffReward (0 : ℤ)) (roundScores t d) := by
  induction T generalizing d with
  | leaf =>
    simp only [value, cutoffReward, minimum_roundScores, Int.ceil_nonpos, sub_nonpos]
  | ask a next ih =>
    simp only [value, ← roundScores_update, ih]

/-- At every real cutoff, every greedy tie-breaking rule maximizes the number of leaves
whose terminal score minimum is at most the cutoff. Each output word has the same weight. -/
theorem singleton_threshold_optimal {n : ℕ} {d : α → ℝ}
    (G T : SingletonTree α n) (hG : G.greedy d) (t : ℝ) :
    T.value (cutoffReward t) d ≤ G.value (cutoffReward t) d := by
  rw [T.cutoff_round, G.cutoff_round,
    G.value_eq_optimum _ (cutoffReward_antitone _) _ (G.greedy_round t d hG)]
  exact T.value_le_optimum _ _

end InfoTheory.PaperProofs.BscFeedbackSingleton
