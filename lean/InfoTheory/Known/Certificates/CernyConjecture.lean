import InfoTheory.Problems.CernyConjecture
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.CernyConjecture`

The frozen statement asks whether every intersymbol-interference finite-state channel
(deterministic state update `f : Fin A → Fin k → Fin A`) that can be driven into a known state
can be driven there by an input sequence of length at most `(A - 1)²` (Černý 1964).

## Certified (about exactly these objects)
* `exists_reset_length_lt_two_pow` — **Gallager's Problem 4.26 bound (subset form).**  If some
  input sequence drives the channel into a known state, then one of length `< 2^A` does: along a
  shortest resetting sequence the sets of reachable states are pairwise distinct (a repeated set
  lets the segment between the repeats be cut out), and there are only `2^A` subsets.
  Gallager's exercise sharpens this to `2^A - A`; the cubic bounds (Pin–Frankl 1983,
  Szykuła 2018, Shitov 2019) are not certified.
* `statement_of_le_two` — the statement holds whenever `A ≤ 2`.
* `cerny3_reset`, `cerny3_no_short_reset` — **the bound cannot be lowered** at `A = 3`: Černý's
  automaton `C₃` (letter `0` rotates the states, letter `1` maps state `0` to `1` and fixes the
  rest) is resettable by `1001` (length `4 = (3 - 1)²`) and by no shorter sequence.
* `cerny4_reset`, `cerny4_no_short_reset` — the same at `A = 4`: `C₄` needs exactly
  `9 = (4 - 1)²` letters.
* `exists_resettable` — for every `A`, the hypothesis of `Statement` is satisfiable (a constant
  update map is reset by any single letter), so the statement is not vacuous.

## Not certified
* The statement for any `A ≥ 3` (exhaustive machine searches verify it for all binary automata
  with `A ≤ 12` and all ternary automata with `A ≤ 8` — Kisielewicz, Kowalski and Szykuła,
  CIAA 2016 — but none of that is formalized here), and the cubic upper bounds.
-/

namespace InfoTheory.Known.Certificates.CernyConjecture

open InfoTheory.Problems.CernyConjecture

section General

variable {A k : ℕ} (f : Fin A → Fin k → Fin A)

/-- The set of states reachable after reading `w`, from any initial state. -/
def imgSet (w : List (Fin k)) : Finset (Fin A) :=
  Finset.univ.image fun s => w.foldl f s

theorem mem_imgSet {w : List (Fin k)} {x : Fin A} :
    x ∈ imgSet f w ↔ ∃ s, w.foldl f s = x := by
  simp [imgSet]

/-- Cutting out a segment between two equal reachable sets preserves the reachable set of the
    whole sequence. -/
theorem imgSet_cut {u v r : List (Fin k)} (h : imgSet f u = imgSet f (u ++ v)) :
    imgSet f (u ++ r) = imgSet f (u ++ v ++ r) := by
  ext x
  simp only [mem_imgSet, List.foldl_append]
  constructor
  · rintro ⟨s, rfl⟩
    have : u.foldl f s ∈ imgSet f (u ++ v) := h ▸ (mem_imgSet f).2 ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := (mem_imgSet f).1 this
    rw [List.foldl_append] at ht
    exact ⟨t, by rw [ht]⟩
  · rintro ⟨s, rfl⟩
    have : (u ++ v).foldl f s ∈ imgSet f u := h.symm ▸ (mem_imgSet f).2 ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := (mem_imgSet f).1 this
    rw [List.foldl_append] at ht
    exact ⟨t, by rw [ht]⟩

theorem isReset_iff_imgSet {w : List (Fin k)} :
    IsResetSequence f w ↔ ∀ x ∈ imgSet f w, ∀ y ∈ imgSet f w, x = y := by
  simp only [mem_imgSet]
  constructor
  · rintro h x ⟨s, rfl⟩ y ⟨t, rfl⟩; exact h s t
  · intro h s t; exact h _ ⟨s, rfl⟩ _ ⟨t, rfl⟩

/-- **Gallager (1968), Problem 4.26 (subset form).**  A resettable ISI finite-state channel with
    `A` states has a resetting input sequence of length `< 2^A`. -/
theorem exists_reset_length_lt_two_pow (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length < 2 ^ A := by
  classical
  have hex : ∃ L, ∃ w : List (Fin k), IsResetSequence f w ∧ w.length = L := by
    obtain ⟨w, hw⟩ := h; exact ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hex
  refine ⟨w, hw, ?_⟩
  -- the reachable sets of the prefixes of a shortest resetting sequence are pairwise distinct
  have hinj : Function.Injective fun i : Fin (w.length + 1) => imgSet f (w.take i) := by
    intro i j hij
    by_contra hne
    wlog hlt : (i : ℕ) < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    -- cut out `w[i, j)`
    set u := w.take i
    set v := (w.drop i).take (j - i)
    set r := w.drop j
    have hdrop : w.drop j = (w.drop i).drop (j - i) := by
      rw [List.drop_drop]; congr 1; omega
    have hw_eq : w = u ++ v ++ r := by
      simp only [u, v, r, List.append_assoc]
      rw [hdrop, List.take_append_drop, List.take_append_drop]
    have huv : u ++ v = w.take j := by
      simp only [u, v]
      rw [← List.take_add]; congr 1; omega
    have hcut := imgSet_cut f (u := u) (v := v) (r := r) (by rw [huv]; exact hij)
    have hreset : IsResetSequence f (u ++ r) := by
      rw [isReset_iff_imgSet, hcut, ← hw_eq, ← isReset_iff_imgSet]; exact hw
    have hshort : (u ++ r).length < w.length := by
      simp only [u, r, List.length_append, List.length_take, List.length_drop]
      have := i.2; have := j.2; omega
    have := Nat.find_min' hex ⟨u ++ r, hreset, rfl⟩
    omega
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_finset] at hcard
  omega

/-- On two states, a letter that is injective keeps `0` and `1` apart. -/
private theorem foldl_ne_of_forall_ne (f : Fin 2 → Fin k → Fin 2)
    (hf : ∀ a, f 0 a ≠ f 1 a) : ∀ (w : List (Fin k)) (s t : Fin 2), s ≠ t →
      w.foldl f s ≠ w.foldl f t := by
  intro w
  induction w with
  | nil => intro s t h; simpa using h
  | cons a w ih =>
    intro s t hst
    simp only [List.foldl_cons]
    apply ih
    fin_cases s <;> fin_cases t <;> simp_all [Ne.symm]

/-- The statement holds for channels with at most two states. -/
theorem statement_of_le_two {A k : ℕ} (hA : A ≤ 2) (f : Fin A → Fin k → Fin A)
    (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ (A - 1) ^ 2 := by
  interval_cases A
  · exact ⟨[], fun s => s.elim0, by simp⟩
  · exact ⟨[], fun s t => Subsingleton.elim _ _, by simp⟩
  · obtain ⟨w, hw⟩ := h
    have : ∃ a, f 0 a = f 1 a := by
      by_contra hcon
      push Not at hcon
      exact foldl_ne_of_forall_ne f hcon w 0 1 (by decide) (hw 0 1)
    obtain ⟨a, ha⟩ := this
    refine ⟨[a], ?_, by simp⟩
    intro s t
    simp only [List.foldl_cons, List.foldl_nil]
    fin_cases s <;> fin_cases t <;> simp [ha]

/-- The hypothesis of `Statement` is satisfiable for every number of states. -/
theorem exists_resettable (A : ℕ) :
    ∃ f : Fin (A + 1) → Fin 1 → Fin (A + 1), ∃ w : List (Fin 1), IsResetSequence f w :=
  ⟨fun _ _ => 0, [0], fun _ _ => rfl⟩

end General

/-! ### Černý's automata `C₃` and `C₄`: the bound `(A - 1)²` is attained -/

/-- Černý's automaton `C_A`: letter `0` rotates `s ↦ s + 1 (mod A)`, letter `1` sends state `0`
    to state `1` and fixes every other state. -/
def cerny (A : ℕ) [NeZero A] : Fin A → Fin 2 → Fin A := fun s a =>
  if a = 0 then s + 1 else if s = 0 then 1 else s

instance {A k : ℕ} (f : Fin A → Fin k → Fin A) (w : List (Fin k)) :
    Decidable (IsResetSequence f w) :=
  inferInstanceAs (Decidable (∀ s t : Fin A, w.foldl f s = w.foldl f t))

theorem cerny3_reset : IsResetSequence (cerny 3) [1, 0, 0, 1] := by decide

theorem cerny3_no_short_reset :
    ∀ n ≤ 3, ∀ w : Fin n → Fin 2, ¬ IsResetSequence (cerny 3) (List.ofFn w) := by
  decide

theorem cerny4_reset : IsResetSequence (cerny 4) [1, 0, 0, 0, 1, 0, 0, 0, 1] := by decide

theorem cerny4_no_short_reset :
    ∀ n ≤ 8, ∀ w : Fin n → Fin 2, ¬ IsResetSequence (cerny 4) (List.ofFn w) := by
  decide +kernel

end InfoTheory.Known.Certificates.CernyConjecture
