import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit
import Mathlib.Data.Nat.Choose.Sum

/-!
# Deletion of a monochromatic run
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Binomial probability of an exact survivor count. -/
def runLengthMass (n : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)

theorem sum_runLengthMass (n : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (n + 1), runLengthMass n p i) = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold runLengthMass
  ring

/-- A surviving run length under independent retention with probability `p`. -/
noncomputable def survivingRun (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) : ProbDist (Fin (n + 1)) where
  pmf i := runLengthMass n p i.val
  nonneg i := by
    unfold runLengthMass
    positivity [hp.1, sub_nonneg.mpr hp.2]
  sum_one := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_runLengthMass n p

theorem survivingRun_zero (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (survivingRun n p hp).pmf 0 = (1 - p) ^ n := by
  simp [survivingRun, runLengthMass]

/-- The multiplicity of a constant subsequence is its binomial coefficient. -/
theorem subseqCount_replicate_input (b : Bool) (n : ℕ) (y : List Bool) :
    subseqCount (List.replicate n b) y =
      if y = List.replicate y.length b then n.choose y.length else 0 := by
  induction n generalizing y with
  | zero =>
    cases y with
    | nil => simp [subseqCount]
    | cons a ys => simp [subseqCount]
  | succ n ih =>
    cases y with
    | nil => simp [subseqCount]
    | cons a ys =>
      rw [List.replicate_succ, subseqCount, ih (a :: ys), ih ys]
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq]
      by_cases hab : a = b
      · subst a
        by_cases hys : ys = List.replicate ys.length b
        · simp only [true_and, ite_true]
          rw [ite_eq_left hys, ite_eq_left hys, ite_eq_left hys, Nat.choose_succ_succ]
          exact Nat.add_comm _ _
        · simp only [true_and, ite_true]
          rw [ite_eq_right hys, ite_eq_right hys, ite_eq_right hys, add_zero]
      · simp [hab, Ne.symm hab]

/-- The frozen deletion probability of a constant input run is supported on
constant subsequences and is binomial in their lengths. -/
theorem deletionProb_replicate_input (d : ℝ) (b : Bool) (n : ℕ) (y : List Bool) :
    deletionProb d (List.replicate n b) y =
      if y = List.replicate y.length b then runLengthMass n (1 - d) y.length else 0 := by
  rw [deletionProb, List.length_replicate, subseqCount_replicate_input]
  by_cases h : y.length ≤ n
  · by_cases hm : y = List.replicate y.length b
    · rw [ite_eq_left h, ite_eq_left hm, ite_eq_left hm]
      simp only [runLengthMass, sub_sub_cancel]
    · rw [ite_eq_left h, ite_eq_right hm, ite_eq_right hm]
      simp only [Nat.cast_zero, zero_mul]
  · have hc : n.choose y.length = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)
    simp [h, runLengthMass, hc]

/-- A monochromatic trace in the fixed-length output alphabet. -/
def monoTrace (b : Bool) {n : ℕ} (i : Fin (n + 1)) : Trace n :=
  packTrace (List.replicate i.val b) (by simpa using Nat.le_of_lt_succ i.isLt)

@[simp] theorem traceList_monoTrace (b : Bool) {n : ℕ} (i : Fin (n + 1)) :
    traceList (monoTrace b i) = List.replicate i.val b := traceList_packTrace _ _

theorem monoTrace_injective (b : Bool) (n : ℕ) : Function.Injective (@monoTrace b n) := by
  intro i j h
  apply Fin.ext
  simpa using congrArg (fun a : Trace n => (traceList a).length) h

/-- Exact row law of a monochromatic input expressed as a pushforward. -/
theorem survivingRun_map_monoTrace (d : ℝ) (hd : 1 - d ∈ Set.Icc 0 1)
    (b : Bool) (n : ℕ) (y : Trace n) :
    ((survivingRun n (1 - d) hd).map (monoTrace b)).pmf y =
      deletionProb d (List.replicate n b) (traceList y) := by
  classical
  rw [deletionProb_replicate_input]
  by_cases h : traceList y = List.replicate (traceList y).length b
  · have hh : monoTrace b y.1 = y := traceList_injective (by simpa using h.symm)
    rw [ite_eq_left h, ← hh]
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single y.1]
    · simp [survivingRun]
    · intro i _ hi
      rw [ite_eq_right (fun he => hi (monoTrace_injective b n he))]
    · simp
  · rw [ite_eq_right h]
    simp only [ProbDist.map]
    apply Finset.sum_eq_zero
    intro i _
    have hi : monoTrace b i ≠ y := by
      intro he
      apply h
      rw [← he, traceList_monoTrace]
      simp
    simp [hi]

run_cmd do
  for decl in [``survivingRun, ``survivingRun_zero,
      ``subseqCount_replicate_input, ``deletionProb_replicate_input,
      ``survivingRun_map_monoTrace] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
