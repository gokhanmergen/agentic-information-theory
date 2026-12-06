import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Coding

/-! Comparison laws obtained by prescribing predictions at selected histories. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators

/-- A prescription chooses either a forced bit or an ordinary tree prediction at each history. -/
abbrev Prescription := List Bool → Option Bool

def obeys (rule : Prescription) (rs : List Row) : Bool :=
  rs.all fun r => (rule r.1).isNone || (rule r.1 == some r.2)

def retained (rule : Prescription) (rs : List Row) : List Row :=
  rs.filter fun r => (rule r.1).isNone

noncomputable def forcedWeight (tree : Tree) (rule : Prescription) (word : List Bool) : ℝ :=
  if obeys rule (rows word) then treeWeight tree (retained rule (rows word)) else 0

theorem forcedWeight_nonneg (tree : Tree) (rule : Prescription) (word : List Bool) :
    0 ≤ forcedWeight tree rule word := by
  unfold forcedWeight
  split
  · exact (treeWeight_pos _ _).le
  · exact le_rfl

theorem forcedWeight_append_bit (tree : Tree) (rule : Prescription) (word : List Bool) :
    forcedWeight tree rule (word ++ [false]) + forcedWeight tree rule (word ++ [true]) =
      forcedWeight tree rule word := by
  have hrows (b : Bool) : rows (word ++ [b]) = rows word ++ [(word.reverse, b)] := by
    simp [rows, rowsFrom_append_bit]
  have ha (b : Bool) :
      obeys rule (rows (word ++ [b])) =
        (obeys rule (rows word) && ((rule word.reverse).isNone ||
          (rule word.reverse == some b))) := by simp [hrows, obeys]
  have ht (b : Bool) :
      retained rule (rows (word ++ [b])) =
        retained rule (rows word) ++ (if (rule word.reverse).isNone then [(word.reverse, b)] else []) := by
    cases h : rule word.reverse <;> simp [hrows, retained, h]
  have ktnext := treeWeight_append_bit tree (retained rule (rows word)) word.reverse
  by_cases hr : obeys rule (rows word) = true
  · cases h : rule word.reverse with
    | none => simpa [forcedWeight, ha, ht, hr, h] using ktnext
    | some bit => cases bit <;> simp [forcedWeight, ha, ht, hr, h, beq_iff_eq]
  · have hf : obeys rule (rows word) = false := Bool.eq_false_of_not_eq_true hr
    simp [forcedWeight, ha, hf]

/-- The forced comparison law remains normalized for arbitrary deterministic prescriptions. -/
theorem forcedWeight_sum (tree : Tree) (rule : Prescription) (n : ℕ) :
    ∑ word : Word n, forcedWeight tree rule (List.ofFn word) = 1 := by
  induction n with
  | zero => simp [forcedWeight, rows, rowsFrom, obeys, retained, treeWeight_nil]
  | succ n ih =>
    rw [sum_words_snoc]
    simpa only [ofFn_snoc, forcedWeight_append_bit] using ih

/-- The observed age is available when a previous renewal is visible. -/
def observedAge : List Bool → Option ℕ
  | [] => none
  | true :: _ => some 0
  | false :: rest => (observedAge rest).map Nat.succ

/-- Start in a renewal and prescribe each bit at the ages used in the event. -/
def renewalPrescription (s length : ℕ) : Prescription
  | [] => some true
  | b :: rest => (observedAge (b :: rest)).bind fun r =>
    if s ≤ r ∧ r < length then some (decide (r + 1 = length)) else none

/-- Number of completed gaps, with both endpoint renewals visible. -/
def completed (length : ℕ) (rs : List Row) : ℕ :=
  rs.countP fun row => row.2 && (observedAge row.1 == some (length - 1))

/-- The event used in the CTW lower bound, including the completed-gap count. -/
def gapEvent (s length m : ℕ) (word : List Bool) : Prop :=
  obeys (renewalPrescription s length) (rows word) = true ∧ m ≤ completed length (rows word)

instance gapEventDecidable (s length m : ℕ) (word : List Bool) :
    Decidable (gapEvent s length m word) := by unfold gapEvent; infer_instance

end InfoTheory.PaperProofs.RenewalCtwRedundancy
