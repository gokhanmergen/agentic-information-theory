import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.Forced
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.DeepTree
import Mathlib.Data.List.Basic

/-! Age counts in the observable part of a renewal block. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

/-- Number of predictions at the indicated age. -/
def visits (r : ℕ) (rs : List Row) : ℕ :=
  rs.countP fun row => observedAge row.1 == some r

private def pending (r length : ℕ) (age : Option ℕ) : ℕ :=
  match age with
  | none => 0
  | some a => if r < a ∧ a < length then 1 else 0

private theorem ageCount_accounting (word : List Bool) {r length : ℕ} (hr : r < length) :
    completed length (rows word) + pending r length (observedAge word.reverse) ≤
      visits r (rows word) := by
  induction word using List.reverseRecOn with
  | nil => simp [completed, rows, rowsFrom, observedAge, pending, visits]
  | append_singleton word bit ih =>
    have hrows : rows (word ++ [bit]) = rows word ++ [(word.reverse, bit)] := by
      simp [rows, rowsFrom_append_bit]
    rw [hrows, List.reverse_append]
    unfold completed visits at *
    simp only [List.countP_append, List.reverse_singleton, List.singleton_append,
      List.countP_cons, List.countP_nil, zero_add]
    cases h : observedAge word.reverse with
    | none =>
      rw [h] at ih
      cases bit <;> simp [h, observedAge, pending] at * <;> omega
    | some a =>
      rw [h] at ih
      cases bit <;> simp [h, observedAge, pending, beq_iff_eq] at ih ⊢ <;>
        split_ifs at ih ⊢ <;> omega

/-- Every completed gap contributes a visit at each of its ages. -/
theorem completed_le_visits (word : List Bool) {r length : ℕ} (hr : r < length) :
    completed length (rows word) ≤ visits r (rows word) :=
  (Nat.le_add_right _ _).trans (ageCount_accounting word hr)

def afterZeros : ℕ → List Bool → Option (List Bool)
  | 0, past => some past
  | r + 1, false :: rest => afterZeros r rest
  | _ + 1, _ => none

theorem afterZeros_isSome_of_age {r age : ℕ} {past : List Bool}
    (hr : r ≤ age) (ha : observedAge past = some age) : (afterZeros r past).isSome = true := by
  induction r generalizing age past with
  | zero => rfl
  | succ r ih =>
    cases past with
    | nil => simp [observedAge] at ha
    | cons b rest =>
      cases b
      · cases h : observedAge rest with
        | none => simp [observedAge, h] at ha
        | some a =>
          have he : a + 1 = age := by simpa [observedAge, h] using ha
          exact ih (by omega) h
      · have : age = 0 := by simpa [observedAge, eq_comm] using ha
        omega

private def ageSuffix (r : ℕ) (past : List Bool) : Option (List Bool) :=
  (afterZeros r past).bind fun rest => match rest with
    | true :: p => some p
    | _ => none

private theorem ageSuffix_isSome (r : ℕ) (past : List Bool) :
    (ageSuffix r past).isSome = (observedAge past == some r) := by
  induction r generalizing past with
  | zero =>
    cases past with
    | nil => rfl
    | cons b rest =>
      cases b
      · cases ha : observedAge rest <;> simp [ha, ageSuffix, afterZeros, observedAge, beq_iff_eq]
      · rfl
  | succ r ih =>
    cases past with
    | nil => rfl
    | cons b rest =>
      cases b
      · change (ageSuffix r rest).isSome = ((observedAge rest).map Nat.succ == some (r + 1))
        rw [ih]
        cases observedAge rest <;> simp
      · rfl

theorem zeroRows_eq_filterMap (r : ℕ) (rs : List Row) :
    zeroRows r rs = rs.filterMap (fun row => (afterZeros r row.1).map ((·, row.2))) := by
  induction r generalizing rs with
  | zero => simp [zeroRows, afterZeros]
  | succ r ih =>
    rw [zeroRows, ih, child, List.filterMap_filterMap]
    congr 1
    funext row
    rcases row with ⟨past, bit⟩
    cases past with
    | nil => rfl
    | cons b rest => cases b <;> rfl

private theorem ageRows_eq_filterMap (r : ℕ) (rs : List Row) :
    ageRows r rs = rs.filterMap (fun row => (ageSuffix r row.1).map ((·, row.2))) := by
  rw [ageRows, zeroRows_eq_filterMap, child, List.filterMap_filterMap]
  congr 1
  funext row
  rcases row with ⟨past, bit⟩
  unfold ageSuffix
  cases afterZeros r past with
  | none => rfl
  | some rest =>
    cases rest with
    | nil => rfl
    | cons b rest => cases b <;> rfl

theorem ageRows_length (r : ℕ) (rs : List Row) : (ageRows r rs).length = visits r rs := by
  rw [ageRows_eq_filterMap, visits]
  induction rs with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.countP_cons]
    rw [← ageSuffix_isSome r row.1]
    cases he : ageSuffix r row.1 <;> simp [he, ih]

theorem prescription_of_age {past : List Bool} {s length r : ℕ}
    (h : observedAge past = some r) (hs : s ≤ r) (hr : r < length) :
    renewalPrescription s length past = some (decide (r + 1 = length)) := by
  cases past with
  | nil => simp [observedAge] at h
  | cons head tail => simp [renewalPrescription, h, hs, hr]

theorem gapEvent_pureAgeInterval {s length m h : ℕ} {word : List Bool}
    (he : gapEvent s length m word) (hh : h < length) :
    PureAgeInterval m s (h - s) (rows word)
      (retained (renewalPrescription s length) (rows word)) := by
  intro r hr hr'
  have hlt : r + 1 < length := by omega
  have hb (u : Row) (hu : u ∈ rows word) (ha : observedAge u.1 = some r) :
      (renewalPrescription s length u.1 = some false) ∧ u.2 = false := by
    have hp := prescription_of_age ha hr (by omega : r < length)
    simp only [show r + 1 ≠ length by omega, decide_false] at hp
    have hc := List.all_eq_true.mp he.1 _ hu
    simp only [hp, Option.isNone_some, Bool.false_or, beq_iff_eq,
      Option.some.injEq] at hc
    exact ⟨hp, hc.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro row hrow
    rw [ageRows_eq_filterMap, List.mem_filterMap] at hrow
    obtain ⟨u, hu, hmap⟩ := hrow
    have hs : (ageSuffix r u.1).isSome = true := by
      cases hh' : ageSuffix r u.1 <;> simp_all
    rw [ageSuffix_isSome, beq_iff_eq] at hs
    rcases List.mem_filter.mp hu with ⟨hu, hkeep⟩
    have hp := (hb u hu hs).1
    simp [hp] at hkeep
  · rw [ageRows_length]
    exact he.2.trans (completed_le_visits word (by omega))
  · intro row hrow
    rw [ageRows_eq_filterMap, List.mem_filterMap] at hrow
    obtain ⟨u, hu, hmap⟩ := hrow
    cases he' : ageSuffix r u.1 with
    | none => simp [he'] at hmap
    | some p =>
      have haw := ageSuffix_isSome r u.1
      simp only [he', Option.isSome_some, eq_comm (a := true), beq_iff_eq] at haw
      simp [he'] at hmap
      subst row
      exact (hb u hu haw).2

end InfoTheory.PaperProofs.RenewalCtwRedundancy
