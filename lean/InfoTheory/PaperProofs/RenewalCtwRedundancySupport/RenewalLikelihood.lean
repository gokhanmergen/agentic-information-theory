import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.AgeCounts
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.BlockLaw

/-! Conditional likelihood at a visible renewal under the stationary block law. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped ENNReal

private noncomputable def fromMass (gap : PMF ℕ) : List Bool → ℕ → ℝ≥0∞
  | [], _ => 1
  | false :: _, 0 => 0
  | false :: w, d + 1 => fromMass gap w d
  | true :: w, 0 => ∑' d, gap d * fromMass gap w d
  | true :: _, _ + 1 => 0

/-- The same stationary block law evaluated on a list of bits. -/
noncomputable def wordMass (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤)
    (w : List Bool) : ℝ≥0∞ :=
  ∑' d, forwardDelay gap hμ d * fromMass gap w d

private theorem fromMass_ofFn (gap : PMF ℕ) (n : ℕ) (d : ℕ) (w : Word n) :
    fromMass gap (List.ofFn w) d = renewalFrom gap n d w := by
  classical
  induction n generalizing d with
  | zero =>
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    simp [fromMass, renewalFrom, hw]
  | succ n ih =>
    have hmap (j : ℕ) (b : Bool) :
        ((renewalFrom gap n j).map (Fin.cons b)) w =
          if w 0 = b then renewalFrom gap n j (Fin.tail w) else 0 := by
      rw [PMF.map_apply]
      by_cases hb : w 0 = b
      · rw [if_pos hb, tsum_eq_single (Fin.tail w)]
        · simp [← hb, Fin.cons_self_tail]
        · intro x hx
          apply if_neg
          intro he
          exact hx (by simpa using congrArg Fin.tail he.symm)
      · rw [if_neg hb]
        have he (x : Word n) : w ≠ Fin.cons b x := fun hh => hb (by simpa using congrFun hh 0)
        simp [he]
    rw [List.ofFn_succ, renewalFrom, PMF.bind_apply]
    simp_rw [hmap, mul_ite, mul_zero]
    cases d with
    | zero =>
      cases hbit : w 0 <;> simp [hbit, fromMass, nextDelay, ih, Fin.tail_def]
    | succ d =>
      cases hbit : w 0 <;> simp [hbit, fromMass, nextDelay, PMF.pure_apply, ih, Fin.tail_def]

theorem wordMass_ofFn (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) {n : ℕ} (w : Word n) :
    wordMass gap hμ (List.ofFn w) = renewalBlock gap hμ n w := by
  simp only [wordMass, fromMass_ofFn, renewalBlock, PMF.bind_apply]

@[simp] theorem wordMass_nil (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) :
    wordMass gap hμ [] = 1 := by
  simpa only [wordMass, fromMass, mul_one] using (forwardDelay gap hμ).tsum_coe

private theorem fromMass_snoc_le (gap : PMF ℕ) (w : List Bool) (b : Bool) (d : ℕ) :
    fromMass gap (w ++ [b]) d ≤ fromMass gap w d := by
  induction w generalizing d with
  | nil =>
    cases b <;> cases d <;> simp [fromMass]
  | cons a w ih =>
    cases a <;> cases d <;> simp only [List.cons_append, fromMass]
    · exact le_rfl
    · exact ih _
    · exact tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i) zero_le
    · exact le_rfl

theorem wordMass_snoc_le (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤)
    (w : List Bool) (b : Bool) :
    wordMass gap hμ (w ++ [b]) ≤ wordMass gap hμ w := by
  apply tsum_le_tsum
  exact fun d => mul_le_mul_of_nonneg_left (fromMass_snoc_le gap w b d) zero_le

private noncomputable def freshMass (gap : PMF ℕ) (v : List Bool) : ℝ≥0∞ :=
  ∑' d, gap d * fromMass gap v d

private theorem fromMass_restart (gap : PMF ℕ) (w v : List Bool) (d : ℕ) :
    fromMass gap (w ++ true :: v) d = fromMass gap (w ++ [true]) d * freshMass gap v := by
  induction w generalizing d with
  | nil => cases d <;> simp [fromMass, freshMass]
  | cons b w ih =>
    cases b <;> cases d <;> simp only [List.cons_append, fromMass, zero_mul]
    · exact ih _
    · simp_rw [ih, ← mul_assoc, ENNReal.tsum_mul_right]

private theorem wordMass_restart (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤)
    (w v : List Bool) :
    wordMass gap hμ (w ++ true :: v) = wordMass gap hμ (w ++ [true]) * freshMass gap v := by
  unfold wordMass
  calc
    _ = ∑' d, (forwardDelay gap hμ d * fromMass gap (w ++ [true]) d) * freshMass gap v := by
      apply tsum_congr
      intro d
      rw [fromMass_restart, mul_assoc]
    _ = _ := ENNReal.tsum_mul_right

private theorem fromMass_zeros (gap : PMF ℕ) (r d : ℕ) :
    fromMass gap (List.replicate r false) d = if r ≤ d then 1 else 0 := by
  induction r generalizing d with
  | zero => simp [fromMass]
  | succ r ih =>
    cases d <;> simp [List.replicate_succ, fromMass, ih]

private theorem fromMass_zeros_one (gap : PMF ℕ) (r d : ℕ) :
    fromMass gap (List.replicate r false ++ [true]) d = if d = r then 1 else 0 := by
  induction r generalizing d with
  | zero => cases d <;> simp [fromMass]
  | succ r ih =>
    cases d <;> simp [List.replicate_succ, fromMass, ih]

private theorem freshMass_zeros (gap : PMF ℕ) (r : ℕ) :
    freshMass gap (List.replicate r false) = gapTail gap r := by
  unfold freshMass
  simp only [fromMass_zeros, mul_ite, mul_one, mul_zero]
  have h (f : ℕ → ℝ≥0∞) (k : ℕ) :
      (∑' i : ℕ, if k ≤ i then f i else 0) = ∑' i : ℕ, f (i + k) := by
    induction k generalizing f with
    | zero => simp
    | succ k ih =>
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp only [ite_eq_right (show ¬ k + 1 ≤ 0 by omega), zero_add, Nat.succ_le_succ_iff]
      simpa only [Nat.add_assoc] using ih (fun i => f (i + 1))
  exact h gap r

private theorem freshMass_zeros_one (gap : PMF ℕ) (r : ℕ) :
    freshMass gap (List.replicate r false ++ [true]) = gap r := by
  simp [freshMass, fromMass_zeros_one, mul_ite, mul_one, mul_zero]

theorem wordMass_zeros_one (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (r : ℕ) :
    wordMass gap hμ (List.replicate r false ++ [true]) = forwardDelay gap hμ r := by
  simp [wordMass, fromMass_zeros_one, mul_ite, mul_one, mul_zero]

private theorem observedAge_split {past : List Bool} {a : ℕ} (h : observedAge past = some a) :
    ∃ rest : List Bool, past = List.replicate a false ++ true :: rest := by
  induction past generalizing a with
  | nil => simp [observedAge] at h
  | cons b past ih =>
    cases b
    · cases hh : observedAge past with
      | none => simp [observedAge, hh] at h
      | some r =>
        have he : r + 1 = a := by simpa [observedAge, hh] using h
        obtain ⟨rest, hr⟩ := ih hh
        exact ⟨rest, by rw [← he, List.replicate_succ, hr]; rfl⟩
    · have he : a = 0 := by simpa [observedAge, eq_comm] using h
      exact ⟨past, by simp [he]⟩

/-- The Bernoulli renewal hazard, with zero assigned at ages outside the support. -/
noncomputable def hazard (gap : PMF ℕ) (a : ℕ) : ℝ≥0∞ :=
  if gapTail gap a = 0 then 0 else gap a / gapTail gap a

theorem gapTail_le_one (gap : PMF ℕ) (a : ℕ) : gapTail gap a ≤ 1 := by
  induction a with
  | zero => simp [gapTail_zero]
  | succ a ih =>
    calc
      gapTail gap (a + 1) ≤ gap a + gapTail gap (a + 1) := le_add_self
      _ ≤ 1 := (gapTail_step gap a).symm ▸ ih

theorem hazard_le_one (gap : PMF ℕ) (a : ℕ) : hazard gap a ≤ 1 := by
  unfold hazard
  split
  · exact zero_le
  · rename_i h
    rw [ENNReal.div_le_iff h (ne_top_of_le_ne_top ENNReal.one_ne_top (gapTail_le_one gap a)), one_mul,
      gapTail_step]
    exact le_self_add

private theorem gapTail_mul_hazard (gap : PMF ℕ) (a : ℕ) :
    gapTail gap a * hazard gap a = gap a := by
  unfold hazard
  split
  · rename_i h
    have hh : gap a ≤ gapTail gap a := by rw [gapTail_step]; exact le_self_add
    simpa [h] using (le_antisymm (h ▸ hh) (zero_le : 0 ≤ gap a)).symm
  · rename_i h
    rw [mul_comm, ENNReal.div_mul_cancel h
      (ne_top_of_le_ne_top ENNReal.one_ne_top (gapTail_le_one gap a))]

private theorem gapTail_mul_failure (gap : PMF ℕ) (a : ℕ) :
    gapTail gap a * (1 - hazard gap a) = gapTail gap (a + 1) := by
  rw [ENNReal.mul_sub (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (gapTail_le_one gap a)),
    mul_one, gapTail_mul_hazard]
  nth_rw 1 [gapTail_step]
  rw [ENNReal.add_sub_cancel_left (PMF.apply_ne_top _ _)]

theorem wordMass_snoc_hazard (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤)
    (w : List Bool) {a : ℕ} (ha : observedAge w.reverse = some a) (b : Bool) :
    wordMass gap hμ (w ++ [b]) =
      wordMass gap hμ w * (if b then hazard gap a else 1 - hazard gap a) := by
  obtain ⟨rest, hr⟩ := observedAge_split ha
  have hw : w = rest.reverse ++ true :: List.replicate a false := by
    have he := congrArg List.reverse hr
    simpa [List.reverse_replicate, List.reverse_append, List.reverse_cons, List.append_assoc] using he
  rw [hw, wordMass_restart, freshMass_zeros]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mul_assoc, gapTail_mul_failure]
    simpa [List.append_assoc, List.replicate_add] using
      (wordMass_restart gap hμ rest.reverse (List.replicate (a + 1) false)).trans
        (by rw [freshMass_zeros])
  · rw [ite_eq_left rfl, mul_assoc, gapTail_mul_hazard]
    simpa [List.append_assoc] using
      (wordMass_restart gap hμ rest.reverse (List.replicate a false ++ [true])).trans
        (by rw [freshMass_zeros_one])

end InfoTheory.PaperProofs.RenewalCtwRedundancy
