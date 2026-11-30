import InfoTheory.Problems.ZeroErrorFeedbackVariableLength
import InfoTheory.Known.Channels

/-!
# Certificate for `InfoTheory.Problems.ZeroErrorFeedbackVariableLength`

The frozen statement asks whether every DMC with `C > 0` and a zero transition admits zero-error
variable-length feedback codes with `E[τ] ≤ log₂ M / C + C₀` for all `M ≥ 2`.

## Certified (about exactly these objects)
* `pathProb_nonneg` — path probabilities are nonnegative.
* `isStopPath_fixed_iff` — for the fixed-length stopping rule `stop t _ = (t = n)`, the
  first-stopping trajectories are exactly those of length `n` (the stopping-time encoding
  behaves as intended).
* `noiseless_isZeroErrorVLFCode`, `noiseless_expectedStopTime` — **regression** on the binary
  noiseless channel (`C = 1`): sending the message bit once is a zero-error VLF code (it
  terminates a.s., has finite `E[τ]`, decodes with zero error) with `E[τ] = 1 = log₂ 2 / C`.
  So `IsZeroErrorVLFCode` is satisfiable and the converse `E[τ] ≥ log₂ M / C` is met with
  equality for `M = 2`.
* `noiseless_hyp` — the binary noiseless channel satisfies both hypotheses of `Statement`
  (`C > 0` and a zero transition), and `noiseless_bound_M2` — the bound of `Statement` holds
  for it at `M = 2` with `C₀ = 0`.

* `no_zeroErrorVLF_of_sameOutputSupport`, `distinguishing_transition_of_zeroErrorVLF` —
  exact decoding for two or more messages requires unequal conditional output supports.
* `stop_false_on_common_symbol`, `survivalMass_ge_pow_of_common_symbol` — a common output
  with probability at least `r > 0` forces survival mass at least `r^t` at every horizon.

## Not certified
* The Wald/Fano converse `E[τ] ≥ log₂ M / C` for general zero-error VLF codes.
* The first-order result (Burnashev 1976) that the zero-error VLF capacity equals `C` when a
  zero transition exists, and any `O(log log M)` overhead achievability.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.ZeroErrorFeedbackVariableLength

open InfoTheory InfoTheory.Known InfoTheory.Problems.ZeroErrorFeedbackVariableLength

theorem pathProb_nonneg {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) {M : ℕ}
    (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α) (m : Fin M) (t : ℕ) (y : Fin t → β) :
    0 ≤ pathProb W enc m t y :=
  Finset.prod_nonneg fun _ _ => W.nonneg _ _

section Supports

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Every input letter gives positive probability to the same set of outputs. -/
def SameOutputSupport (W : DMC α β) : Prop :=
  ∀ x x' y, 0 < W.trans x y ↔ 0 < W.trans x' y

/-- With identical row supports, a path has positive probability for one message
exactly when it has positive probability for another. -/
theorem pathProb_pos_iff_of_sameOutputSupport {W : DMC α β}
    (hW : SameOutputSupport W) {M : ℕ}
    (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
    (m m' : Fin M) (t : ℕ) (y : Fin t → β) :
    0 < pathProb W enc m t y ↔ 0 < pathProb W enc m' t y := by
  have transfer (u v : Fin M) (hp : 0 < pathProb W enc u t y) :
      0 < pathProb W enc v t y := by
    unfold pathProb at hp ⊢
    apply Finset.prod_pos
    intro i hi
    have hne := Finset.prod_ne_zero_iff.mp hp.ne' i hi
    exact (hW _ _ _).mp (lt_of_le_of_ne (W.nonneg _ _) hne.symm)
  exact ⟨transfer m m', transfer m' m⟩

open Classical in
/-- Almost-sure termination supplies a reachable first-stopping transcript for
each message. -/
theorem exists_reachable_stopPath {W : DMC α β} {M : ℕ}
    {enc : ∀ t : ℕ, Fin M → (Fin t → β) → α}
    {stop : ∀ t : ℕ, (Fin t → β) → Bool}
    {dec : ∀ t : ℕ, (Fin t → β) → Fin M}
    (hcode : IsZeroErrorVLFCode W M enc stop dec) (m : Fin M) :
    ∃ (t : ℕ) (y : Fin t → β), IsStopPath stop t y ∧ 0 < pathProb W enc m t y := by
  by_contra! habs
  have hzero (t : ℕ) : (∑ y : Fin t → β,
      if IsStopPath stop t y then pathProb W enc m t y else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with hs
    · exact le_antisymm (habs t y hs) (pathProb_nonneg W enc m t y)
    · rfl
  have hmass := hcode.2.1 m
  simp_rw [hzero, tsum_zero] at hmass
  exact zero_ne_one hmass

/-- The vanishing-error capacity does not enter the support converse. Identical
row supports rule out zero-error variable-length coding for two or more messages. -/
theorem no_zeroErrorVLF_of_sameOutputSupport {W : DMC α β} (hW : SameOutputSupport W)
    {M : ℕ} (hM : 2 ≤ M)
    (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
    (stop : ∀ t : ℕ, (Fin t → β) → Bool)
    (dec : ∀ t : ℕ, (Fin t → β) → Fin M) : ¬ IsZeroErrorVLFCode W M enc stop dec := by
  intro hcode
  let m₀ : Fin M := ⟨0, by omega⟩
  let m₁ : Fin M := ⟨1, by omega⟩
  obtain ⟨t, y, hs, hp⟩ := exists_reachable_stopPath hcode m₀
  have hp₁ := (pathProb_pos_iff_of_sameOutputSupport hW enc m₀ m₁ t y).mp hp
  have he := (hcode.2.2.2 m₀ t y hs hp).symm.trans (hcode.2.2.2 m₁ t y hs hp₁)
  have hv := congrArg Fin.val he
  exact Nat.zero_ne_one hv

/-- A nontrivial zero-error VLF code needs an output possible under one input and
impossible under another. -/
theorem distinguishing_transition_of_zeroErrorVLF {W : DMC α β} {M : ℕ} (hM : 2 ≤ M)
    {enc : ∀ t : ℕ, Fin M → (Fin t → β) → α}
    {stop : ∀ t : ℕ, (Fin t → β) → Bool}
    {dec : ∀ t : ℕ, (Fin t → β) → Fin M}
    (hcode : IsZeroErrorVLFCode W M enc stop dec) :
    ∃ x x' y, 0 < W.trans x y ∧ W.trans x' y = 0 := by
  by_contra! hnone
  have transfer (x x' : α) (y : β) (hp : 0 < W.trans x y) : 0 < W.trans x' y :=
    lt_of_le_of_ne (W.nonneg _ _) (Ne.symm (hnone x x' y hp))
  have hw : SameOutputSupport W := fun x x' y => ⟨transfer x x' y, transfer x' x y⟩
  exact no_zeroErrorVLF_of_sameOutputSupport hw hM enc stop dec hcode

/-- A transcript that repeats an output possible from all inputs can never trigger
a zero-error stop when there are two or more messages. -/
theorem stop_false_on_common_symbol {W : DMC α β} {M : ℕ} (hM : 2 ≤ M)
    {enc : ∀ t : ℕ, Fin M → (Fin t → β) → α}
    {stop : ∀ t : ℕ, (Fin t → β) → Bool}
    {dec : ∀ t : ℕ, (Fin t → β) → Fin M}
    (hcode : IsZeroErrorVLFCode W M enc stop dec) (y : β)
    (hy : ∀ x, 0 < W.trans x y) (t : ℕ) :
    stop t (fun _ => y) = false := by
  classical
  by_contra! hfalse
  have htrue : stop t (fun _ => y) = true := by
    cases h : stop t (fun _ => y) <;> simp_all
  have hex : ∃ n, stop n (fun _ => y) = true := ⟨t, htrue⟩
  let n := Nat.find hex
  have hfirst : IsStopPath stop n (fun _ => y) := by
    refine ⟨Nat.find_spec hex, ?_⟩
    intro s
    have hn : ¬ stop s.1 (fun _ => y) = true := Nat.find_min hex s.isLt
    cases he : stop s.1 (fun _ => y) <;> simp_all
  have hpos (m : Fin M) : 0 < pathProb W enc m n (fun _ => y) :=
    Finset.prod_pos fun i _ => hy (enc i.val m (fun _ => y))
  let m₀ : Fin M := ⟨0, by omega⟩
  let m₁ : Fin M := ⟨1, by omega⟩
  have he := (hcode.2.2.2 m₀ n _ hfirst (hpos m₀)).symm.trans
    (hcode.2.2.2 m₁ n _ hfirst (hpos m₁))
  exact Nat.zero_ne_one (congrArg Fin.val he)

open Classical in
/-- Total probability of length-`t` output paths for which no stop has occurred
at a prefix of length at most `t`. -/
noncomputable def survivalMass {M : ℕ} (W : DMC α β)
    (enc : ∀ s : ℕ, Fin M → (Fin s → β) → α) (m : Fin M)
    (stop : ∀ s : ℕ, (Fin s → β) → Bool) (t : ℕ) : ℝ :=
  ∑ y : Fin t → β,
    if ∀ s : Fin (t + 1), stop s.1
      (fun i => y ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ s.2)⟩) = false
    then pathProb W enc m t y else 0

/-- A common output of probability at least r forces a surviving transcript of
probability at least r^t at every horizon t. -/
theorem survivalMass_ge_pow_of_common_symbol {W : DMC α β} {M : ℕ} (hM : 2 ≤ M)
    {enc : ∀ t : ℕ, Fin M → (Fin t → β) → α}
    {stop : ∀ t : ℕ, (Fin t → β) → Bool}
    {dec : ∀ t : ℕ, (Fin t → β) → Fin M}
    (hcode : IsZeroErrorVLFCode W M enc stop dec) (y : β) {r : ℝ} (hr : 0 < r)
    (hy : ∀ x, r ≤ W.trans x y) (m : Fin M) (t : ℕ) :
    r ^ t ≤ survivalMass W enc m stop t := by
  classical
  let z : Fin t → β := fun _ => y
  have hsurvive (s : Fin (t + 1)) :
      stop s.1 (fun i => z ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ s.2)⟩) = false :=
    stop_false_on_common_symbol hM hcode y (fun x => hr.trans_le (hy x)) s.1
  have hpath : r ^ t ≤ pathProb W enc m t z := by
    calc
      r ^ t = ∏ _ : Fin t, r := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hr.le) (fun i _ => hy (enc i.val m (fun _ => y)))
  unfold survivalMass
  exact hpath.trans (by
    have hsum := Finset.single_le_sum
      (f := fun (z' : Fin t → β) =>
        if ∀ s : Fin (t + 1), stop s.1
          (fun i => z' ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ s.2)⟩) = false
        then pathProb W enc m t z' else 0)
      (fun x _ => by split_ifs; exact pathProb_nonneg W enc m t x; exact le_rfl)
      (a := z) (Finset.mem_univ z)
    simpa only [ite_eq_left hsurvive] using hsum)

/-- A binary symmetric channel with strictly interior crossover probability
has identical full row supports. -/
theorem bsc_sameOutputSupport {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    SameOutputSupport (bsc ε h0.le h1.le) := by
  have hpos (x y : Bool) : 0 < (bsc ε h0.le h1.le).trans x y := by
    simp only [bsc]
    split_ifs <;> linarith
  intro x x' y
  exact iff_of_true (hpos x y) (hpos x' y)

/-- On a binary erasure channel, the all-erasure path contributes at least ε^t
to survival under each message. -/
theorem bec_survivalMass_ge_pow {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {M : ℕ}
    (hM : 2 ≤ M)
    {enc : ∀ t : ℕ, Fin M → (Fin t → Option Bool) → Bool}
    {stop : ∀ t : ℕ, (Fin t → Option Bool) → Bool}
    {dec : ∀ t : ℕ, (Fin t → Option Bool) → Fin M}
    (hcode : IsZeroErrorVLFCode (bec ε h0.le h1) M enc stop dec) (m : Fin M) (t : ℕ) :
    ε ^ t ≤ survivalMass (bec ε h0.le h1) enc m stop t :=
  survivalMass_ge_pow_of_common_symbol hM hcode none h0 (fun _ => le_rfl) m t

end Supports

/-- The fixed-length stopping rule `stop t _ = (t = n)`. -/
def fixedStop {β : Type*} (n : ℕ) : ∀ t : ℕ, (Fin t → β) → Bool := fun t _ => decide (t = n)

theorem isStopPath_fixed_iff {β : Type*} (n t : ℕ) (y : Fin t → β) :
    IsStopPath (fixedStop n) t y ↔ t = n := by
  unfold IsStopPath fixedStop
  constructor
  · rintro ⟨h, -⟩; simpa using h
  · rintro rfl
    refine ⟨by simp, fun s => ?_⟩
    simpa using s.2.ne

/-! ### Regression: the binary noiseless channel -/

/-- Binary noiseless channel. -/
noncomputable abbrev W2 : DMC (Fin 2) (Fin 2) := noiselessChannel (Fin 2)

/-- Encoder: send the message bit (ignoring feedback). -/
def enc2 : ∀ t : ℕ, Fin 2 → (Fin t → Fin 2) → Fin 2 := fun _ m _ => m

/-- Decoder: read the first output symbol. -/
def dec2 : ∀ t : ℕ, (Fin t → Fin 2) → Fin 2 := fun t y => if h : 0 < t then y ⟨0, h⟩ else 0

open Classical in
theorem term_eq (m : Fin 2) (t : ℕ) :
    (∑ y : Fin t → Fin 2,
      if IsStopPath (fixedStop 1) t y then pathProb W2 enc2 m t y else 0) =
      if t = 1 then 1 else 0 := by
  by_cases ht : t = 1
  · subst ht
    simp only [↓reduceIte]
    have : ∀ y : Fin 1 → Fin 2,
        (if IsStopPath (fixedStop 1) 1 y then pathProb W2 enc2 m 1 y else 0) =
          W2.trans m (y 0) := by
      intro y
      simp only [(isStopPath_fixed_iff 1 1 y).2 rfl, ↓reduceIte]
      simp [pathProb, enc2]
    simp only [this]
    rw [← W2.sum_one m]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun y => rfl)
  · simp only [ht, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hn : ¬ IsStopPath (fixedStop 1) t y := fun h => ht ((isStopPath_fixed_iff 1 t y).1 h)
    simp only [hn, ↓reduceIte]

open Classical in
theorem tterm_eq (m : Fin 2) (t : ℕ) :
    (t : ℝ) * (∑ y : Fin t → Fin 2,
      if IsStopPath (fixedStop 1) t y then pathProb W2 enc2 m t y else 0) =
      if t = 1 then 1 else 0 := by
  rw [term_eq]
  split_ifs with h
  · subst h; simp
  · simp

/-- **Regression:** one-shot transmission is a zero-error VLF code on the noiseless channel. -/
theorem noiseless_isZeroErrorVLFCode : IsZeroErrorVLFCode W2 2 enc2 (fixedStop 1) dec2 := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m t y hstop hpos => ?_⟩
  · simp_rw [term_eq]; exact (hasSum_ite_eq 1 (1 : ℝ)).summable
  · simp_rw [term_eq]; exact (hasSum_ite_eq 1 (1 : ℝ)).tsum_eq
  · simp_rw [tterm_eq]; exact (hasSum_ite_eq 1 (1 : ℝ)).summable
  · have ht := (isStopPath_fixed_iff 1 t y).1 hstop
    subst ht
    simp only [pathProb, enc2, Finset.univ_unique, Finset.prod_singleton] at hpos
    have : m = y default := by
      simp only [W2, noiselessChannel] at hpos
      split_ifs at hpos with h
      exacts [h, absurd hpos (lt_irrefl 0)]
    simp [dec2, this]

/-- **Regression:** `E[τ] = 1` for the one-shot code. -/
theorem noiseless_expectedStopTime : expectedStopTime W2 2 enc2 (fixedStop 1) = 1 := by
  unfold expectedStopTime
  simp_rw [tterm_eq, (hasSum_ite_eq 1 (1 : ℝ)).tsum_eq]
  simp

theorem log2_two_nat : log2 ((2 : ℕ) : ℝ) = 1 := by
  unfold log2; push_cast; exact div_self (Real.log_pos one_lt_two).ne'

theorem W2_capacity : W2.capacity = 1 := by
  rw [W2, noiselessChannel_fin_capacity, log2_two_nat]

/-- The binary noiseless channel satisfies the hypotheses of `Statement`. -/
theorem noiseless_hyp : 0 < W2.capacity ∧
    ∃ (x₁ x₂ : Fin 2) (y : Fin 2), 0 < W2.trans x₁ y ∧ W2.trans x₂ y = 0 := by
  refine ⟨by rw [W2_capacity]; norm_num, 0, 1, 0, ?_, ?_⟩ <;> simp [W2, noiselessChannel]

/-- The bound of `Statement` holds for the binary noiseless channel at `M = 2` with `C₀ = 0`. -/
theorem noiseless_bound_M2 :
    ∃ (enc : ∀ t : ℕ, Fin 2 → (Fin t → Fin 2) → Fin 2)
      (stop : ∀ t : ℕ, (Fin t → Fin 2) → Bool) (dec : ∀ t : ℕ, (Fin t → Fin 2) → Fin 2),
      IsZeroErrorVLFCode W2 2 enc stop dec ∧
      expectedStopTime W2 2 enc stop ≤ log2 ((2 : ℕ) : ℝ) / W2.capacity + 0 := by
  refine ⟨enc2, fixedStop 1, dec2, noiseless_isZeroErrorVLFCode, ?_⟩
  rw [noiseless_expectedStopTime, W2_capacity, log2_two_nat]
  norm_num

end InfoTheory.Known.Certificates.ZeroErrorFeedbackVariableLength
