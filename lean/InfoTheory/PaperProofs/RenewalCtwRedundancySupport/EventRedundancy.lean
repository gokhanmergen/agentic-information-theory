import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.EventBound
import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! KL coarse graining from a renewal gap event. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators ENNReal

/-- The real-valued finite alphabet representation of a PMF. -/
noncomputable def finiteLaw {α : Type*} [Fintype α] (P : PMF α) : ProbDist α where
  pmf x := (P x).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    have h (x : α) : P x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (P.coe_le_one x)
    have he : ∑ x : α, P x = 1 := by simpa only [tsum_fintype] using P.tsum_coe
    rw [← ENNReal.toReal_sum (fun i _ => h i), he, ENNReal.toReal_one]

@[simp] theorem ctwBlock_finiteLaw (n : ℕ) (word : Word n) :
    (finiteLaw (ctwBlock n)).pmf word = ctwWeight (List.ofFn word) := by
  have hp : 0 < ctwWeight (List.ofFn word) := depthWeight_pos _ _
  change (ENNReal.ofReal (ctwWeight (List.ofFn word))).toReal = _
  exact ENNReal.toReal_ofReal hp.le

private theorem binary_event_lower (P Q : ProbDist Bool) (hQ : ∀ b, 0 < Q.pmf b) :
    -P.pmf true * log2 (Q.pmf true) - 1 ≤ klDivergence P Q := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : P.pmf false = 1 - P.pmf true := by
    have h := P.sum_one
    simp only [Fintype.sum_bool] at h
    linarith
  have hQle (b : Bool) : Q.pmf b ≤ 1 := by
    have h := Q.sum_one
    simp only [Fintype.sum_bool] at h
    cases b <;> linarith [Q.nonneg false, Q.nonneg true]
  have hid (b : Bool) :
      (if P.pmf b ≤ 0 then 0 else P.pmf b * log2 (P.pmf b / Q.pmf b)) =
      (P.pmf b * Real.log (P.pmf b) - P.pmf b * Real.log (Q.pmf b)) / Real.log 2 := by
    by_cases hz : P.pmf b = 0
    · simp [hz]
    · have hp' : 0 < P.pmf b := lt_of_le_of_ne (P.nonneg b) (Ne.symm hz)
      rw [ite_eq_right (not_le.mpr hp'), log2, Real.log_div hz (hQ b).ne']
      ring
  simp only [klDivergence, Fintype.sum_bool, hid]
  unfold log2
  apply (le_of_mul_le_mul_right · hlog)
  have hE := Real.binEntropy_le_log_two (p := P.pmf true)
  have hneg : P.pmf false * Real.log (Q.pmf false) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (P.nonneg _) (Real.log_nonpos (hQ _).le (hQle _))
  rw [show (-P.pmf true * (Real.log (Q.pmf true) / Real.log 2) - 1) * Real.log 2 =
      -P.pmf true * Real.log (Q.pmf true) - Real.log 2 by field_simp]
  rw [← add_div, div_mul_cancel₀ _ hlog.ne']
  rw [Real.binEntropy, ← hp] at hE
  simp_rw [Real.log_inv] at hE
  linarith

/-- A rare event under the coding law gives an expected excess-length lower bound. -/
theorem klDivergence_ge_event {α : Type*} [Fintype α] (P Q : ProbDist α) (event : α → Bool)
    (hQ : ∀ x, 0 < Q.pmf x) (hyes : ∃ x, event x = true) (hno : ∃ x, event x = false) :
    -(P.map event).pmf true * log2 ((Q.map event).pmf true) - 1 ≤ klDivergence P Q := by
  have hm (b : Bool) : 0 < (Q.map event).pmf b := by
    obtain ⟨x, hx⟩ : ∃ x, event x = b := by cases b <;> assumption
    exact (hQ x).trans_le (by
      classical
      simp only [ProbDist.map]
      let term (a : α) := @ite ℝ (event a = b) (Classical.propDecidable _) (Q.pmf a) 0
      change Q.pmf x ≤ ∑ a, term a
      calc
        Q.pmf x = term x := by simp [term, hx]
        _ ≤ _ := Finset.single_le_sum (fun a _ => by
          dsimp [term]
          split <;> simp [Q.nonneg]) (Finset.mem_univ x))
  exact (binary_event_lower (P.map event) (Q.map event) hm).trans
    (InfoTheory.Bridge.klDivergence_map_le event P Q fun x hx => ((hQ x).ne' hx).elim)

/-- The event comparison also applies to coding laws with zeros, provided the
source is absolutely continuous and both coding event probabilities are positive. -/
theorem klDivergence_ge_event_of_absCont {α : Type*} [Fintype α] (P Q : ProbDist α)
    (event : α → Bool) (hac : AbsCont P Q) (hQ : ∀ b, 0 < (Q.map event).pmf b) :
    -(P.map event).pmf true * log2 ((Q.map event).pmf true) - 1 ≤ klDivergence P Q :=
  (binary_event_lower (P.map event) (Q.map event) hQ).trans
    (InfoTheory.Bridge.klDivergence_map_le event P Q hac)

private theorem map_gap_event_true {n : ℕ} (P : ProbDist (Word n)) (s length m : ℕ) :
    (P.map (fun word => decide (gapEvent s length m (List.ofFn word)))).pmf true =
      ∑ word : Word n with gapEvent s length m (List.ofFn word), P.pmf word := by
  classical
  simp [ProbDist.map, Finset.sum_filter]

/-- The probability of the gap event under the source supplies a finite redundancy lower bound. -/
theorem ctw_redundancy_ge_gapEvent {n s length m h : ℕ} (P : PMF (Word n))
    (hsh : s ≤ h) (hh : h < length)
    (hyes : ∃ w : Word n, gapEvent s length m (List.ofFn w))
    (hno : ∃ w : Word n, ¬ gapEvent s length m (List.ofFn w)) :
    -(∑ w : Word n with gapEvent s length m (List.ofFn w), (P w).toReal) *
        log2 (max ((1 / ((length - h : ℕ) : ℝ)) ^ m) (pureKT m ^ (h - s))) - 1 ≤
      klDivergence (finiteLaw P) (finiteLaw (ctwBlock n)) := by
  let flag (w : Word n) := decide (gapEvent s length m (List.ofFn w))
  let Q := finiteLaw (ctwBlock n)
  let bound := max ((1 / ((length - h : ℕ) : ℝ)) ^ m) (pureKT m ^ (h - s))
  have hs (w : Word n) : 0 < Q.pmf w := by
    exact (ctwBlock_finiteLaw n w).symm ▸ depthWeight_pos _ _
  have hy : ∃ w, flag w = true := by simpa [flag] using hyes
  have hn : ∃ w, flag w = false := by simpa [flag] using hno
  have hQevent : (Q.map flag).pmf true ≤ bound := by
    rw [show (Q.map flag).pmf true = ∑ w : Word n with gapEvent s length m (List.ofFn w),
      Q.pmf w from map_gap_event_true _ _ _ _]
    simpa only [Q, ctwBlock_finiteLaw] using ctw_gapEvent_bound n s length m h hsh hh
  have hQpos : 0 < (Q.map flag).pmf true := by
    obtain ⟨w, hw⟩ := hyes
    rw [show (Q.map flag).pmf true = ∑ w : Word n with gapEvent s length m (List.ofFn w),
      Q.pmf w from map_gap_event_true _ _ _ _]
    exact (hs w).trans_le (Finset.single_le_sum (fun x _ => Q.nonneg x) (by simp [hw]))
  have hl : log2 ((Q.map flag).pmf true) ≤ log2 bound := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log hQpos hQevent) (Real.log_pos (by norm_num)).le
  have hfinal := klDivergence_ge_event (finiteLaw P) Q flag hs hy hn
  rw [show ((finiteLaw P).map flag).pmf true =
    ∑ w : Word n with gapEvent s length m (List.ofFn w), (P w).toReal from
      map_gap_event_true _ _ _ _] at hfinal
  exact (sub_le_sub_right (mul_le_mul_of_nonpos_left hl
    (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))) _).trans hfinal

set_option maxHeartbeats 500000 in
/-- The two cases give a shallow shared-leaf penalty and a deep pure-leaf penalty. -/
theorem ctw_gapEvent_log_penalty {s length h m : ℕ} (hh : h < length) :
    min ((m : ℝ) * log2 ((length - h : ℕ) : ℝ))
        (((h - s : ℕ) : ℝ) / 2 * log2 ((m : ℝ) + 1)) ≤
      -log2 (max ((1 / ((length - h : ℕ) : ℝ)) ^ m) (pureKT m ^ (h - s))) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < ((length - h : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hh
  have hA : -log2 ((1 / ((length - h : ℕ) : ℝ)) ^ m) =
      (m : ℝ) * log2 ((length - h : ℕ) : ℝ) := by
    rw [log2, log2, Real.log_pow, one_div, Real.log_inv]
    ring
  have hp := pureKT_pos m
  have hB : (((h - s : ℕ) : ℝ) / 2) * log2 ((m : ℝ) + 1) ≤
      -log2 (pureKT m ^ (h - s)) := by
    have hsq := Real.log_le_log (pow_pos hp 2) (pureKT_sq_le m)
    rw [Real.log_pow, one_div, Real.log_inv] at hsq
    norm_num at hsq
    have h' : Real.log ((m : ℝ) + 1) / 2 ≤ -Real.log (pureKT m) := by linarith
    rw [log2, log2, Real.log_pow, ← neg_div]
    apply (le_div_iff₀ hlog).2
    calc
      _ = ((h - s : ℕ) : ℝ) * (Real.log ((m : ℝ) + 1) / 2) := by
        field_simp
      _ ≤ ((h - s : ℕ) : ℝ) * (-Real.log (pureKT m)) :=
        mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
      _ = _ := by ring
  rcases le_total ((1 / ((length - h : ℕ) : ℝ)) ^ m) (pureKT m ^ (h - s)) with h | h
  · rw [max_eq_right h]
    exact (min_le_right _ _).trans hB
  · rw [max_eq_left h, hA]
    exact min_le_left _ _

/-- Explicit finite redundancy bound in terms of the source probability of the gap event. -/
theorem ctw_redundancy_gap_count {n s length m h : ℕ} (P : PMF (Word n))
    (hsh : s ≤ h) (hh : h < length)
    (hyes : ∃ w : Word n, gapEvent s length m (List.ofFn w))
    (hno : ∃ w : Word n, ¬ gapEvent s length m (List.ofFn w)) :
    (∑ w : Word n with gapEvent s length m (List.ofFn w), (P w).toReal) *
        min ((m : ℝ) * log2 ((length - h : ℕ) : ℝ))
          (((h - s : ℕ) : ℝ) / 2 * log2 ((m : ℝ) + 1)) - 1 ≤
      klDivergence (finiteLaw P) (finiteLaw (ctwBlock n)) := by
  have hm := mul_le_mul_of_nonneg_left (ctw_gapEvent_log_penalty (s := s) (m := m) hh)
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg :
      0 ≤ ∑ w : Word n with gapEvent s length m (List.ofFn w), (P w).toReal)
  have he := ctw_redundancy_ge_gapEvent P hsh hh hyes hno
  exact (sub_le_sub_right hm 1).trans (by simpa only [mul_neg, neg_mul] using he)

end InfoTheory.PaperProofs.RenewalCtwRedundancy
