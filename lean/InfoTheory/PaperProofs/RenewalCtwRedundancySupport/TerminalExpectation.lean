import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CombLikelihood

/-! Expected terminal ones, using only the stationary suffix marginal. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open scoped BigOperators ENNReal

private theorem afterZeros_isSome_iff {K : ℕ} {w : List Bool} :
    (afterZeros K w).isSome = true ↔ ∃ v, w = List.replicate K false ++ v := by
  induction K generalizing w with
  | zero => simp [afterZeros]
  | succ K ih =>
    cases w with
    | nil => simp [afterZeros, List.replicate_succ]
    | cons b w => cases b <;> simp [afterZeros, List.replicate_succ, ih]

private def terminalEnding (K : ℕ) (w : List Bool) : Bool :=
  match w.reverse with
  | true :: rest => (afterZeros K rest).isSome
  | _ => false

private theorem terminalEnding_iff {K : ℕ} {w : List Bool} :
    terminalEnding K w = true ↔ ∃ v, w = v ++ (List.replicate K false ++ [true]) := by
  constructor
  · intro h
    cases hw : w.reverse with
    | nil => simp [terminalEnding, hw] at h
    | cons b u =>
      cases b
      · simp [terminalEnding, hw] at h
      · obtain ⟨v, hv⟩ := afterZeros_isSome_iff.mp (by simpa [terminalEnding, hw] using h)
        exact ⟨v.reverse, by
          simpa [hv, List.reverse_cons, List.reverse_append, List.append_assoc] using
            congrArg List.reverse hw⟩
  · rintro ⟨v, rfl⟩
    simp only [terminalEnding, List.reverse_append, List.reverse_singleton,
      List.reverse_replicate, List.singleton_append]
    exact afterZeros_isSome_iff.mpr ⟨v.reverse, rfl⟩

private def suffixWord (n : ℕ) : (m : ℕ) → Word (n + m) → Word n
  | 0, w => w
  | m + 1, w => suffixWord n m (Fin.tail w)

private theorem ofFn_suffixWord (n m : ℕ) (w : Word (n + m)) :
    List.ofFn (suffixWord n m w) = (List.ofFn w).drop m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [suffixWord, ih, List.ofFn_succ, List.drop_succ_cons]
    rfl

private theorem renewalBlock_suffixWord (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (n m : ℕ) :
    (renewalBlock gap hμ (n + m)).map (suffixWord n m) = renewalBlock gap hμ n := by
  induction m with
  | zero => exact PMF.map_id _
  | succ m ih =>
    change (renewalBlock gap hμ (n + m + 1)).map (suffixWord n m ∘ Fin.tail) = _
    rw [← PMF.map_comp, renewalBlock_tail, ih]

private theorem sum_pmf_map {α γ : Type*} [Fintype α] [Fintype γ]
    (P : PMF α) (f : α → γ) (g : γ → ℝ) :
    ∑ x : α, (P x).toReal * g (f x) = ∑ y : γ, (P.map f y).toReal * g y := by
  classical
  have hh (y : γ) : (P.map f y).toReal = ∑ x : α, if y = f x then (P x).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum
      (f := fun x => if y = f x then P x else 0) (fun x _ => by split <;> simp [PMF.apply_ne_top])]
    simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  simp_rw [hh, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem terminalEnding_mass_le (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (K n : ℕ) :
    (∑ w : Word n, (renewalBlock gap hμ n w).toReal *
       (if terminalEnding K (List.ofFn w) then 1 else 0)) ≤ (forwardDelay gap hμ K).toReal := by
  classical
  by_cases hn : K + 1 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hz' (l : List Bool) (k : ℕ) (h : l.length = k) :
        ∃ z : Word k, List.ofFn z = l := by
      subst k
      exact ⟨l.get, List.ofFn_get l⟩
    obtain ⟨z, hz⟩ := hz' (List.replicate K false ++ [true]) (K + 1) (by simp)
    have he (w : Word (K + 1 + m)) :
        terminalEnding K (List.ofFn w) = true ↔ suffixWord (K + 1) m w = z := by
      rw [terminalEnding_iff]
      have hpattern : (List.replicate K false ++ [true]).length = K + 1 := by simp
      constructor
      · rintro ⟨v, hv⟩
        have hvlen : v.length = m := by
          have h := congrArg List.length hv
          simp only [List.length_ofFn, List.length_append, hpattern] at h
          omega
        apply List.ofFn_injective
        rw [ofFn_suffixWord, hz, hv, ← hvlen]
        simp
      · intro h
        refine ⟨(List.ofFn w).take m, ?_⟩
        rw [← hz, ← h, ofFn_suffixWord, List.take_append_drop]
    calc
      _ = ∑ w : Word (K + 1 + m), (renewalBlock gap hμ _ w).toReal *
          (if suffixWord (K + 1) m w = z then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro w _
        simp [he]
      _ = ∑ y : Word (K + 1), (renewalBlock gap hμ _ y).toReal * (if y = z then 1 else 0) := by
        rw [sum_pmf_map (renewalBlock gap hμ _) (suffixWord _ _) (fun y => if y = z then 1 else 0),
          renewalBlock_suffixWord]
      _ = (forwardDelay gap hμ K).toReal := by
        rw [show (∑ y : Word (K + 1), (renewalBlock gap hμ _ y).toReal *
            (if y = z then 1 else 0)) = (renewalBlock gap hμ _ z).toReal by simp [mul_ite]]
        rw [← wordMass_ofFn, hz, wordMass_zeros_one]
      _ ≤ _ := le_rfl
  · have he (w : Word n) : terminalEnding K (List.ofFn w) = false := by
      apply Bool.eq_false_of_not_eq_true
      rw [terminalEnding_iff]
      rintro ⟨v, hv⟩
      have he := congrArg List.length hv
      simp at he
      omega
    simpa only [he, Bool.false_eq_true, ite_false, mul_zero, Finset.sum_const_zero]
      using (ENNReal.toReal_nonneg (a := forwardDelay gap hμ K))

/-- At each time the terminal-one probability is bounded by the equilibrium
probability of a delay of exactly the cutoff. -/
theorem renewal_terminalHits_expectation (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) (K n : ℕ) :
    ∑ w : Word n, (renewalBlock gap hμ n w).toReal * (terminalHits K (List.ofFn w) : ℝ) ≤
      (n : ℝ) * (forwardDelay gap hμ K).toReal := by
  induction n with
  | zero => simp [terminalHits, rows, rowsFrom]
  | succ n ih =>
    have hh (w : Word (n + 1)) :
        terminalHits K (List.ofFn w) = terminalHits K (List.ofFn (Fin.init w)) +
          (if terminalEnding K (List.ofFn w) then 1 else 0) := by
      rw [← Fin.snoc_init_self w, ofFn_snoc, terminalHits_snoc, Fin.init_snoc]
      cases w (Fin.last n) <;> simp [terminalEnding, List.reverse_append]
    simp_rw [hh, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [sum_pmf_map (renewalBlock gap hμ _) Fin.init (fun x => (terminalHits K (List.ofFn x) : ℝ)),
      renewalBlock_init]
    have h := terminalEnding_mass_le gap hμ K (n + 1)
    have hm := add_le_add ih h
    simp only [Nat.cast_succ, add_mul, one_mul]
    simpa only [Nat.cast_ite, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add] using hm

end InfoTheory.PaperProofs.RenewalCtwRedundancy
