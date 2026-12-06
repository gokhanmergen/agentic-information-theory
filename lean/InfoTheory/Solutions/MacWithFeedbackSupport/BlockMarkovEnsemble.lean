import InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovProtocol

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovProtocol

variable {X₁ X₂ Y Ω : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype Ω]
variable {M₁ M₂ : ℕ}

open Classical in
/-- Ideal probability that at least one of the three local block tests fails. -/
noncomputable def localError (c : BlockMarkovProtocol (Fin M₁) (Fin M₂) X₁ X₂ Y)
    (W : MACChannel X₁ X₂ Y) (B : ℕ) (initial terminal : Fin M₁ × Fin M₂)
    (m₁ : Fin (M₁ ^ B)) (m₂ : Fin (M₂ ^ B)) (i : Fin (B + 1)) : ℝ :=
  let a := withTerminal B terminal.1 m₁
  let b := withTerminal B terminal.2 m₂
  1 - ∑ y ∈ Finset.univ.filter (c.good initial a b i), W.trans (c.idealInput initial a b i) y

/-- If the ensemble controls each ideal local error on average, some deterministic
feedback code meets the sum of these bounds. -/
theorem exists_feedbackCode_of_ensemble (p : ProbDist Ω)
    (book : Ω → BlockMarkovProtocol (Fin M₁) (Fin M₂) X₁ X₂ Y)
    (W : MACChannel X₁ X₂ Y) (B : ℕ) (initial terminal : Fin M₁ × Fin M₂)
    (ε : Fin (B + 1) → ℝ)
    (h : ∀ (m₁ : Fin (M₁ ^ B)) (m₂ : Fin (M₂ ^ B)) i,
      (∑ ω, p.pmf ω * (book ω).localError W B initial terminal m₁ m₂ i) ≤ ε i) :
    ∃ c : FeedbackCode (B + 1) (M₁ ^ B) (M₂ ^ B) X₁ X₂ Y, c.avgError W ≤ ∑ i, ε i := by
  let c ω := (book ω).feedbackCode B initial terminal
  let Z : ℝ := ((M₁ ^ B * M₂ ^ B : ℕ) : ℝ)
  have hM₁ : 0 < M₁ := Nat.zero_lt_of_lt initial.1.isLt
  have hM₂ : 0 < M₂ := Nat.zero_lt_of_lt initial.2.isLt
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hpoint (m₁ : Fin (M₁ ^ B)) (m₂ : Fin (M₂ ^ B)) :
      (∑ ω, p.pmf ω * (c ω).errorAt W m₁ m₂) ≤ ∑ i, ε i := by
    calc
      _ ≤ ∑ ω, p.pmf ω * ∑ i, (book ω).localError W B initial terminal m₁ m₂ i :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          ((book ω).feedbackCode_error_le W B initial terminal m₁ m₂) (p.nonneg ω)
      _ = ∑ i, ∑ ω, p.pmf ω * (book ω).localError W B initial terminal m₁ m₂ i := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun i _ => h m₁ m₂ i
  have havg : (∑ ω, p.pmf ω * (c ω).avgError W) ≤ ∑ i, ε i := by
    let F (ω : Ω) (a : Fin (M₁ ^ B)) (b : Fin (M₂ ^ B)) :=
      p.pmf ω * (c ω).errorAt W a b
    calc
      _ = ∑ ω, (1 / Z) * ∑ a, ∑ b, F ω a b := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        change p.pmf ω * ((1 / Z) * ∑ a, ∑ b, (c ω).errorAt W a b) = _
        simp only [F, ← Finset.mul_sum]
        ring
      _ = (1 / Z) * ∑ a, ∑ b, ∑ ω, F ω a b := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ (1 / Z) * ∑ _ : Fin (M₁ ^ B), ∑ _ : Fin (M₂ ^ B), ∑ i, ε i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ => hpoint a b) (one_div_nonneg.mpr hZ.le)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcard : ((M₁ ^ B : ℕ) : ℝ) * ((M₂ ^ B : ℕ) : ℝ) = Z := by dsimp [Z]; push_cast; rfl
        rw [← mul_assoc ((M₁ ^ B : ℕ) : ℝ), hcard, ← mul_assoc,
          div_eq_mul_inv, one_mul, inv_mul_cancel₀ hZ.ne', one_mul]
  by_contra! hn
  have hpos : ∃ ω, 0 < p.pmf ω := by
    by_contra! hnonpos
    have hz : ∑ ω, p.pmf ω = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (hnonpos ω) (p.nonneg ω)
    rw [p.sum_one] at hz
    norm_num at hz
  obtain ⟨ω, hω⟩ := hpos
  have hlt : (∑ ω, p.pmf ω * ∑ i, ε i) < ∑ ω, p.pmf ω * (c ω).avgError W :=
    Finset.sum_lt_sum (fun η _ => mul_le_mul_of_nonneg_left (hn (c η)).le (p.nonneg η))
      ⟨ω, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn (c ω)) hω⟩
  rw [← Finset.sum_mul, p.sum_one, one_mul] at hlt
  exact (not_lt_of_ge havg) hlt

end InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovProtocol

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.BlockMarkovProtocol.exists_feedbackCode_of_ensemble
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}"
