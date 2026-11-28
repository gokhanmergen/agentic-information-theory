import HLL.MartonGlue
import HLL.Channel
import InfoTheory.Problems.BroadcastChannel
import InfoTheory.Problems.MartonInnerBoundTightness

/-!
# Reduction of the HLL disproof to two closed numerical facts

`not_statements_of_hll_facts` proves

  `HLL40 → HLL42 → ¬ BroadcastChannel.Statement ∧ ¬ MartonInnerBoundTightness.Statement`

where `HLL40` and `HLL42` are HLL's eqs. (40) and (42) about the explicit channel `hllT`
(`HLL/Channel.lean`), stated against the Core information measures:

* `HLL40` — every single-letter Marton law of `T̃` (finite auxiliaries of any size) has HLL
  functional at most `0.3008427` nats;
* `HLL42` — some law of the two-letter channel `T̃^{⊗2}` (finite auxiliaries) has HLL functional
  at least `0.6016855` nats.

HLL print the stronger values `M_{T̃} ≤ 0.30084186609915448` (40) and
`M_{T̃^{⊗2}} ≥ 0.60168561432394163` (42); our Arb re-certification gives
`≤ 0.30084186609915446…` and `≥ 0.60168561432394164…`. The constants used here are deliberately
weaker (slack `8.3e-7` on the one-letter side, `1.1e-7` on the two-letter side, and
`2 · 0.3008427 = 0.6016854 < 0.6016855`), so that a Lean proof of either hypothesis can work at
moderate precision.

All the glue is proved: Marton's coding theorem on `T̃^{⊗2}`
(`Bridge.martonInnerBound_subset_bcCapacityRegion`), blocking `T̃^{⊗2}` codes into `T̃` codes
(`HLL/Blocking.lean`), relabelling the alphabets into the `Fin` types of the frozen statements,
the chain rule, and the closure arguments.

The generic forms `not_statements_of_capacity_gap`, `not_statements_of_kLetter_gap` and
`not_statements_of_law_gap` hold for every finite DMBC.
-/

open scoped BigOperators Topology

namespace InfoTheory.HLL

open InfoTheory InfoTheory.Bridge

section Generic

variable {X Y₁ Y₂ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- The copy of `W` on the `Fin` alphabets used by the frozen statements. -/
noncomputable def finBC (W : BroadcastChannel X Y₁ Y₂) :
    BroadcastChannel (Fin (Fintype.card X)) (Fin (Fintype.card Y₁)) (Fin (Fintype.card Y₂)) :=
  bcRelabel W (Fintype.equivFin X) (Fintype.equivFin Y₁) (Fintype.equivFin Y₂)

/-- A uniform sum-rate bound transfers to the `Fin` copy. -/
theorem martonSumRate_finBC_le (W : BroadcastChannel X Y₁ Y₂) {c : ℝ}
    (H : ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
      martonSumRate W P ≤ c) :
    ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × Fin (Fintype.card X))),
      martonSumRate (finBC W) P ≤ c := by
  intro kW kU kV P'
  have hP' := map_equiv_symm_map P'
    (lawEquiv (Equiv.refl (Fin kW)) (Equiv.refl (Fin kU)) (Equiv.refl (Fin kV))
      (Fintype.equivFin X))
  rw [← hP']
  unfold finBC
  rw [martonSumRate_relabel]
  exact H kW kU kV _

/-- **Generic reduction, capacity form.** If every single-letter Marton law of `W` has sum-rate
    functional at most `c`, and the capacity region of `W` contains a point with `R₁ + R₂ > c`,
    then both frozen statements are false. -/
theorem not_statements_of_capacity_gap (W : BroadcastChannel X Y₁ Y₂) {c : ℝ}
    (H₁ : ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
      martonSumRate W P ≤ c)
    (H₂ : ∃ r ∈ bcCapacityRegion W, c < r.1 + r.2) :
    ¬ InfoTheory.Problems.BroadcastChannel.Statement ∧
      ¬ InfoTheory.Problems.MartonInnerBoundTightness.Statement := by
  obtain ⟨r, hr, hgt⟩ := H₂
  have hr' : r ∈ bcCapacityRegion (finBC W) := bcCapacityRegion_subset_relabel W _ _ _ hr
  have Hfin := martonSumRate_finBC_le W H₁
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · rw [hS _ _ _ (finBC W)] at hr'
    have := sum_le_of_mem_martonInnerBound (finBC W) Hfin r hr'
    linarith
  · have h0 := mem_bcCommonCapacityRegion_of_mem (finBC W) hr'
    rw [hS _ _ _ (finBC W)] at h0
    have := sum_le_of_mem_martonCommonInnerBound (finBC W) Hfin _ h0
    simp only [zero_add] at this
    linarith

/-- **Generic reduction, `k`-letter form.** It suffices that the capacity region of the
    `k`-letter super-channel contains a point with `R₁ + R₂ > k c`. -/
theorem not_statements_of_kLetter_gap [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) {k : ℕ}
    (hk : 1 ≤ k) {c : ℝ}
    (H₁ : ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
      martonSumRate W P ≤ c)
    (H₂ : ∃ r ∈ bcCapacityRegion (bcPow W k), (k : ℝ) * c < r.1 + r.2) :
    ¬ InfoTheory.Problems.BroadcastChannel.Statement ∧
      ¬ InfoTheory.Problems.MartonInnerBoundTightness.Statement := by
  obtain ⟨r, hr, hgt⟩ := H₂
  refine not_statements_of_capacity_gap W H₁ ⟨_, mem_bcCapacityRegion_of_bcPow hk hr, ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← add_div, lt_div_iff₀ hk0]
  linarith

theorem nonempty_of_probDist {α : Type*} [Fintype α] (P : ProbDist α) : Nonempty α := by
  by_contra h
  have h0 : ∑ a : α, P.pmf a = 0 := Finset.sum_eq_zero fun a _ => (h ⟨a⟩).elim
  linarith [P.sum_one]

/-- **Generic reduction, law form.** If every single-letter Marton law of `W` has HLL functional
    at most `c ≥ 0`, and some law of the `k`-letter super-channel (finite auxiliaries in `Type`)
    has HLL functional larger than `k c`, then both frozen statements are false. -/
theorem not_statements_of_law_gap (W : BroadcastChannel X Y₁ Y₂) {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (hc : 0 ≤ c)
    (H₁ : ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
      hllMarton W P ≤ c)
    (H₂ : ∃ (A B C : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C)
      (P : ProbDist (A × B × C × (Fin k → X))), (k : ℝ) * c < hllMarton (bcPow W k) P) :
    ¬ InfoTheory.Problems.BroadcastChannel.Statement ∧
      ¬ InfoTheory.Problems.MartonInnerBoundTightness.Statement := by
  obtain ⟨A, B, C, iA, iB, iC, P, hP⟩ := H₂
  -- the input alphabet is nonempty
  have hne := nonempty_of_probDist P
  have : Nonempty X := ⟨(hne.some.2.2.2) ⟨0, hk⟩⟩
  -- move the auxiliaries to `Fin` types
  set e := lawEquiv (Fintype.equivFin A) (Fintype.equivFin B) (Fintype.equivFin C)
    (Equiv.refl (Fin k → X))
  have hrel := hllMarton_relabel (bcPow W k) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Fintype.equivFin A) (Fintype.equivFin B) (Fintype.equivFin C) P
  rw [bcRelabel_refl] at hrel
  have hS : (k : ℝ) * c < martonSumRate (bcPow W k) (P.map e) := by
    rw [martonSumRate_eq_hllMarton, hrel]; exact hP
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨r, hr, hsum⟩ := exists_mem_martonInnerBound (bcPow W k) (P.map e)
    (le_trans (mul_nonneg hk0 hc) hS.le)
  refine not_statements_of_kLetter_gap W hk
    (fun kW kU kV P => (martonSumRate_eq_hllMarton W P).le.trans (H₁ kW kU kV P))
    ⟨r, martonInnerBound_subset_bcCapacityRegion (bcPow W k) hr, ?_⟩
  rw [hsum]; exact hS

end Generic

/-! ### The HLL instance -/

/-- **HLL eq. (40)** (one-letter bound, slackened), against the Core information measures:
    every single-letter Marton law of `T̃`, with finite auxiliaries of arbitrary size, has
    `M_{T̃}(P) ≤ 0.3008427` nats (HLL print `≤ 0.30084186609915448`). -/
def HLL40 : Prop :=
  ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × (Fin 3 × Fin hllN))),
    Real.log 2 * hllMarton hllT P ≤ 3008427 / 10 ^ 7

/-- **HLL eq. (42)** (two-letter lower bound, slackened), against the Core information measures:
    some law of the two-letter channel `T̃^{⊗2}`, with finite auxiliaries, has
    `M_{T̃^{⊗2}}(P) ≥ 0.6016855` nats (HLL print `≥ 0.60168561432394163`). -/
def HLL42 : Prop :=
  ∃ (A B C : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C)
    (P : ProbDist (A × B × C × (Fin 2 → Fin 3 × Fin hllN))),
    6016855 / 10 ^ 7 ≤ Real.log 2 * hllMarton (bcPow hllT 2) P

/-- **The HLL disproof, reduced to HLL (40) and (42).** If HLL's one-letter bound (40) and
    two-letter bound (42) hold for the explicit channel `T̃`, then Marton's inner bound (with the
    common auxiliary, with or without a common message) is not the capacity region: both frozen
    statements are false. All glue is machine-checked; (40) and (42) are the only hypotheses. -/
theorem not_statements_of_hll_facts (h40 : HLL40) (h42 : HLL42) :
    ¬ InfoTheory.Problems.BroadcastChannel.Statement ∧
      ¬ InfoTheory.Problems.MartonInnerBoundTightness.Statement := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := (3008427 / 10 ^ 7) / Real.log 2 with hc_def
  have hc0 : 0 ≤ c := div_nonneg (by norm_num) hlog.le
  refine not_statements_of_law_gap hllT (k := 2) (by norm_num) hc0 (fun kW kU kV P => ?_) ?_
  · rw [hc_def, le_div_iff₀ hlog, mul_comm]
    exact h40 kW kU kV P
  · obtain ⟨A, B, C, iA, iB, iC, P, hP⟩ := h42
    refine ⟨A, B, C, iA, iB, iC, P, ?_⟩
    rw [hc_def]
    push_cast
    rw [mul_div_assoc', div_lt_iff₀ hlog, mul_comm (hllMarton _ _)]
    calc 2 * (3008427 / 10 ^ 7 : ℝ) < 6016855 / 10 ^ 7 := by norm_num
      _ ≤ Real.log 2 * hllMarton (bcPow hllT 2) P := hP

/-- The `BroadcastChannel` half of `not_statements_of_hll_facts`. -/
theorem not_broadcastChannel_statement_of_hll_facts (h40 : HLL40) (h42 : HLL42) :
    ¬ InfoTheory.Problems.BroadcastChannel.Statement :=
  (not_statements_of_hll_facts h40 h42).1

/-- The `MartonInnerBoundTightness` half of `not_statements_of_hll_facts`. -/
theorem not_martonInnerBoundTightness_statement_of_hll_facts (h40 : HLL40) (h42 : HLL42) :
    ¬ InfoTheory.Problems.MartonInnerBoundTightness.Statement :=
  (not_statements_of_hll_facts h40 h42).2

end InfoTheory.HLL

#print axioms InfoTheory.HLL.not_statements_of_hll_facts
#print axioms InfoTheory.HLL.not_statements_of_law_gap
#print axioms InfoTheory.HLL.not_statements_of_capacity_gap
