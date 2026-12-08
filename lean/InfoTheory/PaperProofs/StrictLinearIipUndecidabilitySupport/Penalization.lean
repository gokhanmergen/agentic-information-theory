import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Lean.Util.CollectAxioms

/-!
# Penalization on a compact slice

The compactness argument for conditional inequalities uses only continuity and validity of
the antecedent. The threshold arguments also apply to the signed entropy support problem.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Set

/-- Uniform weak validity on a slice. -/
def WeakOn {α : Type*} (K : Set α) (f : α → ℝ) : Prop :=
  ∀ x ∈ K, 0 ≤ f x

/-- Uniform strict validity on a slice. -/
def StrictOn {α : Type*} (K : Set α) (f : α → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε ≤ f x

theorem weakOn_of_strictOn {α : Type*} {K : Set α} {f : α → ℝ}
    (hf : StrictOn K f) : WeakOn K f := by
  obtain ⟨ε, hε, hf⟩ := hf
  exact fun x hx => hε.le.trans (hf x hx)

/-- A positive margin is equivalent to the existence of an integer penalty. -/
theorem strictOn_iff_exists_penalty {α : Type*} {K : Set α} (hK : K.Nonempty) (f : α → ℝ) :
    StrictOn K f ↔ ∃ k : ℕ, WeakOn K (fun x => (k : ℝ) * f x - 1) := by
  constructor
  · rintro ⟨ε, hε, hf⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨k, fun x hx => ?_⟩
    have hk' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    have hh := mul_le_mul_of_nonneg_left (hf x hx) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith
  · rintro ⟨k, hk⟩
    have hk0 : (0 : ℝ) < k := by
      by_contra! he
      obtain ⟨x, hx⟩ := hK
      have hkz : (k : ℝ) = 0 := le_antisymm he (Nat.cast_nonneg k)
      have hh := hk x hx
      change 0 ≤ (k : ℝ) * f x - 1 at hh
      rw [hkz, zero_mul] at hh
      norm_num at hh
    refine ⟨1 / (k : ℝ), div_pos zero_lt_one hk0, fun x hx => ?_⟩
    rw [div_le_iff₀ hk0]
    have hh := hk x hx
    linarith [mul_comm (f x) (k : ℝ)]

private theorem nonneg_of_all_nat_mul_add_one {a : ℝ}
    (h : ∀ k : ℕ, 0 < k → 0 ≤ (k : ℝ) * a + 1) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / -a)
  have hk' : 1 < (k : ℝ) * -a := (div_lt_iff₀ (neg_pos.mpr ha)).mp hk
  have hkp : (0 : ℝ) < k := (div_pos zero_lt_one (neg_pos.mpr ha)).trans hk
  have hh := h k (by exact_mod_cast hkp)
  linarith only [hk', hh, mul_neg (k : ℝ) a]

/-- Weak validity is the universal test of strict validity after a positive shift. -/
theorem weakOn_iff_forall_shift {α : Type*} (K : Set α) (f : α → ℝ) :
    WeakOn K f ↔ ∀ k : ℕ, 0 < k → StrictOn K (fun x => (k : ℝ) * f x + 1) := by
  constructor
  · intro hf k _
    refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    have hp : 0 ≤ (k : ℝ) * f x := mul_nonneg (Nat.cast_nonneg k) (hf x hx)
    linarith
  · intro hf x hx
    exact nonneg_of_all_nat_mul_add_one fun k hk => weakOn_of_strictOn (hf k hk) x hx

/-- The slackened penalty characterization of a conditional inequality on a compact slice. -/
theorem conditionalOn_iff_penalty {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (P Q : α → ℝ)
    (hP : Continuous P) (hQ : Continuous Q) (hPn : WeakOn K P) :
    ((∀ x ∈ K, P x = 0 → 0 ≤ Q x) ↔
      ∀ m : ℕ, 0 < m → ∃ k : ℕ,
        WeakOn K (fun x => (m : ℝ) * Q x + (k : ℝ) * P x + 1)) ∧
    ((∀ x ∈ K, P x = 0 → 0 ≤ Q x) ↔
      ∀ m : ℕ, 0 < m → ∃ k : ℕ,
        StrictOn K (fun x => (m : ℝ) * Q x + (k : ℝ) * P x + 1)) := by
  have forward (h : ∀ x ∈ K, P x = 0 → 0 ≤ Q x) (m : ℕ) (hm : 0 < m) :
      ∃ k : ℕ, StrictOn K (fun x => (m : ℝ) * Q x + (k : ℝ) * P x + 1) := by
    let S := K ∩ {x | (m : ℝ) * Q x + 1 / 2 ≤ 0}
    have hCont : Continuous (fun x => (m : ℝ) * Q x + 1 / 2) := by fun_prop
    have hSc : IsCompact S := hK.inter_right (isClosed_le hCont continuous_const)
    by_cases hSn : S.Nonempty
    · obtain ⟨z, hz, hzmin⟩ := hSc.exists_isMinOn hSn hP.continuousOn
      have hzP : 0 < P z := by
        apply lt_of_le_of_ne (hPn z hz.1)
        intro heq
        have hmul := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (h z hz.1 heq.symm)
        have hzneg : (m : ℝ) * Q z + 1 / 2 ≤ 0 := hz.2
        linarith
      obtain ⟨y, hy, hymin⟩ := hK.exists_isMinOn ⟨z, hz.1⟩ hCont.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_gt (-( (m : ℝ) * Q y + 1 / 2) / P z)
      have hk' : -((m : ℝ) * Q y + 1 / 2) < (k : ℝ) * P z := (div_lt_iff₀ hzP).mp hk
      refine ⟨k, 1 / 2, by norm_num, fun x hx => ?_⟩
      by_cases hxS : x ∈ S
      · have hxy := hymin hx
        have hPzx : P z ≤ P x := hzmin hxS
        have hmul := mul_le_mul_of_nonneg_left hPzx (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
        dsimp at hxy
        linarith
      · have hq : 0 < (m : ℝ) * Q x + 1 / 2 :=
          lt_of_not_ge fun hneg => hxS ⟨hx, hneg⟩
        have hp := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (hPn x hx)
        linarith
    · refine ⟨0, 1 / 2, by norm_num, fun x hx => ?_⟩
      have hq : 0 < (m : ℝ) * Q x + 1 / 2 :=
        lt_of_not_ge fun hneg => hSn ⟨x, hx, hneg⟩
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith
  have backward (h : ∀ m : ℕ, 0 < m → ∃ k : ℕ,
        WeakOn K (fun x => (m : ℝ) * Q x + (k : ℝ) * P x + 1)) :
      ∀ x ∈ K, P x = 0 → 0 ≤ Q x := by
    intro x hx hPx
    apply nonneg_of_all_nat_mul_add_one
    intro m hm
    obtain ⟨k, hk⟩ := h m hm
    simpa [hPx] using hk x hx
  refine ⟨⟨fun h m hm => ?_, backward⟩, ⟨forward, fun h => backward ?_⟩⟩
  · obtain ⟨k, hk⟩ := forward h m hm
    exact ⟨k, weakOn_of_strictOn hk⟩
  · intro m hm
    obtain ⟨k, hk⟩ := h m hm
    exact ⟨k, weakOn_of_strictOn hk⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.weakOn_of_strictOn,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.strictOn_iff_exists_penalty,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.weakOn_iff_forall_shift,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.conditionalOn_iff_penalty] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
