import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.FrozenMachine
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.MarkedGrid
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.SupportApproximation

/-! Uniform consequences of an algorithm for the original frozen validity problem. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability

/-- The output integer is divided by the input denominator and by the precision index. -/
def UniformRationalSupportApproximation : Prop :=
  ∃ approximate : RationalEntropyCode × ℕ → SignedCode, Computable approximate ∧
    ∀ c k, |(approximate (c, k)).value / ((c.2 + 1 : ℕ) : ℝ) -
      (k + 1 : ℕ) * support (((c.2 + 1 : ℕ) : ℝ)⁻¹ • c.1.vector)| < (1 : ℝ)

private theorem support_scale {n : ℕ} (hn : 0 < n) (c : Vector n) {a : ℝ} (ha : 0 ≤ a) :
    support (a • c) = a * support c := by
  obtain ⟨h, hh, he, _⟩ := exists_support_eq hn c
  refine le_antisymm ?_ ((le_support_iff hn).2 fun g hg => ?_)
  · calc
      support (a • c) ≤ pairing (a • c) h := support_le hn hh
      _ = a * support c := by rw [pairing_smul_left, ← he]
  · rw [pairing_smul_left]
    exact mul_le_mul_of_nonneg_left (support_le hn hg) ha

theorem uniform_support_iff_rational :
    UniformSupportApproximation ↔ UniformRationalSupportApproximation := by
  constructor
  · rintro ⟨f, hf, hh⟩
    refine ⟨fun c => f (c.1.1, c.2),
      hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd), ?_⟩
    intro c k
    have hden : (1 : ℝ) ≤ (c.2 + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le c.2)
    have hd : (0 : ℝ) < (c.2 + 1 : ℕ) := zero_lt_one.trans_le hden
    rw [support_scale (Nat.succ_pos _) _ (inv_nonneg.mpr hd.le)]
    have he : ((k + 1 : ℕ) : ℝ) * (((c.2 + 1 : ℕ) : ℝ)⁻¹ * support c.1.vector) =
        (((k + 1 : ℕ) : ℝ) * support c.1.vector) / ((c.2 + 1 : ℕ) : ℝ) := by ring
    rw [he, ← sub_div, abs_div, abs_of_pos hd, div_lt_iff₀ hd, one_mul]
    exact (hh c.1 k).trans_le hden
  · rintro ⟨f, hf, hh⟩
    refine ⟨fun p => f ((p.1, 0), p.2),
      hf.comp ((Computable.fst.pair (Computable.const 0)).pair Computable.snd), ?_⟩
    intro c k
    simpa using hh (c, 0) k

theorem re_strict_iff_core_amem : REPred SIIP ↔ CoREPred AMEM :=
  ⟨fun h => core_amem_of_complete_system (complete_system_of_re_strict h), re_strict_of_core_amem⟩

theorem re_strict_iff_complete_system : REPred SIIP ↔ CompleteRESystem :=
  ⟨complete_system_of_re_strict, fun h => re_strict_of_core_amem (core_amem_of_complete_system h)⟩

/-- Effective equivalence of strict semidecision, rational co-semidecision, an enumerable
complete system, uniform support computation, and off-boundary decision. -/
theorem strict_hierarchy_effective_equivalences (hIIP : CoREPred IIP) :
    (REPred SIIP ↔ CoREPred AMEM) ∧
    (REPred SIIP ↔ CompleteRESystem) ∧
    (REPred SIIP ↔ UniformRationalSupportApproximation) ∧
    (REPred SIIP ↔ OffBoundaryDecision) :=
  ⟨re_strict_iff_core_amem, re_strict_iff_complete_system,
    (re_strict_iff_approximate_support hIIP).trans uniform_support_iff_rational,
    re_strict_iff_offBoundary hIIP⟩

theorem strict_re_of_frozen_statement (h : Statement) : REPred SIIP :=
  strict_re_of_weak_computable (computable_weak_of_frozen_statement h)

/-- Exact weak validity yields a complete enumerable system, uniform support computation,
rational non-membership search, and a partial off-boundary decision procedure. -/
theorem collapse_of_frozen_statement (h : Statement) :
    REPred SIIP ∧ CoREPred AMEM ∧ CompleteRESystem ∧
      UniformSupportApproximation ∧ OffBoundaryDecision := by
  have hWeak := computable_weak_of_frozen_statement h
  have hStrict := strict_re_of_weak_computable hWeak
  have hSystem := complete_system_of_re_strict hStrict
  exact ⟨hStrict, core_amem_of_complete_system hSystem, hSystem,
    approximate_support_of_re_strict hWeak.not.to_re hStrict,
    offBoundary_of_re_strict_of_core_weak hStrict hWeak.not.to_re⟩

theorem frozen_statement_false_of_not_re_strict (h : ¬ REPred SIIP) : ¬ Statement :=
  fun hs => h (strict_re_of_frozen_statement hs)

theorem frozen_statement_false_of_not_core_amem (h : ¬ CoREPred AMEM) : ¬ Statement :=
  fun hs => h (collapse_of_frozen_statement hs).2.1

theorem frozen_statement_false_of_conditional_not_piTwo {α : Type*} [Primcodable α]
    {instanceCode : α → ConditionalCode} (hInstance : Computable instanceCode)
    (hP : ∀ a, IIP (instanceCode a).antecedent)
    (hACII : ¬ PiTwo (fun a => ACIIConclusion (instanceCode a))) : ¬ Statement :=
  fun hs => weak_undecidable_of_conditional_not_piTwo hInstance hP hACII
    (computable_weak_of_frozen_statement hs)

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.uniform_support_iff_rational,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.strict_hierarchy_effective_equivalences,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.collapse_of_frozen_statement,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.frozen_statement_false_of_not_re_strict,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.frozen_statement_false_of_not_core_amem,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.frozen_statement_false_of_conditional_not_piTwo] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
