import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Decisions

/-!
# The effective quantifier reductions

The co-r.e. hypothesis on unrestricted weak validity is the input supplied by the rational
counterexample search (Abo Khamis, Kolaitis, Ngo, Suciu, ICALP 2020, Theorem 7).
The Shannon condition is kept explicit when using the conditional tests on the promised domain.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- A uniform existential query to a fixed oracle predicate. -/
def ExistsOracleQuery (p : α → Prop) (q : β → Prop) : Prop :=
  ∃ query : α × ℕ → β, Computable query ∧ ∀ a, p a ↔ ∃ k, q (query (a, k))

/-- A uniform universal query to a fixed oracle predicate. -/
def ForallOracleQuery (p : α → Prop) (q : β → Prop) : Prop :=
  ∃ query : α × ℕ → β, Computable query ∧ ∀ a, p a ↔ ∀ k, q (query (a, k))

/-- The second existential level of the arithmetical hierarchy. -/
def SigmaTwo (p : α → Prop) : Prop :=
  ∃ r : α × ℕ → Prop, CoREPred r ∧ ∀ a, p a ↔ ∃ k, r (a, k)

/-- The second universal level of the arithmetical hierarchy. -/
def PiTwo (p : α → Prop) : Prop :=
  ∃ r : α × ℕ → Prop, REPred r ∧ ∀ a, p a ↔ ∀ k, r (a, k)

/-- The third universal level of the arithmetical hierarchy. -/
def PiThree (p : α → Prop) : Prop :=
  ∃ r : α × ℕ × ℕ → Prop, CoREPred r ∧ ∀ a, p a ↔ ∀ m, ∃ k, r (a, m, k)

theorem strict_exists_weak_query : ExistsOracleQuery SIIP IIP :=
  ⟨fun x => x.1.shift x.2 false, (IneqCode.prim_shift false).to_comp, strict_shift⟩

theorem weak_forall_strict_query : ForallOracleQuery IIP SIIP :=
  ⟨fun x => x.1.shift (x.2 + 1) true,
    (IneqCode.prim_shift true).to_comp.comp Computable.fst
      (Computable.succ.comp Computable.snd), IIP_iff_every_positive_shift⟩

theorem strict_sigmaTwo (hIIP : CoREPred IIP) : SigmaTwo SIIP := by
  obtain ⟨query, hquery, h⟩ := strict_exists_weak_query
  exact ⟨fun x => IIP (query x), re_preimage hIIP hquery, h⟩

theorem strict_re_of_weak_computable (hIIP : ComputablePred IIP) : REPred SIIP := by
  obtain ⟨query, hquery, h⟩ := strict_exists_weak_query
  exact (re_exists_nat (re_preimage hIIP.to_re hquery)).of_eq fun x => (h x).symm

/-- The conditional upper bound holds uniformly on every effective family with valid antecedent. -/
theorem acii_piThree_of_effective_valid_antecedents {instanceCode : α → ConditionalCode}
    (hInstance : Computable instanceCode) (hP : ∀ a, IIP (instanceCode a).antecedent)
    (hIIP : CoREPred IIP) : PiThree fun a => ACIIConclusion (instanceCode a) := by
  have hquery : Computable (fun x : α × ℕ × ℕ =>
      (instanceCode x.1).combine (x.2.1 + 1) x.2.2) :=
    ConditionalCode.prim_combine.to_comp.comp
      ((hInstance.comp Computable.fst).pair
        ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
          (Computable.snd.comp Computable.snd)))
  exact ⟨_, re_preimage hIIP hquery, fun a =>
    (ACIIConclusion_iff_penalties (instanceCode a) (hP a)).1⟩

/-- If strict validity is r.e., the same penalty map lowers the conditional upper bound. -/
theorem acii_piTwo_of_effective_valid_antecedents {instanceCode : α → ConditionalCode}
    (hInstance : Computable instanceCode) (hP : ∀ a, IIP (instanceCode a).antecedent)
    (hSIIP : REPred SIIP) : PiTwo fun a => ACIIConclusion (instanceCode a) := by
  have hquery : Computable (fun x : (α × ℕ) × ℕ =>
      (instanceCode x.1.1).combine (x.1.2 + 1) x.2) :=
    ConditionalCode.prim_combine.to_comp.comp
      ((hInstance.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.succ.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))
  exact ⟨_, re_exists_nat (re_preimage hSIIP hquery), fun a =>
    (ACIIConclusion_iff_penalties (instanceCode a) (hP a)).2⟩

theorem weak_undecidable_of_conditional_not_piTwo {instanceCode : α → ConditionalCode}
    (hInstance : Computable instanceCode) (hP : ∀ a, IIP (instanceCode a).antecedent)
    (hACII : ¬ PiTwo (fun a => ACIIConclusion (instanceCode a))) : ¬ ComputablePred IIP :=
  fun h => hACII (acii_piTwo_of_effective_valid_antecedents hInstance hP
    (strict_re_of_weak_computable h))

/-- A partial procedure may halt with either answer at zero. Its requirements on the
two nonzero branches are stated separately from the behavior at zero. -/
def OffBoundaryDecision : Prop :=
  ∃ decideSign : IneqCode →. Bool, Partrec decideSign ∧
    (∀ c, SIIP c → true ∈ decideSign c) ∧
    (∀ c, ¬ IIP c → false ∈ decideSign c)

/-- When positive and negative inputs are both r.e., dovetail the two semidecision procedures. -/
theorem offBoundary_of_re_strict_of_core_weak
    (hSIIP : REPred SIIP) (hIIP : CoREPred IIP) : OffBoundaryDecision := by
  have hT : Partrec (fun c => Part.assert (SIIP c) fun _ => Part.some true) := by
    exact (hSIIP.map (Computable.const true).to₂).of_eq fun _ => by
      apply Part.ext
      intro b
      simp
  have hF : Partrec (fun c => Part.assert (¬ IIP c) fun _ => Part.some false) := by
    exact (hIIP.map (Computable.const false).to₂).of_eq fun _ => by
      apply Part.ext
      intro b
      simp
  obtain ⟨procedure, hp, hP⟩ := Partrec.merge hT hF (by
    intro c x hx y hy
    have hS : SIIP c := (Part.mem_assert_iff.mp hx).1
    have hW : IIP c := (IIP_iff_weakOn _).2 (weakOn_of_strictOn ((SIIP_iff_strictOn _).1 hS))
    exact ((Part.mem_assert_iff.mp hy).1 hW).elim)
  refine ⟨procedure, hp, fun c hc => ?_, fun c hc => ?_⟩
  · exact (hP c true).2 (Or.inl (by simp [hc]))
  · exact (hP c false).2 (Or.inr (by simp [hc]))

/-- A positive shift of the support margin survives a large enough integer multiplier. -/
theorem SIIP_exists_strict_negative_shift (c : IneqCode) :
    SIIP c ↔ ∃ k : ℕ, SIIP (c.shift k false) := by
  constructor
  · intro h
    obtain ⟨ε, hε, h⟩ := (SIIP_iff_strictOn _).1 h
    obtain ⟨k, hk⟩ := exists_nat_gt ((2 : ℝ) / ε)
    have hk' := (div_lt_iff₀ hε).mp hk
    refine ⟨k, (SIIP_iff_strictOn _).2 ⟨1, zero_lt_one, fun x hx => ?_⟩⟩
    rw [IneqCode.evaluate_shift]
    have hmul := mul_le_mul_of_nonneg_left (h x hx) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    simp only [Bool.false_eq_true, ite_false, hx.2, mul_one]
    linarith
  · rintro ⟨k, hk⟩
    exact (strict_shift _).2 ⟨k,
      (IIP_iff_weakOn _).2 (weakOn_of_strictOn ((SIIP_iff_strictOn _).1 hk))⟩

/-- A possibly incorrect answer at equality is harmless after subtracting a positive
amount of total entropy. This yields a semidecider without computing a real margin. -/
theorem re_strict_of_offBoundary (hOff : OffBoundaryDecision) : REPred SIIP := by
  obtain ⟨decideSign, hComp, hPos, hNeg⟩ := hOff
  have hTrue : REPred (fun c => true ∈ decideSign c) := by
    have hBranch : Partrec (fun b : Bool => if b then Part.some () else Part.none) :=
      (Partrec.cond Computable.id (Partrec.const' (Part.some ())) Partrec.none).of_eq
        fun b => by cases b <;> rfl
    have hBind := hComp.bind (hBranch.comp Computable.snd).to₂
    exact hBind.dom_re.of_eq fun c => by
      simp only [Part.dom_iff_mem, Part.mem_bind_iff]
      constructor
      · rintro ⟨u, b, hb, hu⟩
        cases b
        · simp at hu
        · exact hb
      · exact fun h => ⟨(), true, h, by simp⟩
  have hShift : REPred fun x : IneqCode × ℕ => true ∈ decideSign (x.1.shift x.2 false) :=
    re_preimage hTrue (IneqCode.prim_shift false).to_comp
  refine (re_exists_nat hShift).of_eq fun c => ?_
  constructor
  · rintro ⟨k, hk⟩
    apply (strict_shift c).2
    refine ⟨k, ?_⟩
    by_contra h
    exact Bool.noConfusion (Part.mem_unique hk (hNeg _ h))
  · intro hc
    obtain ⟨k, hk⟩ := (SIIP_exists_strict_negative_shift c).1 hc
    exact ⟨k, hPos _ hk⟩

theorem re_strict_iff_offBoundary (hIIP : CoREPred IIP) :
    REPred SIIP ↔ OffBoundaryDecision :=
  ⟨fun h => offBoundary_of_re_strict_of_core_weak h hIIP, re_strict_of_offBoundary⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.strict_exists_weak_query,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.weak_forall_strict_query,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.strict_sigmaTwo,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.strict_re_of_weak_computable,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.acii_piThree_of_effective_valid_antecedents,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.acii_piTwo_of_effective_valid_antecedents,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.weak_undecidable_of_conditional_not_piTwo,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.offBoundary_of_re_strict_of_core_weak,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_strict_iff_offBoundary] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
