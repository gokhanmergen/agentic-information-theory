import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.DowlingReduction
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EncodedDisjointSum
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Matroid

/-! The Dowling reduction with the entropy-cone target and exact integer arithmetic. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open scoped BigOperators

/-- A simplified geometry carries its rank table and a sparse list of the summands
of the integer basis/flat penalty. -/
abbrev EncodedDowlingMatroid := IneqCode × List IntegerTerm

def encodedPenalty (m : EncodedDowlingMatroid) : IneqCode :=
  compileTerms m.1.1 m.2

theorem prim_encodedPenalty : Primrec encodedPenalty :=
  prim_compileTerms.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

/-- An encoding witness ties the finite tables to an actual connected full-ground-set matroid.
Each basis and selected flat basis may be listed by its bit mask. -/
structure DowlingRankAndPenalty (m : EncodedDowlingMatroid) where
  matroid : Matroid (Fin m.1.arity)
  fullGround : matroid.E = Set.univ
  rankThree : matroidRank matroid Finset.univ = 3
  enoughElements : 2 ≤ m.1.arity
  connected : CircuitConnected matroid
  chooseFlatBasis : Finset (Fin m.1.arity) → Finset (Fin m.1.arity)
  flatBasis : IsFlatBasisSelector matroid chooseFlatBasis
  rankMatches : m.1.vector = matroidRank matroid
  penaltyMatches : (encodedPenalty m).vector = matroidPenalty matroid chooseFlatBasis

def encodedRankAlmostEntropic (m : EncodedDowlingMatroid) : Prop :=
  InAlmostEntropicCone m.1.arity m.1.vector

private theorem zeroCode_shannon : IsShannonCode ((0, []) : IneqCode) := by
  intro g hg
  rw [IneqCode.pairing_vector]
  simp [IneqCode.evaluate, IneqCode.coefficients, IneqCode.atMask, SignedCode.value]

private theorem zeroCode_not_strict : ¬ SIIP ((0, []) : IneqCode) := by
  intro hs
  obtain ⟨g, hg⟩ := slice_nonempty (n := 1) (by decide)
  obtain ⟨ε, hε, h⟩ := (SIIP_iff_strictOn _).1 hs
  have hc := h g hg
  simp [IneqCode.evaluate, IneqCode.coefficients, IneqCode.atMask, SignedCode.value] at hc
  linarith

variable {Word Raw Table : Type*} [Primcodable Word] [Primcodable Raw] [Primcodable Table]

/-- The effective input consists of connected simple rank-three geometry codes after
simplification. A degenerate member instead triggers the fixed zero output. -/
abbrev encodedDowlingTarget {almostEntropic : Table → Prop}
    (encodeMatroid : Table → EncodedDowlingMatroid) (hEncode : Primrec encodeMatroid)
    (hMatroid : ∀ t, DowlingRankAndPenalty (encodeMatroid t))
    (hMembership : ∀ t, almostEntropic t ↔ encodedRankAlmostEntropic (encodeMatroid t)) :
    DowlingPenalties (Code := IneqCode) almostEntropic where
  shannon := IsShannonCode
  strict := SIIP
  weak := IIP
  boundary := OnDualBoundary
  zero := (0, [])
  penalty := fun t => encodedPenalty (encodeMatroid t)
  join := joinCodes
  shift := fun c k => c.shift k false
  prim_penalty := prim_encodedPenalty.comp hEncode
  prim_join := prim_joinCodes
  prim_shift := IneqCode.prim_shift false
  zero_shannon := zeroCode_shannon
  zero_not_strict := zeroCode_not_strict
  penalty_shannon t := by
    let m := hMatroid t
    unfold IsShannonCode
    rw [m.penaltyMatches]
    exact matroidPenalty_shannon m.flatBasis
  penalty_strict t := by
    let m := hMatroid t
    rw [hMembership t, encodedRankAlmostEntropic, m.rankMatches, SIIP, m.penaltyMatches]
    exact (matroidRank_not_almostEntropic_iff_support_pos m.fullGround m.enoughElements
      m.connected m.flatBasis).symm
  join_shannon _ _ := joinCodes_shannon
  join_strict _ _ := joinCodes_strict
  boundary_iff _ := boundary_iff_not_SIIP
  penalty_exists := strict_shift
  shift_mono _ _ _ hc hij hv := shift_mono_of_shannon hc hij hv

/-- The least penalty is the ceiling of the inverse margin. -/
theorem shifted_weak_iff_penalty_bound (c : IneqCode) (hc : SIIP c) (k : ℕ) :
    IIP (c.shift k false) ↔ ⌈1 / support c.vector⌉₊ ≤ k := by
  have hmu : 0 < support c.vector := hc
  have hn : 0 < c.arity := Nat.succ_pos _
  obtain ⟨x, hx, hex, _⟩ := exists_support_eq hn c.vector
  rw [Nat.ceil_le, div_le_iff₀ hmu, IIP_iff_weakOn]
  constructor
  · intro hv
    have h := hv x hx
    change 0 ≤ (c.shift k false).evaluate x at h
    rw [IneqCode.evaluate_shift, ← IneqCode.pairing_vector, ← hex] at h
    simp [hx.2] at h
    linarith
  · intro hk g hg
    have h := mul_le_mul_of_nonneg_left (support_le hn hg (c := c.vector))
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    change 0 ≤ (c.shift k false).evaluate g
    rw [IneqCode.evaluate_shift, ← IneqCode.pairing_vector]
    simp [hg.2]
    linarith

/-- A single computable output map yields all five strict/tight reductions. -/
theorem encoded_dowling_manyOne {wordProblem : Word → Prop}
    (D : DowlingFamilies (Raw := Raw) (Matroid := Table) wordProblem)
    (encodeMatroid : Table → EncodedDowlingMatroid) (hEncode : Primrec encodeMatroid)
    (hMatroid : ∀ t, DowlingRankAndPenalty (encodeMatroid t))
    (hMembership : ∀ t, D.almostEntropic t ↔ encodedRankAlmostEntropic (encodeMatroid t)) :
    ∃ f : Word → IneqCode, Computable f ∧ ∀ w,
      (wordProblem w ↔ SIIP (f w)) ∧ (wordProblem w ↔ SIIPSh (f w)) ∧
      (wordProblem w ↔ UPP (f w)) ∧ (¬ wordProblem w ↔ TightSh (f w)) ∧
      (¬ wordProblem w ↔ OnDualBoundary (f w)) := by
  let T := encodedDowlingTarget encodeMatroid hEncode hMatroid hMembership
  refine ⟨reduceWord D T, computable_reduceWord D T, fun w => ?_⟩
  have h := word_manyOne D T w
  have tight (c : IneqCode) : (IsShannonCode c ∧ ¬ SIIP c) ↔ TightSh c := by
    constructor
    · rintro ⟨hs, hn⟩
      exact (tight_iff_boundary hs).2 ((boundary_iff_not_SIIP hs).2 hn)
    · intro ht
      exact ⟨ht.1, (boundary_iff_not_SIIP ht.1).1 ((tight_iff_boundary ht.1).1 ht)⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (tight _), h.2.2.2.2⟩

theorem encoded_dowling_undecidability {wordProblem : Word → Prop}
    (D : DowlingFamilies (Raw := Raw) (Matroid := Table) wordProblem)
    (encodeMatroid : Table → EncodedDowlingMatroid) (hEncode : Primrec encodeMatroid)
    (hMatroid : ∀ t, DowlingRankAndPenalty (encodeMatroid t))
    (hMembership : ∀ t, D.almostEntropic t ↔ encodedRankAlmostEntropic (encodeMatroid t))
    (hRe : REPred wordProblem) (hUndec : ¬ ComputablePred wordProblem) :
    (¬ CoREPred SIIP) ∧ (¬ CoREPred SIIPSh) ∧ (¬ CoREPred UPP) ∧
      (¬ REPred TightSh) ∧ (¬ REPred OnDualBoundary) := by
  obtain ⟨f, hf, h⟩ := encoded_dowling_manyOne D encodeMatroid hEncode hMatroid hMembership
  have hSource := not_core_of_re_of_not_computable hRe hUndec
  refine ⟨not_core_of_reduction ⟨f, hf, fun w => (h w).1⟩ hSource,
    not_core_of_reduction ⟨f, hf, fun w => (h w).2.1⟩ hSource,
    not_core_of_reduction ⟨f, hf, fun w => (h w).2.2.1⟩ hSource, ?_, ?_⟩
  · exact fun ht => hSource ((re_preimage ht hf).of_eq fun w => (h w).2.2.2.1.symm)
  · exact fun ht => hSource ((re_preimage ht hf).of_eq fun w => (h w).2.2.2.2.symm)

theorem encoded_dowling_no_computable_bound {wordProblem : Word → Prop}
    (D : DowlingFamilies (Raw := Raw) (Matroid := Table) wordProblem)
    (encodeMatroid : Table → EncodedDowlingMatroid) (hEncode : Primrec encodeMatroid)
    (hMatroid : ∀ t, DowlingRankAndPenalty (encodeMatroid t))
    (hMembership : ∀ t, D.almostEntropic t ↔ encodedRankAlmostEntropic (encodeMatroid t))
    (hRe : REPred wordProblem) (hUndec : ¬ ComputablePred wordProblem) (hWeak : CoREPred IIP) :
    ¬ ∃ bound : Table → ℕ, Computable bound ∧ ∀ t, ¬ D.almostEntropic t →
      ⌈1 / support (encodedPenalty (encodeMatroid t)).vector⌉₊ ≤ bound t := by
  let T := encodedDowlingTarget encodeMatroid hEncode hMatroid hMembership
  rintro ⟨bound, hbound, h⟩
  refine not_computable_penalty_bound D T hRe hUndec hWeak ⟨bound, hbound, fun t ht => ?_⟩
  exact ⟨bound t, le_rfl, (shifted_weak_iff_penalty_bound _ ((T.penalty_strict t).2 ht) _).2 (h t ht)⟩


theorem encoded_dowling_no_computable_arity_bound {wordProblem : Word → Prop}
    (D : DowlingFamilies (Raw := Raw) (Matroid := Table) wordProblem)
    (encodeMatroid : Table → EncodedDowlingMatroid) (hEncode : Primrec encodeMatroid)
    (hMatroid : ∀ t, DowlingRankAndPenalty (encodeMatroid t))
    (hMembership : ∀ t, D.almostEntropic t ↔ encodedRankAlmostEntropic (encodeMatroid t))
    (hRe : REPred wordProblem) (hUndec : ¬ ComputablePred wordProblem) (hWeak : CoREPred IIP) :
    ¬ ∃ bound : ℕ → ℕ, Computable bound ∧ ∀ t, ¬ D.almostEntropic t →
      ⌈1 / support (encodedPenalty (encodeMatroid t)).vector⌉₊ ≤ (bound (encodeMatroid t).1.arity) := by
  rintro ⟨bound, hbound, hh⟩
  exact encoded_dowling_no_computable_bound D encodeMatroid hEncode hMatroid hMembership hRe hUndec
    hWeak ⟨_, hbound.comp (IneqCode.prim_arity.to_comp.comp (Computable.fst.comp hEncode.to_comp)), hh⟩

theorem encoded_dowling_not_decidable {wordProblem : Word → Prop}
    (D : DowlingFamilies (Raw := Raw) (Matroid := Table) wordProblem)
    (encodeMatroid : Table → EncodedDowlingMatroid) (hEncode : Primrec encodeMatroid)
    (hMatroid : ∀ t, DowlingRankAndPenalty (encodeMatroid t))
    (hMembership : ∀ t, D.almostEntropic t ↔ encodedRankAlmostEntropic (encodeMatroid t))
    (hRe : REPred wordProblem) (hUndec : ¬ ComputablePred wordProblem) :
    (¬ ComputablePred SIIP) ∧ (¬ ComputablePred SIIPSh) ∧ (¬ ComputablePred UPP) ∧
      (¬ ComputablePred TightSh) ∧ (¬ ComputablePred OnDualBoundary) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    encoded_dowling_undecidability D encodeMatroid hEncode hMatroid hMembership hRe hUndec
  exact ⟨fun h => h₁ h.not.to_re, fun h => h₂ h.not.to_re, fun h => h₃ h.not.to_re,
    fun h => h₄ h.to_re, fun h => h₅ h.to_re⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.shifted_weak_iff_penalty_bound,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.encoded_dowling_manyOne,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.encoded_dowling_undecidability,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.encoded_dowling_no_computable_bound,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.encoded_dowling_no_computable_arity_bound,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.encoded_dowling_not_decidable] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
