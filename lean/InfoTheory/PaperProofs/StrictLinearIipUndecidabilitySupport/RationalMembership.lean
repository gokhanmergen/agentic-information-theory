import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Separation

/-! A complete recursively enumerable family semidecides rational non-membership. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

/-- The second component is the common denominator less one. -/
abbrev RationalEntropyCode := IneqCode × ℕ

/-- The rational almost-entropic membership problem with uniform arity. -/
def AMEM (v : RationalEntropyCode) : Prop :=
  InAlmostEntropicCone v.1.arity (((v.2 + 1 : ℕ) : ℝ)⁻¹ • v.1.vector)

theorem AMEM_iff_numerator (v : RationalEntropyCode) :
    AMEM v ↔ InAlmostEntropicCone v.1.arity v.1.vector := by
  have hp : 0 < ((v.2 + 1 : ℕ) : ℝ) := by positivity
  constructor
  · intro h
    have hs := almostEntropic_smul h hp.le
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at hs
    exact hs
  · exact fun h => almostEntropic_smul h (inv_nonneg.mpr hp.le)

private def mulSigned (a b : SignedCode) : SignedCode :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private theorem value_mulSigned (a b : SignedCode) :
    (mulSigned a b).value = a.value * b.value := by
  simp [mulSigned, SignedCode.value]
  ring

private theorem prim_mulSigned : Primrec₂ mulSigned := by
  let A := SignedCode × SignedCode
  have ha : Primrec (fun p : A => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : A => p.1.2) := Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun p : A => p.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun p : A => p.2.2) := Primrec.snd.comp Primrec.snd
  exact (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc))).to₂

def dotSigned (c v : IneqCode) : SignedCode :=
  (List.range (2 ^ c.arity)).foldr (fun m acc =>
    (mulSigned (c.atMask m) (v.atMask m)).add acc) (0, 0)

theorem prim_dotSigned : Primrec₂ dotSigned := by
  change Primrec (fun x : IneqCode × IneqCode => dotSigned x.1 x.2)
  let A := IneqCode × IneqCode
  have hp : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hr : Primrec (fun x : A => List.range (2 ^ x.1.arity)) :=
    Primrec.list_range.comp (hp.comp (IneqCode.prim_arity.comp Primrec.fst))
  have hc : Primrec (fun z : A × ℕ × SignedCode => z.1.1.atMask z.2.1) :=
    IneqCode.prim_atMask.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hv : Primrec (fun z : A × ℕ × SignedCode => z.1.2.atMask z.2.1) :=
    IneqCode.prim_atMask.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ (fun (x : A) (q : ℕ × SignedCode) =>
      (mulSigned (x.1.atMask q.1) (x.2.atMask q.1)).add q.2) :=
    (SignedCode.prim_add.comp (prim_mulSigned.comp hc hv) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr hr (Primrec.const (0, 0)) hstep

theorem evaluate_dotSigned (c v : IneqCode) (e : c.arity = v.arity) :
    ((dotSigned c v).value : ℝ) =
      c.evaluate (fun S => v.vector (S.map (finCongr e).toEmbedding)) := by
  have hmask (m : Fin (2 ^ c.arity)) :
      v.vector ((maskSubset _ m.1).map (finCongr e).toEmbedding) =
        ((v.atMask m.1).value : ℝ) := by
    have h : (maskSubset c.arity m.1).map (finCongr e).toEmbedding = maskSubset v.arity m.1 := by
      ext i
      simp only [Finset.mem_map, maskSubset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hi
        exact ⟨Fin.cast e.symm i, hi, by simp⟩
    rw [h]
    unfold IneqCode.vector
    let i : Fin (2 ^ v.arity) := Fin.cast (congrArg (2 ^ ·) e) m
    let b : Fin (2 ^ v.arity) ≃ Finset (Fin v.arity) := Equiv.ofBijective _
      (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
        v.arity)
    change (v.coefficients (b.symm (b i)) : ℝ) = _
    rw [b.symm_apply_apply]
    rfl
  have hfold (xs : List ℕ) :
      (xs.foldr (fun m acc => (mulSigned (c.atMask m) (v.atMask m)).add acc) (0, 0)).value =
        (xs.map fun m => (c.atMask m).value * (v.atMask m).value).sum := by
    induction xs with
    | nil => simp [SignedCode.value]
    | cons m xs ih =>
      simp only [List.foldr_cons, SignedCode.value_add, value_mulSigned, ih,
        List.map_cons, List.sum_cons]
  have hRange : (List.finRange (2 ^ c.arity)).map Fin.val = List.range (2 ^ c.arity) := by
    apply List.ext_getElem
    · simp
    · simp
  unfold dotSigned IneqCode.evaluate
  rw [hfold, ← hRange, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, Int.cast_sum]
  exact Finset.sum_congr rfl fun m _ => by
    -- The cast of the integer dot product is taken before multiplying by the decoded coordinate.
    change (((c.atMask m.1).value * (v.atMask m.1).value : ℤ) : ℝ) =
      (c.coefficients m : ℝ) * v.vector ((maskSubset c.arity m.1).map (finCongr e).toEmbedding)
    rw [hmask, Int.cast_mul]
    rfl

private def separates (c v : IneqCode) : Bool :=
  (c.1 == v.1) && decide ((dotSigned c v).1 < (dotSigned c v).2)

private theorem separates_spec (c v : IneqCode) :
    separates c v = true ↔
      ∃ e : c.arity = v.arity,
        c.evaluate (fun S => v.vector (S.map (finCongr e).toEmbedding)) < 0 := by
  constructor
  · intro hs
    obtain ⟨hd, hneg⟩ : (c.1 == v.1) = true ∧
        decide ((dotSigned c v).1 < (dotSigned c v).2) = true := by
      simpa [separates] using hs
    have e : c.arity = v.arity := congrArg (· + 1) (beq_iff_eq.mp hd)
    refine ⟨e, ?_⟩
    rw [← evaluate_dotSigned c v e]
    have hn : (dotSigned c v).1 < (dotSigned c v).2 := of_decide_eq_true hneg
    simp only [SignedCode.value, Int.cast_sub, Int.cast_natCast]
    exact sub_neg.mpr (by exact_mod_cast hn)
  · rintro ⟨e, h⟩
    have he : c.1 = v.1 := by
      change c.1 + 1 = v.1 + 1 at e
      omega
    rw [← evaluate_dotSigned c v e] at h
    simp only [SignedCode.value, Int.cast_sub, Int.cast_natCast, sub_neg] at h
    have h' : (dotSigned c v).1 < (dotSigned c v).2 := by exact_mod_cast h
    simp [separates, he, h']

private theorem prim_separates : Primrec₂ separates := by
  let A := IneqCode × IneqCode
  have hp : Primrec (fun x : A => dotSigned x.1 x.2) := prim_dotSigned
  exact (Primrec.and.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_lt.decide.comp (Primrec.fst.comp hp) (Primrec.snd.comp hp))).to₂

private theorem reindex_almostEntropic {n m : ℕ} (e : n = m) {h : Vector m}
    (hh : InAlmostEntropicCone m h) :
    InAlmostEntropicCone n (fun S => h (S.map (finCongr e).toEmbedding)) := by
  subst m
  simpa using hh

theorem core_amem_of_complete_system (h : CompleteRESystem) : CoREPred AMEM := by
  obtain ⟨C, hC, hvalid, hsep⟩ := h
  obtain ⟨enumerate, henumerate, hspec⟩ := re_iff_stage.1 hC
  let stage (v : RationalEntropyCode) (k : ℕ) : Bool :=
    let c := Denumerable.ofNat IneqCode k.unpair.1
    separates c v.1 && enumerate c k.unpair.2
  have hstage : Computable₂ stage := by
    let A := RationalEntropyCode × ℕ
    have hd : Computable (fun p : A => Denumerable.ofNat IneqCode p.2.unpair.1) :=
      (Computable.ofNat _).comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    exact Primrec.and.to_comp.comp
      (prim_separates.to_comp.comp hd (Computable.fst.comp Computable.fst))
      (henumerate.comp hd (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  refine re_iff_stage.2 ⟨stage, hstage, fun v => ?_⟩
  rw [AMEM_iff_numerator]
  constructor
  · intro hv
    obtain ⟨c, e, hC, hlt⟩ := hsep v.1.arity (Nat.succ_pos _) v.1.vector hv
    obtain ⟨t, ht⟩ := (hspec c).1 hC
    refine ⟨Nat.pair (Encodable.encode c) t, ?_⟩
    have hlt' := (separates_spec c v.1).2 ⟨e, hlt⟩
    simp only [stage, Nat.unpair_pair, Denumerable.ofNat_encode, ht, hlt', Bool.and_self]
  · rintro ⟨k, hk⟩ hV
    let c := Denumerable.ofNat IneqCode k.unpair.1
    have hBoth : separates c v.1 = true ∧ enumerate c k.unpair.2 = true := by
      simpa [stage, c] using hk
    obtain ⟨e, hsep⟩ := (separates_spec c v.1).1 hBoth.1
    have hc := (weak_iff_dual c).1 (hvalid c ((hspec c).2 ⟨_, hBoth.2⟩))
    have hV' := reindex_almostEntropic e hV
    have hnon := hc _ hV'
    rw [IneqCode.pairing_vector] at hnon
    exact hsep.not_ge hnon

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.AMEM_iff_numerator,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.core_amem_of_complete_system] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
