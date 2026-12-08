import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.IntegerCompiler
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Hierarchy

/-!
# Computing the support margin

Rational thresholds are tested by scaling to an integer table and translating the total-entropy
coefficient. Two strict threshold semideciders can be dovetailed using bounded stage witnesses.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

/-- A total-entropy translation of a scaled objective. -/
abbrev IneqCode.translate (c : IneqCode) (k : ℕ) (z : SignedCode) : IneqCode :=
  compileTerms c.1 ((2 ^ c.arity - 1, z) ::
    (termsOf c).map (fun t => (t.1, t.2.scale k)))

private theorem prim_translate :
    Primrec (fun x : IneqCode × ℕ × SignedCode => x.1.translate x.2.1 x.2.2) := by
  let A := IneqCode × ℕ × SignedCode
  have hp : Primrec (fun n : ℕ => 2 ^ n) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hl : Primrec (fun x : A => 2 ^ x.1.arity - 1) :=
    Primrec.nat_sub.comp (hp.comp (IneqCode.prim_arity.comp Primrec.fst)) (Primrec.const 1)
  have hscaled : Primrec (fun x : A =>
      (termsOf x.1).map (fun t => (t.1, t.2.scale x.2.1))) :=
    Primrec.list_map (prim_termsOf.comp Primrec.fst)
      ((Primrec.fst.comp Primrec.snd).pair (SignedCode.prim_scale.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))).to₂
  exact prim_compileTerms.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.list_cons.comp (hl.pair (Primrec.snd.comp Primrec.snd)) hscaled)

private theorem translate_evaluate (c : IneqCode) (k : ℕ) (z : SignedCode)
    (h : Vector c.arity) :
    (c.translate k z).evaluate h = (k : ℝ) * c.evaluate h + (z.value : ℝ) * h Finset.univ := by
  have hRange : (List.finRange (2 ^ c.arity)).map Fin.val = List.range (2 ^ c.arity) := by
    apply List.ext_getElem
    · simp
    · simp
  unfold IneqCode.translate
  rw [evaluate_compileTerms]
  · simp only [List.map_cons, List.sum_cons, maskSubset_top, List.map_map, termsOf]
    rw [← hRange, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    unfold IneqCode.evaluate
    rw [Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by
      simp [Function.comp_def, IneqCode.coefficients, SignedCode.value_scale, mul_assoc]
  · intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · have := Nat.two_pow_pos c.arity
      change 2 ^ c.arity - 1 < 2 ^ c.arity
      omega
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hs
      exact List.mem_range.mp hm

/-- Exact transformation of the support margin under integer dilation and translation. -/
theorem support_translate (c : IneqCode) (k : ℕ) (z : SignedCode) :
    support (c.translate k z).vector = (k : ℝ) * support c.vector + (z.value : ℝ) := by
  have hn : 0 < c.arity := Nat.succ_pos _
  obtain ⟨x, hx, he, _⟩ := exists_support_eq hn c.vector
  have hform (h) (hh : h ∈ slice c.arity) :
      pairing (c.translate k z).vector h = (k : ℝ) * pairing c.vector h + (z.value : ℝ) := by
    rw [IneqCode.pairing_vector, translate_evaluate, IneqCode.pairing_vector, hh.2, mul_one]
  refine le_antisymm ?_ ((le_support_iff hn).2 fun h hh => ?_)
  · calc
      support (c.translate k z).vector ≤ pairing (c.translate k z).vector x := support_le hn hx
      _ = (k : ℝ) * support c.vector + (z.value : ℝ) := by rw [hform x hx, he]
  · rw [hform h hh]
    gcongr
    exact support_le hn hh

/-- Signed integer endpoints on the grid of step `1 / (k + 1)`. -/
abbrev Threshold := IneqCode × ℕ × SignedCode

def lowerCut (q : Threshold) : Prop :=
  (q.2.2.value : ℝ) < (q.2.1 + 1 : ℕ) * support q.1.vector

def upperCut (q : Threshold) : Prop :=
  (q.2.1 + 1 : ℕ) * support q.1.vector < (q.2.2.value : ℝ)

private def thresholdTranslate (q : Threshold) : IneqCode :=
  q.1.translate (q.2.1 + 1) (q.2.2.2, q.2.2.1)

private theorem computable_thresholdTranslate : Computable thresholdTranslate := by
  have hLeft : Primrec (Prod.fst : Threshold → IneqCode) := Primrec.fst
  have hRight : Primrec (Prod.snd : Threshold → ℕ × SignedCode) := Primrec.snd
  have hNat : Primrec (Prod.fst : ℕ × SignedCode → ℕ) := Primrec.fst
  have hSigned : Primrec (Prod.snd : ℕ × SignedCode → SignedCode) := Primrec.snd
  have hSwap : Primrec (fun z : SignedCode => (z.2, z.1)) :=
    Primrec.snd.pair Primrec.fst
  have hArgs : Primrec (fun q : Threshold => (q.1, q.2.1 + 1, (q.2.2.2, q.2.2.1))) :=
    hLeft.pair ((Primrec.succ.comp (hNat.comp hRight)).pair (hSwap.comp (hSigned.comp hRight)))
  have hc : Primrec thresholdTranslate := prim_translate.comp hArgs
  exact hc.to_comp

private theorem support_thresholdTranslate (q : Threshold) :
    support (thresholdTranslate q).vector =
      (q.2.1 + 1 : ℕ) * support q.1.vector - (q.2.2.value : ℝ) := by
  rw [thresholdTranslate, support_translate]
  simp [SignedCode.value]
  ring

private theorem re_lowerCut (hs : REPred SIIP) : REPred lowerCut :=
  (re_preimage hs computable_thresholdTranslate).of_eq fun q => by
    simp only [SIIP, support_thresholdTranslate, sub_pos, lowerCut]

private theorem re_upperCut (hw : CoREPred IIP) : REPred upperCut :=
  (re_preimage hw computable_thresholdTranslate).of_eq fun q => by
    rw [weak_iff_dual, not_mem_dual_iff_support_neg (Nat.succ_pos _), support_thresholdTranslate]
    exact sub_neg

/-- Uniform rational approximability, including rational objectives by clearing
a common denominator and scaling the requested precision. -/
def UniformSupportApproximation : Prop :=
  ∃ approximate : IneqCode × ℕ → SignedCode, Computable approximate ∧ ∀ c k,
    |(approximate (c, k)).value - (k + 1 : ℕ) * support c.vector| < (1 : ℝ)

private def lowerNeighbor (z : SignedCode) : SignedCode := (z.1, z.2 + 1)

private def upperNeighbor (z : SignedCode) : SignedCode := (z.1 + 1, z.2)

private theorem prim_lowerNeighbor : Primrec lowerNeighbor :=
  Primrec.fst.pair (Primrec.succ.comp Primrec.snd)

private theorem prim_upperNeighbor : Primrec upperNeighbor :=
  (Primrec.succ.comp Primrec.fst).pair Primrec.snd

private theorem signNeighbors (z : SignedCode) :
    ((lowerNeighbor z).value : ℝ) = (z.value : ℝ) - 1 ∧
      ((upperNeighbor z).value : ℝ) = (z.value : ℝ) + 1 := by
  simp only [lowerNeighbor, upperNeighbor, SignedCode.value, Int.cast_sub, Int.cast_natCast,
    Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
  constructor <;> ring

theorem approximate_support_of_re_strict (hIIP : CoREPred IIP) (hSIIP : REPred SIIP) :
    UniformSupportApproximation := by
  obtain ⟨lo, hl, hlo⟩ := re_iff_stage.1 (re_lowerCut hSIIP)
  obtain ⟨hi, hh, hhi⟩ := re_iff_stage.1 (re_upperCut hIIP)
  let A := IneqCode × ℕ
  let search (a : A) (n : ℕ) : Bool :=
    lo (a.1, a.2, lowerNeighbor n.unpair.1.unpair) n.unpair.2.unpair.1 &&
      hi (a.1, a.2, upperNeighbor n.unpair.1.unpair) n.unpair.2.unpair.2
  have hsearch : Computable₂ search := by
    let B := A × ℕ
    have hA : Computable (fun p : B => p.1) := Computable.fst
    have hsplit : Computable (fun p : B => p.2.unpair) := Computable.unpair.comp Computable.snd
    have hz := Computable.unpair.comp (Computable.fst.comp hsplit)
    have ht := Computable.unpair.comp (Computable.snd.comp hsplit)
    have hThres {f : SignedCode → SignedCode} (hf : Computable f) :
        Computable (fun p : B => (p.1.1, p.1.2, f p.2.unpair.1.unpair)) :=
      (Computable.fst.comp hA).pair ((Computable.snd.comp hA).pair (hf.comp hz))
    exact Primrec.and.to_comp.comp
      (hl.comp (hThres prim_lowerNeighbor.to_comp) (Computable.fst.comp ht))
      (hh.comp (hThres prim_upperNeighbor.to_comp) (Computable.snd.comp ht))
  have hExists (a : A) : ∃ n, search a n = true := by
    let x : ℝ := (a.2 + 1 : ℕ) * support a.1.vector
    let i : ℤ := ⌊x⌋
    let z : SignedCode := (i.toNat, (-i).toNat)
    have hz : z.value = i := by
      simp [z, SignedCode.value]
    have hlo' : lowerCut (a.1, a.2, lowerNeighbor z) := by
      change ((lowerNeighbor z).value : ℝ) < x
      rw [(signNeighbors z).1, hz]
      linarith [Int.floor_le x]
    have hhi' : upperCut (a.1, a.2, upperNeighbor z) := by
      change x < ((upperNeighbor z).value : ℝ)
      rw [(signNeighbors z).2, hz]
      exact Int.lt_floor_add_one x
    obtain ⟨l, hl'⟩ := (hlo _).1 hlo'
    obtain ⟨u, hu'⟩ := (hhi _).1 hhi'
    exact ⟨Nat.pair (Nat.pair z.1 z.2) (Nat.pair l u), by simp [search, hl', hu']⟩
  have hfind : Computable (fun a => Nat.find (hExists a)) := by
    apply Computable.find _ hExists
    exact (Primrec.beq.to_comp.comp hsearch (Computable.const true)).computablePred
  refine ⟨fun a => (Nat.find (hExists a)).unpair.1.unpair,
    Computable.unpair.comp (Computable.fst.comp (Computable.unpair.comp hfind)), ?_⟩
  intro c k
  let n := Nat.find (hExists (c, k))
  have htest : search (c, k) n = true := Nat.find_spec (hExists (c, k))
  obtain ⟨htl, htu⟩ :
      lo (c, k, lowerNeighbor n.unpair.1.unpair) n.unpair.2.unpair.1 = true ∧
      hi (c, k, upperNeighbor n.unpair.1.unpair) n.unpair.2.unpair.2 = true := by
    simpa [search] using htest
  have hL := (hlo _).2 ⟨_, htl⟩
  have hU := (hhi _).2 ⟨_, htu⟩
  dsimp [lowerCut, upperCut] at hL hU
  rw [(signNeighbors _).1] at hL
  rw [(signNeighbors _).2] at hU
  change |(SignedCode.value n.unpair.1.unpair : ℝ) - (k + 1 : ℕ) * support c.vector| < 1
  rw [abs_lt]
  constructor <;> linarith

theorem re_strict_of_approximate_support (h : UniformSupportApproximation) : REPred SIIP := by
  obtain ⟨f, hf, happ⟩ := h
  let stage (c : IneqCode) (k : ℕ) := decide ((f (c, k)).2 + 1 < (f (c, k)).1)
  have hStage : Computable₂ stage :=
    Primrec.nat_lt.decide.to_comp.comp
      (Computable.succ.comp (Computable.snd.comp hf))
      (Computable.fst.comp hf)
  refine re_iff_stage.2 ⟨stage, hStage, fun c => ?_⟩
  have htest (k : ℕ) : stage c k = true ↔ 1 < ((f (c, k)).value : ℝ) := by
    simp only [stage, decide_eq_true_eq, SignedCode.value, Int.cast_sub, Int.cast_natCast]
    exact_mod_cast (show (f (c, k)).2 + 1 < (f (c, k)).1 ↔
      (1 : ℤ) < ((f (c, k)).1 : ℤ) - ((f (c, k)).2 : ℤ) by omega)
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / support c.vector)
    have ha := (div_lt_iff₀ hs).1 hk
    have ha' := mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast (Nat.le_succ k)) hs.le
    refine ⟨k, (htest k).2 ?_⟩
    have hval := (abs_lt.mp (happ c k)).1
    linarith
  · rintro ⟨k, hk⟩
    have hp := (htest k).1 hk
    have hval := (abs_lt.mp (happ c k)).2
    have hmul : 0 < ((k + 1 : ℕ) : ℝ) * support c.vector := by linarith
    exact pos_of_mul_pos_right hmul (by positivity)

theorem re_strict_iff_approximate_support (hIIP : CoREPred IIP) :
    REPred SIIP ↔ UniformSupportApproximation :=
  ⟨approximate_support_of_re_strict hIIP, re_strict_of_approximate_support⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.support_translate,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.re_strict_iff_approximate_support] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
