import InfoTheory.Core

open scoped BigOperators

namespace InfoTheory.Problems.FourSourceEntropyCharacterization

/-! ### Four-source entropy characterization problem (Csiszár–Körner 1981, Ch. 3 §§1, 3) -/

/-- `n`-fold i.i.d. product distribution `P^{⊗ n}` on `Fin n → α`. -/
def prodDist {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ) : ProbDist (Fin n → α) where
  pmf := fun z => ∏ i : Fin n, P.pmf (z i)
  nonneg := fun z => Finset.prod_nonneg (fun i _ => P.nonneg (z i))
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun _ _ => P.sum_one)

/-- Normalized 4-tuple of conditional entropies
    `(H(Xⁿ | f(Xⁿ))/n, H(Y₁ⁿ | f(Xⁿ))/n, H(Y₂ⁿ | f(Xⁿ))/n, H(Y₃ⁿ | f(Xⁿ))/n)`
    induced by an i.i.d. 4-component discrete memoryless source `P` at blocklength `n` and
    deterministic encoding `f : (Fin n → X) → Fin K`. -/
noncomputable def fourSourceEntropyTuple {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (P : ProbDist (X × Y₁ × Y₂ × Y₃)) (n K : ℕ) (f : (Fin n → X) → Fin K) :
    ℝ × ℝ × ℝ × ℝ :=
  let Pn := prodDist P n
  let hX  := condEntropy (Pn.map (fun z => (fun i => (z i).1,     f (fun i => (z i).1)))) / (n : ℝ)
  let hY₁ := condEntropy (Pn.map (fun z => (fun i => (z i).2.1,   f (fun i => (z i).1)))) / (n : ℝ)
  let hY₂ := condEntropy (Pn.map (fun z => (fun i => (z i).2.2.1, f (fun i => (z i).1)))) / (n : ℝ)
  let hY₃ := condEntropy (Pn.map (fun z => (fun i => (z i).2.2.2, f (fun i => (z i).1)))) / (n : ℝ)
  (hX, hY₁, hY₂, hY₃)

/-- Set of all finite-blocklength normalized conditional entropy 4-tuples achieved by some
    blocklength `n ≥ 1`, alphabet size `K ≥ 1`, and function `f : (Fin n → X) → Fin K`. -/
def fourSourceEntropySet {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (P : ProbDist (X × Y₁ × Y₂ × Y₃)) : Set (ℝ × ℝ × ℝ × ℝ) :=
  { v | ∃ (n K : ℕ) (f : (Fin n → X) → Fin K),
      1 ≤ n ∧ 1 ≤ K ∧ v = fourSourceEntropyTuple P n K f }

/-- Asymptotic 4-source entropy region `cl(E(P)) ⊆ ℝ⁴`: topological closure of the set of
    achievable normalized conditional entropy 4-tuples. -/
def fourSourceEntropyRegion {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (P : ProbDist (X × Y₁ × Y₂ × Y₃)) : Set (ℝ × ℝ × ℝ × ℝ) :=
  closure (fourSourceEntropySet P)

/-- Support function of `fourSourceEntropyRegion P` in direction `w ∈ ℝ⁴`. Since
    `fourSourceEntropyRegion P` is compact and convex (by time-sharing across independent blocks),
    evaluating `fourSourceSupport P w` over signed rational weight vectors `w ∈ ℚ⁴` determines
    the entire region. -/
noncomputable def fourSourceSupport {X Y₁ Y₂ Y₃ : Type*}
    [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (P : ProbDist (X × Y₁ × Y₂ × Y₃)) (w : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  sSup { val : ℝ | ∃ v ∈ fourSourceEntropyRegion P,
    val = w.1 * v.1 + w.2.1 * v.2.1 + w.2.2.1 * v.2.2.1 + w.2.2.2 * v.2.2.2 }

/-! ### Rational 4-source instances -/

/-- Rational 4-source joint distribution from nonnegative integer weights. -/
noncomputable def dist4OfWeights {kX k1 k2 k3 : ℕ}
    (v : Fin kX → Fin k1 → Fin k2 → Fin k3 → ℕ)
    (hv : 0 < ∑ x : Fin kX, ∑ y1 : Fin k1, ∑ y2 : Fin k2, ∑ y3 : Fin k3, v x y1 y2 y3) :
    ProbDist (Fin kX × Fin k1 × Fin k2 × Fin k3) where
  pmf := fun t =>
    (v t.1 t.2.1 t.2.2.1 t.2.2.2 : ℝ) /
      ∑ x : Fin kX, ∑ y1 : Fin k1, ∑ y2 : Fin k2, ∑ y3 : Fin k3, (v x y1 y2 y3 : ℝ)
  nonneg := fun t => div_nonneg (Nat.cast_nonneg _) (by positivity)
  sum_one := by
    have hpos : (0 : ℝ) <
        ∑ x : Fin kX, ∑ y1 : Fin k1, ∑ y2 : Fin k2, ∑ y3 : Fin k3, (v x y1 y2 y3 : ℝ) := by
      exact_mod_cast hv
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    exact div_self hpos.ne'

/-! ### Machine model (as in `InfoTheory.Problems.AvcDeterministicMaximalError`) -/

/-- Deterministic single-tape Turing machine over `{false, true}` with halt state `0`. -/
structure TuringMachine where
  numStates : ℕ
  hpos : 1 < numStates
  trans : Fin numStates → Bool → Fin numStates × Bool × Bool

/-- Configuration `(state, head, tape)` of a Turing machine. -/
structure TMConfig (M : TuringMachine) where
  state : Fin M.numStates
  head : ℤ
  tape : ℤ → Bool

/-- Single execution step of a Turing machine. -/
def tmStep (M : TuringMachine) (cfg : TMConfig M) : TMConfig M :=
  if cfg.state.1 = 0 then cfg
  else
    let res := M.trans cfg.state (cfg.tape cfg.head)
    let newTape : ℤ → Bool := fun p => if p = cfg.head then res.2.1 else cfg.tape p
    let newHead : ℤ := if res.2.2 then cfg.head + 1 else cfg.head - 1
    ⟨res.1, newHead, newTape⟩

/-- Run a Turing machine for `steps` steps. -/
def tmRun (M : TuringMachine) (steps : ℕ) (cfg : TMConfig M) : TMConfig M :=
  Nat.rec cfg (fun _ c => tmStep M c) steps

/-- Predicate: `M` halts on input bitstring `inp` with output bit `b` at tape cell `0`. -/
def tmOutputs (M : TuringMachine) (inp : List Bool) (b : Bool) : Prop :=
  let init : TMConfig M :=
    ⟨⟨1, M.hpos⟩, 0, fun p => if 0 ≤ p then inp.getD p.toNat false else false⟩
  ∃ steps : ℕ, (tmRun M steps init).state.1 = 0 ∧ (tmRun M steps init).tape 0 = b

/-- Prefix-free unary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- Prefix-free encoding of a signed integer `z : ℤ`. -/
def encInt (z : ℤ) : List Bool :=
  (if z < 0 then [true] else [false]) ++ encNat z.natAbs

/-- Canonical binary encoding of a rational 4-source `(kX, k1, k2, k3, v)`, signed rational
    weight vector `(wX, w1, w2, w3) / wDen`, and signed rational threshold query
    `(tNum, tDen, prec)`. -/
def encodeQuery (kX k1 k2 k3 : ℕ) (v : Fin kX → Fin k1 → Fin k2 → Fin k3 → ℕ)
    (wX w1 w2 w3 : ℤ) (wDen : ℕ) (tNum : ℤ) (tDen prec : ℕ) : List Bool :=
  encNat kX ++ encNat k1 ++ encNat k2 ++ encNat k3 ++
  (List.ofFn fun x : Fin kX =>
    (List.ofFn fun y1 : Fin k1 =>
      (List.ofFn fun y2 : Fin k2 =>
        (List.ofFn fun y3 : Fin k3 => encNat (v x y1 y2 y3)).flatten).flatten).flatten).flatten ++
  encInt wX ++ encInt w1 ++ encInt w2 ++ encInt w3 ++ encNat wDen ++
  encInt tNum ++ encNat tDen ++ encNat prec

/-- Four-Source Entropy Characterization Problem (Körner–Marton 1977; Csiszár–Körner 1981,
    Ch. 3 §1 Comments on Computability pp. 259–260 & Discussion p. 261, Ch. 3 §3 Discussion
    pp. 342–343 & Problems 16–20 pp. 352–357): given a 4-component discrete memoryless source
    `P(x, y₁, y₂, y₃)`, determine a single-letter characterization of the closure `cl(E(P)) ⊆ ℝ⁴`
    of all achievable normalized conditional entropy 4-tuples
    `(H(Xⁿ|f(Xⁿ))/n, H(Y₁ⁿ|f(Xⁿ))/n, H(Y₂ⁿ|f(Xⁿ))/n, H(Y₃ⁿ|f(Xⁿ))/n)` over all `n ≥ 1` and
    functions `f` of `Xⁿ`. While the 3-source case `(X, Y₁, Y₂)` (the Körner–Marton images-of-a-set
    / entropy characterization theorem) and the sub-achievable cone for `k` sources are solved,
    the full 4-source region remains open and governs 3-receiver degraded-message broadcast and
    multi-terminal source coding. Formal proxy: is the support function `fourSourceSupport P w`
    algorithmically computable from rational descriptions of `P` and signed rational weight
    vectors `w ∈ ℚ⁴`? -/
def Statement : Prop :=
  ∃ M : TuringMachine,
    ∀ (kX k1 k2 k3 : ℕ) (v : Fin kX → Fin k1 → Fin k2 → Fin k3 → ℕ)
      (wX w1 w2 w3 : ℤ) (wDen : ℕ) (tNum : ℤ) (tDen prec : ℕ)
      (hv : 0 < ∑ x : Fin kX, ∑ y1 : Fin k1, ∑ y2 : Fin k2, ∑ y3 : Fin k3, v x y1 y2 y3),
      0 < kX → 0 < k1 → 0 < k2 → 0 < k3 → 0 < wDen → 0 < tDen → 0 < prec →
      let w : ℝ × ℝ × ℝ × ℝ :=
        ((wX : ℝ) / (wDen : ℝ), (w1 : ℝ) / (wDen : ℝ),
         (w2 : ℝ) / (wDen : ℝ), (w3 : ℝ) / (wDen : ℝ))
      let supVal := fourSourceSupport (dist4OfWeights v hv) w
      let inp := encodeQuery kX k1 k2 k3 v wX w1 w2 w3 wDen tNum tDen prec
      (∃ bit : Bool, tmOutputs M inp bit) ∧
      (supVal ≤ (tNum : ℝ) / (tDen : ℝ) - (1 : ℝ) / (prec : ℝ) → tmOutputs M inp true) ∧
      ((tNum : ℝ) / (tDen : ℝ) + (1 : ℝ) / (prec : ℝ) ≤ supVal → tmOutputs M inp false)

def problem : OpenProblem where
  id := "four-source-entropy-characterization"
  title := "Four-Source Entropy Characterization Problem"
  category := .entropyInequalities
  status := .open
  posedBy := "János Körner and Katalin Marton; Imre Csiszár and János Körner"
  posedYear := 1977
  statement := Statement

end InfoTheory.Problems.FourSourceEntropyCharacterization
