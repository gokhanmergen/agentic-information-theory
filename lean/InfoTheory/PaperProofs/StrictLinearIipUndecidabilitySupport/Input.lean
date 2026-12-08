import InfoTheory.Problems.LinearInformationInequalityDecidability
import Mathlib.Computability.Primrec.List
import Lean.Util.CollectAxioms

/-!
# Uniform integer inputs

Lists use the frozen bit-mask order. Each pair of natural numbers denotes their difference
as an integer. Missing entries are zero and entries past the coefficient count are ignored.
This total decoding includes every frozen nonzero-arity instance.
-/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

/-- A signed integer, encoded as a difference. -/
abbrev SignedCode := ℕ × ℕ

def SignedCode.value (z : SignedCode) : ℤ := (z.1 : ℤ) - (z.2 : ℤ)

def SignedCode.add (a b : SignedCode) : SignedCode := (a.1 + b.1, a.2 + b.2)

def SignedCode.scale (k : ℕ) (a : SignedCode) : SignedCode := (k * a.1, k * a.2)

@[simp] theorem SignedCode.value_add (a b : SignedCode) :
    (a.add b).value = a.value + b.value := by
  simp [SignedCode.add, SignedCode.value, Nat.cast_add]
  ring

@[simp] theorem SignedCode.value_scale (k : ℕ) (a : SignedCode) :
    (SignedCode.scale k a).value = (k : ℤ) * a.value := by
  simp [SignedCode.scale, SignedCode.value, Nat.cast_mul, mul_sub]

theorem SignedCode.prim_add : Primrec₂ SignedCode.add :=
  (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

theorem SignedCode.prim_scale : Primrec₂ SignedCode.scale :=
  (Primrec.pair
    (Primrec.nat_mul.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂

/-- The first component stores the arity less one. -/
abbrev IneqCode := ℕ × List SignedCode

abbrev IneqCode.arity (c : IneqCode) : ℕ := c.1 + 1

def IneqCode.atMask (c : IneqCode) (m : ℕ) : SignedCode := c.2.getD m (0, 0)

def IneqCode.coefficients (c : IneqCode) (m : Fin (2 ^ c.arity)) : ℤ := (c.atMask m.1).value

/-- Form the bit-mask table with coefficients supplied by `f`. -/
abbrev IneqCode.table (a : ℕ) (f : ℕ → SignedCode) : IneqCode :=
  (a, (List.range (2 ^ (a + 1))).map f)

@[simp] theorem IneqCode.arity_table (a : ℕ) (f : ℕ → SignedCode) :
    (IneqCode.table a f).arity = a + 1 := rfl

@[simp] theorem IneqCode.atMask_table {a m : ℕ} (f : ℕ → SignedCode)
    (hm : m < 2 ^ (a + 1)) : (IneqCode.table a f).atMask m = f m := by
  simp [IneqCode.atMask, IneqCode.table, List.getD_eq_getElem?_getD, hm]

theorem IneqCode.prim_arity : Primrec IneqCode.arity :=
  Primrec.succ.comp Primrec.fst

theorem IneqCode.prim_atMask : Primrec₂ IneqCode.atMask :=
  (Primrec.list_getD (0, 0)).comp₂ (Primrec.snd.comp Primrec.fst).to₂ Primrec.snd.to₂

theorem IneqCode.prim_table {α : Type*} [Primcodable α] {a : α → ℕ} {f : α → ℕ → SignedCode}
    (ha : Primrec a) (hf : Primrec₂ f) : Primrec fun x => IneqCode.table (a x) (f x) := by
  have hp : Primrec (fun n : ℕ => 2 ^ n) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  exact ha.pair (Primrec.list_map (Primrec.list_range.comp
    (hp.comp (Primrec.succ.comp ha))) hf)

theorem maskSubset_top (n : ℕ) : maskSubset n (2 ^ n - 1) = Finset.univ := by
  ext i
  simp [maskSubset, Nat.testBit_two_pow_sub_one]

/-- The complete frozen weak inequality predicate, restricted to positive arities. -/
def IIP (c : IneqCode) : Prop := IsValidLinearInequality c.arity c.coefficients

/-- Evaluate a decoded table on a full subset-entropy vector. -/
noncomputable def IneqCode.evaluate (c : IneqCode) (h : Finset (Fin c.arity) → ℝ) : ℝ :=
  ∑ m : Fin (2 ^ c.arity), ((c.coefficients m : ℤ) : ℝ) * h (maskSubset c.arity m.1)

theorem IIP_covers_frozen (n : ℕ) (hpos : 0 < n) (b : Fin (2 ^ n) → ℤ) :
    ∃ c : IneqCode, ∃ e : c.arity = n,
      (∀ m, c.coefficients m = b (Fin.cast (congrArg (2 ^ ·) e) m)) ∧
      (IIP c ↔ IsValidLinearInequality n b) := by
  cases n with
  | zero => omega
  | succ a =>
    let f (m : ℕ) : SignedCode :=
      if hm : m < 2 ^ (a + 1) then
        ((b ⟨m, hm⟩).toNat, (-b ⟨m, hm⟩).toNat)
      else (0, 0)
    let c := IneqCode.table a f
    have hc (m : Fin (2 ^ (a + 1))) : c.coefficients m = b m := by
      simp [c, IneqCode.coefficients, f, m.2, SignedCode.value]
    refine ⟨c, rfl, fun m => ?_, ?_⟩
    · change c.coefficients m = b m
      exact hc m
    · change IsValidLinearInequality (a + 1) c.coefficients ↔ _
      rw [funext hc]

/-- The arithmetic instance `k C ± H([n])`. -/
abbrev IneqCode.shift (c : IneqCode) (k : ℕ) (plus : Bool) : IneqCode :=
  IneqCode.table c.1 fun m => SignedCode.add (SignedCode.scale k (c.atMask m))
    (if m = 2 ^ c.arity - 1 then (if plus then (1, 0) else (0, 1)) else (0, 0))

@[simp] theorem IneqCode.arity_shift (c : IneqCode) (k : ℕ) (plus : Bool) :
    (c.shift k plus).arity = c.arity := rfl

theorem IneqCode.prim_shift (plus : Bool) :
    Primrec₂ (fun (c : IneqCode) (k : ℕ) => c.shift k plus) := by
  let α := IneqCode × ℕ
  have hp : Primrec fun n : ℕ => 2 ^ n := (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
  have hlast : Primrec fun a : α => 2 ^ a.1.arity - 1 :=
    Primrec.nat_sub.comp (hp.comp (IneqCode.prim_arity.comp Primrec.fst)) (Primrec.const 1)
  change Primrec (fun x : α => x.1.shift x.2 plus)
  unfold IneqCode.shift
  refine IneqCode.prim_table (α := α) (Primrec.fst.comp Primrec.fst) ?_
  apply SignedCode.prim_add.comp₂
  · exact SignedCode.prim_scale.comp₂ (Primrec.snd.comp Primrec.fst).to₂
      (IneqCode.prim_atMask.comp₂ (Primrec.fst.comp Primrec.fst).to₂ Primrec.snd.to₂)
  · exact (Primrec.ite (Primrec.eq.comp Primrec.snd (hlast.comp Primrec.fst))
      (Primrec.const (if plus then (1, 0) else (0, 1))) (Primrec.const (0, 0))).to₂

theorem IneqCode.evaluate_shift (c : IneqCode) (k : ℕ) (plus : Bool)
    (h : Finset (Fin c.arity) → ℝ) :
    (c.shift k plus).evaluate h =
      (k : ℝ) * c.evaluate h + (if plus then 1 else -1) * h Finset.univ := by
  classical
  have hpos : 0 < 2 ^ c.arity := pow_pos (by decide) _
  let t : Fin (2 ^ c.arity) := ⟨2 ^ c.arity - 1, by omega⟩
  have hval (m : Fin (2 ^ c.arity)) :
      (c.shift k plus).coefficients m =
        (k : ℤ) * c.coefficients m + (if m = t then (if plus then 1 else -1) else 0) := by
    have ht : m.1 = 2 ^ c.arity - 1 ↔ m = t := (Fin.ext_iff (a := m) (b := t)).symm
    simp only [IneqCode.coefficients, IneqCode.shift, IneqCode.atMask_table _ m.2,
      SignedCode.value_add, SignedCode.value_scale, ht]
    split_ifs <;> rfl
  change (∑ m : Fin (2 ^ c.arity), ((c.shift k plus).coefficients m : ℝ) *
    h (maskSubset c.arity m.1)) = _
  simp only [hval, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, IneqCode.evaluate]
  congr 1
  rw [Finset.sum_eq_single t]
  · simp [t, maskSubset_top]
  · intro m _ hm
    simp [hm]
  · simp

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.SignedCode.value_add,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.SignedCode.value_scale,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.SignedCode.prim_add,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.SignedCode.prim_scale,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.IneqCode.prim_table,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.maskSubset_top,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.IIP_covers_frozen,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.IneqCode.prim_shift,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.IneqCode.evaluate_shift] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
