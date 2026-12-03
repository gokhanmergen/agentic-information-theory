import InfoTheory.Solutions.LiLi.BHCheck
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Li–Li disproof: soundness of the bit-sliced `𝔽₉` arithmetic

`𝔽₉ := QuadraticAlgebra (ZMod 3) (-1) 0 = 𝔽₃[θ]/(θ² + 1)` (Mathlib's `CommRing`).
For every coordinate `j < 157`, the bit-sliced operations of `BHCheck` compute `𝔽₉`
arithmetic on well-formed inputs (no coordinate with both its `+1` and `-1` bit set):
`toF9 (add9v u v) j = toF9 u j + toF9 v j`, `toF9 (smul9v c v) j = coefF9 c * toF9 v j`, and
`toF9 (combo cs kvs) j = ∑ coefF9 cᵢ * toF9 kvᵢ j`.
-/

namespace InfoTheory.Solutions.LiLi.BH

abbrev F9 := QuadraticAlgebra (ZMod 3) (-1) 0

def b2z (b : Bool) : ZMod 3 := if b then 1 else 0
def val3 (x : Nat × Nat) (j : Nat) : ZMod 3 := b2z (x.1.testBit j) - b2z (x.2.testBit j)
def ok3 (x : Nat × Nat) (j : Nat) : Prop := ¬ (x.1.testBit j = true ∧ x.2.testBit j = true)
def sm3 (s : Nat) : ZMod 3 := if s = 0 then 0 else if s = 1 then 1 else -1

def toF9 (x : V9) (j : Nat) : F9 := ⟨val3 x.1 j, val3 x.2 j⟩
def ok9 (x : V9) (j : Nat) : Prop := ok3 x.1 j ∧ ok3 x.2 j
/-- The `𝔽₉` element `a + bθ` coded by the `Nat` `c`, with `a = c % 3`, `b = c / 3`, read as
    `smul3` reads them (`0 ↦ 0`, `1 ↦ 1`, otherwise `-1`). -/
def coefF9 (c : Nat) : F9 := ⟨sm3 (c % 3), sm3 (c / 3)⟩

theorem testBit_cpl {z j : Nat} (hj : j < 157) : (cpl z).testBit j = !z.testBit j := by
  rw [cpl, mask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem add3_spec {x y : Nat × Nat} {j : Nat} (hj : j < 157) (hx : ok3 x j) (hy : ok3 y j) :
    ok3 (add3 x y) j ∧ val3 (add3 x y) j = val3 x j + val3 y j := by
  unfold ok3 at *
  unfold val3
  simp only [add3, Nat.testBit_or, Nat.testBit_and, testBit_cpl hj]
  revert hx hy
  cases x.1.testBit j <;> cases x.2.testBit j <;> cases y.1.testBit j <;>
    cases y.2.testBit j <;> decide

theorem neg3_spec {x : Nat × Nat} {j : Nat} (hx : ok3 x j) :
    ok3 (neg3 x) j ∧ val3 (neg3 x) j = - val3 x j := by
  refine ⟨fun h => hx ⟨h.2, h.1⟩, ?_⟩
  simp only [val3, neg3]; ring

theorem smul3_spec (s : Nat) {x : Nat × Nat} {j : Nat} (hx : ok3 x j) :
    ok3 (smul3 s x) j ∧ val3 (smul3 s x) j = sm3 s * val3 x j := by
  unfold smul3 sm3
  split_ifs
  · refine ⟨by simp [ok3], by simp [val3, b2z]⟩
  · exact ⟨hx, by ring⟩
  · obtain ⟨h1, h2⟩ := neg3_spec hx
    exact ⟨h1, by rw [h2]; ring⟩

theorem add9v_spec {u v : V9} {j : Nat} (hj : j < 157) (hu : ok9 u j) (hv : ok9 v j) :
    ok9 (add9v u v) j ∧ toF9 (add9v u v) j = toF9 u j + toF9 v j := by
  obtain ⟨a1, a2⟩ := add3_spec hj hu.1 hv.1
  obtain ⟨b1, b2⟩ := add3_spec hj hu.2 hv.2
  refine ⟨⟨a1, b1⟩, ?_⟩
  ext
  · simp only [toF9, add9v, QuadraticAlgebra.re_add, a2]
  · simp only [toF9, add9v, QuadraticAlgebra.im_add, b2]

theorem smul9v_spec (c : Nat) {v : V9} {j : Nat} (hj : j < 157) (hv : ok9 v j) :
    ok9 (smul9v c v) j ∧ toF9 (smul9v c v) j = coefF9 c * toF9 v j := by
  obtain ⟨p1, p2⟩ := smul3_spec (c % 3) hv.1
  obtain ⟨q1, q2⟩ := smul3_spec (c / 3) hv.2
  obtain ⟨r1, r2⟩ := smul3_spec (c % 3) hv.2
  obtain ⟨s1, s2⟩ := smul3_spec (c / 3) hv.1
  obtain ⟨n1, n2⟩ := neg3_spec q1
  obtain ⟨a1, a2⟩ := add3_spec hj p1 n1
  obtain ⟨b1, b2⟩ := add3_spec hj r1 s1
  refine ⟨⟨a1, b1⟩, ?_⟩
  ext
  · simp only [toF9, smul9v, coefF9, QuadraticAlgebra.re_mul, a2, p2, n2, q2]; ring
  · simp only [toF9, smul9v, coefF9, QuadraticAlgebra.im_mul, b2, r2, s2]; ring

theorem zeroV_spec (j : Nat) : ok9 zeroV j ∧ toF9 zeroV j = 0 := by
  refine ⟨⟨by simp [ok3, zeroV], by simp [ok3, zeroV]⟩, ?_⟩
  ext <;> simp [toF9, zeroV, val3, b2z]

theorem unitV_spec (i j : Nat) :
    ok9 (unitV i) j ∧ toF9 (unitV i) j = if j = i then 1 else 0 := by
  refine ⟨⟨by simp [ok3, unitV], by simp [ok3, unitV]⟩, ?_⟩
  split_ifs with h
  · subst h; ext <;> simp [toF9, unitV, val3, b2z, Nat.testBit_two_pow]
  · ext <;> simp [toF9, unitV, val3, b2z, Nat.testBit_two_pow, Ne.symm h]

theorem ok9_of_wf9 {x : V9} (h : wf9 x = true) (j : Nat) : ok9 x j := by
  simp only [wf9, wfP, Bool.and_eq_true, beq_iff_eq] at h
  constructor
  · intro hb
    have := congrArg (fun z => z.testBit j) h.1
    simp [Nat.testBit_and, hb.1, hb.2] at this
  · intro hb
    have := congrArg (fun z => z.testBit j) h.2
    simp [Nat.testBit_and, hb.1, hb.2] at this

theorem foldl_spec {j : Nat} (hj : j < 157) :
    ∀ (cs : List Nat) (kvs : List V9) (acc : V9), ok9 acc j → (∀ x ∈ kvs, ok9 x j) →
      ok9 ((List.zip cs kvs).foldl (fun acc p => add9v acc (smul9v p.1 p.2)) acc) j ∧
      toF9 ((List.zip cs kvs).foldl (fun acc p => add9v acc (smul9v p.1 p.2)) acc) j =
        toF9 acc j + ((List.zip cs kvs).map fun p => coefF9 p.1 * toF9 p.2 j).sum
  | [], _, acc, hacc, _ => by simp [hacc]
  | _ :: _, [], acc, hacc, _ => by simp [hacc]
  | c :: cs, x :: kvs, acc, hacc, hkvs => by
    have hx : ok9 x j := hkvs x (by simp)
    obtain ⟨m1, m2⟩ := smul9v_spec c hj hx
    obtain ⟨a1, a2⟩ := add9v_spec hj hacc m1
    obtain ⟨i1, i2⟩ := foldl_spec hj cs kvs _ a1 (fun y hy => hkvs y (by simp [hy]))
    refine ⟨by simpa using i1, ?_⟩
    simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.sum_cons]
    rw [i2, a2, m2]; ring

theorem combo_spec {j : Nat} (hj : j < 157) (cs : List Nat) (kvs : List V9)
    (hkvs : ∀ x ∈ kvs, ok9 x j) :
    toF9 (combo cs kvs) j = ((List.zip cs kvs).map fun p => coefF9 p.1 * toF9 p.2 j).sum := by
  obtain ⟨-, h⟩ := foldl_spec hj cs kvs zeroV (zeroV_spec j).1 hkvs
  rw [combo, h, (zeroV_spec j).2, zero_add]

end InfoTheory.Solutions.LiLi.BH
