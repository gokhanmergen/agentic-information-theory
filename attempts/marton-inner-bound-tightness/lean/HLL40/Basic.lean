/-!
# Scheme-K kernel checker for `HLL40`: basic data types and constants

Core Lean only (no Mathlib), so that the computational part can be evaluated by the kernel
(`decide +kernel`) with GMP-accelerated `Nat` literals. The checker mirrors
`attempts/marton-inner-bound-tightness/code/bnb-kernel/schemek.py` step by step.
-/

namespace InfoTheory.HLL40

/-- A complete binary table of integer enclosures, indexed by the bits of the index
    (least significant bit first). -/
inductive Tbl where
  | leaf (lo hi : Int)
  | node (l r : Tbl)

/-- Table lookup: `8` (or `9`) case splits for a depth-`8` (`9`) tree. -/
def Tbl.get : Tbl → Nat → Int × Int
  | .leaf a b, _ => (a, b)
  | .node l r, i => if i % 2 = 0 then l.get (i / 2) else r.get (i / 2)

/-- One term `w · φ(c · p)` of the objective; `W`, `C` are integers over `10^12`; `ord` lists
    the coordinates by decreasing coefficient (used only to pick the LP-dual candidate, so it
    affects the quality of the bound but never its soundness). -/
structure Term where
  W : Int
  C : List Int
  ord : List Nat

/-- The objective `G(p) = Σ_h W h(C·p) + Σ_g W g(C·p) + lin·p`, `h = -t log t`, `g = t log t`. -/
structure Model where
  hs : List Term
  gs : List Term
  lin : List Int

/-- Scale of the coefficients: `10^12`. -/
def SC : Int := 1000000000000
/-- Box coordinates are integers over `ONE = 2^64`. -/
def ONE : Int := 18446744073709551616
/-- Log values are integers over `2^P`. -/
def P : Nat := 64
def TWOP : Int := 18446744073709551616
def EMAX : Nat := 60
/-- Constants are integers over `SC · 2^(P+QA)`. -/
def QA : Nat := 84
/-- Denominator of the affine coefficients: `SC² · 2^P`. -/
def DC : Int := 18446744073709551616000000000000000000000000
/-- Denominator of the constant part: `SC · 2^(P+QA)`. -/
def DK : Int := 356811923176489970264571492362373784095686656000000000000
/-- Denominator of the `t` values: `SC · ONE`. -/
def denT : Int := 18446744073709551616000000000000

/-- `2^k` as an integer (kernel: one GMP `Nat.pow`). -/
def pow2 (k : Nat) : Int := Int.ofNat (2 ^ k)

end InfoTheory.HLL40
