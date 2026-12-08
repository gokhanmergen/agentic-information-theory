import Lean

/-!
# Activity profiles beating TDMA in the partially asynchronous collision-MAC extremal problem

For activity profiles `a, b : ℤ_n → [0,1]` (stored as integers on the grid `1/D`) and band `d`,
the collision-MAC converse functional of the earlier attempts is
`V = min(A, B) - max_{|s| ≤ d} (1/n) ∑_j a_j b_(j+s)` (means `A, B`).
Two-delay TDMA gives `V = 1/2 - d/n`. The finite facts below certify explicit profiles with
`V > 1/2 - d/n` at `(n, d) = (17, 3)` (0/1 profiles) and `(200, 17)` (`D = 1000`).

Shift `s ∈ [-d, d]` is encoded as `n - d + s'` with `s' < 2d + 1`; all arithmetic is in `ℕ`.
-/

namespace InfoTheory.PaperProofs.PartialAsyncTdmaBeaten

/-- `∑_(j<n) a_j * b_((j + sh) mod n)`. -/
def overlap (n : Nat) (a b : List Nat) (sh : Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc + a.getD j 0 * b.getD ((j + sh) % n) 0) 0

def setS : List Nat := [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0]
def setT : List Nat := [1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `(n,d) = (17,3)`: `|S| = |T| = 8`, every overlap over the band is at most `2`, so
`V ≥ (8 - 2)/17 = 6/17 > 11/34 = 1/2 - 3/17`. -/
theorem sets_17_3 :
    setS.length = 17 ∧ setT.length = 17 ∧ setS.sum = 8 ∧ setT.sum = 8 ∧
    (∀ x ∈ setS, x ≤ 1) ∧ (∀ x ∈ setT, x ≤ 1) ∧
    (∀ s, s < 7 → overlap 17 setS setT (17 - 3 + s) ≤ 2) ∧
    17 - 2 * 3 < 2 * (8 - 2) := by
  decide +kernel

def profA : List Nat := [0, 0, 0, 0, 0, 0, 0, 1000, 1000, 1000, 0, 0, 1000, 0, 1000, 1000, 803, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 813, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 464, 1000, 1000, 0, 0, 523, 0, 0, 213, 0, 1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000, 1000, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 1000, 1000, 0, 552, 1000, 0, 1000, 0, 0, 0, 1000, 0]
def profB : List Nat := [1000, 960, 582, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 241, 0, 886, 0, 987, 1000, 1000, 1000, 0, 0, 0, 0, 0, 0, 0, 778, 996, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 990, 1000]

/-- `(n,d,D) = (200,17,1000)`: with `A0 = 97420 ≤ ΣA, ΣB` and every band overlap at most
`M = 13920206`, `V ≥ (A0·D - M)/(n D²) > (n - 2d)/(2n) = 1/2 - 17/200`. -/
theorem profile_200_17 :
    profA.length = 200 ∧ profB.length = 200 ∧
    (∀ x ∈ profA, x ≤ 1000) ∧ (∀ x ∈ profB, x ≤ 1000) ∧
    97420 ≤ profA.sum ∧ 97420 ≤ profB.sum ∧
    (∀ s, s < 35 → overlap 200 profA profB (200 - 17 + s) ≤ 13920206) ∧
    (200 - 2 * 17) * 1000 ^ 2 < 2 * (97420 * 1000 - 13920206) := by
  decide +kernel

run_cmd do
  for result in #[``sets_17_3, ``profile_200_17] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartialAsyncTdmaBeaten
