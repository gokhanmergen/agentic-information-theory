import HLL40.Tables

/-!
# Scheme-K box checker (computational part)

`checkBox M lo hi Tn Td = true` is meant to imply `G_M(p) < Tn/Td` for every `p` with
`lo/2^64 ≤ p ≤ hi/2^64` and `Σ p = 1` (soundness: `HLL40/Soundness.lean`). Every function here
is a step-by-step transcription of `code/bnb-kernel/schemek.py`; all arithmetic is on `Int`/`Nat`
literals, so `decide +kernel` evaluates it with GMP.

`bnb` is the branch-and-bound itself (longest-side midpoint splits of the bounds-consistent hull),
run inside the kernel: it needs no certificate data beyond the model and the target.
-/

namespace InfoTheory.HLL40

/-! ### Exact LP over a box slice `{lo ≤ p ≤ hi, Σ p = ONE}` -/

/-- `Σ_i (C_i - ck)⁺ hi_i - (ck - C_i)⁺ lo_i`. -/
def lpAcc (ck : Int) : List Int → List Int → List Int → Int
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: _, _ :: _, [] => 0
  | c :: cs, l :: ls, h :: hs =>
      let d := c - ck
      (if 0 < d then d * h else if d < 0 then d * l else 0) + lpAcc ck cs ls hs

/-- `min_k (C_k · ONE + lpAcc C_k)`: an upper bound for `C · p` (exact if the slice is nonempty). -/
def lpMax (C lo hi : List Int) : Int :=
  match C with
  | [] => 0
  | c0 :: cs => cs.foldl (fun b ck => min b (ck * ONE + lpAcc ck C lo hi)) (c0 * ONE + lpAcc c0 C lo hi)

def lpMin (C lo hi : List Int) : Int := - lpMax (C.map (fun c => -c)) lo hi

/-- Greedy breakpoint along `ord` with free capacity `cap = ONE - Σ lo`. -/
def breakIdx (lo hi : List Int) : Int → List Nat → Nat
  | _, [] => 0
  | _, [k] => k
  | cap, k :: k' :: ks =>
    let w := hi.getD k 0 - lo.getD k 0
    if cap ≤ w then k else breakIdx lo hi (cap - w) (k' :: ks)

/-- One LP-dual candidate: an upper bound for `C · p` for every `ck`. -/
def lpCand (ck : Int) (C lo hi : List Int) : Int := ck * ONE + lpAcc ck C lo hi

def lpMaxO (C : List Int) (ord : List Nat) (lo hi : List Int) (cap : Int) : Int :=
  lpCand (C.getD (breakIdx lo hi cap ord) 0) C lo hi

def lpMinO (C : List Int) (ord : List Nat) (lo hi : List Int) (cap : Int) : Int :=
  let nC := C.map (fun c => -c)
  0 - lpCand (nC.getD (breakIdx lo hi cap ord.reverse) 0) nC lo hi

/-! ### Grid points and log bounds -/

/-- Ceiling division `⌈a / b⌉` for `b > 0` (`/` on `Int` is floor division for `b > 0`). -/
def cdiv (a b : Int) : Int := -((-a) / b)

/-- Grid point `m(e,i,j) = (256+i)(65536+j)/2^(24+e) ≤ num/den` (see `schemek.grid_floor`). -/
def gridFloor (num den : Nat) : Option (Nat × Nat × Nat) :=
  let e0 := Nat.log2 den - Nat.log2 num
  let e := if num <<< e0 < den then e0 + 1 else e0
  if EMAX < e then none else
  let qi := (num <<< (e + 8)) / den
  if qi < 256 ∨ 512 ≤ qi then none else
  let qj := (num <<< (e + 24)) / (qi * den)
  if qj < 65536 ∨ 65536 + 255 < qj then none else
  some (e, qi - 256, qj - 65536)

def logLo (e i j : Nat) : Int := (LA.get i).1 + (LB.get j).1 - (e : Int) * ln2hi
def logHi (e i j : Nat) : Int := (LA.get i).2 + (LB.get j).2 - (e : Int) * ln2lo

/-- `AN` with `AN / 2^(P+QA) ≥ t log t`, `t = num/den` (see `schemek.xlogx_upper_N`). -/
def xlogxUp (num den : Int) : Int :=
  match gridFloor num.toNat den.toNat with
  | none => if num ≤ den then 0 else cdiv (num * (num - den) * pow2 (P + QA)) (den * den)
  | some (e, i, j) =>
    let mn : Int := (256 + (i : Int)) * (65536 + (j : Int))
    let Lh := logHi e i j
    let top := num * Lh * den * mn + (num * (num * pow2 (24 + e) - mn * den)) * TWOP
    let bot := den * den * mn
    cdiv (top * pow2 QA) bot

/-! ### The box bound -/

def addScaled (s : Int) : List Int → List Int → List Int
  | a :: as, c :: cs => (a + s * c) :: addScaled s as cs
  | as, [] => as
  | [], _ :: _ => []

/-- `Σ cᵢ aᵢ` on integers. -/
def dotI : List Int → List Int → Int
  | c :: cs, x :: xs => c * x + dotI cs xs
  | _, _ => 0

/-- Anchor point `aᵢ = loᵢ + ⌊(hiᵢ - loᵢ) uᵢ / 2^12⌋` (`schemek.anchor_point`). -/
def anchorPt : List Int → List Int → List Nat → List Int
  | l :: ls, h :: hs, u :: us => (l + ((h - l) * (u : Int)) / 4096) :: anchorPt ls hs us
  | _, _, _ => []

/-- Tangent grid point of an h-term: at the midpoint of its `t`-range (no anchor), or at `C · a`
    (anchor `a`); `2^-EMAX` if the grid search fails. Any choice is sound. -/
def hPoint (t : Term) (lo hi : List Int) (cap : Int) (t2 : Int) : Option (List Int) → Nat × Nat × Nat
  | none => (gridFloor (lpMinO t.C t.ord lo hi cap + t2).toNat (2 * denT).toNat).getD (EMAX, 0, 0)
  | some a => (gridFloor (dotI t.C a).toNat denT.toNat).getD (EMAX, 0, 0)

def hStep (lo hi : List Int) (cap : Int) (a : Option (List Int)) (acc : Int × List Int) (t : Term) :
    Int × List Int :=
  let t2 := lpMaxO t.C t.ord lo hi cap
  if t2 ≤ 0 then acc else
  match hPoint t lo hi cap t2 a with
  | (e, i, j) =>
    let mn : Int := (256 + (i : Int)) * (65536 + (j : Int))
    let Ll := logLo e i j
    (acc.1 + t.W * mn * pow2 (P + QA - (24 + e)), addScaled (-(TWOP + Ll) * t.W) acc.2 t.C)

def gStep (lo hi : List Int) (cap : Int) (acc : Int × List Int) (t : Term) : Int × List Int :=
  let t2 := lpMaxO t.C t.ord lo hi cap
  if t2 ≤ 0 then acc else
  let t1 := max (lpMinO t.C t.ord lo hi cap) 0
  let AN := if 0 < t1 then xlogxUp t1 denT else 0
  let BN := xlogxUp t2 denT
  if t1 = t2 then (acc.1 + t.W * AN, acc.2) else
  let SG := cdiv ((BN - AN) * denT) ((t2 - t1) * pow2 QA)
  let KN := AN - (SG * t1 * pow2 QA) / denT
  (acc.1 + t.W * KN, addScaled (t.W * SG) acc.2 t.C)

/-- `(const, coef)` with `G(p) ≤ const/DK + coef·p/DC` on the box slice; `u` is an optional
    anchor (see `hPoint`). -/
def boxBound (M : Model) (lo hi : List Int) (u : Option (List Nat) := none) : Int × List Int :=
  let cap := ONE - lo.foldl (· + ·) 0
  let a := u.map (anchorPt lo hi)
  M.gs.foldl (gStep lo hi cap) (M.hs.foldl (hStep lo hi cap a) (0, M.lin))

def checkBox (M : Model) (lo hi : List Int) (Tn Td : Int) (u : Option (List Nat) := none) : Bool :=
  match boxBound M lo hi u with
  | (k, coef) => decide ((k * DC * ONE + lpMax coef lo hi * DK) * Td < Tn * DK * DC * ONE)

/-! ### Branch and bound inside the kernel -/

def tighten (lo hi : List Int) : Option (List Int × List Int) :=
  let slo := lo.foldl (· + ·) 0
  let shi := hi.foldl (· + ·) 0
  if ONE < slo ∨ shi < ONE then none else
  let nlo := List.zipWith (fun l h => max l (ONE - (shi - h))) lo hi
  let nhi := List.zipWith (fun l h => min h (ONE - (slo - l))) lo hi
  if (List.zipWith (fun a b => decide (b < a)) nlo nhi).any id then none else some (nlo, nhi)

/-- Index of the longest side (ties: lowest index), as in `bnb.py`. -/
def longest (lo hi : List Int) : Nat :=
  let ws := List.zipWith (fun l h => h - l) lo hi
  (ws.foldl (fun (acc : Nat × Int × Nat) w =>
      if acc.2.1 < w then (acc.2.2, w, acc.2.2 + 1) else (acc.1, acc.2.1, acc.2.2 + 1))
    (0, -1, 0)).1

/-- Kernel branch and bound: `true` only if every leaf passes `checkBox`. -/
def bnb (M : Model) (Tn Td : Int) : Nat → List Int → List Int → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    checkBox M lo hi Tn Td ||
      (let ax := longest lo hi
       let mid := (lo.getD ax 0 + hi.getD ax 0) / 2
       (match tighten lo (hi.set ax mid) with
        | none => true
        | some (l, h) => bnb M Tn Td fuel l h) &&
       (match tighten (lo.set ax mid) hi with
        | none => true
        | some (l, h) => bnb M Tn Td fuel l h))

/-- A branch-and-bound certificate: the tree shape (splits are recomputed by the checker) and,
    for anchored leaves, the anchor. -/
inductive Cert where
  | leaf
  | aleaf (u : List Nat)
  | split (l r : Cert)

/-- Certificate checker: structural recursion on the certificate, no fuel. -/
def checkCert (M : Model) (Tn Td : Int) : Cert → List Int → List Int → Bool
  | .leaf, lo, hi => checkBox M lo hi Tn Td
  | .aleaf u, lo, hi => checkBox M lo hi Tn Td (some u)
  | .split l r, lo, hi =>
    let ax := longest lo hi
    let mid := (lo.getD ax 0 + hi.getD ax 0) / 2
    (match tighten lo (hi.set ax mid) with
     | none => true
     | some (a, b) => checkCert M Tn Td l a b) &&
    (match tighten (lo.set ax mid) hi with
     | none => true
     | some (a, b) => checkCert M Tn Td r a b)

/-- Root of a job: the bounds-consistent hull of `[0,1]^n`. -/
def rootBox (n : Nat) : List Int × List Int :=
  ((tighten (List.replicate n 0) (List.replicate n ONE)).getD ([], []))

end InfoTheory.HLL40
