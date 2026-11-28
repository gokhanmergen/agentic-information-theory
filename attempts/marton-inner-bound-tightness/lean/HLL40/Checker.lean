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
  | c :: cs, l :: ls, h :: hs =>
      let d := c - ck
      (if 0 < d then d * h else if d < 0 then d * l else 0) + lpAcc ck cs ls hs
  | _, _, _ => 0

/-- `min_k (C_k · ONE + lpAcc C_k)`: an upper bound for `C · p` (exact if the slice is nonempty). -/
def lpMax (C lo hi : List Int) : Int :=
  match C with
  | [] => 0
  | c0 :: cs => cs.foldl (fun b ck => min b (ck * ONE + lpAcc ck C lo hi)) (c0 * ONE + lpAcc c0 C lo hi)

def lpMin (C lo hi : List Int) : Int := - lpMax (C.map (fun c => -c)) lo hi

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
  | none => 0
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

def hStep (lo hi : List Int) (acc : Int × List Int) (t : Term) : Int × List Int :=
  let t2 := lpMax t.C lo hi
  if t2 ≤ 0 then acc else
  let t1 := lpMin t.C lo hi
  match (gridFloor (t1 + t2).toNat (2 * denT).toNat).getD (EMAX, 0, 0) with
  | (e, i, j) =>
    let mn : Int := (256 + (i : Int)) * (65536 + (j : Int))
    let Ll := logLo e i j
    (acc.1 + t.W * mn * pow2 (P + QA - (24 + e)), addScaled (-(TWOP + Ll) * t.W) acc.2 t.C)

def gStep (lo hi : List Int) (acc : Int × List Int) (t : Term) : Int × List Int :=
  let t2 := lpMax t.C lo hi
  if t2 ≤ 0 then acc else
  let t1 := lpMin t.C lo hi
  let AN := if 0 < t1 then xlogxUp t1 denT else 0
  let BN := xlogxUp t2 denT
  if t1 = t2 then (acc.1 + t.W * AN, acc.2) else
  let SG := cdiv ((BN - AN) * denT) ((t2 - t1) * pow2 QA)
  let KN := AN - (SG * t1 * pow2 QA) / denT
  (acc.1 + t.W * KN, addScaled (t.W * SG) acc.2 t.C)

/-- `(const, coef)` with `G(p) ≤ const/DK + coef·p/DC` on the box slice. -/
def boxBound (M : Model) (lo hi : List Int) : Int × List Int :=
  M.gs.foldl (gStep lo hi) (M.hs.foldl (hStep lo hi) (0, M.lin))

def checkBox (M : Model) (lo hi : List Int) (Tn Td : Int) : Bool :=
  match boxBound M lo hi with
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

/-- Root of a job: the bounds-consistent hull of `[0,1]^n`. -/
def rootBox (n : Nat) : List Int × List Int :=
  ((tighten (List.replicate n 0) (List.replicate n ONE)).getD ([], []))

end InfoTheory.HLL40
