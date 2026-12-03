import InfoTheory.Solutions.LiLi.BHData

/-!
# Li–Li disproof: kernel checks on the Braverman–He data

Plain `Nat`/`List`/`Bool` checkers over `BHData`, evaluated by the kernel (`decide +kernel`;
no `native_decide`). Their meaning is established in `Instance.lean`:

* `checkVertex v`: rounds increase along every outgoing edge of `v`; the heads of `v`'s outgoing
  edges are distinct; every known item of `v` is valid (an incoming edge from a vertex that
  really sends to `v`, or an own source of a session starting at `v`); every stored global
  coding vector is well formed and equals the bit-sliced `𝔽₉`-combination of `v`'s known vectors.
* `checkSess q`: `s_q ≠ t_q`; the decoder at `t_q` reproduces the unit vector `e_q`; the
  potential `φ_q` is `0` at `s_q`, `5` at `t_q` and `1`-Lipschitz across every edge.

Bit-sliced `𝔽₃`-vectors: a pair `(p, n)` of `Nat` bitmasks, bit `j` of `p` (resp. `n`) set
meaning coordinate `j` is `+1` (resp. `-1`).
-/

set_option maxRecDepth 100000

namespace InfoTheory.Solutions.LiLi.BH

def mask : Nat := 2 ^ 157 - 1
def cpl (z : Nat) : Nat := mask ^^^ z

/-- Sum of two bit-sliced `𝔽₃`-vectors. -/
def add3 (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 &&& cpl (y.1 ||| y.2)) ||| (y.1 &&& cpl (x.1 ||| x.2)) ||| (x.2 &&& y.2),
   (x.2 &&& cpl (y.1 ||| y.2)) ||| (y.2 &&& cpl (x.1 ||| x.2)) ||| (x.1 &&& y.1))
def neg3 (x : Nat × Nat) : Nat × Nat := (x.2, x.1)
def smul3 (s : Nat) (x : Nat × Nat) : Nat × Nat :=
  if s = 0 then (0, 0) else if s = 1 then x else neg3 x
def add9v (u v : V9) : V9 := (add3 u.1 v.1, add3 u.2 v.2)
/-- Multiplication by the `𝔽₉` element `c % 3 + (c / 3) θ`, `θ² = -1`. -/
def smul9v (c : Nat) (v : V9) : V9 :=
  (add3 (smul3 (c % 3) v.1) (neg3 (smul3 (c / 3) v.2)),
   add3 (smul3 (c % 3) v.2) (smul3 (c / 3) v.1))
def zeroV : V9 := ((0, 0), (0, 0))
def unitV (i : Nat) : V9 := ((2 ^ i, 0), (0, 0))
def combo (cs : List Nat) (kvs : List V9) : V9 :=
  (List.zip cs kvs).foldl (fun acc p => add9v acc (smul9v p.1 p.2)) zeroV

def getV (v : Nat) : VD := vdata.getD v default
def rndOf (v : Nat) : Nat := rnd.getD v 0
def sessOf (q : Nat) : Nat × Nat × Nat := sess.getD q (0, 0, 0)
def findOut (u w : Nat) : Option (Nat × List Nat × V9) := (getV u).outs.find? (fun p => p.1 == w)
def gLookup (u w : Nat) : V9 :=
  match findOut u w with
  | some p => p.2.2
  | none => zeroV
def isOut (u w : Nat) : Bool := (getV u).outs.any (fun p => p.1 == w)
/-- Global coding vector of a known item at vertex `v`. -/
def kv (v : Nat) (it : Nat × Nat) : V9 :=
  if it.1 = 0 then gLookup it.2 v else if it.1 = 1 then unitV it.2 else zeroV
def wfP (x : Nat × Nat) : Bool := (x.1 &&& x.2) == 0
def wf9 (x : V9) : Bool := wfP x.1 && wfP x.2
def itemOk (v : Nat) (it : Nat × Nat) : Bool :=
  if it.1 = 0 then decide (it.2 < 182) && isOut it.2 v
  else if it.1 = 1 then decide (it.2 < 157) && (sessOf it.2).1 == v
  else true
def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupB l

def checkVertex (v : Nat) (d : VD) : Bool :=
  decide (rndOf v < 182) &&
  d.outs.all (fun p => decide (p.1 < 182) && decide (rndOf v < rndOf p.1)) &&
  nodupB (d.outs.map (·.1)) &&
  d.known.all (itemOk v) &&
  d.outs.all (fun p => wf9 p.2.2 && p.2.2 == combo p.2.1 (d.known.map (kv v)))

def phi (P v : Nat) : Nat := (P >>> (3 * v)) &&& 7
def lip (P a b : Nat) : Bool := Nat.ble (phi P a) (phi P b + 1) && Nat.ble (phi P b) (phi P a + 1)

def allIdx {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, a :: l => f i a && allIdx f (i + 1) l

def decOk (q t : Nat) : Bool :=
  match (getV t).decs.find? (fun p => p.1 == q) with
  | some p => unitV q == combo p.2 ((getV t).known.map (kv t))
  | none => false

def checkSess (q : Nat) (x : Nat × Nat × Nat) : Bool :=
  decide (x.1 < 182) && decide (x.2.1 < 182) && !(x.1 == x.2.1) &&
  decOk q x.2.1 &&
  phi x.2.2 x.1 == 0 && phi x.2.2 x.2.1 == 5 &&
  allIdx (fun u d => d.outs.all (fun p => lip x.2.2 u p.1)) 0 vdata

def numEdges : Nat := ((List.range 182).map fun u => (getV u).outs.length).sum

theorem vdata_length : vdata.length = 182 := by decide +kernel
theorem sess_length : sess.length = 157 := by decide +kernel
theorem numEdges_eq : numEdges = 735 := by decide +kernel
theorem checkVertices : allIdx checkVertex 0 vdata = true := by decide +kernel
theorem checkSessions : allIdx checkSess 0 sess = true := by decide +kernel

end InfoTheory.Solutions.LiLi.BH
