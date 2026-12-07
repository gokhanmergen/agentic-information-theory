import Mathlib

/-!
# A rate-`8/13` `F₂`-linear MDS-TPIR scheme over `F₄` storage: finite certificates

Setting: `(N, K, T, M) = (4, 2, 2, 2)`.  Each file is `(a, b) ∈ F₄² × F₄²` (two stripes, `K = 2`),
and the four servers store `a`, `b`, `a + b`, `a + ω b` (the `[4, 2]` MDS code with columns
`(1,0), (0,1), (1,1), (1,ω)`).

Encodings (all on `Nat`, so that the kernel evaluates with its accelerated bit operations):
* an `F₄` element is `c₀ + 2 c₁ ↔ c₀ + c₁ ω` (`0, 1, 2, 3 = 0, 1, ω, ω²`), with `ω² = ω + 1`;
* a vector `(x₀, x₁) ∈ F₄²` is `x₀ + 4 x₁` (`< 16`);
* an `F₂`-linear functional on `F₄²` is `x ↦ Tr(w₀ x₀ + w₁ x₁)` for a unique `w ∈ F₄²`
  (`Tr z = z + z²`); it is encoded by `w`;
* a server functional on both files is `f = w + 16 w'` (`< 256`): `Tr(w·share₁) + Tr(w'·share₂)`;
* a functional on one file `(a, b)` is `u = u_a + 16 u_b` (`< 256`), acting as
  `Tr(u_a · a) + Tr(u_b · b)`; on both files it is `u₁ + 256 u₂` (`< 65536`).

Contents:
* `f4` semantics: `pairing_add_left`, `pairing_nondeg` (the trace pairing is bilinear and
  nondegenerate) and `lift_correct` (a server-`n` functional `w` evaluated on the stored share
  equals the file functional `lift n w` evaluated on `(a, b)`, for all `w, a, b`).
* `gl_commutes_tau`: the 180 matrices of `GL₂(F₄)` commute with `τ = ω ·`, so randomising
  the query vectors by `w ↦ w g` is compatible with `lift` (`lift_equivariant`).
* `decoders_ok`: for each of the six query templates, explicit `F₂`-combinations of the 13
  downloaded functionals equal each of the 8 coordinate functionals of file 1 (correctness).
* `privacy_certs`: for each of the six server pairs there are `g, h ∈ GL₂(F₄)` and a permutation
  `π` of the templates such that the demand-2 pair view of template `t` equals the demand-1 pair
  view of template `π t` transformed by `(g, h)`; this yields the seed bijection proving 2-privacy.

The assembly of these certificates into a scheme in the sense of the catalog's
`HasMDSTPIRRate` model is the argument in the accompanying attempt file, where it is also
verified end to end by exhaustive exact enumeration.
-/

namespace InfoTheory.PaperProofs.MdsPirSubfieldScheme

/-! ## `F₄` arithmetic on codes `0..3` -/

/-- Multiplication in `F₄ = F₂[ω]/(ω² + ω + 1)` on codes `c₀ + 2 c₁`. -/
def fmul (x y : Nat) : Nat :=
  let a0 := x % 2
  let a1 := x / 2 % 2
  let b0 := y % 2
  let b1 := y / 2 % 2
  ((a0 * b0 + a1 * b1) % 2) + 2 * ((a0 * b1 + a1 * b0 + a1 * b1) % 2)

/-- Addition in `F₄` (and in `F₄²`, `F₂ⁿ`): bitwise xor. -/
def fadd (x y : Nat) : Nat := x ^^^ y

/-- Absolute trace `F₄ → F₂`, `Tr z = z + z²`. -/
def ftr (z : Nat) : Nat := if z = 2 ∨ z = 3 then 1 else 0

/-- Components of a vector code `x₀ + 4 x₁`. -/
def c0 (v : Nat) : Nat := v % 4
def c1 (v : Nat) : Nat := v / 4 % 4
def vmk (x0 x1 : Nat) : Nat := x0 + 4 * x1

/-- Scalar multiple `s • v` in `F₄²`. -/
def smul (s v : Nat) : Nat := vmk (fmul s (c0 v)) (fmul s (c1 v))

/-- The twist `τ w = ω w` (`ω` has code `2`). -/
def tau (w : Nat) : Nat := smul 2 w

/-- Trace pairing `⟨w, x⟩ = Tr(w₀ x₀ + w₁ x₁) ∈ {0,1}`. -/
def pairing (w x : Nat) : Nat := ftr (fadd (fmul (c0 w) (c0 x)) (fmul (c1 w) (c1 x)))

/-- Share stored at server `n ∈ {0,1,2,3}` for the file `(a, b)`: `a, b, a + b, a + ω b`. -/
def share (n a b : Nat) : Nat :=
  match n with
  | 0 => a
  | 1 => b
  | 2 => fadd a b
  | _ => fadd a (smul 2 b)

/-- The file functional induced by the server-`n` functional `w` (code `u_a + 16 u_b`). -/
def lift (n w : Nat) : Nat :=
  match n with
  | 0 => w
  | 1 => 16 * w
  | 2 => w + 16 * w
  | _ => w + 16 * tau w

/-- Evaluation of a file functional `u = u_a + 16 u_b` on `(a, b)`. -/
def fileEval (u a b : Nat) : Nat := (pairing (u % 16) a + pairing (u / 16) b) % 2

/-- The pairing is additive in the functional. -/
theorem pairing_add_left :
    (List.range 16).all (fun w => (List.range 16).all (fun w' => (List.range 16).all (fun x =>
      pairing (fadd w w') x == (pairing w x + pairing w' x) % 2))) = true := by
  decide +kernel

/-- The pairing is nondegenerate: the four unit functionals determine `x ∈ F₄²`. -/
theorem pairing_nondeg :
    (List.range 16).all (fun x => (List.range 16).all (fun y =>
      (x == y) || (List.range 4).any (fun e => pairing (2 ^ e) x != pairing (2 ^ e) y))) = true := by
  decide +kernel

/-- Semantics of `lift`: for every server `n`, server functional `w` and file `(a, b)`,
`⟨w, share n a b⟩ = fileEval (lift n w) a b`. -/
theorem lift_correct :
    (List.range 4).all (fun n => (List.range 16).all (fun w => (List.range 16).all (fun a =>
      (List.range 16).all (fun b => pairing w (share n a b) == fileEval (lift n w) a b)))) = true := by
  decide +kernel

/-- The 2×2 matrix `g = (p, q; r, s)` over `F₄` acting on row vectors: `(x₀, x₁) ↦ (x₀ p + x₁ r, x₀ q + x₁ s)`. -/
def act (g : Nat × Nat × Nat × Nat) (v : Nat) : Nat :=
  vmk (fadd (fmul (c0 v) g.1) (fmul (c1 v) g.2.2.1)) (fadd (fmul (c0 v) g.2.1) (fmul (c1 v) g.2.2.2))

/-- All matrices over `F₄` with nonzero determinant (`GL₂(F₄)`, 180 elements). -/
def glF4 : List (Nat × Nat × Nat × Nat) :=
  ((List.range 4).flatMap fun p => (List.range 4).flatMap fun q =>
    (List.range 4).flatMap fun r => (List.range 4).map fun s => (p, q, r, s)).filter
    fun g => fadd (fmul g.1 g.2.2.2) (fmul g.2.1 g.2.2.1) != 0

theorem glF4_length : glF4.length = 180 := by decide +kernel

/-- Every element of `GL₂(F₄)` acts bijectively and commutes with `τ`. -/
theorem gl_commutes_tau :
    glF4.all (fun g => (List.range 16).all (fun w => act g (tau w) == tau (act g w)) &&
      (List.range 16).all (fun w => (List.range 16).all (fun w' => (w == w') || act g w != act g w'))) = true := by
  decide +kernel

/-- Consequently `lift n (w g) = (g ⊕ g) (lift n w)` coordinatewise. -/
theorem lift_equivariant :
    glF4.all (fun g => (List.range 4).all (fun n => (List.range 16).all (fun w =>
      lift n (act g w) == act g (lift n w % 16) + 16 * act g (lift n w / 16)))) = true := by
  decide +kernel

/-! ## The six templates (demand 1) -/

/-- Downloaded server functionals (`w + 16 w'`) of template `t` at server `n`
(servers `0,1,2` download 3 bits, server `3` downloads 4 bits). -/
def template : List (List (List Nat)) :=
  [ [[1, 64, 20], [1, 144, 24], [12, 16, 229], [2, 5, 64, 160]],
    [[1, 64, 20], [8, 144, 17], [5, 240, 25], [2, 5, 64, 160]],
    [[4, 16, 65], [9, 128, 17], [9, 224, 21], [2, 5, 64, 160]],
    [[4, 16, 65], [9, 16, 129], [5, 240, 25], [2, 5, 64, 160]],
    [[5, 80, 17], [1, 16, 136], [12, 16, 229], [2, 5, 64, 160]],
    [[5, 80, 17], [8, 128, 17], [9, 224, 21], [2, 5, 64, 160]] ]

/-- Lift of a server functional `f = w + 16 w'` at server `n` to a functional on both files. -/
def lift2 (n f : Nat) : Nat := lift n (f % 16) + 256 * lift n (f / 16)

/-- The 13 downloaded functionals of a template, as functionals on both files. -/
def downloads (tpl : List (List Nat)) : List Nat :=
  (List.range 4).flatMap fun n => (tpl.getD n []).map (lift2 n)

def xorSel (vs : List Nat) (sel : Nat) : Nat :=
  ((List.range vs.length).filter (fun i => sel.testBit i)).foldl (fun acc i => acc ^^^ vs.getD i 0) 0

/-- Decoder certificates: `decoder[t][e]` selects downloads whose sum is the `e`-th coordinate
functional of file 1. -/
def decoder : List (List Nat) :=
  [ [1, 1709, 2198, 4459, 8, 1189, 4495, 2098],
    [1, 7869, 4230, 4523, 2098, 5263, 6389, 8],
    [2068, 3613, 1, 2140, 6320, 5293, 2359, 6328],
    [4230, 5775, 1, 4508, 6306, 3117, 2149, 6314],
    [148, 3771, 149, 6636, 8, 3251, 4491, 2226],
    [2070, 7865, 2071, 4334, 6320, 1033, 2355, 8] ]

/-- Correctness certificate: each template downloads `3 + 3 + 3 + 4 = 13` bits, and the 8
coordinate functionals of file 1 are explicit sums of the downloaded functionals. -/
theorem decoders_ok :
    (List.range 6).all (fun t =>
      ((template.getD t []).map List.length == [3, 3, 3, 4]) &&
      (List.range 8).all (fun e =>
        xorSel (downloads (template.getD t [])) ((decoder.getD t []).getD e 0) == 2 ^ e)) = true := by
  decide +kernel

/-! ## Privacy certificates -/

/-- Membership bitmask (over the 256 server functionals) of the `F₂`-span of a list. -/
def spanList (vs : List Nat) : List Nat :=
  vs.foldl (fun s v => s ++ s.map (fun x => x ^^^ v)) [0]

def spanMask (vs : List Nat) : Nat := (spanList vs).foldl (fun m x => m ||| 2 ^ x) 0

/-- Exchange the roles of the two files in a server functional (the demand-2 query). -/
def swapF (f : Nat) : Nat := f / 16 + 16 * (f % 16)

/-- Apply `g` to the file-1 part and `h` to the file-2 part of a server functional. -/
def actF (g h : Nat × Nat × Nat × Nat) (f : Nat) : Nat := act g (f % 16) + 16 * act h (f / 16)

def pairs : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- For each server pair: the template permutation `π` and the group elements `(g, h)`. -/
def privCert : List (List Nat × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)) :=
  [ ([3, 2, 1, 0, 4, 5], (1, 0, 0, 1), (1, 0, 0, 1)),
    ([1, 0, 5, 4, 3, 2], (0, 1, 1, 1), (1, 1, 1, 0)),
    ([4, 5, 2, 3, 0, 1], (1, 1, 1, 0), (0, 1, 1, 1)),
    ([5, 1, 4, 3, 2, 0], (0, 2, 3, 1), (1, 2, 3, 0)),
    ([0, 4, 2, 5, 1, 3], (1, 2, 3, 0), (0, 2, 3, 1)),
    ([0, 2, 1, 5, 4, 3], (0, 3, 2, 0), (0, 3, 2, 0)) ]

/-- Privacy certificate: for every pair `(i, j)` (index `k`), `π` is a permutation of the six
templates, `g, h ∈ GL₂(F₄)`, and for every template `t` the swapped (demand-2) query spaces of
`t` at servers `i, j` equal the `(g, h)`-transforms of the demand-1 query spaces of `π t`. -/
theorem privacy_certs :
    (List.range 6).all (fun k =>
      let ij := pairs.getD k (0, 0)
      let c := privCert.getD k ([], (0, 0, 0, 0), (0, 0, 0, 0))
      let π := c.1
      let g := c.2.1
      let h := c.2.2
      (π.length == 6) && (List.range 6).all (fun t => π.contains t) &&
      glF4.contains g && glF4.contains h &&
      (List.range 6).all (fun t =>
        let T := template.getD t []
        let T' := template.getD (π.getD t 0) []
        [ij.1, ij.2].all (fun n =>
          spanMask ((T.getD n []).map swapF) == spanMask ((T'.getD n []).map (actF g h))))) = true := by
  decide +kernel

end InfoTheory.PaperProofs.MdsPirSubfieldScheme

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MdsPirSubfieldScheme.pairing_add_left,
      ``InfoTheory.PaperProofs.MdsPirSubfieldScheme.pairing_nondeg,
      ``InfoTheory.PaperProofs.MdsPirSubfieldScheme.lift_correct,
      ``InfoTheory.PaperProofs.MdsPirSubfieldScheme.glF4_length,
      ``InfoTheory.PaperProofs.MdsPirSubfieldScheme.gl_commutes_tau,
      ``InfoTheory.PaperProofs.MdsPirSubfieldScheme.lift_equivariant,
      ``InfoTheory.PaperProofs.MdsPirSubfieldScheme.decoders_ok,
      ``InfoTheory.PaperProofs.MdsPirSubfieldScheme.privacy_certs] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
