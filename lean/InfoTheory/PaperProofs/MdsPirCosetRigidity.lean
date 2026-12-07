import Mathlib

/-!
# Coset rigidity of answer functions on linear `[4,2]` MDS storage

Setting (one file of a two-file MDS-TPIR scheme, one fixed seed): the shares of a file
`(c, d)` at the four servers are `c`, `d`, `c + d`, `c + φ d`, where `φ` is an additive
endomorphism of the share group (`φ = λ •` for the scalar code `(c, d, c + d, c + λ d)`).
Answers are arbitrary functions of the local share: `X = f c`, `Y = g (c + d)`,
`Z = h (c + φ d)`.

* `rigidity` : if, given the share `d`, `X` and `Y` determine each other and `X` determines
  `Z`, and if `φ` maps every period of `f` to a period of `f`, then `(X, Y)` determines `Z`
  (for every database).  This holds in particular for `φ = n •` (`rigidity_nsmul`), i.e. for
  any scalar code over a prime field, whatever the (nonlinear) answer functions.
* `f4_*` : over `F₄ ≅ (ZMod 2)²` with `φ` = multiplication by a primitive element, the
  `F₂`-linear answers `X = Y = Z = snd` satisfy both bijective relations, yet
  `(X, Y, Z)` is uniform on `(ZMod 2)³` (every value has exactly two preimages among the
  16 databases), so `Z` is independent of `(X, Y)`.
-/

namespace InfoTheory.PaperProofs.MdsPirCosetRigidity

section General

variable {G α β γ : Type*} [AddCommGroup G]

/-- `ε` is a period of `f`. -/
def IsPeriod (f : G → α) (ε : G) : Prop := ∀ y, f y = f (y + ε)

theorem isPeriod_add {f : G → α} {a b : G} (ha : IsPeriod f a) (hb : IsPeriod f b) :
    IsPeriod f (a + b) := by
  intro y
  rw [ha y, hb (y + a), add_assoc]

theorem isPeriod_nsmul {f : G → α} {a : G} (ha : IsPeriod f a) (n : ℕ) :
    IsPeriod f (n • a) := by
  induction n with
  | zero => intro y; simp
  | succ k ih =>
    rw [succ_nsmul]
    exact isPeriod_add ih ha

/-- Every difference of an `f`-fiber is a period of `f`, when `f` and `g (· + d)` induce the
same partition for every `d`. -/
theorem isPeriod_of_fiber (f : G → α) (g : G → β)
    (H1 : ∀ c c' d : G, f c = f c' ↔ g (c + d) = g (c' + d))
    {x x' : G} (hx : f x = f x') : IsPeriod f (x' - x) := by
  intro y
  have h := (H1 x x' (y - x)).1 hx
  have e1 : x + (y - x) = y + 0 := by abel
  have e2 : x' + (y - x) = (y + (x' - x)) + 0 := by abel
  rw [e1, e2] at h
  exact (H1 y (y + (x' - x)) 0).2 h

/-- **Coset rigidity.**  Let `f`, `g (· + d)` induce the same partition for every `d`, let
`f c = f c'` force `h (c + φ d) = h (c' + φ d)`, and let `φ` preserve the periods of `f`.
Then `f c` and `g (c + d)` determine `h (c + φ d)`. -/
theorem rigidity (f : G → α) (g : G → β) (h : G → γ) (φ : G →+ G)
    (H1 : ∀ c c' d : G, f c = f c' ↔ g (c + d) = g (c' + d))
    (H2 : ∀ c c' d : G, f c = f c' → h (c + φ d) = h (c' + φ d))
    (hφ : ∀ e : G, IsPeriod f e → IsPeriod f (φ e))
    (c d c' d' : G) (hX : f c = f c') (hY : g (c + d) = g (c' + d')) :
    h (c + φ d) = h (c' + φ d') := by
  -- `c'' := c' + d' - d` has `c'' + d = c' + d'`, hence `f c = f c''`.
  have hY' : g (c + d) = g ((c' + d' - d) + d) := by
    rw [hY]; congr 1; abel
  have hc'' : f c = f (c' + d' - d) := (H1 c (c' + d' - d) d).2 hY'
  have pδ : IsPeriod f (c' - c) := isPeriod_of_fiber f g H1 hX
  have pδε : IsPeriod f (c' + d' - d - c) := isPeriod_of_fiber f g H1 hc''
  -- the difference `d' - d` is a period
  have pε : IsPeriod f (d' - d) := by
    intro y
    have h1 := pδ (y + (d' - d))
    have h2 := pδε y
    have e : y + (d' - d) + (c' - c) = y + (c' + d' - d - c) := by abel
    rw [e] at h1
    rw [h1, ← h2]
  have pφε : IsPeriod f (φ (d' - d)) := hφ _ pε
  have pall : IsPeriod f ((c' - c) + φ (d' - d)) := isPeriod_add pδ pφε
  have hfc : f c = f (c + ((c' - c) + φ (d' - d))) := pall c
  have := H2 c (c + ((c' - c) + φ (d' - d))) d hfc
  rw [this]
  congr 1
  rw [map_sub]
  abel

/-- Rigidity for a scalar code `(c, d, c + d, c + n d)` with an integer coefficient `n`
(every coefficient of a code over a prime field is of this form). -/
theorem rigidity_nsmul (f : G → α) (g : G → β) (h : G → γ) (n : ℕ)
    (H1 : ∀ c c' d : G, f c = f c' ↔ g (c + d) = g (c' + d))
    (H2 : ∀ c c' d : G, f c = f c' → h (c + n • d) = h (c' + n • d))
    (c d c' d' : G) (hX : f c = f c') (hY : g (c + d) = g (c' + d')) :
    h (c + n • d) = h (c' + n • d') :=
  rigidity f g h (nsmulAddMonoidHom n) H1 H2
    (fun _ hε => isPeriod_nsmul hε n) c d c' d' hX hY

end General

section F4

/-- `F₄ = F₂[ω]/(ω² + ω + 1)` in the basis `(1, ω)`, as an additive group. -/
abbrev F4 := ZMod 2 × ZMod 2

/-- Multiplication by `ω`: `(x + y ω) ω = y + (x + y) ω`. -/
def mulω : F4 →+ F4 where
  toFun p := (p.2, p.1 + p.2)
  map_zero' := by decide
  map_add' := by decide

/-- The code `(c, d, c + d, c + ω d)` is MDS: `ω` and `ω - 1` are invertible. -/
theorem f4_mds : Function.Bijective mulω ∧ Function.Bijective (fun p : F4 => mulω p - p) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- `ω` is not an integer multiple of the identity. -/
theorem f4_mulω_not_scalar : ∀ n : ℕ, ∃ p : F4, mulω p ≠ n • p := by
  intro n
  refine ⟨(1, 0), fun h => ?_⟩
  have h2 := congrArg Prod.snd h
  simp [mulω] at h2

/-- Hypothesis `H1` for the `F₂`-linear answer `snd`. -/
theorem f4_H1 : ∀ c c' d : F4, c.2 = c'.2 ↔ (c + d).2 = (c' + d).2 := by decide

/-- Hypothesis `H2` (both directions) for `snd` and the twist `ω`. -/
theorem f4_H2 : ∀ c c' d : F4, c.2 = c'.2 ↔ (c + mulω d).2 = (c' + mulω d).2 := by decide

/-- The conclusion of `rigidity` fails for `φ = ω`. -/
theorem f4_not_rigid : ∃ c d c' d' : F4, c.2 = c'.2 ∧ (c + d).2 = (c' + d').2 ∧
    (c + mulω d).2 ≠ (c' + mulω d').2 := ⟨0, 0, 0, (1, 0), by decide⟩

/-- `(X, Y, Z) = (c.2, (c + d).2, (c + ω d).2)` takes every value in `(ZMod 2)³` for exactly
two of the 16 databases, so for uniform `(c, d)` the three answers are independent uniform
bits. -/
theorem f4_uniform : ∀ v : ZMod 2 × ZMod 2 × ZMod 2,
    (Finset.univ.filter (fun cd : F4 × F4 =>
      (cd.1.2, (cd.1 + cd.2).2, (cd.1 + mulω cd.2).2) = v)).card = 2 := by decide

end F4

end InfoTheory.PaperProofs.MdsPirCosetRigidity

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MdsPirCosetRigidity.rigidity,
      ``InfoTheory.PaperProofs.MdsPirCosetRigidity.rigidity_nsmul,
      ``InfoTheory.PaperProofs.MdsPirCosetRigidity.f4_mds,
      ``InfoTheory.PaperProofs.MdsPirCosetRigidity.f4_mulω_not_scalar,
      ``InfoTheory.PaperProofs.MdsPirCosetRigidity.f4_H1,
      ``InfoTheory.PaperProofs.MdsPirCosetRigidity.f4_H2,
      ``InfoTheory.PaperProofs.MdsPirCosetRigidity.f4_not_rigid,
      ``InfoTheory.PaperProofs.MdsPirCosetRigidity.f4_uniform] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
