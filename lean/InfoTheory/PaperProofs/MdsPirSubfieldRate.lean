import Mathlib
import InfoTheory.Problems.PirCodedCollusionCapacity
import InfoTheory.Known.Certificates.PirCodedCollusionCapacity
import InfoTheory.PaperProofs.MdsPirSubfieldScheme

/-!
# The rate-`8/13` `F₂`-linear MDS-TPIR scheme, assembled in the frozen model

This module turns the finite certificates of `InfoTheory.PaperProofs.MdsPirSubfieldScheme`
into a scheme in the exact sense of the catalog predicate
`InfoTheory.Problems.PirCodedCollusionCapacity.HasMDSTPIRRate`, at
`(N, K, T, M) = (4, 2, 2, 2)` over a field `F4` with four elements:

* `hasRate_8_13 : HasMDSTPIRRate F4 4 2 2 2 (8 / 13)`;
* `capacity_ge_8_13 : 8 / 13 ≤ mdsTPirCapacity 4 2 2 2`.

## The scheme

* Storage: file `m` is `W m : Matrix (Fin 2) (Fin 2) F4` (`L = 2` stripes `ℓ`, `K = 2` message
  symbols `r`), and server `n` stores `W m *ᵥ col n` with generator columns
  `(1,0), (0,1), (1,1), (1,ω)`.
* A *server functional* `f : Fin 2 → Fin 2 → F4` acts on the stored pair of shares `s` by the
  `F₂`-valued trace form `sval f s = Tr (∑ m, f m ⬝ᵥ s m)`.
* Seed `(t, g, h, A)`: a template `t : Fin 6`, `g, h ∈ GL₂(F₄)`, and for every server `n` an
  `F₂`-basis change `A n ∈ GL_{d n}(F₂)` (`d = (3, 3, 3, 4)`).
* Demand `0`: server `n` receives the ordered list `A n • (Φ_{g,h} ∘ B t n)` of `d n` server
  functionals, where `B` are the six templates of the certificate module and
  `Φ_{g,h} f = (f 0 ᵥ* g, f 1 ᵥ* h)`. Demand `1`: the same list with the two files exchanged.
* Answer: the `d n` trace bits, i.e. `D n = 2 ^ d n`, so `∑ log₂ D = 13` and the rate is
  `L K log₂ 4 / 13 = 8/13`.
* Decoder: any database consistent with the answers (a choice function); correctness is the
  statement that the answers determine the demanded file.

Compared with the certificate module, the query is an *ordered basis* randomised by `A`, so that
privacy is an exact equality of query values; the span-level certificates there are refined
here to explicit `F₂` change-of-basis matrices (`Mraw`, `Minv`). The template data and the
privacy permutations and group elements are tied to the certificate module's `template` and
`privCert` lists by `tplP_eq_template` and `privData_eq`.

All finite facts are checked with `decide` (kernel evaluation, no `native_decide`).
-/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.MdsPirSubfieldRate

/-! ## The field with four elements -/

/-- `F₄ = {0, 1, ω, ω²}` with `ω² = ω + 1`; constructors `O, I, W, V = 0, 1, ω, ω²`. -/
inductive F4 | O | I | W | V
  deriving DecidableEq, Repr

namespace F4

instance : Fintype F4 := ⟨⟨{O, I, W, V}, by decide⟩, fun x => by cases x <;> decide⟩

def add : F4 → F4 → F4
  | O, x => x
  | x, O => x
  | I, I => O | I, W => V | I, V => W
  | W, I => V | W, W => O | W, V => I
  | V, I => W | V, W => I | V, V => O

def mul : F4 → F4 → F4
  | O, _ => O
  | _, O => O
  | I, x => x
  | x, I => x
  | W, W => V | W, V => I
  | V, W => I | V, V => W

def inv : F4 → F4
  | O => O | I => I | W => V | V => W

instance : Zero F4 := ⟨O⟩
instance : One F4 := ⟨I⟩
instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨id⟩
instance : Inv F4 := ⟨inv⟩

instance instField : Field F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨O, I, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

theorem card_F4 : Fintype.card F4 = 4 := rfl

/-- `F₄` as an `F₂`-vector space. -/
instance instModule : Module (ZMod 2) F4 where
  smul c x := if c = 0 then 0 else x
  one_smul := by decide
  mul_smul := by decide
  smul_zero := by decide
  smul_add := by decide
  add_smul := by decide
  zero_smul := by decide

instance : IsScalarTower (ZMod 2) F4 F4 := ⟨by decide⟩
instance : SMulCommClass (ZMod 2) F4 F4 := ⟨by decide⟩

/-- The absolute trace `F₄ → F₂`, `Tr z = z + z²`. -/
def trace : F4 →ₗ[ZMod 2] ZMod 2 where
  toFun
    | O => 0 | I => 0 | W => 1 | V => 1
  map_add' := by decide
  map_smul' := by decide

/-- The two trace coordinates `Tr x`, `Tr (ω x)` determine `x`. -/
theorem trace_inj : ∀ a b : F4, trace (I * a) = trace (I * b) → trace (W * a) = trace (W * b) →
    a = b := by decide

end F4

open F4

/-! ## Storage, functionals and the trace form -/

/-- Databases: `W m ℓ r` (file `m`, stripe `ℓ`, message symbol `r`). -/
abbrev DB := Fin 2 → Matrix (Fin 2) (Fin 2) F4

/-- Server functionals `f m ℓ`, and also stored share pairs `s m ℓ`. -/
abbrev SF := Fin 2 → Fin 2 → F4

/-- Generator matrix with columns `(1,0), (0,1), (1,1), (1,ω)`. -/
def G : Matrix (Fin 2) (Fin 4) F4 := !![I, O, I, I; O, I, I, W]

def col (n : Fin 4) : Fin 2 → F4 := fun r => G r n

/-- Shares stored at server `n`. -/
def stored (W : DB) (n : Fin 4) : SF := fun m => W m *ᵥ col n

/-- The trace form as an `F₂`-linear map in the functional. -/
def svalL (s : SF) : SF →ₗ[ZMod 2] ZMod 2 :=
  trace ∘ₗ
    { toFun := fun f => ∑ m, f m ⬝ᵥ s m
      map_add' := fun f f' => by simp [add_dotProduct, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [smul_dotProduct] }

/-- `sval f s = Tr (∑ m, f m ⬝ᵥ s m)`: the bit returned for functional `f` on shares `s`. -/
def sval (f s : SF) : ZMod 2 := svalL s f

theorem sval_def (f s : SF) : sval f s = trace (∑ m, f m ⬝ᵥ s m) := rfl

/-- File functionals and their values `Tr (∑ u m ℓ r * W m ℓ r)`. -/
def fval (u W : DB) : ZMod 2 := trace (∑ m, ∑ ℓ, ∑ r, u m ℓ r * W m ℓ r)

theorem fval_add (u u' W : DB) : fval (u + u') W = fval u W + fval u' W := by
  simp [fval, add_mul, Finset.sum_add_distrib, map_add]

theorem fval_zero (W : DB) : fval 0 W = 0 := by simp [fval]

/-- Lift of a server-`n` functional to a file functional. -/
def lift (n : Fin 4) (f : SF) : DB := fun m => Matrix.of fun ℓ r => f m ℓ * G r n

theorem sval_stored (n : Fin 4) (f : SF) (W : DB) : sval f (stored W n) = fval (lift n f) W := by
  simp only [sval_def, fval, stored, lift, dotProduct, mulVec, col, Matrix.of_apply,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ℓ _ =>
    Finset.sum_congr rfl fun r _ => ?_
  ring

theorem fval_list_sum (L : List DB) (W W' : DB) (h : ∀ u ∈ L, fval u W = fval u W') :
    fval L.sum W = fval L.sum W' := by
  induction L with
  | nil => simp [fval_zero]
  | cons a L ih =>
    simp only [List.sum_cons, fval_add]
    rw [h a (by simp), ih fun u hu => h u (by simp [hu])]

/-- Coordinate file functional `W ↦ Tr (x · W 0 ℓ r)`. -/
def unitU (ℓ r : Fin 2) (x : F4) : DB :=
  fun m => Matrix.of fun ℓ' r' => if m = 0 ∧ ℓ' = ℓ ∧ r' = r then x else 0

theorem fval_unitU (ℓ r : Fin 2) (x : F4) (W : DB) : fval (unitU ℓ r x) W = trace (x * W 0 ℓ r) := by
  simp only [fval, unitU, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases ℓ <;> fin_cases r <;> simp

/-! ## Templates and the decoder certificate -/

/-- Download dimensions: servers `0, 1, 2` return 3 bits, server `3` returns 4 bits. -/
def d : Fin 4 → ℕ := ![3, 3, 3, 4]

theorem d_le (n : Fin 4) : d n ≤ 4 := by fin_cases n <;> decide

/-- Padded templates `tplP t n k` (servers `0,1,2` use `k < 3`; the fourth slot is `0`). -/
def tplP : Fin 6 → Fin 4 → Fin 4 → SF :=
  ![![![![![I, O], ![O, O]], ![![O, O], ![O, I]], ![![O, I], ![I, O]], 0],
      ![![![I, O], ![O, O]], ![![O, O], ![I, W]], ![![O, W], ![I, O]], 0],
      ![![![O, V], ![O, O]], ![![O, O], ![I, O]], ![![I, I], ![W, V]], 0],
      ![![![W, O], ![O, O]], ![![I, I], ![O, O]], ![![O, O], ![O, I]], ![![O, O], ![W, W]]]],
    ![![![![I, O], ![O, O]], ![![O, O], ![O, I]], ![![O, I], ![I, O]], 0],
      ![![![O, W], ![O, O]], ![![O, O], ![I, W]], ![![I, O], ![I, O]], 0],
      ![![![I, I], ![O, O]], ![![O, O], ![V, V]], ![![I, W], ![I, O]], 0],
      ![![![W, O], ![O, O]], ![![I, I], ![O, O]], ![![O, O], ![O, I]], ![![O, O], ![W, W]]]],
    ![![![![O, I], ![O, O]], ![![O, O], ![I, O]], ![![I, O], ![O, I]], 0],
      ![![![I, W], ![O, O]], ![![O, O], ![O, W]], ![![I, O], ![I, O]], 0],
      ![![![I, W], ![O, O]], ![![O, O], ![W, V]], ![![I, I], ![I, O]], 0],
      ![![![W, O], ![O, O]], ![![I, I], ![O, O]], ![![O, O], ![O, I]], ![![O, O], ![W, W]]]],
    ![![![![O, I], ![O, O]], ![![O, O], ![I, O]], ![![I, O], ![O, I]], 0],
      ![![![I, W], ![O, O]], ![![O, O], ![I, O]], ![![I, O], ![O, W]], 0],
      ![![![I, I], ![O, O]], ![![O, O], ![V, V]], ![![I, W], ![I, O]], 0],
      ![![![W, O], ![O, O]], ![![I, I], ![O, O]], ![![O, O], ![O, I]], ![![O, O], ![W, W]]]],
    ![![![![I, I], ![O, O]], ![![O, O], ![I, I]], ![![I, O], ![I, O]], 0],
      ![![![I, O], ![O, O]], ![![O, O], ![I, O]], ![![O, W], ![O, W]], 0],
      ![![![O, V], ![O, O]], ![![O, O], ![I, O]], ![![I, I], ![W, V]], 0],
      ![![![W, O], ![O, O]], ![![I, I], ![O, O]], ![![O, O], ![O, I]], ![![O, O], ![W, W]]]],
    ![![![![I, I], ![O, O]], ![![O, O], ![I, I]], ![![I, O], ![I, O]], 0],
      ![![![O, W], ![O, O]], ![![O, O], ![O, W]], ![![I, O], ![I, O]], 0],
      ![![![I, W], ![O, O]], ![![O, O], ![W, V]], ![![I, I], ![I, O]], 0],
      ![![![W, O], ![O, O]], ![![I, I], ![O, O]], ![![O, O], ![O, I]], ![![O, O], ![W, W]]]]]


/-- The ordered template basis of server `n` in template `t`. -/
def B (t : Fin 6) (n : Fin 4) : Fin (d n) → SF := fun k => tplP t n (Fin.castLE (d_le n) k)

/-- `F₄` code `c₀ + 2 c₁ ↔ c₀ + c₁ ω` of the certificate module. -/
def code : F4 → ℕ
  | O => 0 | I => 1 | W => 2 | V => 3

/-- Code `w + 16 w'` (`w = x₀ + 4 x₁`) of a server functional in the certificate module. -/
def sfCode (f : SF) : ℕ :=
  code (f 0 0) + 4 * code (f 0 1) + 16 * (code (f 1 0) + 4 * code (f 1 1))

/-- Data provenance: the templates are those of `MdsPirSubfieldScheme.template`. -/
theorem tplP_eq_template : ∀ t : Fin 6, ∀ n : Fin 4, ∀ k : Fin 4,
    (((MdsPirSubfieldScheme.template.getD t []).getD n []).length = d n) ∧
    (k.val < d n → sfCode (tplP t n k) =
      ((MdsPirSubfieldScheme.template.getD t []).getD n []).getD k 0) := by
  decide

/-- Decoder selections: `decSel t e` lists download indices `(n, k)` whose lifts sum to the
`e`-th coordinate functional of file `0`. -/
def decSel : Fin 6 → Fin 8 → List (Fin 4 × Fin 4) :=
  ![![[(0, 0)], [(0, 0), (0, 2), (1, 0), (1, 2), (2, 1), (3, 0), (3, 1)], [(1, 0)], [(0, 0), (0, 2), (1, 2), (2, 1), (3, 1)], [(0, 1), (0, 2), (1, 1), (2, 1), (3, 2)], [(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 2), (3, 3)], [(0, 0), (0, 1), (0, 2), (1, 0), (2, 1), (2, 2), (3, 3)], [(0, 1), (1, 1), (1, 2), (3, 2)]],
    ![[(0, 0)], [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3)], [(0, 1), (1, 1), (1, 2), (3, 2)], [(0, 0), (0, 1), (0, 2), (1, 0), (2, 1), (3, 1), (3, 3)], [(0, 1), (0, 2), (2, 1), (3, 3)], [(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2), (3, 3)], [(0, 0), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (3, 2), (3, 3)], [(1, 0)]],
    ![[(0, 2), (1, 1), (3, 2)], [(0, 0), (0, 2), (1, 0), (1, 1), (3, 0), (3, 1), (3, 2)], [(1, 1), (1, 2), (2, 1), (3, 2), (3, 3)], [(0, 0), (0, 2), (1, 0), (1, 2), (2, 1), (3, 1), (3, 3)], [(0, 0)], [(0, 2), (1, 0), (1, 1), (2, 0), (3, 2)], [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 2)], [(1, 0), (1, 1), (1, 2), (2, 1), (3, 2), (3, 3)]],
    ![[(0, 1), (0, 2), (2, 1), (3, 3)], [(0, 0), (0, 1), (0, 2), (1, 0), (2, 1), (3, 0), (3, 1), (3, 3)], [(0, 1), (1, 2), (2, 1), (3, 2), (3, 3)], [(0, 0), (0, 2), (1, 0), (1, 2), (3, 1), (3, 2)], [(0, 0)], [(0, 2), (1, 0), (1, 1), (2, 1), (2, 2), (3, 3)], [(0, 0), (0, 2), (1, 2), (2, 0), (3, 2)], [(0, 1), (1, 0), (1, 2), (2, 1), (3, 2), (3, 3)]],
    ![[(0, 2), (1, 1), (2, 1)], [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 0), (3, 1), (3, 2)], [(1, 0)], [(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2)], [(0, 0), (0, 2), (1, 1), (2, 1)], [(0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2), (3, 2), (3, 3)], [(0, 0), (0, 1), (1, 0), (2, 1), (2, 2), (3, 3)], [(0, 1), (1, 1), (1, 2), (2, 1), (3, 2)]],
    ![[(0, 1), (0, 2), (1, 1), (3, 2)], [(0, 0), (1, 0), (1, 1), (1, 2), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3)], [(1, 1), (1, 2), (2, 1), (3, 2), (3, 3)], [(0, 0), (1, 0), (3, 1)], [(0, 0), (0, 1), (0, 2), (1, 1), (3, 2)], [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (3, 3)], [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2)], [(1, 0)]]]

/-- Coordinates `(ℓ, r, x)` of the eight trace coordinates `Tr (x W 0 ℓ r)`, `x ∈ {1, ω}`. -/
def coordE : Fin 8 → Fin 2 × Fin 2 × F4 :=
  ![(0, 0, I), (0, 0, W), (0, 1, I), (0, 1, W), (1, 0, I), (1, 0, W), (1, 1, I), (1, 1, W)]

/-- Decoder certificate (field level): for every template `t` and coordinate `e`, the selected
downloads are genuine (`k < d n`) and their lifts sum to the `e`-th coordinate functional. -/
theorem decoder_cert : ∀ t : Fin 6, ∀ e : Fin 8,
    (∀ p ∈ decSel t e, p.2.val < d p.1) ∧
    ((decSel t e).map fun p => lift p.1 (tplP t p.1 p.2)).sum =
      unitU (coordE e).1 (coordE e).2.1 (coordE e).2.2 := by
  decide

/-- Each template decodes file `0`: if all downloaded bits agree on `W` and `W'`, then
`W 0 = W' 0`. -/
theorem tpl_decode (t : Fin 6) (W W' : DB)
    (h : ∀ n (k : Fin (d n)), sval (B t n k) (stored W n) = sval (B t n k) (stored W' n)) :
    W 0 = W' 0 := by
  have hc : ∀ e : Fin 8, trace ((coordE e).2.2 * W 0 (coordE e).1 (coordE e).2.1) =
      trace ((coordE e).2.2 * W' 0 (coordE e).1 (coordE e).2.1) := by
    intro e
    obtain ⟨hsel, hsum⟩ := decoder_cert t e
    rw [← fval_unitU, ← fval_unitU, ← hsum]
    apply fval_list_sum
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    have := h p.1 ⟨p.2.val, hsel p hp⟩
    simp only [B, sval_stored] at this
    have hk : Fin.castLE (d_le p.1) ⟨p.2.val, hsel p hp⟩ = p.2 := Fin.ext rfl
    rwa [hk] at this
  funext ℓ r
  apply trace_inj
  · fin_cases ℓ <;> fin_cases r
    exacts [hc 0, hc 2, hc 4, hc 6]
  · fin_cases ℓ <;> fin_cases r
    exacts [hc 1, hc 3, hc 5, hc 7]

/-! ## Randomisation and the change-of-basis algebra -/

abbrev GL2 := GL (Fin 2) F4

/-- `Φ_{g,h} f = (f 0 ᵥ* g, f 1 ᵥ* h)`: `g` acts on the file-`0` part, `h` on the file-`1` part. -/
def phiL (g h : Matrix (Fin 2) (Fin 2) F4) : SF →ₗ[ZMod 2] SF where
  toFun f := fun m => f m ᵥ* (![g, h] m)
  map_add' f f' := by funext m; simp [add_vecMul]
  map_smul' c f := by funext m; simp [smul_vecMul]

/-- Exchange of the two files in a server functional. -/
def swapL : SF →ₗ[ZMod 2] SF where
  toFun f := fun m => f (1 - m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem phi_swap (g h : Matrix (Fin 2) (Fin 2) F4) (f : SF) :
    swapL (phiL g h f) = phiL h g (swapL f) := by
  funext m; fin_cases m <;> rfl

theorem phi_comp (g h g' h' : Matrix (Fin 2) (Fin 2) F4) (f : SF) :
    phiL h g (phiL g' h' f) = phiL (g' * h) (h' * g) f := by
  funext m; fin_cases m <;> simp [phiL, vecMul_vecMul]

/-- `F₂`-combination of an ordered list of functionals: `(A • B) i = ∑ l, A i l • B l`. -/
def bmul {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (Bv : Fin k → SF) : Fin k → SF :=
  fun i => ∑ l, A i l • Bv l

theorem map_bmul {k : ℕ} (L : SF →ₗ[ZMod 2] SF) (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (Bv : Fin k → SF) : (fun i => L (bmul A Bv i)) = bmul A (fun i => L (Bv i)) := by
  funext i; simp [bmul, map_sum, map_smul]

theorem bmul_bmul {k : ℕ} (A M : Matrix (Fin k) (Fin k) (ZMod 2)) (Bv : Fin k → SF) :
    bmul A (bmul M Bv) = bmul (A * M) Bv := by
  funext i
  simp only [bmul, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem sval_bmul {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (Bv : Fin k → SF) (i : Fin k)
    (s : SF) : sval (bmul A Bv i) s = ∑ l, A i l * sval (Bv l) s := by
  simp [sval, bmul, map_sum, map_smul]

theorem sval_phi (g h : Matrix (Fin 2) (Fin 2) F4) (f s : SF) :
    sval (phiL g h f) s = sval f (fun m => ![g, h] m *ᵥ s m) := by
  simp only [sval_def, phiL, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  exact Finset.sum_congr rfl fun m _ => (dotProduct_mulVec _ _ _).symm

theorem sval_swap (f s : SF) : sval (swapL f) s = sval f (fun m => s (1 - m)) := by
  simp only [sval_def, swapL, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two]
  rw [add_comm]; rfl

/-! ## The scheme -/

/-- Seeds `(t, g, h, A)`. -/
abbrev Seed := Fin 6 × GL2 × GL2 × ((n : Fin 4) → GL (Fin (d n)) (ZMod 2))

instance : Nonempty Seed := ⟨(0, 1, 1, fun _ => 1)⟩

/-- Demand-`0` query (ordered list of `d n` server functionals) at server `n`. -/
def raw0 (u : Seed) (n : Fin 4) : Fin (d n) → SF :=
  bmul (u.2.2.2 n : Matrix (Fin (d n)) (Fin (d n)) (ZMod 2)) fun k => phiL u.2.1 u.2.2.1 (B u.1 n k)

/-- Query for demand `θ`: demand `1` is demand `0` with the two files exchanged. -/
def raw (θ : Fin 2) (u : Seed) (n : Fin 4) : Fin (d n) → SF :=
  if θ = 0 then raw0 u n else fun k => swapL (raw0 u n k)

/-- Query values, padded to a uniform type. -/
abbrev QT := Fin 4 → SF

def pad (n : Fin 4) (v : Fin (d n) → SF) : QT := fun k => if h : k.val < d n then v ⟨k.val, h⟩ else 0

/-- The bits a server returns: the trace form of each of its `d n` functionals. -/
def bits (n : Fin 4) (q : QT) (s : SF) : Fin (d n) → ZMod 2 :=
  fun k => sval (q (Fin.castLE (d_le n) k)) s

theorem bits_pad (n : Fin 4) (v : Fin (d n) → SF) (s : SF) :
    bits n (pad n v) s = fun k => sval (v k) s := by
  funext k; simp [bits, pad, k.isLt]

/-- Demand-`0` decodability for every seed. -/
theorem decode0 (u : Seed) (W W' : DB)
    (hall : ∀ n (k : Fin (d n)), sval (raw0 u n k) (stored W n) = sval (raw0 u n k) (stored W' n)) :
    W 0 = W' 0 := by
  obtain ⟨t, g, h, A⟩ := u
  have h1 : ∀ n (k : Fin (d n)), sval (phiL g h (B t n k)) (stored W n) =
      sval (phiL g h (B t n k)) (stored W' n) := by
    intro n
    have hv : (A n : Matrix (Fin (d n)) (Fin (d n)) (ZMod 2)) *ᵥ
        (fun l => sval (phiL g h (B t n l)) (stored W n)) =
        (A n : Matrix (Fin (d n)) (Fin (d n)) (ZMod 2)) *ᵥ
        (fun l => sval (phiL g h (B t n l)) (stored W' n)) := by
      funext k
      have := hall n k
      simp only [raw0, sval_bmul] at this
      simpa [mulVec, dotProduct] using this
    have := congrArg (fun v => (((A n)⁻¹ : GL (Fin (d n)) (ZMod 2)) :
      Matrix (Fin (d n)) (Fin (d n)) (ZMod 2)) *ᵥ v) hv
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec] at this
    exact fun k => congrFun this k
  have hΨ : ∀ X : DB, ∀ n, (fun m => ![(g : Matrix (Fin 2) (Fin 2) F4), h] m *ᵥ stored X n m) =
      stored (fun m => ![(g : Matrix (Fin 2) (Fin 2) F4), h] m * X m) n := by
    intro X n; funext m; exact mulVec_mulVec _ _ _
  have h2' : ∀ n (k : Fin (d n)),
      sval (B t n k) (stored (fun m => ![(g : Matrix (Fin 2) (Fin 2) F4), h] m * W m) n) =
      sval (B t n k) (stored (fun m => ![(g : Matrix (Fin 2) (Fin 2) F4), h] m * W' m) n) := by
    intro n k
    have := h1 n k
    rw [sval_phi, sval_phi, hΨ, hΨ] at this
    exact this
  have h2 := tpl_decode t _ _ h2'
  have h3 : (g : Matrix (Fin 2) (Fin 2) F4) * W 0 = g * W' 0 := by simpa using h2
  have := congrArg (fun X => ((g⁻¹ : GL2) : Matrix (Fin 2) (Fin 2) F4) * X) h3
  simpa [← Matrix.mul_assoc] using this

/-- Decodability for both demands. -/
theorem decode (θ : Fin 2) (u : Seed) (W W' : DB)
    (hall : ∀ n (k : Fin (d n)), sval (raw θ u n k) (stored W n) = sval (raw θ u n k) (stored W' n)) :
    W θ = W' θ := by
  fin_cases θ
  · exact decode0 u W W' fun n k => by simpa [raw] using hall n k
  · have := decode0 u (fun m => W (1 - m)) (fun m => W' (1 - m)) fun n k => by
      have := hall n k
      simp only [raw] at this
      rw [ite_eq_right_of_eq_false _ _ (by decide), sval_swap, sval_swap] at this
      exact this
    exact this

/-! ## Privacy certificates (ordered-basis refinement) -/

def gsM : Fin 6 → Matrix (Fin 2) (Fin 2) F4 := ![!![I, O; O, I], !![O, I; I, I], !![I, I; I, O], !![O, W; V, I], !![I, W; V, O], !![O, V; W, O]]
def gsI : Fin 6 → Matrix (Fin 2) (Fin 2) F4 := ![!![I, O; O, I], !![I, I; I, O], !![O, I; I, I], !![I, W; V, O], !![O, W; V, I], !![O, V; W, O]]
def hsM : Fin 6 → Matrix (Fin 2) (Fin 2) F4 := ![!![I, O; O, I], !![I, I; I, O], !![O, I; I, I], !![I, W; V, O], !![O, W; V, I], !![O, V; W, O]]
def hsI : Fin 6 → Matrix (Fin 2) (Fin 2) F4 := ![!![I, O; O, I], !![O, I; I, I], !![I, I; I, O], !![O, W; V, I], !![I, W; V, O], !![O, V; W, O]]
def piC : Fin 6 → Fin 6 → Fin 6 := ![![3, 2, 1, 0, 4, 5], ![1, 0, 5, 4, 3, 2], ![4, 5, 2, 3, 0, 1], ![5, 1, 4, 3, 2, 0], ![0, 4, 2, 5, 1, 3], ![0, 2, 1, 5, 4, 3]]
def Mraw : Fin 6 → Fin 6 → Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![![![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]]],
    ![![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]]],
    ![![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]]],
    ![![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]]],
    ![![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]]],
    ![![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]]]]
def Minv : Fin 6 → Fin 6 → Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![![![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]]],
    ![![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]]],
    ![![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
      ![!![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]]],
    ![![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]]],
    ![![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 1; 0, 0, 0, 1; 1, 1, 0, 0; 0, 1, 0, 0]]],
    ![![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]],
      ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![0, 1, 0, 0; 1, 0, 0, 0; 1, 1, 1, 0; 0, 0, 0, 1], !![0, 0, 1, 0; 0, 0, 1, 1; 1, 0, 0, 0; 1, 1, 0, 0]]]]

/-- The six server pairs. -/
def pairsC : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def inPair (k : Fin 6) (n : Fin 4) : Prop := n = (pairsC k).1 ∨ n = (pairsC k).2

instance (k : Fin 6) (n : Fin 4) : Decidable (inPair k n) := by unfold inPair; infer_instance

/-- `F₄` matrix code `(p, q, r, s)` of the certificate module. -/
def m2code (g : Matrix (Fin 2) (Fin 2) F4) : ℕ × ℕ × ℕ × ℕ :=
  (code (g 0 0), code (g 0 1), code (g 1 0), code (g 1 1))

/-- Data provenance: pairs, template permutations and `(g*, h*)` are those of
`MdsPirSubfieldScheme.pairs` and `MdsPirSubfieldScheme.privCert`. -/
theorem privData_eq : ∀ k : Fin 6,
    ((pairsC k).1.val, (pairsC k).2.val) = MdsPirSubfieldScheme.pairs.getD k (0, 0) ∧
    (List.ofFn fun t => (piC k t).val) =
      (MdsPirSubfieldScheme.privCert.getD k ([], (0, 0, 0, 0), (0, 0, 0, 0))).1 ∧
    m2code (gsM k) = (MdsPirSubfieldScheme.privCert.getD k ([], (0, 0, 0, 0), (0, 0, 0, 0))).2.1 ∧
    m2code (hsM k) = (MdsPirSubfieldScheme.privCert.getD k ([], (0, 0, 0, 0), (0, 0, 0, 0))).2.2 := by
  decide

theorem gs_ok : ∀ k, gsM k * gsI k = 1 ∧ gsI k * gsM k = 1 := by decide
theorem hs_ok : ∀ k, hsM k * hsI k = 1 ∧ hsI k * hsM k = 1 := by decide

def gsU (k : Fin 6) : GL2 := ⟨gsM k, gsI k, (gs_ok k).1, (gs_ok k).2⟩
def hsU (k : Fin 6) : GL2 := ⟨hsM k, hsI k, (hs_ok k).1, (hs_ok k).2⟩

/-- The change-of-basis matrices, restricted to dimension `d n`. -/
def Mmat (k t : Fin 6) (n : Fin 4) : Matrix (Fin (d n)) (Fin (d n)) (ZMod 2) :=
  fun i j => Mraw k t n (Fin.castLE (d_le n) i) (Fin.castLE (d_le n) j)

def Mimat (k t : Fin 6) (n : Fin 4) : Matrix (Fin (d n)) (Fin (d n)) (ZMod 2) :=
  fun i j => Minv k t n (Fin.castLE (d_le n) i) (Fin.castLE (d_le n) j)

theorem M_ok : ∀ k t n, Mmat k t n * Mimat k t n = 1 ∧ Mimat k t n * Mmat k t n = 1 := by
  decide +kernel

def Mu (k t : Fin 6) (n : Fin 4) : GL (Fin (d n)) (ZMod 2) :=
  ⟨Mmat k t n, Mimat k t n, (M_ok k t n).1, (M_ok k t n).2⟩

theorem piC_inj : ∀ k a b, piC k a = piC k b → a = b := by decide

/-- Privacy certificate: on both servers of pair `k`, the file-exchanged template `t` is the
`F₂`-basis change `Mmat k t n` of the `(g*, h*)`-transform of template `piC k t`. -/
theorem privacy_cert : ∀ k t : Fin 6, ∀ n : Fin 4, inPair k n →
    (fun i => swapL (B t n i)) =
      bmul (Mmat k t n) (fun i => phiL (gsM k) (hsM k) (B (piC k t) n i)) := by
  decide

/-- Every set of at most two servers lies in one of the six pairs. -/
theorem cover : ∀ S : Finset (Fin 4), S.card ≤ 2 → ∃ k : Fin 6, ∀ j ∈ S, inPair k j := by
  decide

/-! ## The seed bijection -/

/-- `σ_k (t, g, h, A) = (π_k t, g*_k h, h*_k g, A')`, `A' n = A n · M_{k,t,n}` on the pair. -/
def sigma (k : Fin 6) (u : Seed) : Seed :=
  (piC k u.1, gsU k * u.2.2.1, hsU k * u.2.1,
    fun n => if inPair k n then u.2.2.2 n * Mu k u.1 n else u.2.2.2 n)

theorem sigma_inj (k : Fin 6) : Function.Injective (sigma k) := by
  rintro ⟨t, g, h, A⟩ ⟨t', g', h', A'⟩ heq
  simp only [sigma, Prod.mk.injEq] at heq
  obtain ⟨ht, hh, hg, hA⟩ := heq
  obtain rfl := piC_inj k t t' ht
  obtain rfl := mul_left_cancel hh
  obtain rfl := mul_left_cancel hg
  have : A = A' := by
    funext n
    have := congrFun hA n
    by_cases hn : inPair k n
    · simp only [hn, ite_true] at this
      exact mul_right_cancel this
    · simpa [hn] using this
  rw [this]

/-- On the servers of pair `k`, the demand-`1` query of `u` is the demand-`0` query of `σ_k u`. -/
theorem raw_one_eq (k : Fin 6) (u : Seed) (n : Fin 4) (hn : inPair k n) :
    raw 1 u n = raw0 (sigma k u) n := by
  obtain ⟨t, g, h, A⟩ := u
  have hraw : raw 1 (t, g, h, A) n = fun i => swapL (raw0 (t, g, h, A) n i) := by
    simp only [raw]; exact ite_eq_right_of_eq_false _ _ (by decide)
  rw [hraw]
  simp only [raw0, sigma, hn, ite_true, Units.val_mul]
  have hc := congrArg (fun F : Fin (d n) → SF => fun i => phiL h g (F i)) (privacy_cert k t n hn)
  rw [map_bmul, show (fun i => swapL (phiL g h (B t n i))) = fun i => phiL h g (swapL (B t n i))
    from funext fun i => phi_swap _ _ _, hc, map_bmul, bmul_bmul]
  simp only [phi_comp]
  rfl

/-! ## Assembly in the frozen model -/

open InfoTheory InfoTheory.Problems.PirCodedCollusionCapacity

noncomputable def eS : Seed ≃ Fin (Fintype.card Seed) := Fintype.equivFin Seed
noncomputable def eQ : QT ≃ Fin (Fintype.card QT) := Fintype.equivFin QT

/-- Answer sizes `D n = 2 ^ d n`. -/
def Dn (n : Fin 4) : ℕ := 2 ^ d n

noncomputable def query (θ : Fin 2) (i : Fin (Fintype.card Seed)) (j : Fin 4) :
    Fin (Fintype.card QT) :=
  eQ (pad j (raw θ (eS.symm i) j))

/-- Server `j` returns the `d j` trace bits of the functionals in its query. -/
noncomputable def ans (j : Fin 4) (s : Fin 2 → Fin 2 → F4) (q : Fin (Fintype.card QT)) :
    Fin (Dn j) :=
  finFunctionFinEquiv (bits j (eQ.symm q) s)

noncomputable def answers (θ : Fin 2) (i : Fin (Fintype.card Seed)) (W : DB) :
    ∀ j : Fin 4, Fin (Dn j) :=
  fun j => ans j (stored W j) (query θ i j)

/-- Decoder: the demanded file of any database consistent with the answers. -/
noncomputable def dec (θ : Fin 2) (i : Fin (Fintype.card Seed)) (y : ∀ j : Fin 4, Fin (Dn j)) :
    Fin 2 → Fin 2 → F4 := by
  classical
  exact if h : ∃ W : DB, answers θ i W = y then (fun ℓ r => Classical.choose h θ ℓ r) else 0

theorem dec_correct (θ : Fin 2) (i : Fin (Fintype.card Seed)) (W : DB) :
    dec θ i (answers θ i W) = W θ := by
  classical
  have key : ∀ W' : DB, answers θ i W' = answers θ i W → W' θ = W θ := by
    intro W' hW
    apply decode θ (eS.symm i) W' W
    intro n k
    have hj := congrFun hW n
    have hj' : bits n (eQ.symm (query θ i n)) (stored W' n) =
        bits n (eQ.symm (query θ i n)) (stored W n) := finFunctionFinEquiv.injective hj
    rw [query, Equiv.symm_apply_apply, bits_pad, bits_pad] at hj'
    exact congrFun hj' k
  have hex : ∃ W' : DB, answers θ i W' = answers θ i W := ⟨W, rfl⟩
  unfold dec
  split
  · rename_i h
    funext ℓ r
    exact congrFun (congrFun (key _ (Classical.choose_spec h)) ℓ) r
  · exact absurd hex ‹_›

theorem G_mds_pairs : ∀ i j : Fin 4, i ≠ j → ∀ a b a' b' : F4,
    a * G 0 i + b * G 1 i = a' * G 0 i + b' * G 1 i →
    a * G 0 j + b * G 1 j = a' * G 0 j + b' * G 1 j → a = a' ∧ b = b' := by
  decide

theorem G_mds : IsMDSGenerator F4 4 2 G := by
  intro S hS x₁ x₂ h
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS
  have hi := h i (by simp)
  have hj := h j (by simp)
  simp only [Fin.sum_univ_two] at hi hj
  obtain ⟨h0, h1⟩ := G_mds_pairs i j hij _ _ _ _ hi hj
  funext r; fin_cases r
  exacts [h0, h1]

theorem privacy_one_zero (S : Finset (Fin 4)) (hS : S.card ≤ 2) (qObs : Fin 4 → Fin (Fintype.card QT)) :
    (Finset.univ.filter fun i => ∀ j ∈ S, query 1 i j = qObs j).card =
    (Finset.univ.filter fun i => ∀ j ∈ S, query 0 i j = qObs j).card := by
  obtain ⟨k, hk⟩ := cover S hS
  let τ : Fin (Fintype.card Seed) → Fin (Fintype.card Seed) := fun i => eS (sigma k (eS.symm i))
  have hτinj : Function.Injective τ := by
    intro a b hab
    simpa using sigma_inj k (eS.injective hab)
  have hτ : ∀ i, ∀ j ∈ S, query 1 i j = query 0 (τ i) j := by
    intro i j hj
    simp only [query, τ, Equiv.symm_apply_apply, raw_one_eq k _ j (hk j hj)]
    simp [raw]
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro j hj; rw [← hτ i j hj]; exact hi j hj
  · intro a _ b _ hab; exact hτinj hab
  · intro b hb
    obtain ⟨a, rfl⟩ := (Finite.injective_iff_surjective.mp hτinj) b
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    intro j hj; rw [hτ a j hj]; exact hb j hj

theorem log2_two_pow (n : ℕ) : log2 ((2 ^ n : ℕ) : ℝ) = n := by
  rw [Nat.cast_pow, InfoTheory.Known.Certificates.PirCodedCollusionCapacity.log2_pow']
  simp [log2, div_self (Real.log_pos one_lt_two).ne']

theorem sum_log2_D : ∑ j : Fin 4, log2 ((Dn j : ℕ) : ℝ) = 13 := by
  simp only [Dn, log2_two_pow, Fin.sum_univ_four]
  norm_num [d]

/-- **Main theorem.** The frozen model admits a zero-error, 2-private scheme of rate `8/13`
at `(N, K, T, M) = (4, 2, 2, 2)` over `F₄`. -/
theorem hasRate_8_13 : HasMDSTPIRRate F4 4 2 2 2 (8 / 13) := by
  refine ⟨2, Fintype.card Seed, Fintype.card QT, Dn, G, query, ans, dec, by norm_num,
    Fintype.card_pos, Fintype.card_pos, fun j => by unfold Dn; positivity, G_mds, ?_, ?_, ?_, ?_⟩
  · intro W θ u
    exact dec_correct θ u W
  · intro S hS θ₁ θ₂ qObs
    fin_cases θ₁ <;> fin_cases θ₂
    · rfl
    · exact (privacy_one_zero S hS qObs).symm
    · exact privacy_one_zero S hS qObs
    · rfl
  · rw [sum_log2_D]; norm_num
  · rw [sum_log2_D, card_F4, show ((4 : ℕ) : ℝ) = ((2 ^ 2 : ℕ) : ℝ) by norm_num, log2_two_pow]
    norm_num

/-- Consequently `C(4, 2, 2, 2) ≥ 8/13` for the frozen capacity. -/
theorem capacity_ge_8_13 : (8 / 13 : ℝ) ≤ mdsTPirCapacity 4 2 2 2 :=
  le_csSup (InfoTheory.Known.Certificates.PirCodedCollusionCapacity.rateSet_bddAbove 4 2 2 2
    (by norm_num)) ⟨F4, inferInstance, inferInstance, inferInstance, hasRate_8_13⟩

end InfoTheory.PaperProofs.MdsPirSubfieldRate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.tplP_eq_template,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.decoder_cert,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.tpl_decode,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.decode,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.privData_eq,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.privacy_cert,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.raw_one_eq,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.privacy_one_zero,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.hasRate_8_13,
      ``InfoTheory.PaperProofs.MdsPirSubfieldRate.capacity_ge_8_13] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
