import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Pentagon
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Rank eleven on the pentagon OR cube

Five diagonal characters detect a zero coordinate sum. The six permutations of
the frequency triple `(2,3,4)` correct this detector on the six permutations of
`(0,2,3)` over a field of characteristic two.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
open scoped BigOperators

namespace InfoTheory.Solutions.GraphEntropySubadditivitySupport

abbrev Alphabet := Pentagon × Pentagon × Pentagon
abbrev cube : SimpleGraph Alphabet := orProd pentagon twoPentagons

private abbrev K := AlgebraicClosure (ZMod 2)

private instance : CharP K 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

/-- The eleven frequencies of the fitting kernel. -/
def freq : Fin 11 → Alphabet :=
  ![(0,0,0), (1,1,1), (2,2,2), (3,3,3), (4,4,4),
    (2,3,4), (2,4,3), (3,2,4), (3,4,2), (4,2,3), (4,3,2)]

/-- The dot product of a frequency and a vertex, modulo five. -/
def phase (u x : Alphabet) : Pentagon :=
  u.1 * x.1 + u.2.1 * x.2.1 + u.2.2 * x.2.2

/-- The character at one of the eleven frequencies. -/
def character {L : Type*} [Field L] (ζ : L) (k : Fin 11) (x : Alphabet) : L :=
  ζ ^ (phase (freq k) x).val

/-- The nonzero coefficients of the fitting kernel. -/
def coefficient {L : Type*} [Field L] (ζ : L) (k : Fin 11) : L :=
  if k.val < 5 then 1 else ζ ^ 2 + ζ ^ 3

/-- Inverse Fourier expansion of the fitting kernel. -/
def kernel {L : Type*} [Field L] (ζ : L) (x : Alphabet) : L :=
  ∑ k, coefficient ζ k * character ζ k x

private theorem character_sub {ζ : K} (hζ : IsPrimitiveRoot ζ 5) (k : Fin 11)
    (x y : Alphabet) : character ζ k (x-y) = character ζ k x * character ζ k (-y) := by
  have hadd : phase (freq k) (x-y) = phase (freq k) x + phase (freq k) (-y) := by
    simp [phase, sub_eq_add_neg]
    ring
  simp only [character, hadd, ZMod.val_add, ← pow_add]
  simpa only [← hζ.eq_orderOf] using
    pow_mod_orderOf ζ ((phase (freq k) x).val + (phase (freq k) (-y)).val)

/-- At nonedges the kernel is the Kronecker delta at zero. -/
theorem kernel_fits {L : Type*} [Field L] [CharP L 2] {ζ : L} (hζ : IsPrimitiveRoot ζ 5) :
    ∀ x : Alphabet, ¬ cube.Adj x 0 → kernel ζ x = if x = 0 then 1 else 0 := by
  have hz : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    simpa [Finset.sum_range_succ, pow_zero, pow_one] using hζ.geom_sum_eq_zero (by decide)
  have htwo : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hthree : (3 : L) = 1 := by linear_combination htwo
  have hfour : (4 : L) = 0 := by linear_combination 2 * htwo
  have hfive : (5 : L) = 1 := by linear_combination 2 * htwo
  have hsix : (6 : L) = 0 := by linear_combination 3 * htwo
  have hseven : (7 : L) = 1 := by linear_combination 3 * htwo
  have hz6 : ζ ^ 6 = ζ := by rw [show 6 = 5 + 1 by decide, pow_add, hζ.pow_eq_one, one_mul, pow_one]
  have hz7 : ζ ^ 7 = ζ ^ 2 := by rw [show 7 = 5 + 2 by decide, pow_add, hζ.pow_eq_one, one_mul]
  have h2nz : (2 : Pentagon) ≠ 0 := by decide
  have h3nz : (3 : Pentagon) ≠ 0 := by decide
  have nonedge : ∀ x : Pentagon, ¬ pentagon.Adj x 0 → x = 0 ∨ x = 2 ∨ x = 3 := by decide
  rintro ⟨x,y,z⟩ h
  change ¬ (pentagon.Adj x 0 ∨ pentagon.Adj y 0 ∨ pentagon.Adj z 0) at h
  push Not at h
  rcases nonedge x h.1 with rfl | rfl | rfl <;>
    rcases nonedge y h.2.1 with rfl | rfl | rfl <;>
    rcases nonedge z h.2.2 with rfl | rfl | rfl <;>
    simp only [kernel, Fin.sum_univ_succ, Fin.sum_univ_zero, coefficient, character, freq, phase,
      Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  all_goals
    -- Numeric phases are reduced modulo five before using polynomial identities.
    norm_num [ZMod.val_ofNat, ZMod.val_natCast, h2nz, h3nz]
    ring_nf
    simp only [hz6, hz7, hζ.pow_eq_one, htwo, hthree, hfour, hfive, hsix, hseven,
      mul_one, mul_zero, add_zero]
  all_goals linear_combination hz

private theorem cycle_sub_iff (x y : Pentagon) :
    pentagon.Adj (x-y) 0 ↔ pentagon.Adj x y := by decide +revert

/-- Adjacency depends only on the vertex difference. -/
theorem cube_sub_iff (x y : Alphabet) :
    cube.Adj (x-y) 0 ↔ cube.Adj x y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  change (pentagon.Adj (a-d) 0 ∨ pentagon.Adj (b-e) 0 ∨ pentagon.Adj (c-f) 0) ↔
    (pentagon.Adj a d ∨ pentagon.Adj b e ∨ pentagon.Adj c f)
  simp only [cycle_sub_iff]

/-- Tensoring the eleven features bounds the independence number at every length. -/
theorem cube_independent_bound (t : ℕ) : indepNumber (strongPower cube t) ≤ 11 ^ t := by
  classical
  let : NeZero (5 : ZMod 2) := ⟨by decide⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 5
  apply indepNumber_le_iff.mpr
  intro S hS
  let u (x : S) (a : Fin t → Fin 11) :=
    ∏ i, coefficient ζ (a i) * character ζ (a i) (x.val i)
  let v (y : S) (a : Fin t → Fin 11) :=
    ∏ i, character ζ (a i) (-y.val i)
  have hpair (x y : S) :
      ∑ a, u x a * v y a = if x = y then 1 else 0 := by
    simp only [u, v, ← Finset.prod_mul_distrib, mul_assoc, ← character_sub hζ]
    rw [← Fintype.prod_sum (fun (i : Fin t) (k : Fin 11) =>
      coefficient ζ k * character ζ k (x.val i - y.val i))]
    change (∏ i, kernel ζ (x.val i - y.val i)) = _
    split_ifs with h
    · subst y
      simp [kernel_fits hζ 0 (cube.loopless.irrefl 0)]
    · have hne : x.val ≠ y.val := fun hn => h (Subtype.ext hn)
      have hh : ¬ ∀ i, x.val i = y.val i ∨ cube.Adj (x.val i) (y.val i) :=
        fun ha => hS _ x.property _ y.property ⟨hne, ha⟩
      push Not at hh
      obtain ⟨i, hi, hj⟩ := hh
      have hz := kernel_fits hζ (x.val i - y.val i) (fun ha => hj ((cube_sub_iff _ _).mp ha))
      rw [ite_eq_right (sub_ne_zero.mpr hi)] at hz
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  have hind : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    have hp (a : Fin t → Fin 11) : ∑ x : S, c x * u x a = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc a
    calc
      c y = ∑ x : S, c x * (∑ a, u x a * v y a) := by simp [hpair]
      _ = ∑ a, (∑ x : S, c x * u x a) * v y a := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hp a, zero_mul]
  simpa [Module.finrank_fintype_fun_eq_card] using hind.fintype_card_le_finrank

end InfoTheory.Solutions.GraphEntropySubadditivitySupport
