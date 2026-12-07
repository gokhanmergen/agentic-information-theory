import InfoTheory.Problems.ListDecodingZeroErrorCapacity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.TrifferentFourierLP

open InfoTheory.Problems.ListDecodingZeroErrorCapacity (IsTrifferentCode)

abbrev Word (n : ℕ) := Fin n → ZMod 3

/-- Encode the field alphabet in the alphabet of the frozen code predicate. -/
def alphabetEquiv (n : ℕ) : Word n ≃ (Fin n → Fin 3) :=
  Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv 3).symm.toEquiv

def Trifferent {n : ℕ} (C : Finset (Word n)) : Prop :=
  IsTrifferentCode n (C.map (alphabetEquiv n).toEmbedding)

lemma separates {n : ℕ} {C : Finset (Word n)} (hC : Trifferent C)
    {x y z : Word n} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ i, x i ≠ y i ∧ y i ≠ z i ∧ x i ≠ z i := by
  obtain ⟨i, hi, hj, hk⟩ := hC _ (mem_map_of_mem _ hx) _ (mem_map_of_mem _ hy)
    _ (mem_map_of_mem _ hz) (fun h => hxy ((alphabetEquiv n).injective h))
    (fun h => hyz ((alphabetEquiv n).injective h))
    (fun h => hxz ((alphabetEquiv n).injective h))
  exact ⟨i, fun h => hi (congrArg (ZMod.finEquiv 3).symm h),
    fun h => hj (congrArg (ZMod.finEquiv 3).symm h),
    fun h => hk (congrArg (ZMod.finEquiv 3).symm h)⟩

def wordSupport {n : ℕ} (u : Word n) : Finset (Fin n) := univ.filter fun i => u i ≠ 0

def weight {n : ℕ} (u : Word n) : ℕ := (wordSupport u).card

def repeated {n : ℕ} (C : Finset (Word n)) (u : Word n) : Finset (Word n) :=
  C.filter fun x => x + u ∈ C

private lemma endpoint_ne {n : ℕ} (x : Word n) {u : Word n} (hu : u ≠ 0) : x ≠ x + u :=
  fun h => hu (add_left_cancel (show x + u = x + 0 by simpa using h.symm))

/-- Evaluation of the product of the linear factors associated with an ordered pair. -/
def pairEval {n : ℕ} (S : Finset (Fin n)) (x y z : Word n) : ZMod 3 :=
  ∏ i ∈ S, (1 - x i / (y i - x i) + z i / (y i - x i))

private lemma pairEval_eq {n : ℕ} {C : Finset (Word n)} (hC : Trifferent C)
    {x y z : Word n} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hxy : x ≠ y) :
    pairEval (wordSupport (y - x)) x y z =
      if z = x then 1 else if z = y then (-1 : ZMod 3) ^ weight (y - x) else 0 := by
  classical
  split_ifs with hzx hzy
  · subst z
    simp [pairEval]
  · subst z
    unfold pairEval weight
    calc
      _ = ∏ _i ∈ wordSupport (y - x), (-1 : ZMod 3) := by
        apply prod_congr rfl
        intro i hi
        have h : y i - x i ≠ 0 := (mem_filter.mp hi).2
        rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_div, div_self h]
        decide
      _ = _ := prod_const _
  · obtain ⟨i, hi, hj, hk⟩ := separates hC hx hy hz hxy (Ne.symm hzy) (Ne.symm hzx)
    rw [pairEval]
    apply prod_eq_zero (i := i) (mem_filter.mpr ⟨mem_univ _, sub_ne_zero.mpr hi.symm⟩)
    have h : ∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c →
        c - a = -(b - a) := by decide
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_div, h _ _ _ hi hj hk, neg_div,
      div_self (sub_ne_zero.mpr hi.symm), add_neg_cancel]

private lemma rank_pairEval_le {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Finset (Fin n)) (x y : ι → Word n) (z : κ → Word n) :
    (Matrix.of fun i j => pairEval S (x i) (y i) (z j)).rank ≤ 2 ^ S.card := by
  classical
  let L : Matrix ι S.powerset (ZMod 3) := fun i T =>
    (∏ k ∈ (T : Finset (Fin n)), (y i k - x i k)⁻¹) *
      ∏ k ∈ S \ (T : Finset (Fin n)), (1 - x i k / (y i k - x i k))
  let R : Matrix S.powerset κ (ZMod 3) := fun T j => ∏ k ∈ (T : Finset (Fin n)), z j k
  have he : (Matrix.of fun i j => pairEval S (x i) (y i) (z j)) = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, L, R]
    unfold pairEval
    simp only [add_comm (1 - _ : ZMod 3), Finset.prod_add]
    rw [← Finset.sum_attach S.powerset]
    apply sum_congr rfl
    intro T _
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
    simp [div_eq_mul_inv, mul_comm]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (L.rank_le_card_width.trans_eq (by rw [Fintype.card_coe, card_powerset]))

/-- Signed incidence matrix for all ordered edges with the specified exact support.
Choosing one orientation per unordered edge takes a row submatrix. -/
noncomputable def signedIncidence {n : ℕ} (C : Finset (Word n)) (S : Finset (Fin n)) :
    Matrix {e : C × C // wordSupport ((e.2 : Word n) - (e.1 : Word n)) = S} C (ZMod 3) :=
  fun e z => if (z : Word n) = (e.val.1 : Word n) then 1 else
    if (z : Word n) = (e.val.2 : Word n) then (-1 : ZMod 3) ^ S.card else 0

theorem signed_incidence_rank {n : ℕ} {C : Finset (Word n)}
    (hC : Trifferent C) {S : Finset (Fin n)} (hS : S.Nonempty) :
    (signedIncidence C S).rank ≤ 2 ^ S.card := by
  classical
  let E := {e : C × C // wordSupport ((e.2 : Word n) - (e.1 : Word n)) = S}
  let x : E → Word n := fun e => e.val.1
  let y : E → Word n := fun e => e.val.2
  have he : signedIncidence C S = (Matrix.of fun (e : E) (z : C) => pairEval S (x e) (y e) z) := by
    ext e z
    have hxy : x e ≠ y e := by
      intro h
      have hs := e.property
      change wordSupport (y e - x e) = S at hs
      simp [← h, wordSupport] at hs
      exact hS.ne_empty hs.symm
    have hs : wordSupport (y e - x e) = S := e.property
    simp only [Matrix.of_apply]
    conv_rhs => rw [← hs, pairEval_eq hC e.val.1.property e.val.2.property z.property hxy]
    simp only [signedIncidence, weight, e.property]
  rw [he]
  exact rank_pairEval_le S x y Subtype.val

private lemma three_steps {n : ℕ} (x u : Word n) : x + u + u + u = x := by
  ext i
  change x i + u i + u i + u i = x i
  exact (show ∀ a b : ZMod 3, a + b + b + b = a by decide) _ _

lemma rank_restriction_eq {n : ℕ} {C D : Finset (Word n)} {u : Word n}
    (hC : Trifferent C) (hu : u ≠ 0) (hD : D ⊆ repeated C u)
    (hfull : Even (weight u) ∨ ∀ x ∈ D, x + u ∈ D → x + u + u ∉ D) :
    (Matrix.of fun (x z : D) => pairEval (wordSupport u) x (x + u) z).rank = D.card := by
  classical
  let K : Matrix D D (ZMod 3) := fun x z => pairEval (wordSupport u) x (x + u) z
  let s : ZMod 3 := (-1) ^ weight u
  suffices hinj : Function.Injective K.mulVecLin by
    change K.rank = _
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
  apply (LinearMap.ker_eq_bot).mp
  rw [eq_bot_iff]
  intro f hf
  have hz : K.mulVecLin f = 0 := LinearMap.mem_ker.mp hf
  let g : Word n → ZMod 3 := fun x => if hx : x ∈ D then f ⟨x, hx⟩ else 0
  have hstep (x : Word n) (hx : x ∈ D) : g x + s * g (x + u) = 0 := by
    have hxC := mem_filter.mp (hD hx)
    have row (z : D) : K ⟨x, hx⟩ z =
        if (z : Word n) = x then 1 else if (z : Word n) = x + u then s else 0 := by
      have := pairEval_eq hC hxC.1 hxC.2 (mem_filter.mp (hD z.property)).1 (endpoint_ne x hu)
      simpa [K, s] using this
    have he : ∀ z : D, K ⟨x, hx⟩ z * f z =
        (if (z : Word n) = x then f z else 0) +
          (if (z : Word n) = x + u then s * f z else 0) := by
      intro z
      rw [row]
      split_ifs <;> simp_all [endpoint_ne x hu]
    have hh := congrFun hz ⟨x, hx⟩
    change (∑ z : D, K ⟨x, hx⟩ z * f z) = 0 at hh
    simp only [he, sum_add_distrib] at hh
    have hg (y : Word n) (a : ZMod 3) :
        (∑ z : D, if (z : Word n) = y then a * f z else 0) = a * g y := by
      by_cases hy : y ∈ D
      · rw [sum_eq_single ⟨y, hy⟩]
        · simp [g, hy]
        · intro b _ hb
          simp [show (b : Word n) ≠ y from fun h => hb (Subtype.ext h)]
        · simp
      · rw [sum_eq_zero]
        · simp [g, hy]
        · intro b _
          simp [show (b : Word n) ≠ y from fun h => hy (h ▸ b.property)]
    have hg' : (∑ z : D, if (z : Word n) = x then f z else 0) = g x := by
      simpa using hg x 1
    rwa [hg', hg] at hh
  have hvan (x : Word n) (hx : x ∈ D) : g x = 0 := by
    by_cases h1 : x + u ∈ D
    · have eq0 := hstep x hx
      have eq1 := hstep (x + u) h1
      by_cases h2 : x + u + u ∈ D
      · have eq2 := hstep (x + u + u) h2
        rw [three_steps] at eq2
        have hs : s = 1 := (hfull.resolve_right (fun h => h x hx h1 h2)).neg_one_pow
        rw [hs, one_mul] at eq0 eq1 eq2
        exact (show ∀ a b c : ZMod 3, a + b = 0 → b + c = 0 → c + a = 0 → a = 0
          by decide) _ _ _ eq0 eq1 eq2
      · simp [g, h2] at eq1
        have hg1 : g (x + u) = 0 := by simpa [g, h1] using eq1
        simpa [hg1] using eq0
    · simpa [show g (x + u) = 0 by simp [g, h1]] using hstep x hx
  simpa only [Submodule.mem_bot, funext_iff] using fun x : D =>
    (show f x = (0 : D → ZMod 3) x by simpa [g, x.property] using hvan x x.property)

/-- Even-weight differences give a full-rank evaluation matrix. -/
theorem repeated_card_even {n : ℕ} {C : Finset (Word n)} (hC : Trifferent C)
    {u : Word n} (hu : u ≠ 0) (heven : Even (weight u)) :
    (repeated C u).card ≤ 2 ^ weight u := by
  rw [← rank_restriction_eq (D := repeated C u) hC hu (Subset.refl _) (Or.inl heven)]
  exact rank_pairEval_le _ Subtype.val (fun x => x.val + u) Subtype.val

lemma large_restriction {n : ℕ} (C : Finset (Word n)) {u : Word n} (hu : u ≠ 0) :
    ∃ D ⊆ repeated C u, 2 * (repeated C u).card ≤ 3 * D.card ∧
      ∀ x ∈ D, x + u ∈ D → x + u + u ∉ D := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  let B := repeated C u
  have hsum : (∑ a : ZMod 3, (B.filter fun x => x i = a).card) = B.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  obtain ⟨a, ha⟩ : ∃ a : ZMod 3, 3 * (B.filter fun x => x i = a).card ≤ B.card := by
    by_contra! hn
    have H := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (ZMod 3))) univ_nonempty
      (fun a _ => hn a)
    rw [← mul_sum, hsum, sum_const, card_univ, ZMod.card, smul_eq_mul] at H
    exact (lt_irrefl _) H
  refine ⟨B.filter (fun x => x i ≠ a), filter_subset _ _, ?_, ?_⟩
  · change 2 * B.card ≤ 3 * (B.filter fun x => ¬ x i = a).card
    have h := card_filter_add_card_filter_not (s := B) (p := fun x => x i = a)
    omega
  · intro x hx hx1 hx2
    exact (show ∀ b t a : ZMod 3, t ≠ 0 → b ≠ a → b + t ≠ a → b + t + t ≠ a → False
      by decide) (x i) (u i) a hi (mem_filter.mp hx).2 (mem_filter.mp hx1).2
      (mem_filter.mp hx2).2

/-- The odd-weight estimate, written with integer coefficients. -/
theorem repeated_card_odd {n : ℕ} {C : Finset (Word n)} (hC : Trifferent C)
    {u : Word n} (hu : u ≠ 0) : 2 * (repeated C u).card ≤ 3 * 2 ^ weight u := by
  obtain ⟨D, hD, hc, htri⟩ := large_restriction C hu
  have hr := rank_restriction_eq hC hu hD (Or.inr htri)
  have hb := rank_pairEval_le (wordSupport u) (Subtype.val : D → Word n)
    (fun x => x.val + u) (Subtype.val : D → Word n)
  have hb' : D.card ≤ 2 ^ weight u := hr ▸ hb
  omega

end InfoTheory.PaperProofs.TrifferentFourierLP
