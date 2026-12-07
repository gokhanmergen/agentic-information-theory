import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Rank
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

open Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.TrifferentFourierLP

/-- The two neighbors in each coordinate of the ternary Hamming graph. -/
noncomputable def adjacency {n : ℕ} (h : Word n → ℝ) (x : Word n) : ℝ :=
  ∑ i : Fin n, (h (x + Pi.single i 1) + h (x - Pi.single i 1))

private def dot {n : ℕ} (x u : Word n) : ZMod 3 := ∑ i, x i * u i

private lemma dot_add {n : ℕ} (x y u : Word n) : dot (x + y) u = dot x u + dot y u := by
  simp [dot, Pi.add_apply, add_mul, sum_add_distrib]

private lemma dot_sub {n : ℕ} (x y u : Word n) : dot (x - y) u = dot x u - dot y u := by
  simp [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

private lemma dot_add_right {n : ℕ} (a u v : Word n) : dot a (u + v) = dot a u + dot a v := by
  simp [dot, Pi.add_apply, mul_add, sum_add_distrib]

private lemma dot_sub_right {n : ℕ} (a u v : Word n) : dot a (u - v) = dot a u - dot a v := by
  simp [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

private lemma dot_single {n : ℕ} (i : Fin n) (u : Word n) :
    dot (Pi.single i 1) u = u i := by
  classical
  simp [dot, Pi.single_apply, ite_mul]

private def integerKernel (a : ZMod 3) : ℤ := if a = 0 then 2 else -1

/-- Real part of the standard character on the ternary field. -/
private noncomputable def kernel (a : ZMod 3) : ℝ := (integerKernel a : ℝ) / 2

private lemma kernel_eq (a : ZMod 3) : kernel a = if a = 0 then 1 else -1 / 2 := by
  by_cases h : a = 0 <;> norm_num [kernel, integerKernel, h]

private lemma kernel_step (a b : ZMod 3) :
    kernel (a + b) + kernel (a - b) = (if b = 0 then 2 else -1) * kernel a := by
  have he : ∀ a b : ZMod 3, integerKernel (a + b) + integerKernel (a - b) =
      (if b = 0 then (2 : ℤ) else -1) * integerKernel a := by decide +kernel
  have hh := congrArg (fun x : ℤ => (x : ℝ)) (he a b)
  push_cast at hh
  unfold kernel
  linarith only [hh]

private lemma kernel_gram (a b : ZMod 3) :
    kernel (a - b) = (1 / 6 : ℝ) * ∑ j : ZMod 3,
      (integerKernel (a - j) : ℝ) * integerKernel (b - j) := by
  have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hq : ∀ a b : ZMod 3, 3 * integerKernel (a - b) =
      integerKernel (a - 0) * integerKernel (b - 0) +
        (integerKernel (a - 1) * integerKernel (b - 1) +
          integerKernel (a - 2) * integerKernel (b - 2)) := by decide +kernel
  rw [kernel, hu]
  simp only [Finset.sum_insert (show (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3)) by decide),
    Finset.sum_insert (show (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) by decide), sum_singleton]
  have hh := congrArg (fun x : ℤ => (x : ℝ)) (hq a b)
  push_cast at hh
  linarith only [hh]

private lemma kernel_positive {ι : Type*} (S : Finset ι) (a : ι → ZMod 3) (h : ι → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, h x * h y * kernel (a x - a y) := by
  let g (j : ZMod 3) (x : ι) := h x * (integerKernel (a x - j) : ℝ)
  have he (x y : ι) : h x * h y * kernel (a x - a y) =
      (1 / 6 : ℝ) * ∑ j, g j x * g j y := by
    rw [kernel_gram]
    simp only [mul_sum, ← mul_assoc]
    apply sum_congr rfl
    intro j _
    unfold g
    ring
  simp only [he, ← mul_sum]
  apply mul_nonneg (by norm_num)
  simp_rw [sum_comm (s := S) (t := (univ : Finset (ZMod 3)))]
  exact sum_nonneg fun j _ => by simp_rw [← mul_sum, ← sum_mul]; exact mul_self_nonneg _

private noncomputable def transform {n : ℕ} (q : Word n → ℝ) (u : Word n) : ℝ :=
  ∑ x, q x * kernel (dot x u)

private noncomputable def correlation {n : ℕ} (h : Word n → ℝ) (x : Word n) : ℝ :=
  ∑ y, h (x + y) * h y

private lemma sum_shift {G : Type*} [AddGroup G] [Fintype G] (f : G → ℝ) (a : G) :
    (∑ x, f (x + a)) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight a) f

private lemma transform_correlation {n : ℕ} (h : Word n → ℝ) (u : Word n) :
    transform (correlation h) u = ∑ x, ∑ y, h x * h y * kernel (dot x u - dot y u) := by
  unfold transform correlation
  simp_rw [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_shift (fun x => h x * h y * kernel (dot x u - dot y u)) y]
  simp [dot_add]

private lemma transform_adjacency {n : ℕ} (q : Word n → ℝ) (u : Word n) :
    transform (adjacency q) u = (2 * n - 3 * weight u) * transform q u := by
  classical
  unfold transform adjacency
  simp_rw [sum_mul, add_mul]
  rw [sum_comm]
  trans ∑ i : Fin n, ∑ x, q x *
      (kernel (dot x u - u i) + kernel (dot x u + u i))
  · apply sum_congr rfl
    intro i _
    simp_rw [mul_add, sum_add_distrib]
    congr 1
    · rw [← sum_shift (fun x => q x * kernel (dot x u - u i)) (Pi.single i 1)]
      simp [dot_add, dot_single]
    · rw [← sum_shift (fun x => q x * kernel (dot x u + u i)) (-Pi.single i 1)]
      simp [← sub_eq_add_neg, dot_sub, dot_single]
  · have he (i : Fin n) (x : Word n) : kernel (dot x u - u i) + kernel (dot x u + u i) =
        (if u i = 0 then 2 else -1) * kernel (dot x u) := by
      rw [add_comm, kernel_step]
    simp_rw [he, mul_left_comm (q _), ← mul_sum]
    rw [← sum_mul]
    congr 1
    have h (i : Fin n) : (if u i = 0 then (2 : ℝ) else -1) =
        2 - if u i ≠ 0 then 3 else 0 := by by_cases h : u i = 0 <;> norm_num [h]
    simp_rw [h, sum_sub_distrib, ← sum_filter]
    simp [weight, wordSupport, nsmul_eq_mul, mul_comm]

private lemma adjacency_correlation {n : ℕ} (h : Word n → ℝ) (x : Word n) :
    adjacency (correlation h) x = ∑ y, adjacency h (x + y) * h y := by
  unfold adjacency correlation
  simp_rw [sum_mul, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  rw [add_mul]
  congr 1 <;> congr 2 <;> abel

private lemma transform_linear {n : ℕ} (q : Word n → ℝ) (d : ℝ) (u : Word n) :
    transform (fun x => (adjacency q x + (3 * d - 2 * n) * q x) / 3) u =
      (d - weight u) * transform q u := by
  simp only [transform, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib, mul_assoc,
    ← mul_sum]
  change (transform (adjacency q) u + (3 * d - 2 * n) * transform q u) / 3 =
    (d - weight u) * transform q u
  rw [transform_adjacency]
  ring

/-- Density in the parent additive subgroup. -/
noncomputable def density {n : ℕ} (C : Finset (Word n)) (V : AddSubgroup (Word n)) : ℝ :=
  C.card / Fintype.card V

/-- The normalized overlap at a difference. -/
noncomputable def overlap {n : ℕ} (C : Finset (Word n)) (V : AddSubgroup (Word n))
    (u : Word n) : ℝ := (repeated C u).card / Fintype.card V

private lemma sum_overlap {n : ℕ} (C : Finset (Word n)) (V : AddSubgroup (Word n))
    (hCV : ∀ x ∈ C, x ∈ V) (F : Word n → ℝ) :
    (∑ u : V, overlap C V u * F u) =
      (∑ x ∈ C, ∑ y ∈ C, F (y - x)) / Fintype.card V := by
  classical
  let diff (p : Word n × Word n) : Word n := p.2 - p.1
  let vs : Finset (Word n) := univ.filter (· ∈ V)
  have hmap : ∀ p ∈ C ×ˢ C, diff p ∈ vs := by
    intro p hp
    simp only [mem_product] at hp
    exact mem_filter.mpr ⟨mem_univ _, V.sub_mem (hCV _ hp.2) (hCV _ hp.1)⟩
  have hc (u : Word n) : ((C ×ˢ C).filter fun p => diff p = u).card =
      (repeated C u).card := by
    apply card_bij (fun p _ => p.1)
    · intro p hp
      rcases mem_filter.mp hp with ⟨hp, hd⟩
      rw [mem_product] at hp
      exact mem_filter.mpr ⟨hp.1, by
        rw [← hd, show p.1 + diff p = p.2 by dsimp [diff]; abel]
        exact hp.2⟩
    · intro p hp q hq h
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      dsimp [diff] at hp' hq'
      exact Prod.ext h (sub_left_inj.mp (by rw [hp', ← hq', h]))
    · intro x hx
      obtain ⟨hx, hy⟩ := mem_filter.mp hx
      exact ⟨(x, x + u), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, by simp [diff]⟩, rfl⟩
  change (∑ u : V, overlap C V u * F u) = (∑ x ∈ C, ∑ y ∈ C, F (diff (x,y))) / _
  rw [← sum_product', ← sum_fiberwise_of_maps_to' hmap F]
  simp_rw [sum_const, nsmul_eq_mul, hc, sum_div]
  rw [Finset.sum_subtype (p := fun x : Word n => x ∈ V) vs (by simp [vs])]
  apply sum_congr rfl
  intro u _
  simp [overlap, div_mul_eq_mul_div]

private lemma moment {n : ℕ} (C : Finset (Word n)) (V : AddSubgroup (Word n))
    (hCV : ∀ x ∈ C, x ∈ V) (a : Word n) :
    0 ≤ ∑ u : V, overlap C V u * kernel (dot a u) := by
  rw [sum_overlap C V hCV (fun u => kernel (dot a u))]
  apply div_nonneg _ (by positivity)
  simp_rw [dot_sub_right]
  rw [sum_comm]
  simpa using kernel_positive C (dot a) (fun _ => 1)

private lemma sum_kernel {n : ℕ} (V : AddSubgroup (Word n)) (a : Word n) :
    (∑ u : V, kernel (dot a u)) = if ∀ u : V, dot a u = 0 then Fintype.card V else 0 := by
  classical
  split_ifs with h
  · simp [h, kernel_eq]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    let f : V → ℝ := fun u => kernel (dot a u)
    have h₁ := sum_shift f v
    have h₂ := sum_shift f (-v)
    change (∑ u : V, kernel (dot a ((u : Word n) + v))) = ∑ u : V, kernel (dot a u) at h₁
    change (∑ u : V, kernel (dot a ((u : Word n) + -(v : Word n)))) =
      ∑ u : V, kernel (dot a u) at h₂
    have he (u : V) : kernel (dot a ((u : Word n) + v)) +
        kernel (dot a ((u : Word n) + -(v : Word n))) = -kernel (dot a u) := by
      rw [← sub_eq_add_neg, dot_add_right, dot_sub_right, kernel_step, if_neg hv, neg_one_mul]
    have hh := sum_congr (s₁ := (univ : Finset V)) rfl (fun u _ => he u)
    rw [sum_add_distrib, sum_neg_distrib, h₁, h₂] at hh
    let S : ℝ := ∑ u : V, kernel (dot a u)
    change S + S = -S at hh
    change S = 0
    linarith only [hh]

private lemma moment_ge_mean {n : ℕ} (C : Finset (Word n)) (V : AddSubgroup (Word n))
    (hCV : ∀ x ∈ C, x ∈ V) (a : Word n) :
    density C V ^ 2 * (∑ u : V, kernel (dot a u)) ≤
      ∑ u : V, overlap C V u * kernel (dot a u) := by
  classical
  rw [sum_kernel]
  split_ifs with h
  · rw [sum_overlap C V hCV (fun u => kernel (dot a u))]
    have hz (x y : Word n) (hx : x ∈ C) (hy : y ∈ C) : dot a (y - x) = 0 :=
      h ⟨_, V.sub_mem (hCV y hy) (hCV x hx)⟩
    have he : (∑ x ∈ C, ∑ y ∈ C, kernel (dot a (y - x))) = (C.card : ℝ) ^ 2 := by
      calc
        _ = ∑ _x ∈ C, ∑ _y ∈ C, (1 : ℝ) := by
          apply sum_congr rfl
          intro x hx
          exact sum_congr rfl (fun y hy => by simp [hz x y hx hy, kernel_eq])
        _ = _ := by simp [pow_two, nsmul_eq_mul]
    have hv : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [he, density]
    field_simp
    exact le_rfl
  · simpa using moment C V hCV a

/-- The first LP bound with a nonnegative tolerance for short nonzero differences. -/
theorem fourier_overlap_bound {n : ℕ} (C : Finset (Word n)) (V : AddSubgroup (Word n))
    (hC : C.Nonempty) (hCV : ∀ x ∈ C, x ∈ V) (h : Word n → ℝ) (hh : h ≠ 0)
    (hpos : ∀ x, 0 ≤ h x) {d η eigenvalue : ℝ} (hd : 0 < d) (hη : 0 ≤ η)
    (hspec : ∀ x, eigenvalue * h x ≤ adjacency h x)
    (hshort : ∀ u ∈ V, u ≠ 0 → (weight u : ℝ) < d → overlap C V u ≤ η)
    (hgap : d * η < ((eigenvalue - 2 * n + 3 * d) / 3) * density C V ^ 2) :
    (C.card : ℝ) ≤
      (d * density C V ^ 2 / (((eigenvalue - 2 * n + 3 * d) / 3) * density C V ^ 2 - d * η)) *
        (univ.filter fun x => h x ≠ 0).card := by
  classical
  let ρ := density C V
  let c := (eigenvalue - 2 * n + 3 * d) / 3
  let q := correlation h
  let a (x : Word n) := (adjacency q x + (3 * d - 2 * n) * q x) / 3
  let g := transform q
  let f := transform a
  let T := (univ : Finset (Word n)).filter fun x => h x ≠ 0
  let N : ℝ := Fintype.card V
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hρ : 0 < ρ := div_pos (Nat.cast_pos.mpr hC.card_pos) hN
  have hc : 0 < c := pos_of_mul_pos_left (lt_of_le_of_lt (mul_nonneg hd.le hη) hgap)
    (sq_nonneg ρ)
  have hq (x : Word n) : 0 ≤ q x := sum_nonneg fun y _ => mul_nonneg (hpos _) (hpos _)
  have ha (x : Word n) : c * q x ≤ a x := by
    have hsum : eigenvalue * q x ≤ adjacency q x := by
      change eigenvalue * correlation h x ≤ adjacency (correlation h) x
      rw [adjacency_correlation]
      unfold correlation
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hspec (x + y)) (hpos y)
    dsimp [a, c]
    linarith
  have ha0 (x : Word n) : 0 ≤ a x := (mul_nonneg hc.le (hq x)).trans (ha x)
  have hg (u : Word n) : 0 ≤ g u := by
    change 0 ≤ transform (correlation h) u
    rw [transform_correlation]
    exact kernel_positive univ (fun x => dot x u) h
  have hf (u : Word n) : f u = (d - weight u) * g u := transform_linear q d u
  have expand (p : Word n → ℝ) (b : V → ℝ) :
      (∑ u : V, b u * transform p u) =
        ∑ x, p x * ∑ u : V, b u * kernel (dot x u) := by
    simp_rw [transform, mul_sum, mul_left_comm (b _) (p _)]
    rw [sum_comm]
  have hlow : c * ρ ^ 2 * (∑ u : V, g u) ≤ ∑ u : V, overlap C V u * f u := by
    change _ ≤ ∑ u : V, overlap C V u * transform a u
    rw [expand]
    have he : (∑ u : V, g u) = ∑ x, q x * ∑ u : V, kernel (dot x u) := by
      simpa [g] using expand q (fun _ => 1)
    rw [he, mul_sum]
    apply sum_le_sum
    intro x _
    calc
      _ = (c * q x) * (ρ ^ 2 * ∑ u : V, kernel (dot x u)) := by ring
      _ ≤ a x * (ρ ^ 2 * ∑ u : V, kernel (dot x u)) := by
        apply mul_le_mul_of_nonneg_right (ha x)
        rw [sum_kernel]
        positivity
      _ ≤ _ := mul_le_mul_of_nonneg_left (moment_ge_mean C V hCV x) (ha0 x)
  have hupp : (∑ u : V, overlap C V u * f u) ≤ d * ρ * g 0 + d * η * ∑ u : V, g u := by
    calc
      _ ≤ ∑ u : V, ((if u = 0 then d * ρ * g 0 else 0) + d * η * g u) := by
        apply sum_le_sum
        intro u _
        rw [hf]
        have hp : 0 ≤ overlap C V u := by unfold overlap; positivity
        by_cases hz : u = 0
        · subst u
          have ho : overlap C V 0 = ρ := by simp [overlap, ρ, repeated, density]
          simp only [AddSubgroup.coe_zero, ho, if_pos rfl]
          have hw : weight (0 : Word n) = 0 := by simp [weight, wordSupport]
          rw [hw, Nat.cast_zero, sub_zero, ← mul_assoc, mul_comm ρ d]
          exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hd.le hη) (hg _))
        · rw [if_neg hz, zero_add, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (hg u)
          by_cases ht : (weight (u : Word n) : ℝ) < d
          · have hpη := hshort u u.property (fun he => hz (Subtype.ext he)) ht
            calc
              _ ≤ η * (d - weight (u : Word n)) :=
                mul_le_mul_of_nonneg_right hpη (sub_nonneg.mpr ht.le)
              _ ≤ d * η := by
                rw [mul_comm d η]
                exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hη
          · exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr (le_of_not_gt ht))).trans
              (mul_nonneg hd.le hη)
      _ = _ := by simp [sum_add_distrib, ← mul_sum]
  have hgN : N * q 0 ≤ ∑ u : V, g u := by
    have he := expand q (fun _ => 1)
    simp only [one_mul] at he
    change _ ≤ ∑ u : V, transform q u
    rw [he]
    refine le_trans ?_ (single_le_sum (fun x _ => ?_) (mem_univ (0 : Word n)))
    · rw [sum_kernel, if_pos (by simp [dot]), mul_comm]
    · rw [sum_kernel]
      exact mul_nonneg (hq x) (by split_ifs <;> positivity)
  have hhpos : ∃ x, h x ≠ 0 := by
    by_contra! hz
    exact hh (funext hz)
  have hq0 : 0 < q 0 := by
    obtain ⟨x, hx⟩ := hhpos
    change 0 < ∑ y, h (0 + y) * h y
    exact sum_pos' (fun y _ => mul_nonneg (hpos _) (hpos _))
      ⟨x, mem_univ _, by simpa using mul_self_pos.mpr hx⟩
  have hg0 : g 0 ≤ T.card * q 0 := by
    change transform (correlation h) 0 ≤ _
    rw [transform_correlation]
    simp only [dot, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero, kernel_eq,
      eq_self, if_true, mul_one]
    have hs : (∑ x : Word n, ∑ y : Word n, h x * h y) = (∑ x, h x) * (∑ y, h y) := by
      rw [sum_mul]
      simp_rw [mul_sum]
    rw [hs]
    have ht₁ : (∑ x ∈ T, h x) = ∑ x, h x := sum_filter_ne_zero (f := h) univ
    have ht₂ : (∑ x ∈ T, h x * h x) = q 0 := by
      simp only [q, correlation, zero_add]
      simpa [T, mul_self_eq_zero] using (sum_filter_ne_zero (f := fun x => h x * h x) univ)
    rw [← ht₁, ← ht₂]
    simpa [pow_two, mul_comm] using (sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) h)
  have hpositive : 0 < c * ρ ^ 2 - d * η := sub_pos.mpr hgap
  have hmain : (c * ρ ^ 2 - d * η) * (N * q 0) ≤ d * ρ * (T.card * q 0) := by
    calc
      _ ≤ (c * ρ ^ 2 - d * η) * ∑ u : V, g u :=
        mul_le_mul_of_nonneg_left hgN hpositive.le
      _ ≤ d * ρ * g 0 := by nlinarith [hlow.trans hupp]
      _ ≤ _ := mul_le_mul_of_nonneg_left hg0 (mul_nonneg hd.le hρ.le)
  have hcancel : (c * ρ ^ 2 - d * η) * N ≤ d * ρ * T.card := by
    apply (mul_le_mul_iff_right₀ hq0).mp
    convert hmain using 1 <;> ring
  have hsize : (C.card : ℝ) = ρ * N := (div_mul_cancel₀ _ hN.ne').symm
  change (C.card : ℝ) ≤ d * ρ ^ 2 / (c * ρ ^ 2 - d * η) * T.card
  rw [hsize, div_mul_eq_mul_div, le_div_iff₀ hpositive]
  calc
    _ = ρ * ((c * ρ ^ 2 - d * η) * N) := by ring
    _ ≤ ρ * (d * ρ * T.card) := mul_le_mul_of_nonneg_left hcancel hρ.le
    _ = _ := by ring

end InfoTheory.PaperProofs.TrifferentFourierLP
