import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Normed

/-! Balanced interleavings of strong-product codes in a disjoint union. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known Filter
open scoped Topology

variable {V W : Type*} [Fintype V] [Fintype W]

private theorem balanced_code (G : SimpleGraph V) (H : SimpleGraph W) (n : ℕ) :
    n.centralBinom * indepNumber (strongPower (strongProd G H) n) ≤
      indepNumber (strongPower (disjointUnionGraph G H) (2 * n)) := by
  classical
  let labels := (Finset.univ : Finset (Fin (2 * n))).powersetCard n
  have hcard (s : labels) : s.val.card = n := (Finset.mem_powersetCard.mp s.property).2
  have hcard' (s : labels) : s.valᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  let e (s : labels) : s.val ≃ Fin n :=
    (Fintype.equivFin s.val).trans (Fin.castOrderIso (by simp [hcard]) |>.toEquiv)
  let e' (s : labels) : ↥(s.valᶜ) ≃ Fin n :=
    (Fintype.equivFin (↥(s.valᶜ))).trans (Fin.castOrderIso (by rw [Fintype.card_coe]; exact hcard' s) |>.toEquiv)
  obtain ⟨A, hA, hAc⟩ := exists_indepSet_card_eq_indepNumber (strongPower (strongProd G H) n)
  let f (p : labels × A) (i : Fin (2 * n)) : V ⊕ W :=
    if h : i ∈ p.1.val then Sum.inl ((p.2.val (e p.1 ⟨i, h⟩)).1)
    else Sum.inr ((p.2.val (e' p.1 ⟨i, Finset.mem_compl.mpr h⟩)).2)
  let conf (x y : V ⊕ W) := x = y ∨ (disjointUnionGraph G H).Adj x y
  have tag {p q : labels × A} (h : ∀ i, conf (f p i) (f q i)) : p.1 = q.1 := by
    apply Subtype.ext
    ext i
    specialize h i
    by_cases hp : i ∈ p.1.val <;> by_cases hq : i ∈ q.1.val <;>
      simp_all [conf, f, disjointUnionGraph]
  have conf_payload {s : labels} {p q : A}
      (h : ∀ i, conf (f (s, p) i) (f (s, q) i)) :
      ∀ j, p.val j = q.val j ∨ (strongProd G H).Adj (p.val j) (q.val j) := by
    intro j
    by_cases he : p.val j = q.val j
    · exact Or.inl he
    · have hl := h ((e s).symm j).val
      have hr := h ((e' s).symm j).val
      have hls := ((e s).symm j).property
      have hrs := Finset.mem_compl.mp ((e' s).symm j).property
      refine Or.inr ⟨he, ?_, ?_⟩
      · simpa [conf, f, hls, disjointUnionGraph] using hl
      · simpa [conf, f, hrs, disjointUnionGraph] using hr
  have aux {p q : labels × A} (h : ∀ i, conf (f p i) (f q i)) : p = q := by
    rcases p with ⟨s, p⟩
    rcases q with ⟨t, q⟩
    have hst : s = t := tag h
    subst t
    by_contra hne
    have hpq : p.val ≠ q.val := fun he => hne (Prod.ext rfl (Subtype.ext he))
    exact hA _ p.property _ q.property ⟨hpq, conf_payload h⟩
  have hinj : Function.Injective f :=
    fun _ _ h => aux (fun i => Or.inl (congrFun h i))
  let code := Finset.univ.image f
  have hc : code.card = n.centralBinom * A.card := by
    simp [code, Finset.card_image_of_injective _ hinj, Fintype.card_prod, labels, Nat.centralBinom]
  rw [← hAc, ← hc]
  apply card_le_indepNumber
  intro x hx y hy h
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
  exact h.1 (congrArg f (aux h.2))

private theorem le_of_pow_le_linear_mul_pow {x y c : ℝ} (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ (c * (n : ℝ) + 1) * y ^ n) : x ≤ y := by
  by_contra! hn
  have hq : 1 < x / y := (one_lt_div hy).2 hn
  have ht := (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hq).tendsto_div_nhds_zero
  have ht' : Tendsto (fun n : ℕ => (c * (n : ℝ) + 1) / (x / y) ^ n) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt hq).inv_tendsto_atTop
    simpa only [mul_zero, add_zero] using
      ((ht.const_mul c).add h1).congr (fun n => by dsimp; ring)
  have hb : ∀ n : ℕ, 1 ≤ (c * (n : ℝ) + 1) / (x / y) ^ n := by
    intro n
    rw [le_div_iff₀ (pow_pos (zero_lt_one.trans hq) _), one_mul, div_pow,
      div_le_iff₀ (pow_pos hy _)]
    exact h n
  exact (not_le_of_gt zero_lt_one) (le_of_tendsto_of_tendsto' tendsto_const_nhds ht' hb)

private theorem repeat_code (G : SimpleGraph V) (m n : ℕ) :
    indepNumber (strongPower G m) ^ n ≤ indepNumber (strongPower G (m * n)) := by
  induction n with
  | zero => simp [indepNumber_strongPower_zero]
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (indepNumber_strongPower_add_ge G _ _)

/-- Shannon's union capacity is at least twice the square root of the strong-product capacity.
The proof uses balanced interleavings of repeated fixed-length codes. -/
theorem twice_sqrt_product_le_union [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    2 * Real.sqrt (shannonCapacity (strongProd G H)) ≤ shannonCapacity (disjointUnionGraph G H) := by
  let u := shannonCapacity (disjointUnionGraph G H)
  have hu : 0 < u := zero_lt_one.trans_le (one_le_shannonCapacity _)
  suffices h : shannonCapacity (strongProd G H) ≤ u ^ 2 / 4 by
    have hs := Real.sq_sqrt (shannonCapacity_nonneg (strongProd G H))
    change _ ≤ u
    apply le_of_sq_le_sq _ hu.le
    nlinarith
  apply capacity_le_of_power_bound (strongProd G H) (by positivity)
  intro m _
  let a : ℝ := indepNumber (strongPower (strongProd G H) m)
  have h : 4 ^ m * a ≤ (u ^ 2) ^ m := by
    apply le_of_pow_le_linear_mul_pow (c := 2 * (m : ℝ)) (pow_pos (pow_pos hu 2) m)
    intro n
    have hc : (4 : ℝ) ^ (m * n) ≤ (2 * (m : ℝ) * (n : ℝ) + 1) *
        ((m * n).centralBinom : ℝ) := by
      rw [mul_assoc (2 : ℝ)]
      exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom (m * n)
    have hp : a ^ n ≤ (indepNumber (strongPower (strongProd G H) (m * n)) : ℝ) := by
      dsimp [a]
      exact_mod_cast repeat_code (strongProd G H) m n
    calc
      _ ≤ ((2 * (m : ℝ) * (n : ℝ) + 1) * ((m * n).centralBinom : ℝ)) *
          (indepNumber (strongPower (strongProd G H) (m * n)) : ℝ) := by
        rw [mul_pow, ← pow_mul]
        gcongr
      _ ≤ (2 * (m : ℝ) * (n : ℝ) + 1) *
          (indepNumber (strongPower (disjointUnionGraph G H) (2 * (m * n))) : ℝ) := by
        rw [mul_assoc]
        gcongr
        exact_mod_cast balanced_code G H (m * n)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul]
        gcongr
        exact indep_power_le_capacity_pow _ _
  change a ≤ (u ^ 2 / 4) ^ m
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm a]
  exact h

theorem four_mul_indep_le_union_sq [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    4 * (indepNumber (strongProd G H) : ℝ) ≤ shannonCapacity (disjointUnionGraph G H) ^ 2 := by
  have h := twice_sqrt_product_le_union G H
  have hr := Real.sqrt_nonneg (shannonCapacity (strongProd G H))
  have hs := Real.sq_sqrt (shannonCapacity_nonneg (strongProd G H))
  have hi := le_shannonCapacity (strongProd G H)
  have h₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr) h 2
  nlinarith

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
