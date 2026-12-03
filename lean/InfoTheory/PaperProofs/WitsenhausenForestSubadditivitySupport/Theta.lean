import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Transitive
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.FractionalRate
import Mathlib.Analysis.SpecialFunctions.Log.Base

open InfoTheory InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V W : Type*} [Fintype V] [Fintype W]

/-- D. E. Knuth, The Electronic Journal of Combinatorics 1 (1994), A1,
§21, equation (21.3), for the unit weight vectors in equation (20.4).
Section 5, equations (5.1)–(5.2), identifies the objective with the
orthonormal-representation theta number used here. -/
def KnuthOrProduct (V W : Type*) [Fintype V] [Fintype W] : Prop :=
  ∀ (G : SimpleGraph V) (H : SimpleGraph W),
    lovaszTheta (orProd G H) = lovaszTheta G * lovaszTheta H

private theorem theta_values_pullback {X Y : Type*} {F : SimpleGraph X} {J : SimpleGraph Y}
    (f : F ≃g J) {r : ℝ} (d : ℕ) (u : Y → Fin d → ℝ) (c : Fin d → ℝ)
    (hu : IsOrthonormalRep J d u) (hc : ∑ i, c i ^ 2 = 1)
    (hw : ∀ y, (∑ i, c i * u y i) ≠ 0 ∧ 1 / (∑ i, c i * u y i) ^ 2 ≤ r) :
    ∃ (d : ℕ) (u : X → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthonormalRep F d u ∧ (∑ i, c i ^ 2 = 1) ∧
      ∀ x, (∑ i, c i * u x i) ≠ 0 ∧ 1 / (∑ i, c i * u x i) ^ 2 ≤ r := by
  refine ⟨d, u ∘ f, c, ⟨fun x => hu.1 (f x), ?_⟩, hc, fun x => hw (f x)⟩
  intro x y hxy hn
  exact hu.2 _ _ (f.injective.ne hxy) (fun hf => hn (f.map_adj_iff.mp hf))

/-- Relabeling the vertex set preserves the orthonormal-representation infimum. -/
theorem lovaszTheta_relabel {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    lovaszTheta G = lovaszTheta H := by
  unfold lovaszTheta
  congr 1
  ext r
  exact ⟨fun ⟨d,u,c,hu,hc,hw⟩ => theta_values_pullback e.symm d u c hu hc hw,
    fun ⟨d,u,c,hu,hc,hw⟩ => theta_values_pullback e d u c hu hc hw⟩

private theorem theta_nonneg (G : SimpleGraph V) : 0 ≤ lovaszTheta G := by
  by_cases h : Nonempty V
  · letI := h
    exact (Nat.cast_nonneg (indepNumber G)).trans (indepNumber_le_lovaszTheta G)
  · letI : IsEmpty V := not_nonempty_iff.mp h
    rw [lovaszTheta_of_isEmpty]

private theorem tensor_dot {m n : ℕ} (u x : Fin m → ℝ) (v y : Fin n → ℝ) :
    (∑ i : Fin (m * n), (u (finProdFinEquiv.symm i).1 * v (finProdFinEquiv.symm i).2) *
      (x (finProdFinEquiv.symm i).1 * y (finProdFinEquiv.symm i).2)) =
      (∑ i, u i * x i) * ∑ j, v j * y j := by
  rw [← (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem theta_compl_union_le_values [Nonempty V] (F G : SimpleGraph V)
    {a b : ℝ} {m n : ℕ} {u : V → Fin m → ℝ} {v : V → Fin n → ℝ}
    {c : Fin m → ℝ} {d : Fin n → ℝ}
    (hu : IsOrthonormalRep Fᶜ m u) (hv : IsOrthonormalRep Gᶜ n v)
    (hc : ∑ i, c i ^ 2 = 1) (hd : ∑ i, d i ^ 2 = 1)
    (ha : ∀ w, (∑ i, c i * u w i) ≠ 0 ∧ 1 / (∑ i, c i * u w i) ^ 2 ≤ a)
    (hb : ∀ w, (∑ i, d i * v w i) ≠ 0 ∧ 1 / (∑ i, d i * v w i) ^ 2 ≤ b) :
    lovaszTheta (graphUnion F G)ᶜ ≤ a * b := by
  let t (x : Fin m → ℝ) (y : Fin n → ℝ) (i : Fin (m*n)) :=
    x (finProdFinEquiv.symm i).1 * y (finProdFinEquiv.symm i).2
  have dot (p q : Fin m → ℝ) (r s : Fin n → ℝ) :
      (∑ i, t p r i * t q s i) = (∑ i, p i * q i) * ∑ j, r j * s j :=
    tensor_dot p q r s
  apply csInf_le (lovaszTheta_set_bddBelow _)
  refine ⟨m*n, fun w => t (u w) (v w), t c d, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w
    simp only [pow_two]
    rw [dot]
    simp only [← pow_two, hu.1, hv.1, one_pow]
  · intro x y hxy hne
    rw [dot]
    have hadj : F.Adj x y ∨ G.Adj x y := by
      by_contra hn
      exact hne ⟨hxy, hn⟩
    rcases hadj with h | h
    · rw [hu.2 x y hxy (fun h' => h'.2 h), zero_mul]
    · rw [hv.2 x y hxy (fun h' => h'.2 h), mul_zero]
  · simp only [pow_two] at hc hd ⊢
    rw [dot, hc, hd, one_mul]
  · intro w
    rw [dot, mul_pow, one_div, mul_inv]
    exact ⟨mul_ne_zero (ha w).1 (hb w).1,
      mul_le_mul (by simpa only [one_div] using (ha w).2)
        (by simpa only [one_div] using (hb w).2) (by positivity)
        ((by positivity : 0 ≤ 1 / (∑ i, c i * u w i) ^ 2).trans (ha w).2)⟩

/-- The first theta inequality in Proposition 1. -/
theorem lovaszTheta_compl_union_le (F G : SimpleGraph V) :
    lovaszTheta (graphUnion F G)ᶜ ≤ lovaszTheta Fᶜ * lovaszTheta Gᶜ := by
  by_cases h : Nonempty V
  · letI := h
    have hnear (ε : ℝ) (he : 0 < ε) :
        lovaszTheta (graphUnion F G)ᶜ ≤ (lovaszTheta Fᶜ + ε) * (lovaszTheta Gᶜ + ε) := by
      obtain ⟨a, ⟨m,u,c,hu,hc,ha⟩, hnearA⟩ :=
        exists_lt_of_csInf_lt (lovaszTheta_set_nonempty Fᶜ) (lt_add_of_pos_right _ he)
      obtain ⟨b, ⟨n,v,d,hv,hd,hb⟩, hnearB⟩ :=
        exists_lt_of_csInf_lt (lovaszTheta_set_nonempty Gᶜ) (lt_add_of_pos_right _ he)
      have h₀ : 0 ≤ b := (by positivity : 0 ≤ 1 / (∑ i, d i * v (Classical.choice h) i) ^ 2).trans
        (hb (Classical.choice h)).2
      exact (theta_compl_union_le_values F G hu hv hc hd ha hb).trans
        (mul_le_mul hnearA.le hnearB.le h₀ (add_nonneg (theta_nonneg _) he.le))
    have hc : Continuous fun t : ℝ => (lovaszTheta Fᶜ + t) * (lovaszTheta Gᶜ + t) := by fun_prop
    have ht := hc.continuousAt.tendsto.mono_left
      (show nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
    have hg := ge_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin hnear)
    simpa using hg
  · letI : IsEmpty V := not_nonempty_iff.mp h
    simp [lovaszTheta_of_isEmpty]

private def complement_strongPower_succ_iso (F : SimpleGraph V) (k : ℕ) :
    orProd Fᶜ (strongPower F k)ᶜ ≃g (strongPower F (k+1))ᶜ :=
  ⟨Fin.consEquiv (fun _ : Fin (k+1) => V), by
    intro x y
    change _ ≠ _ ∧ ¬ (strongPower F (k+1)).Adj _ _ ↔
      (x.1 ≠ y.1 ∧ ¬ F.Adj x.1 y.1) ∨
        (x.2 ≠ y.2 ∧ ¬ (strongPower F k).Adj x.2 y.2)
    let e := Fin.consEquiv (fun _ : Fin (k+1) => V)
    have head : e x 0 = x.1 ∧ e y 0 = y.1 := ⟨rfl, rfl⟩
    have tail (i : Fin k) : e x i.succ = x.2 i ∧ e y i.succ = y.2 i := ⟨rfl, rfl⟩
    change e x ≠ e y ∧ ¬ (strongPower F (k+1)).Adj (e x) (e y) ↔ _
    by_cases hx : x.1 = y.1 <;> by_cases hy : x.2 = y.2
    · have hxy : e x = e y := congrArg e (Prod.ext hx hy)
      simp [hx, hy, hxy]
    · have heq : e x ≠ e y := fun he => hy (congrArg Prod.snd (e.injective he))
      have ha : (strongPower F (k+1)).Adj (e x) (e y) ↔
          (strongPower F k).Adj x.2 y.2 := by
        constructor
        · exact fun h => ⟨hy, fun i => by simpa only [(tail i).1, (tail i).2] using h.2 i.succ⟩
        · exact fun h => ⟨heq, Fin.cases (Or.inl (by simpa only [head.1, head.2] using hx))
            (fun i => by simpa only [(tail i).1, (tail i).2] using h.2 i)⟩
      simp [hx, hy, heq, ha]
    · have heq : e x ≠ e y := fun he => hx (congrArg Prod.fst (e.injective he))
      have ha : (strongPower F (k+1)).Adj (e x) (e y) ↔ F.Adj x.1 y.1 := by
        constructor
        · intro h
          simpa only [head.1, head.2, hx, false_or] using h.2 0
        · exact fun h => ⟨heq, Fin.cases (Or.inr (by simpa only [head.1, head.2] using h))
            (fun i => Or.inl (by simpa only [(tail i).1, (tail i).2] using congrFun hy i))⟩
      simp [hx, hy, heq, ha]
    · have heq : e x ≠ e y := fun he => hx (congrArg Prod.fst (e.injective he))
      have ha : (strongPower F (k+1)).Adj (e x) (e y) ↔
          F.Adj x.1 y.1 ∧ (strongPower F k).Adj x.2 y.2 := by
        constructor
        · exact fun h => ⟨by simpa only [head.1, head.2, hx, false_or] using h.2 0,
            ⟨hy, fun i => by simpa only [(tail i).1, (tail i).2] using h.2 i.succ⟩⟩
        · exact fun h => ⟨heq, Fin.cases (Or.inr (by simpa only [head.1, head.2] using h.1))
            (fun i => by simpa only [(tail i).1, (tail i).2] using h.2.2 i)⟩
      simp [hx, hy, heq, ha]
      tauto⟩

private theorem theta_compl_le_coloring [Nonempty V] (F : SimpleGraph V)
    {m : ℕ} (hm : 0 < m) (f : V → Fin m) (hf : ∀ x y, F.Adj x y → f x ≠ f y) :
    lovaszTheta Fᶜ ≤ (m : ℝ) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let u (v : V) (i : Fin m) : ℝ := if f v = i then 1 else 0
  let c (_ : Fin m) : ℝ := 1 / Real.sqrt m
  refine csInf_le (lovaszTheta_set_bddBelow _) ⟨m, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v
    simp [u]
  · intro v w hvw hn
    have h : F.Adj v w := by
      by_contra hh
      exact hn ⟨hvw, hh⟩
    simp [u, hf _ _ h]
  · simp only [c, div_pow, one_pow, Real.sq_sqrt hmR.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro v
    have hc : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hmR).ne'
    simp only [u, c, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hmR.le, one_pow, one_div_one_div]

private theorem theta_strongPower_compl
    (mulTheta : ∀ k : ℕ, KnuthOrProduct V (Fin k → V))
    (F : SimpleGraph V) : ∀ k : ℕ,
    lovaszTheta (strongPower F k)ᶜ = lovaszTheta Fᶜ ^ k := by
  intro k
  induction k with
  | zero =>
    have h₁ : (1 : ℝ) ≤ lovaszTheta (strongPower F 0)ᶜ := by
      have h : (1 : ℝ) ≤ (indepNumber (strongPower F 0)ᶜ : ℝ) := by
        exact_mod_cast one_le_indepNumber (strongPower F 0)ᶜ
      exact h.trans (indepNumber_le_lovaszTheta _)
    have h₂ := theta_compl_le_coloring (strongPower F 0)
      Nat.one_pos (fun _ => (0 : Fin 1)) (fun x y h => (h.1 (Subsingleton.elim x y)).elim)
    simpa using le_antisymm h₂ h₁
  | succ k ih =>
    rw [← lovaszTheta_relabel (complement_strongPower_succ_iso F k), mulTheta,
      ih, pow_succ']

/-- The rate comparison in Proposition 1. The only literature input is
Knuth's OR-product multiplicativity, encoded by `KnuthOrProduct`. -/
theorem lovaszTheta_compl_le_asymptoticChromatic [Nonempty V]
    (mulTheta : ∀ k : ℕ, KnuthOrProduct V (Fin k → V)) (F : SimpleGraph V) :
    lovaszTheta Fᶜ ≤ asymptoticChromatic F := by
  have h₀ : 0 < lovaszTheta Fᶜ := by
    have h : (1 : ℝ) ≤ (indepNumber Fᶜ : ℝ) := by exact_mod_cast one_le_indepNumber Fᶜ
    exact zero_lt_one.trans_le (h.trans (indepNumber_le_lovaszTheta Fᶜ))
  have hlog : log2 (lovaszTheta Fᶜ) ≤ witsenhausenRate F := by
    unfold witsenhausenRate
    have hs : {r : ℝ | ∃ (k m : ℕ) (c : (Fin k → V) → Fin m), 0 < k ∧ 0 < m ∧
      (∀ x y, (strongPower F k).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (k : ℝ)}.Nonempty := by
      let e := Fintype.equivFin (Fin 1 → V)
      exact ⟨_, 1, _, e, Nat.one_pos, Fintype.card_pos, fun _ _ h => e.injective.ne h.1, rfl⟩
    refine le_csInf hs ?_
    rintro _ ⟨k,m,f,hk,hm,hf,rfl⟩
    have hc := theta_compl_le_coloring (strongPower F k) hm f hf
    rw [theta_strongPower_compl mulTheta] at hc
    have hl := log₂_le_log₂ (pow_pos h₀ k) hc
    unfold log2 at hl
    rw [Real.log_pow, mul_div_assoc] at hl
    exact (le_div_iff₀ (by exact_mod_cast hk)).mpr (by simpa [log2, mul_comm] using hl)
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
  change (2 : ℝ) ^ Real.logb 2 (lovaszTheta Fᶜ) ≤ asymptoticChromatic F at hh
  simpa [Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) h₀] using hh

/-- The two theta bounds and strict-gap consequence in Proposition 1. -/
theorem theta_compl_union_barriers [Nonempty V]
    (mulTheta : ∀ k : ℕ, KnuthOrProduct V (Fin k → V)) (F G : SimpleGraph V) :
    lovaszTheta (graphUnion F G)ᶜ ≤ lovaszTheta Fᶜ * lovaszTheta Gᶜ ∧
    lovaszTheta Fᶜ * lovaszTheta Gᶜ ≤ asymptoticChromatic F * asymptoticChromatic G ∧
    (witsenhausenRate F + witsenhausenRate G < witsenhausenRate (graphUnion F G) →
      lovaszTheta (graphUnion F G)ᶜ < asymptoticChromatic (graphUnion F G)) := by
  have h₁ := lovaszTheta_compl_union_le F G
  have h₂ := mul_le_mul (lovaszTheta_compl_le_asymptoticChromatic mulTheta F)
    (lovaszTheta_compl_le_asymptoticChromatic mulTheta G) (theta_nonneg Gᶜ)
    (show 0 ≤ asymptoticChromatic F by unfold asymptoticChromatic; positivity)
  refine ⟨h₁, h₂, fun h => (h₁.trans h₂).trans_lt ?_⟩
  unfold asymptoticChromatic
  rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
