import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.CliqueIteration
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Theta

import Mathlib.Analysis.SpecialFunctions.Log.Base

open InfoTheory InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Fractional chromatic number on a finite vertex-transitive graph. Averaging
the images of one maximum independent set covers every vertex equally. -/
theorem fractionalChromatic_eq_card_div_indepNumber {G : SimpleGraph V}
    (htrans : VertexTransitive G) :
    fractionalChromatic G = (Fintype.card V : ℝ) / indepNumber G := by
  classical
  obtain ⟨I, hI, hcard⟩ := exists_indepSet_card_eq_indepNumber G
  let A := G ≃g G
  letI : Finite A := Finite.of_injective (fun e : A => e.toHom) (by
    intro e f h
    ext v
    exact congrArg (fun f : G →g G => f v) h)
  letI : Fintype A := Fintype.ofFinite A
  letI : Nonempty A := ⟨SimpleGraph.Iso.refl⟩
  let S (e : A) := I.map e.toEquiv.toEmbedding
  have hS (e : A) (v : V) : v ∈ S e ↔ e.symm v ∈ I := by
    change v ∈ I.map e.toEquiv.toEmbedding ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      change e.toEquiv.symm (e.toEquiv x) ∈ I
      rwa [Equiv.symm_apply_apply]
    · intro hv
      exact ⟨e.symm v, hv, RelIso.apply_symm_apply e v⟩
  have hSind (e : A) : IsIndepSet G (S e) := by
    intro v hv w hw h
    exact hI _ ((hS e v).mp hv) _ ((hS e w).mp hw) (e.symm.toHom.map_adj h)
  let n (v : V) := (Finset.univ.filter fun e : A => v ∈ S e).card
  have hcounts (v w : V) : n v = n w := by
    obtain ⟨r, hr⟩ := htrans v w
    let t : A ≃ A :=
      ⟨fun e => e.trans r, fun e => e.trans r.symm, by intro e; ext x; simp,
        by intro e; ext x; simp⟩
    unfold n
    simp only [Finset.card_filter]
    apply Fintype.sum_equiv t
    intro e
    have he : w ∈ S (t e) ↔ v ∈ S e := by
      rw [hS, hS, ← hr]
      change e.symm (r.symm (r v)) ∈ I ↔ e.symm v ∈ I
      rw [RelIso.symm_apply_apply]
    simp only [he]
  let v₀ : V := Classical.choice inferInstance
  have hmass : Fintype.card V * n v₀ = Fintype.card A * indepNumber G := calc
    _ = ∑ v : V, n v := by
      have h : (∑ v : V, n v) = ∑ _ : V, n v₀ :=
        Finset.sum_congr rfl fun v _ => hcounts v v₀
      rw [h]
      simp
    _ = ∑ e : A, (S e).card := by
      simp only [n, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_boole]
      simp
    _ = _ := by simp [S, hcard]
  have hα : 0 < indepNumber G := (one_le_indepNumber G)
  have hn : 0 < (n v₀ : ℝ) := by
    have h : 0 < Fintype.card V * n v₀ := by
      rw [hmass]
      exact Nat.mul_pos Fintype.card_pos hα
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h)
  let weight (_ : A) : ℝ := 1 / n v₀
  have hnonneg (e : A) : 0 ≤ weight e := by dsimp [weight]; positivity
  have hcover (v : V) : 1 ≤ ∑ e with v ∈ S e, weight e := by
    simp only [weight, Finset.sum_const, nsmul_eq_mul]
    change (1 : ℝ) ≤ (n v : ℝ) * (1 / (n v₀ : ℝ))
    rw [hcounts v v₀]
    exact Eq.le (by field_simp)
  let C := FractionalCover.ofIndexed S hSind weight hnonneg hcover
  have hc := fractionalChromatic_le_cost C
  rw [show C.cost = ∑ e, weight e from FractionalCover.cost_ofIndexed S hSind weight hnonneg hcover] at hc
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div] at hc
  have hαR : (0 : ℝ) < indepNumber G := by exact_mod_cast hα
  have hrat : (Fintype.card A : ℝ) / n v₀ = Fintype.card V / (indepNumber G : ℝ) :=
    (div_eq_div_iff hn.ne' hαR.ne').mpr (by exact_mod_cast hmass.symm)
  exact le_antisymm (hc.trans_eq hrat)
    ((div_le_iff₀ hαR).mpr (card_le_fractionalChromatic_mul_indepNumber G))

omit [Fintype V] [Nonempty V] in
/-- The strong power of a vertex-transitive graph is vertex-transitive. -/
theorem strongPower_vertexTransitive {G : SimpleGraph V} (h : VertexTransitive G) (k : ℕ) :
    VertexTransitive (strongPower G k) := by
  intro x y
  choose E hE using fun i => h (x i) (y i)
  let e := Equiv.piCongrRight (fun i : Fin k => (E i).toEquiv)
  refine ⟨⟨e, ?_⟩, funext hE⟩
  intro a b
  change e a ≠ e b ∧ (∀ i, E i (a i) = E i (b i) ∨ G.Adj (E i (a i)) (E i (b i))) ↔
    a ≠ b ∧ ∀ i, a i = b i ∨ G.Adj (a i) (b i)
  simp only [e.injective.ne_iff, (E _).injective.eq_iff, SimpleGraph.Iso.map_adj_iff]

/-- The published vertex-transitive rate identity follows from the finite
fractional-cover calculation and the block variational formulas. -/
theorem transitiveRateIdentity_proved : TransitiveRateIdentity V := by
  intro G hG
  let A (k : ℕ) : ℝ := indepNumber (strongPower G k)
  let Q (k : ℕ) : ℝ := A k ^ (1 / (k : ℝ))
  let L := (Fintype.card V : ℝ)
  have hL : 0 < L := by
    dsimp only [L]
    exact_mod_cast Fintype.card_pos (α := V)
  have hA (k) : 0 < A k := by
    dsimp only [A]
    exact_mod_cast (show 0 < indepNumber (strongPower G k) from one_le_indepNumber _)
  have hQ (k) : 0 < Q k := Real.rpow_pos_of_pos (hA k) _
  have hQa (k : ℕ) (hk : 0 < k) : Q k ≤ shannonCapacity G :=
    indepNumber_strongPower_rpow_le_shannonCapacity G hk
  have hs : 0 < shannonCapacity G := (hQ 1).trans_le (hQa 1 Nat.one_pos)
  have heq (k : ℕ) (hk : 0 < k) : fractionalBlockRate G k + log2 (Q k) = log2 L := by
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [fractionalBlockRate, fractionalChromatic_eq_card_div_indepNumber (strongPower_vertexTransitive hG k),
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    change log2 (L ^ k / A k) / (k : ℝ) + log2 (Q k) = log2 L
    unfold log2 Q
    rw [Real.log_div (pow_ne_zero _ hL.ne') (hA k).ne', Real.log_pow, Real.log_rpow (hA k)]
    field_simp [hkR.ne', (Real.log_pos one_lt_two).ne']
    ring
  have hupper : shannonCapacity G ≤ (2 : ℝ) ^ (log2 L - witsenhausenRate G) := by
    apply (shannonCapacity_le_iff G).2
    intro k hk
    have hr := witsenhausenRate_le_fractionalBlockRate G hk
    have hq : log2 (Q k) ≤ log2 L - witsenhausenRate G := by linarith [heq k hk]
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (hQ k)).mp hq
  have hlower : log2 L - log2 (shannonCapacity G) ≤ witsenhausenRate G := by
    rw [witsenhausenRate_eq_fractionalInf]
    refine le_csInf ⟨_, 1, Nat.one_pos, rfl⟩ ?_
    rintro _ ⟨k,hk,rfl⟩
    linarith [heq k hk, log₂_le_log₂ (hQ k) (hQa k hk)]
  have hlog : witsenhausenRate G + log2 (shannonCapacity G) = log2 L := by
    have hx := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hs).mpr hupper
    change log2 (shannonCapacity G) ≤ _ at hx
    linarith
  change (2 : ℝ) ^ witsenhausenRate G * shannonCapacity G = L
  have hp (r : ℝ) (hr : 0 < r) : (2 : ℝ) ^ log2 r = r :=
    Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1) hr
  calc
    _ = (2 : ℝ) ^ (witsenhausenRate G + log2 (shannonCapacity G)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hp _ hs]
    _ = _ := by rw [hlog, hp _ hL]

/-- L. Lovász, IEEE Transactions on Information Theory 25(1), 1979,
p. 5, Theorem 8. The product of the theta values of a vertex-transitive
graph and its complement is the vertex count. -/
def LovaszTransitive (V : Type*) [Fintype V] : Prop :=
  ∀ G : SimpleGraph V, VertexTransitive G →
    lovaszTheta G * lovaszTheta Gᶜ = Fintype.card V

omit [Nonempty V] in
private theorem card_le_indepNumber_self_complementary_square {G : SimpleGraph V}
    (e : G ≃g Gᶜ) : Fintype.card V ≤ indepNumber (strongPower G 2) := by
  classical
  let c (v : V) : Fin 2 → V := ![v, e v]
  have hc : Function.Injective c := fun x y h => by simpa [c] using congrFun h 0
  let S := Finset.univ.image c
  have hS : IsIndepSet (strongPower G 2) S := by
    intro a ha b hb hab
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    have hne : x ≠ y := fun he => hab.1 (congrArg c he)
    have hf : G.Adj x y := ((by simpa [c] using hab.2 0) :
      x = y ∨ G.Adj x y).resolve_left hne
    have hg : G.Adj (e x) (e y) := ((by simpa [c] using hab.2 1) :
      e x = e y ∨ G.Adj (e x) (e y)).resolve_left (e.injective.ne hne)
    exact (e.map_adj_iff.mpr hf).2 hg
  simpa [S, Finset.card_image_of_injective _ hc] using card_le_indepNumber hS

/-- The single-graph theta, capacity and even-block independence identities
used in Corollary 3 and Theorem 5. -/
theorem self_complementary_transitive_powers {G : SimpleGraph V}
    (lovasz : LovaszTransitive V) (hG : VertexTransitive G) (e : G ≃g Gᶜ) :
    lovaszTheta G = Real.sqrt (Fintype.card V) ∧
      shannonCapacity G = Real.sqrt (Fintype.card V) ∧
        ∀ m : ℕ, indepNumber (strongPower G (2 * m)) = (Fintype.card V) ^ m := by
  let n := Fintype.card V
  have hn : (0 : ℝ) ≤ n := by positivity
  have hθ : lovaszTheta G = Real.sqrt n := by
    have h := lovasz G hG
    rw [← lovaszTheta_relabel e] at h
    have hx : 0 ≤ lovaszTheta G := (Nat.cast_nonneg _).trans (indepNumber_le_lovaszTheta G)
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn]
  have hcapUpper : shannonCapacity G ≤ Real.sqrt n :=
    (shannonCapacity_le_lovaszTheta G).trans_eq hθ
  have hαlower : n ≤ indepNumber (strongPower G 2) := card_le_indepNumber_self_complementary_square e
  have hcap : shannonCapacity G = Real.sqrt n := by
    apply le_antisymm hcapUpper
    calc
      _ = (n : ℝ) ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow _
      _ ≤ ((indepNumber (strongPower G 2) : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow hn (by exact_mod_cast hαlower) (by positivity)
      _ ≤ _ := indepNumber_strongPower_rpow_le_shannonCapacity G (by decide)
  refine ⟨hθ, hcap, fun m => le_antisymm ?_ ?_⟩
  · by_cases hm : m = 0
    · subst m
      simp only [Nat.mul_zero, pow_zero, indepNumber_strongPower_zero, le_refl]
    have hk : 0 < 2 * m := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hm)
    have hkR : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast hk
    have h := (indepNumber_strongPower_rpow_le_shannonCapacity G hk).trans hcapUpper
    have hr := Real.rpow_le_rpow (by positivity) h hkR.le
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hkR.ne', Real.rpow_one,
      Real.rpow_natCast, pow_mul, Real.sq_sqrt hn] at hr
    exact_mod_cast hr
  · induction m with
    | zero => simp [indepNumber_strongPower_zero]
    | succ m ih =>
      rw [Nat.mul_succ, pow_succ]
      exact (Nat.mul_le_mul ih hαlower).trans (indepNumber_strongPower_add_ge G _ _)

/-- The even-block fractional chromatic number used in the proof of
Theorem 5. -/
theorem fractionalChromatic_even_self_complementary {G : SimpleGraph V}
    (lovasz : LovaszTransitive V) (hG : VertexTransitive G) (e : G ≃g Gᶜ) (m : ℕ) :
    fractionalChromatic (strongPower G (2*m)) = (Fintype.card V : ℝ)^m := by
  rw [fractionalChromatic_eq_card_div_indepNumber (strongPower_vertexTransitive hG _),
    (self_complementary_transitive_powers lovasz hG e).2.2 m]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hq : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := V)).ne'
  rw [Nat.mul_comm 2 m, pow_mul, pow_two]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hq)

/-- Theorem 4's asymptotic chromatic number, with the vertex-transitive
rate identity supplied by the checked fractional-cover calculation. -/
theorem theorem4_asymptoticChromatic_proved : asymptoticChromatic twoPentagons = 5 :=
  theorem4_asymptoticChromatic transitiveRateIdentity_proved

/-- The Shannon-capacity implication in Proposition 2, with the
vertex-transitive rate identity proved. -/
theorem orProd_capacity_ge_of_union_subadd_proved {W : Type*} [Fintype W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : VertexTransitive G) (hH : VertexTransitive H)
    (subadd : ∀ F J : SimpleGraph (V × W),
      witsenhausenRate (graphUnion F J) ≤ witsenhausenRate F + witsenhausenRate J) :
    shannonCapacity G * shannonCapacity H ≤ shannonCapacity (orProd G H) :=
  orProd_capacity_ge_of_union_subadd transitiveRateIdentity_proved transitiveRateIdentity_proved
    transitiveRateIdentity_proved G H hG hH subadd

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
