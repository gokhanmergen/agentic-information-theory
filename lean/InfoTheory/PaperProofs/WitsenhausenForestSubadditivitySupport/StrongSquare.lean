import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.TransitiveFractional
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.EulerCapacity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

open InfoTheory InfoTheory.Known InfoTheory.Bridge InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V W : Type*} [Fintype V] [Fintype W]

private noncomputable def squareLaw : Fin 2 → ℝ := ![0, 1]

private theorem squareLaw_nonneg (i : Fin 2) : 0 ≤ squareLaw i := by
  fin_cases i <;> simp [squareLaw]

private theorem squareLaw_sum : ∑ i, squareLaw i = 1 := by
  simp [Fin.sum_univ_two, squareLaw]

private theorem squareLaw_euler :
    1 ≤ (∑ i, squareLaw i / (i.val + 1 : ℕ)) + ∑ i, squareLaw i / (i.val + 1 : ℕ) := by
  norm_num [Fin.sum_univ_two, squareLaw]

theorem corollary3_rate [Nonempty V] (F G : SimpleGraph V) :
    witsenhausenRate (graphUnion F G) ≤ fractionalBlockRate F 2 + fractionalBlockRate G 2 := by
  simpa [Fin.sum_univ_two, squareLaw] using
    theorem2a_euler_rate F G squareLaw squareLaw squareLaw_nonneg squareLaw_sum
      squareLaw_nonneg squareLaw_sum squareLaw_euler

private theorem two_rpow_fractionalBlockRate_two [Nonempty V] (F : SimpleGraph V) :
    (2 : ℝ) ^ fractionalBlockRate F 2 = Real.sqrt (fractionalChromatic (strongPower F 2)) := by
  have hpos : 0 < fractionalChromatic (strongPower F 2) :=
    zero_lt_one.trans_le (one_le_fractionalChromatic _)
  rw [fractionalBlockRate, Real.sqrt_eq_rpow]
  change (2 : ℝ) ^ (Real.logb 2 (fractionalChromatic (strongPower F 2)) / (2 : ℝ)) = _
  rw [div_eq_mul_one_div, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hpos]

theorem corollary3_chromatic [Nonempty V] (F G : SimpleGraph V) :
    asymptoticChromatic (graphUnion F G) ≤
      Real.sqrt (fractionalChromatic (strongPower F 2)) *
        Real.sqrt (fractionalChromatic (strongPower G 2)) := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (corollary3_rate F G)
  simpa only [asymptoticChromatic, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    two_rpow_fractionalBlockRate_two] using h

theorem corollary3_entropy [Nonempty V] [DecidableEq V]
    (coding : ∀ k : ℕ, KornerCoding (Fin k → V))
    (packing : ∀ k : ℕ, CKLMSPacking (Fin k → V))
    (F G : SimpleGraph V) (P : ProbDist V) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      graphEntropyBlockRate F P 2 + graphEntropyBlockRate G P 2 := by
  simpa [Fin.sum_univ_two, squareLaw] using
    theorem2b_euler_entropy coding packing F G P squareLaw squareLaw squareLaw_nonneg
      squareLaw_sum squareLaw_nonneg squareLaw_sum squareLaw_euler

theorem corollary3_capacity (G : SimpleGraph V) (H : SimpleGraph W) :
    Real.sqrt (indepNumber (strongPower G 2) : ℝ) * Real.sqrt (indepNumber (strongPower H 2) : ℝ) ≤
      shannonCapacity (orProd G H) := by
  have hA (a : Fin 2 → ℝ) :
      (∏ i, a i ^ (squareLaw i / (i.val + 1 : ℕ))) = Real.sqrt (a 1) := by
    rw [Fin.prod_univ_two, Real.sqrt_eq_rpow]
    norm_num [squareLaw]
  have h := theorem2c_euler_capacity G H squareLaw squareLaw squareLaw_nonneg squareLaw_sum
      squareLaw_nonneg squareLaw_sum squareLaw_euler
  rw [hA (fun i => (indepNumber (strongPower G (i.val + 1)) : ℝ)),
    hA (fun i => (indepNumber (strongPower H (i.val + 1)) : ℝ))] at h
  exact h

theorem corollary3_rate_of_tight [Nonempty V] (F G : SimpleGraph V)
    (hF : witsenhausenRate F = fractionalBlockRate F 2)
    (hG : witsenhausenRate G = fractionalBlockRate G 2) :
    witsenhausenRate (graphUnion F G) ≤ witsenhausenRate F + witsenhausenRate G := by
  rw [hF, hG]
  exact corollary3_rate F G

theorem corollary3_entropy_of_tight [Nonempty V] [DecidableEq V]
    (coding : ∀ k : ℕ, KornerCoding (Fin k → V))
    (packing : ∀ k : ℕ, CKLMSPacking (Fin k → V))
    (F G : SimpleGraph V) (P : ProbDist V)
    (hF : complementaryGraphEntropy F P = graphEntropyBlockRate F P 2)
    (hG : complementaryGraphEntropy G P = graphEntropyBlockRate G P 2) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      complementaryGraphEntropy F P + complementaryGraphEntropy G P := by
  rw [hF, hG]
  exact corollary3_entropy coding packing F G P

theorem self_complementary_transitive_square_tight [Nonempty V] {G : SimpleGraph V}
    (lovasz : LovaszTransitive V) (hG : VertexTransitive G) (e : G ≃g Gᶜ) :
    witsenhausenRate G = fractionalBlockRate G 2 := by
  have hc := (self_complementary_transitive_powers lovasz hG e).2.1
  have hf := fractionalChromatic_even_self_complementary lovasz hG e 1
  norm_num only [mul_one, pow_one] at hf
  have h := transitiveRateIdentity_proved G hG
  rw [hc] at h
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := Real.sqrt_pos_of_pos hn
  have he : asymptoticChromatic G = Real.sqrt (Fintype.card V : ℝ) := by
    apply (mul_left_inj' hs.ne').mp
    rw [h, ← pow_two, Real.sq_sqrt hn.le]
  apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective
  change asymptoticChromatic G = (2 : ℝ) ^ fractionalBlockRate G 2
  rw [he, two_rpow_fractionalBlockRate_two]
  exact congrArg Real.sqrt hf.symm

theorem corollary3_self_complementary_capacity [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (lv : LovaszTransitive V) (lw : LovaszTransitive W)
    (knuth : KnuthOrProduct V W) (hG : VertexTransitive G) (hH : VertexTransitive H)
    (eG : G ≃g Gᶜ) (eH : H ≃g Hᶜ) :
    shannonCapacity (orProd G H) = shannonCapacity G * shannonCapacity H ∧
      shannonCapacity (orProd G H) = Real.sqrt ((Fintype.card V : ℝ) * (Fintype.card W : ℝ)) := by
  obtain ⟨hθG, hcG, haG⟩ := self_complementary_transitive_powers lv hG eG
  obtain ⟨hθH, hcH, haH⟩ := self_complementary_transitive_powers lw hH eH
  have hu := shannonCapacity_le_lovaszTheta (orProd G H)
  rw [knuth G H, hθG, hθH] at hu
  have hl := corollary3_capacity G H
  have h1 := haG 1
  have h2 := haH 1
  norm_num only [mul_one, pow_one] at h1 h2
  rw [h1, h2] at hl
  have he := le_antisymm hu hl
  exact ⟨by rw [he, hcG, hcH], by rw [he, Real.sqrt_mul (by positivity)]⟩

/-- Disjoint union of copies of a graph indexed by a nonempty type. -/
def isomorphicCopies (F : SimpleGraph V) (W : Type*) : SimpleGraph (W × V) where
  Adj x y := x.1 = y.1 ∧ F.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => F.irrefl h.2⟩

theorem square_tight_isomorphicCopies [Nonempty V] (F : SimpleGraph V) (w : W)
    (hF : witsenhausenRate F = fractionalBlockRate F 2) :
    witsenhausenRate (isomorphicCopies F W) = fractionalBlockRate (isomorphicCopies F W) 2 := by
  let p : isomorphicCopies F W →g F := ⟨Prod.snd, fun h => h.2⟩
  let i : F →g isomorphicCopies F W := ⟨fun x => (w, x), fun h => ⟨rfl, h⟩⟩
  rw [le_antisymm (witsenhausenRate_mono_hom p) (witsenhausenRate_mono_hom i),
    hF, fractionalBlockRate, fractionalBlockRate,
    le_antisymm (fractionalChromatic_mono_hom (strongPower_hom p 2))
      (fractionalChromatic_mono_hom (strongPower_hom i 2))]

theorem square_tight_indepBlowup [Nonempty V] (F : SimpleGraph V) (w : W)
    (hF : witsenhausenRate F = fractionalBlockRate F 2) :
    witsenhausenRate (indepBlowup F W) = fractionalBlockRate (indepBlowup F W) 2 := by
  rw [blowup_rate_eq F w, hF, fractionalBlockRate, fractionalBlockRate,
    strongPower_blowup_fractional_eq F w]

/-- The Paley graph on a field of cardinality congruent to one modulo four. -/
def paleyGraph (K : Type*) [Field K] [Fintype K] (hq : Fintype.card K % 4 = 1) : SimpleGraph K where
  Adj x y := x ≠ y ∧ IsSquare (x - y)
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_⟩
    have hm : IsSquare (-1 : K) :=
      FiniteField.isSquare_neg_one_iff.mpr (by omega)
    rw [show y - x = -1 * (x - y) by ring]
    exact hm.mul h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem paleyGraph_vertexTransitive {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) : VertexTransitive (paleyGraph K hq) := by
  intro x y
  let e := Equiv.addRight (y - x)
  let E : paleyGraph K hq ≃g paleyGraph K hq := ⟨e, by
    intro a b
    change (e a ≠ e b ∧ IsSquare (e a - e b)) ↔ a ≠ b ∧ IsSquare (a - b)
    have hd : e a - e b = a - b := by change a + (y - x) - (b + (y - x)) = _; ring
    rw [hd, e.injective.ne_iff]⟩
  refine ⟨E, ?_⟩
  change x + (y - x) = y
  ring

theorem paleyGraph_additive_complement {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) :
    ∃ π : K ≃+ K, ∀ a b, (paleyGraph K hq)ᶜ.Adj (π a) (π b) ↔ (paleyGraph K hq).Adj a b := by
  classical
  have hchar : ringChar K ≠ 2 := by
    intro h
    have he := (FiniteField.even_card_iff_char_two (F := K)).mp h
    omega
  obtain ⟨d, hd⟩ := quadraticChar_exists_neg_one hchar
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, quadraticChar_zero] at hd
    norm_num at hd
  let e := Equiv.mulLeft₀ d hd0
  let π : K ≃+ K := ⟨e, by intro a b; change d * (a+b) = d*a+d*b; ring⟩
  refine ⟨π, ?_⟩
  intro a b
  rw [SimpleGraph.compl_adj]
  by_cases hab : a = b
  · simp [paleyGraph, hab]
  have he : e a ≠ e b := e.injective.ne hab
  have ht : d * (a - b) ≠ 0 := mul_ne_zero hd0 (sub_ne_zero.mpr hab)
  have hd' : e a - e b = d * (a - b) := by change d * a - d * b = _; ring
  change (e a ≠ e b ∧ ¬(e a ≠ e b ∧ IsSquare (e a - e b))) ↔
    (a ≠ b ∧ IsSquare (a - b))
  rw [hd']
  suffices (¬IsSquare (d * (a - b))) ↔ IsSquare (a - b) by tauto
  rw [← quadraticChar_one_iff_isSquare ht,
    ← quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hab), map_mul, hd]
  rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab) with h | h <;> norm_num [h]

theorem paleyGraph_self_complementary {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) :
    Nonempty (paleyGraph K hq ≃g (paleyGraph K hq)ᶜ) := by
  obtain ⟨π, hπ⟩ := paleyGraph_additive_complement hq
  exact ⟨⟨π.toEquiv, fun {x y} => hπ x y⟩⟩

theorem square_tight_paley {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) (lovasz : LovaszTransitive K) :
    witsenhausenRate (paleyGraph K hq) = fractionalBlockRate (paleyGraph K hq) 2 := by
  obtain ⟨e⟩ := paleyGraph_self_complementary hq
  exact self_complementary_transitive_square_tight lovasz (paleyGraph_vertexTransitive hq) e

theorem square_tight_pentagon (lovasz : LovaszTransitive Pentagon) :
    witsenhausenRate pentagon = fractionalBlockRate pentagon 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : paleyGraph Pentagon (by decide) = pentagon := by
    ext x y
    exact (show ∀ a b : Pentagon, (a ≠ b ∧ IsSquare (a - b)) ↔ pentagon.Adj a b by
      decide) x y
  simpa only [h] using square_tight_paley (K := Pentagon) (by decide) lovasz

theorem graphEntropyBlockRate_two_le_one [DecidableEq V]
    (packing : ∀ k : ℕ, CKLMSPacking (Fin k → V)) (F : SimpleGraph V) (P : ProbDist V) :
    graphEntropyBlockRate F P 2 ≤ graphEntropyBlockRate F P 1 := by
  let e (b : Fin 2) : Fin 1 ↪ Fin 2 := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := kornerGraphEntropy_le_sum_of_block_maps (B := Fin 2) (packing 2) (fun _ => packing 1)
    (strongPower F 2) (iidDist P 2) (fun _ => strongPower F 1) (fun _ => iidDist P 1)
    (fun b x i => x (e b i)) (fun b => iidDist_map_restriction P (e b)) (by
      intro x y hxy
      have he : ∃ i, x i ≠ y i := by
        by_contra! h
        exact hxy.1 (funext h)
      obtain ⟨b, hb⟩ := he
      exact ⟨b, fun h => hb (congrFun h 0), fun _ => hxy.2 b⟩)
  rw [Fin.sum_univ_two] at h
  unfold graphEntropyBlockRate
  change kornerGraphEntropy (strongPower F 2) (iidDist P 2) / 2 ≤
    kornerGraphEntropy (strongPower F 1) (iidDist P 1) / 1
  linarith

theorem entropy_tight_at_m_le_two [DecidableEq V] [Nonempty V]
    (coding : ∀ k : ℕ, KornerCoding (Fin k → V))
    (packing : ∀ k : ℕ, CKLMSPacking (Fin k → V))
    (F : SimpleGraph V) (P : ProbDist V) {m : ℕ} (hm : 0 < m) (hm' : m ≤ 2)
    (h : complementaryGraphEntropy F P = graphEntropyBlockRate F P m) :
    complementaryGraphEntropy F P = graphEntropyBlockRate F P 2 := by
  have hs := coEntropy_le_grouped_korner F P (by decide : 0 < 2) (coding 2)
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · exact le_antisymm hs ((graphEntropyBlockRate_two_le_one packing F P).trans_eq h.symm)
  · exact h

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
