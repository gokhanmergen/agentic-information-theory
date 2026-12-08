import InfoTheory.PaperProofs.EntropicDoublingExchangeableSupport.Comparison
import InfoTheory.PaperProofs.EntropicDoublingExchangeableSupport.Symmetry
import InfoTheory.Bridge.MethodOfTypes

/-! Hamming-weight conditioning for permutation-invariant laws. -/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.PaperProofs.ShearerGibbsStability
open Finset

namespace InfoTheory.PaperProofs.EntropicDoublingExchangeable

variable {n : ℕ}

private theorem typeCount_filter (x : Word n) (a : ZMod 2) :
    typeCount x a = (Finset.univ.filter (fun i => x i = a)).card := by
  unfold typeCount
  congr

noncomputable def weight (x : Word n) : Fin (n + 1) :=
  ⟨typeCount x 1, Nat.lt_succ_of_le (by
    rw [typeCount_filter]
    exact (Finset.card_filter_le _ _).trans_eq (by simp))⟩

private theorem typeCount_eq_card (x : Word n) (a : ZMod 2) :
    typeCount x a = Fintype.card {i // x i = a} := by
  rw [Fintype.card_subtype, typeCount_filter]

private theorem typeCount_zero_add_one (x : Word n) : typeCount x 0 + typeCount x 1 = n := by
  have he : ∀ i, x i ≠ 1 ↔ x i = 0 := by
    intro i
    have h : ∀ a : ZMod 2, a ≠ 1 ↔ a = 0 := by decide
    exact h (x i)
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i = 1)
  simp only [he, Finset.card_univ, Fintype.card_fin] at h
  simpa only [typeCount_filter, Nat.add_comm] using h

private theorem weight_permute (e : Equiv.Perm (Fin n)) (x : Word n) :
    weight (permute e x) = weight x := by
  apply Fin.ext
  change typeCount (permute e x) 1 = typeCount x 1
  simp only [typeCount_eq_card]
  exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

private theorem exists_perm_of_weight_eq {x y : Word n} (h : weight x = weight y) :
    ∃ e : Equiv.Perm (Fin n), permute e x = y := by
  have h₁ : typeCount x 1 = typeCount y 1 := congrArg Fin.val h
  have h₀ : typeCount x 0 = typeCount y 0 := by
    have hx := typeCount_zero_add_one x
    have hy := typeCount_zero_add_one y
    omega
  have hc (a : ZMod 2) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    rw [← typeCount_eq_card, ← typeCount_eq_card]
    fin_cases a
    · exact h₀.symm
    · exact h₁.symm
  let e := Equiv.ofFiberEquiv (f := y) (g := x) (fun a => Fintype.equivOfCardEq (hc a))
  exact ⟨e, funext (Equiv.ofFiberEquiv_map _ )⟩

private theorem Exchangeable.mass_eq (P : ProbDist (Word n)) (hP : Exchangeable P)
    {x y : Word n} (hxy : weight x = weight y) : P.pmf x = P.pmf y := by
  obtain ⟨e, he⟩ := exists_perm_of_weight_eq hxy
  have h := map_equiv_pmf P (permute e).toEquiv y
  change (P.map (permute e)).pmf y = P.pmf ((permute e).symm y) at h
  rw [hP e, ← he, LinearEquiv.symm_apply_apply] at h
  simpa only [he] using h.symm

private noncomputable def wordOfWeight (k : Fin (n + 1)) : Word n :=
  fun i => if i.val < k.val then 1 else 0

private theorem weight_wordOfWeight (k : Fin (n + 1)) :
    weight (wordOfWeight k) = k := by
  apply Fin.ext
  change typeCount (wordOfWeight k) 1 = k.val
  rw [typeCount_eq_card, ← Fintype.card_fin k.val]
  refine Fintype.card_congr ?_
  have h (i : Fin n) : wordOfWeight k i = 1 ↔ i.val < k.val := by
    by_cases hi : i.val < k.val <;> simp [wordOfWeight, hi, show (0 : ZMod 2) ≠ 1 by decide]
  exact {
    toFun := fun i => ⟨i.val.val, (h i.val).1 i.property⟩
    invFun := fun i => ⟨⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ k.isLt)⟩, (h _).2 i.isLt⟩
    left_inv := by intro i; rfl
    right_inv := by intro i; rfl }

noncomputable def hammingSphere (k : Fin (n + 1)) : Finset (Word n) :=
  Finset.univ.filter (fun x => weight x = k)

private theorem mem_hammingSphere (x : Word n) (k : Fin (n + 1)) :
    x ∈ hammingSphere k ↔ weight x = k := by simp [hammingSphere]

private instance (k : Fin (n + 1)) : Nonempty (hammingSphere k) :=
  ⟨⟨wordOfWeight k, (mem_hammingSphere _ _).2 (weight_wordOfWeight k)⟩⟩

/-- Uniform law on the binary words of a fixed Hamming weight. -/
noncomputable def sphereLaw (k : Fin (n + 1)) : ProbDist (Word n) :=
  (ProbDist.uniform : ProbDist (hammingSphere k)).map Subtype.val

theorem sphereLaw_mass (k : Fin (n + 1)) (x : Word n) :
    (sphereLaw k).pmf x = if weight x = k then 1 / ((hammingSphere k).card : ℝ) else 0 := by
  by_cases hx : weight x = k
  · have hx' := (mem_hammingSphere x k).2 hx
    rw [ite_eq_left hx]
    simp only [sphereLaw, ProbDist.map, ProbDist.uniform, Fintype.card_coe]
    rw [Finset.sum_eq_single (⟨x, hx'⟩ : hammingSphere k)]
    · simp
    · exact fun y _ hy => ite_eq_right fun h => hy (Subtype.ext h)
    · simp
  · rw [ite_eq_right hx]
    simp only [sphereLaw, ProbDist.map, ProbDist.uniform]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hy : (y : Word n) ≠ x := fun h => hx (h ▸ (mem_hammingSphere _ _).1 y.property)
    simp [hy]

theorem sphereLaw_exchangeable (k : Fin (n + 1)) : Exchangeable (sphereLaw k) := by
  intro e
  refine probDist_eq_of_pmf fun x => ?_
  change ((sphereLaw k).map (permute e).toEquiv).pmf x = _
  rw [map_equiv_pmf, sphereLaw_mass, sphereLaw_mass]
  have h := weight_permute e ((permute e).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  change (if weight ((permute e).symm x) = k then _ else 0) = _
  rw [← h]

theorem entropy_sphereLaw (k : Fin (n + 1)) :
    shannonEntropy (sphereLaw k) = log2 (hammingSphere k).card := by
  rw [sphereLaw, shannonEntropy_map_of_injective _ Subtype.val_injective, Known.shannonEntropy_uniform]
  simp only [Fintype.card_coe]

theorem exchangeable_eq_mixture_spheres (P : ProbDist (Word n)) (hP : Exchangeable P) :
    mixture (P.map weight) sphereLaw = P := by
  refine probDist_eq_of_pmf fun x => ?_
  simp only [mixture, taggedLaw, ProbDist.fst, sphereLaw_mass, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcard : (0 : ℝ) < (hammingSphere (weight x)).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, (mem_hammingSphere _ _).2 rfl⟩)
  have hmass : (P.map weight).pmf (weight x) = (hammingSphere (weight x)).card * P.pmf x := by
    have h (y : Word n) (hy : y ∈ hammingSphere (weight x)) : P.pmf y = P.pmf x :=
      Exchangeable.mass_eq P hP ((mem_hammingSphere _ _).1 hy)
    calc (P.map weight).pmf (weight x) = ∑ y ∈ hammingSphere (weight x), P.pmf y := by
          simp only [ProbDist.map, hammingSphere, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : weight y = weight x <;> simp [hy]
      _ = _ := by rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  rw [hmass]
  field_simp

private theorem sum_coord_mass (P : ProbDist (Word n)) :
    (∑ i, (P.map (fun x => x i)).pmf 1) = ∑ x, P.pmf x * (weight x).val := by
  simp only [ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Eq.trans (b := ∑ i ∈ Finset.univ.filter (fun i => x i = 1), P.pmf x) ?_ ?_
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = 1 <;> simp [hi]
  · rw [Finset.sum_const, nsmul_eq_mul]
    change _ = P.pmf x * typeCount x 1
    rw [typeCount_filter, mul_comm]

theorem sphereLaw_coord_mass (k : Fin (n + 1)) (i : Fin n) :
    ((sphereLaw k).map (fun x => x i)).pmf 1 = (k.val : ℝ) / n := by
  let P := sphereLaw k
  have hh (j : Fin n) : (P.map (fun x => x j)).pmf 1 = (P.map (fun x => x i)).pmf 1 := by
    have he : P.map (permute (Equiv.swap i j)) = P := sphereLaw_exchangeable k _
    have h : (P.map (permute (Equiv.swap i j))).map (fun x => x i) = P.map (fun x => x j) := by
      rw [map_comp_eq]
      simp [Function.comp_def]
    rw [he] at h
    rw [h]
  have hm : (∑ x, P.pmf x * (weight x).val) = k.val := by
    have h (x : Word n) : P.pmf x * (weight x).val = P.pmf x * k.val := by
      by_cases hx : weight x = k
      · simp [hx]
      · simp [P, sphereLaw_mass, hx]
    simp_rw [h, ← Finset.sum_mul, P.sum_one, one_mul]
  have h := sum_coord_mass P
  rw [hm] at h
  simp_rw [hh] at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  exact (eq_div_iff hn).2 (by linarith only [h])

private theorem empiricalType_wordOfWeight (hn : 0 < n) (k : Fin (n + 1)) :
    shannonEntropy (empiricalType hn (wordOfWeight k)) = binaryEntropy ((k.val : ℝ) / n) := by
  rw [bit_entropy]
  congr 1
  exact congrArg (fun v : Fin (n+1) => (v.val : ℝ) / n) (weight_wordOfWeight k)

private theorem typeClass_wordOfWeight (hn : 0 < n) (k : Fin (n + 1)) :
    typeClass hn (empiricalType hn (wordOfWeight k)) = hammingSphere k := by
  ext x
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and, mem_hammingSphere]
  constructor
  · intro he
    have h := congrArg (fun p : ProbDist (ZMod 2) => p.pmf 1) he
    change (typeCount x 1 : ℝ) / n = (typeCount (wordOfWeight k) 1 : ℝ) / n at h
    have hh := (div_left_inj₀ (Nat.cast_ne_zero.mpr hn.ne')).1 h
    rw [← weight_wordOfWeight k]
    exact Fin.ext (by exact_mod_cast hh)
  · intro he
    have h₁ : typeCount x 1 = typeCount (wordOfWeight k) 1 :=
      congrArg Fin.val (he.trans (weight_wordOfWeight k).symm)
    have h₀ : typeCount x 0 = typeCount (wordOfWeight k) 0 := by
      have hx := typeCount_zero_add_one x
      have hy := typeCount_zero_add_one (wordOfWeight k)
      omega
    refine probDist_eq_of_pmf fun a => ?_
    change (typeCount x a : ℝ) / n = (typeCount (wordOfWeight k) a : ℝ) / n
    have ha : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases ha a with rfl | rfl
    · rw [h₀]
    · rw [h₁]

/-- The binary type-class estimate yields a logarithmic entropy budget for each sphere. -/
theorem sphereLaw_totalCorrelation_le (hn : 0 < n) (k : Fin (n + 1)) :
    totalCorrelation (sphereLaw k) ≤ 2 * log2 (n + 1) := by
  have hm : empiricalType hn (wordOfWeight k) ∈ typesSet (ZMod 2) hn :=
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have h := typeClass_card_ge hn hm
  rw [typeClass_wordOfWeight, empiricalType_wordOfWeight, ZMod.card] at h
  have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh := Real.log_le_log (show 0 < ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹ *
      (2 : ℝ) ^ ((n : ℝ) * binaryEntropy ((k.val : ℝ) / n)) by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hh
  unfold totalCorrelation
  simp_rw [bit_entropy, sphereLaw_coord_mass, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, entropy_sphereLaw]
  unfold log2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← mul_div_assoc, le_div_iff₀ hl, sub_mul, div_mul_cancel₀ _ hl.ne']
  norm_num at hh
  linarith

theorem sphereMixture_error_le (P : ProbDist (Word n)) (hn : 0 < n) :
    latentError (P.map weight) sphereLaw ≤ 3 * log2 (n + 1) := by
  have hδ : latentCorrelation (P.map weight) sphereLaw ≤ 2 * log2 (n + 1) := by
    unfold latentCorrelation mean
    have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_left (sphereLaw_totalCorrelation_le hn k) ((P.map weight).nonneg k)
    simpa only [← Finset.sum_mul, (P.map weight).sum_one, one_mul] using h
  have hL : labelInformation (P.map weight) sphereLaw ≤ log2 (n + 1) := by
    rw [labelInformation_eq]
    refine (Known.mutualInfo_le_entropy_snd _).trans ?_
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      shannonEntropy_le_log2_card (taggedLaw (P.map weight) sphereLaw).snd
  unfold latentError
  linarith

theorem exchangeable_bernoulli_bound (P : ProbDist (Word n)) (hP : Exchangeable P) (hn : 0 < n) :
    nearestDistance P ≤ bernoulliConstant * doubling P +
      3 * (bernoulliConstant + 1 / 2) * log2 (n + 1) := by
  have h := nearestDistance_le_bernoulli (P.map weight) sphereLaw
  rw [exchangeable_eq_mixture_spheres P hP] at h
  have hb := mul_le_mul_of_nonneg_left (sphereMixture_error_le P hn)
    (by linarith [bernoulliConstant_pos] : 0 ≤ bernoulliConstant + 1 / 2)
  linarith

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``weight,
      ``hammingSphere,
      ``sphereLaw,
      ``sphereLaw_mass,
      ``sphereLaw_exchangeable,
      ``entropy_sphereLaw,
      ``exchangeable_eq_mixture_spheres,
      ``sphereLaw_coord_mass,
      ``sphereLaw_totalCorrelation_le,
      ``sphereMixture_error_le,
      ``exchangeable_bernoulli_bound] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingExchangeable
