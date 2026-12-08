import InfoTheory.PaperProofs.EntropicDoublingExchangeable
import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.Known.Certificates.EntropicDoublingConstant

/-!
# Factor two for binary laws of small total correlation in some basis

For `X ~ P` on `𝔽₂ⁿ` write `m(P) = min_H d[P; U_H]` and `D(P) = d[P; P]`.

* `bernoulliGain_half_gt` : `1/6 < g(1/2) = h(2p(1-p)) - 1/2`, `h(p) = 1/2`
  (crude rational logarithm bounds), hence `bernoulliConstant_lt` : `C_Bern < 3/2`.
* `doubling_map_linearEquiv`, `nearestDistance_map_linearEquiv` : both quantities are
  invariant under linear automorphisms of `𝔽₂ⁿ`.
* `nearestDistance_le_totalCorrelation` : for every linear automorphism `e`,
  `m(P) ≤ C_Bern D(P) + (C_Bern + 1/2) TC(e_* P)`, where `TC` is total correlation.
* `exists_uniform_le_of_totalCorrelation_le` : the frozen factor-two inequality holds whenever
  `TC(e_* P) ≤ D(P) / 4` for some linear automorphism `e`.
* `exists_uniform_le_of_independent` : if the coordinates of `e_* P` are independent
  (`TC = 0`), the sharp one-bit coefficient `C_Bern` holds.
* `exists_uniform_le_of_dim_le_one` : the frozen statement, with the sharp coefficient
  `C_Bern < 3/2 ≤ 2`, holds in dimensions `n ≤ 1`.
-/

open scoped BigOperators Classical

open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.PaperProofs.ShearerGibbsStability

namespace InfoTheory.PaperProofs.EntropicDoublingLowCorrelation

open InfoTheory.Problems.EntropicDoublingConstant
open InfoTheory.PaperProofs.EntropicDoublingExchangeable

/-! ## A rational lower bound for the one-bit gain -/

private lemma log_sub_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - b / a ≤ Real.log a - Real.log b := by
  rw [← Real.log_div ha.ne' hb.ne']
  have h := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rwa [inv_div] at h

private lemma log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ a / b - 1 := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_sub_one_of_pos (div_pos ha hb)

/-- `h(1/10) < 1/2`. -/
theorem binaryEntropy_tenth_lt : binaryEntropy (1 / 10) < 1 / 2 := by
  rw [Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num),
    div_lt_iff₀ (Real.log_pos one_lt_two), Real.binEntropy, Real.log_inv, Real.log_inv]
  rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h1 : Real.log 1 = 0 := Real.log_one
  have a := log_sub_le (a := 10) (b := 8) (by norm_num) (by norm_num)
  have b := log_sub_le (a := 10) (b := 9) (by norm_num) (by norm_num)
  have l2 := Real.log_two_gt_d9
  norm_num at a b l2
  linarith

/-- `h(9/50) > 2/3`. -/
theorem binaryEntropy_nine_fiftieths_gt : 2 / 3 < binaryEntropy (9 / 50) := by
  rw [Known.binaryEntropy_eq_binEntropy (by norm_num) (by norm_num),
    lt_div_iff₀ (Real.log_pos one_lt_two), Real.binEntropy, Real.log_inv, Real.log_inv]
  rw [show (1 : ℝ) - 9 / 50 = 41 / 50 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have h50 : Real.log 50 = 2 * Real.log 2 + Real.log (25 / 2) := by
    rw [show (50 : ℝ) = 2 ^ 2 * (25 / 2) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have a1 := log_sub_ge (a := 50) (b := 48) (by norm_num) (by norm_num)
  have a2 := log_sub_ge (a := 48) (b := 46) (by norm_num) (by norm_num)
  have a3 := log_sub_ge (a := 46) (b := 44) (by norm_num) (by norm_num)
  have a4 := log_sub_ge (a := 44) (b := 42) (by norm_num) (by norm_num)
  have a5 := log_sub_ge (a := 42) (b := 41) (by norm_num) (by norm_num)
  have b1 := log_sub_ge (a := 25 / 2) (b := 47 / 4) (by norm_num) (by norm_num)
  have b2 := log_sub_ge (a := 47 / 4) (b := 11) (by norm_num) (by norm_num)
  have b3 := log_sub_ge (a := 11) (b := 83 / 8) (by norm_num) (by norm_num)
  have b4 := log_sub_ge (a := 83 / 8) (b := 77 / 8) (by norm_num) (by norm_num)
  have b5 := log_sub_ge (a := 77 / 8) (b := 9) (by norm_num) (by norm_num)
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  norm_num at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 l2 l2'
  linarith

/-- The one-bit doubling gain at entropy `1/2` exceeds `1/6`. -/
theorem bernoulliGain_half_gt : 1 / 6 < bernoulliGain (1 / 2) := by
  set p := invBinaryEntropy (1 / 2) with hpdef
  have hp := invBinaryEntropy_mem_Icc (u := 1 / 2) (by norm_num) (by norm_num)
  have hhp : binaryEntropy p = 1 / 2 := binaryEntropy_invBinaryEntropy (by norm_num) (by norm_num)
  have hp10 : 1 / 10 ≤ p := by
    by_contra hlt
    push Not at hlt
    have := binaryEntropy_strictMonoOn ⟨hp.1, hp.2⟩
      (show (1 / 10 : ℝ) ∈ Set.Icc 0 (1 / 2) from ⟨by norm_num, by norm_num⟩) hlt
    linarith [binaryEntropy_tenth_lt]
  have hc1 : 9 / 50 ≤ binaryConv p p := by unfold binaryConv; nlinarith [hp.2]
  have hc2 : binaryConv p p ≤ 1 / 2 := by unfold binaryConv; nlinarith [sq_nonneg (p - 1 / 2)]
  have hmono := binaryEntropy_strictMonoOn.monotoneOn
    (show (9 / 50 : ℝ) ∈ Set.Icc 0 (1 / 2) from ⟨by norm_num, by norm_num⟩)
    (show binaryConv p p ∈ Set.Icc 0 (1 / 2) from ⟨by linarith, hc2⟩) hc1
  have hg : bernoulliGain (1 / 2) = binaryEntropy (binaryConv p p) - 1 / 2 := rfl
  linarith [binaryEntropy_nine_fiftieths_gt]

theorem bernoulliConstant_lt : bernoulliConstant < 3 / 2 := by
  have h := bernoulliGain_half_gt
  unfold bernoulliConstant
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-! ## Invariance under linear automorphisms -/

variable {n : ℕ}

private theorem map_prod_map {A B C F : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype F]
    (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → F) :
    (P.map f).prod (Q.map g) = (P.prod Q).map (Prod.map f g) := by
  classical
  refine probDist_eq_of_pmf fun ⟨c, d⟩ => ?_
  simp only [ProbDist.map, ProbDist.prod]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : f a = c <;> by_cases hb : g b = d <;> simp [ha, hb]

private theorem map_id' {A : Type*} [Fintype A] (P : ProbDist A) : P.map id = P := by
  classical
  refine probDist_eq_of_pmf fun a => ?_
  simp [ProbDist.map]

theorem doubling_map_linearEquiv (P : ProbDist (Word n)) (e : Word n ≃ₗ[ZMod 2] Word n) :
    doubling (P.map e) = doubling P := by
  unfold doubling ruzsaDist
  have hs : ((P.map e).prod (P.map e)).map (fun xy i => xy.1 i + xy.2 i) =
      ((P.prod P).map (fun xy i => xy.1 i + xy.2 i)).map e := by
    rw [map_prod_map, map_comp_eq, map_comp_eq]
    congr 1
    funext xy
    change e xy.1 + e xy.2 = e (xy.1 + xy.2)
    rw [map_add]
  have he : shannonEntropy (P.map e) = shannonEntropy P := shannonEntropy_map_equiv e.toEquiv P
  have he' : shannonEntropy (((P.prod P).map (fun xy i => xy.1 i + xy.2 i)).map e) =
      shannonEntropy ((P.prod P).map (fun xy i => xy.1 i + xy.2 i)) :=
    shannonEntropy_map_equiv e.toEquiv _
  rw [hs, he', he]

private theorem nearestDistance_le_map (Q : ProbDist (Word n)) (f : Word n ≃ₗ[ZMod 2] Word n) :
    nearestDistance Q ≤ nearestDistance (Q.map f) := by
  obtain ⟨V, hV⟩ := minimizers_nonempty (Q.map f)
  rw [← hV.cost_eq]
  have h := subspaceCost_map Q f (V.comap f.toLinearMap)
  rw [Submodule.map_comap_eq_of_surjective f.surjective] at h
  rw [h]
  exact nearestDistance_le Q _

theorem nearestDistance_map_linearEquiv (P : ProbDist (Word n)) (e : Word n ≃ₗ[ZMod 2] Word n) :
    nearestDistance (P.map e) = nearestDistance P := by
  refine le_antisymm ?_ (nearestDistance_le_map P e)
  have h := nearestDistance_le_map (P.map e) e.symm
  have hid : ((e.symm : Word n → Word n) ∘ (e : Word n → Word n)) = id := by
    funext x
    simp
  rwa [map_comp_eq, hid, map_id'] at h

/-! ## The bound with a trivial label -/

private noncomputable def unitLaw : ProbDist Unit where
  pmf _ := 1
  nonneg _ := zero_le_one
  sum_one := by simp

private theorem mixture_unit (P : ProbDist (Word n)) : mixture unitLaw (fun _ => P) = P := by
  refine probDist_eq_of_pmf fun x => ?_
  change (∑ t : Unit, unitLaw.pmf t * P.pmf x) = P.pmf x
  simp [unitLaw]

private theorem latentError_unit (P : ProbDist (Word n)) :
    latentError unitLaw (fun _ => P) = totalCorrelation P := by
  unfold latentError latentCorrelation labelInformation mean
  rw [mixture_unit]
  simp [unitLaw]

/-- `m(P) ≤ C_Bern D(P) + (C_Bern + 1/2) TC(e_* P)` for every linear automorphism `e`. -/
theorem nearestDistance_le_totalCorrelation (P : ProbDist (Word n))
    (e : Word n ≃ₗ[ZMod 2] Word n) :
    nearestDistance P ≤ bernoulliConstant * doubling P +
      (bernoulliConstant + 1 / 2) * totalCorrelation (P.map e) := by
  have h := nearestDistance_le_bernoulli unitLaw (fun _ => P.map e)
  rw [mixture_unit, latentError_unit, nearestDistance_map_linearEquiv,
    doubling_map_linearEquiv] at h
  exact h

private theorem totalCorrelation_nonneg' (P : ProbDist (Word n)) : 0 ≤ totalCorrelation P := by
  rw [totalCorrelation_eq_kl]
  exact klDivergence_nonneg _ _ (absCont_marginalProduct _)

/-- Explicit form: `m(P) ≤ (3/2) D(P) + 2 TC(e_* P)`. -/
theorem nearestDistance_le_explicit (P : ProbDist (Word n)) (e : Word n ≃ₗ[ZMod 2] Word n) :
    nearestDistance P ≤ 3 / 2 * doubling P + 2 * totalCorrelation (P.map e) := by
  have h := nearestDistance_le_totalCorrelation P e
  have hC := bernoulliConstant_lt
  have hD : 0 ≤ doubling P := by
    have := Known.Certificates.EntropicDoublingConstant.ruzsaDist_nonneg n P P
    exact this
  have hT := totalCorrelation_nonneg' (P.map e)
  nlinarith

/-! ## Consequences for the frozen statement -/

/-- If some linear image of `P` has total correlation at most `D(P)/4`, the frozen
factor-two inequality holds for `P`. -/
theorem exists_uniform_le_of_totalCorrelation_le (P : ProbDist (Word n))
    (e : Word n ≃ₗ[ZMod 2] Word n) (h : totalCorrelation (P.map e) ≤ ruzsaDist n P P / 4) :
    ∃ U, IsUniformOnSubspace n U ∧ ruzsaDist n P U ≤ 2 * ruzsaDist n P P := by
  obtain ⟨⟨U, hU, hUeq⟩, -⟩ := nearestDistance_isLeast P
  refine ⟨U, hU, ?_⟩
  have hb := nearestDistance_le_explicit P e
  change nearestDistance P ≤ 3 / 2 * ruzsaDist n P P + _ at hb
  rw [hUeq]
  linarith

/-- If the coordinates of some linear image of `P` are independent, the sharp one-bit
coefficient `C_Bern < 3/2` holds. -/
theorem exists_uniform_le_of_independent (P : ProbDist (Word n))
    (e : Word n ≃ₗ[ZMod 2] Word n) (h : totalCorrelation (P.map e) = 0) :
    ∃ U, IsUniformOnSubspace n U ∧ ruzsaDist n P U ≤ bernoulliConstant * ruzsaDist n P P := by
  obtain ⟨⟨U, hU, hUeq⟩, -⟩ := nearestDistance_isLeast P
  refine ⟨U, hU, ?_⟩
  have hb := nearestDistance_le_totalCorrelation P e
  rw [h, mul_zero, add_zero] at hb
  rw [hUeq]
  exact hb

private theorem totalCorrelation_dim_le_one (hn : n ≤ 1) (P : ProbDist (Word n)) :
    totalCorrelation P = 0 := by
  refine le_antisymm ?_ (totalCorrelation_nonneg' P)
  unfold totalCorrelation
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp [shannonEntropy_nonneg P]
  · rw [Fin.sum_univ_one]
    have hinj : Function.Injective (fun x : Word 1 => x 0) := by
      intro x y hxy
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact hxy
    rw [shannonEntropy_map_of_injective _ hinj P, sub_self]

/-- In dimensions `n ≤ 1` the frozen statement holds with the sharp coefficient `C_Bern`. -/
theorem exists_uniform_le_of_dim_le_one (hn : n ≤ 1) (P : ProbDist (Word n)) :
    ∃ U, IsUniformOnSubspace n U ∧ ruzsaDist n P U ≤ bernoulliConstant * ruzsaDist n P P :=
  exists_uniform_le_of_independent P (LinearEquiv.refl _ _)
    (totalCorrelation_dim_le_one hn _)

/-- The frozen statement restricted to dimensions `n ≤ 1`. -/
theorem statement_dim_le_one (hn : n ≤ 1) (P : ProbDist (Word n)) :
    ∃ U, IsUniformOnSubspace n U ∧ ruzsaDist n P U ≤ 2 * ruzsaDist n P P := by
  obtain ⟨U, hU, h⟩ := exists_uniform_le_of_dim_le_one hn P
  have hD := Known.Certificates.EntropicDoublingConstant.ruzsaDist_nonneg n P P
  refine ⟨U, hU, h.trans ?_⟩
  nlinarith [bernoulliConstant_lt]

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``binaryEntropy_tenth_lt,
      ``binaryEntropy_nine_fiftieths_gt,
      ``bernoulliGain_half_gt,
      ``bernoulliConstant_lt,
      ``doubling_map_linearEquiv,
      ``nearestDistance_map_linearEquiv,
      ``nearestDistance_le_totalCorrelation,
      ``nearestDistance_le_explicit,
      ``exists_uniform_le_of_totalCorrelation_le,
      ``exists_uniform_le_of_independent,
      ``exists_uniform_le_of_dim_le_one,
      ``statement_dim_le_one] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingLowCorrelation
