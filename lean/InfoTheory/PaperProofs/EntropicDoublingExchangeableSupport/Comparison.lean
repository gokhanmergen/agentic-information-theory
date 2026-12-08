import InfoTheory.PaperProofs.EntropicDoublingExchangeableSupport.Bernoulli
import InfoTheory.PaperProofs.EntropicDoublingExchangeableSupport.Latent

/-! From the finite latent comparison to the sharp Bernoulli coefficient. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Set

namespace InfoTheory.PaperProofs.EntropicDoublingExchangeable

theorem sum_bit (f : ZMod 2 → ℝ) : (∑ a, f a) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
  simp [show (0 : ZMod 2) ≠ 1 by decide]

lemma bit_mass_bounds (P : ProbDist (ZMod 2)) : P.pmf 1 ∈ Icc (0 : ℝ) 1 := by
  have h := P.sum_one
  rw [sum_bit] at h
  exact ⟨P.nonneg _, by linarith [P.nonneg 0]⟩

private lemma bit_mass_zero (P : ProbDist (ZMod 2)) : P.pmf 0 = 1 - P.pmf 1 := by
  have h := P.sum_one
  rw [sum_bit] at h
  linarith

theorem bit_entropy (P : ProbDist (ZMod 2)) : shannonEntropy P = binaryEntropy (P.pmf 1) := by
  rw [shannonEntropy, sum_bit, bit_mass_zero, binaryEntropy, add_comm]

theorem bit_xor_mass (P Q : ProbDist (ZMod 2)) :
    (xorLaw P Q).pmf 1 = binaryConv (P.pmf 1) (Q.pmf 1) := by
  classical
  simp only [xorLaw, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  simp_rw [sum_bit]
  norm_num [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide,
    bit_mass_zero, binaryConv]
  simp [show (2 : ZMod 2) ≠ 1 by decide]
  ring

theorem bit_xor_entropy (P Q : ProbDist (ZMod 2)) :
    shannonEntropy (xorLaw P Q) = bitSumEntropy (shannonEntropy P) (shannonEntropy Q) := by
  rw [bit_entropy (xorLaw P Q), bit_xor_mass, bit_entropy P, bit_entropy Q]
  have hp := bit_mass_bounds P
  have hq := bit_mass_bounds Q
  unfold bitSumEntropy
  rw [show binaryEntropy (binaryConv (invBinaryEntropy (binaryEntropy (P.pmf 1)))
    (invBinaryEntropy (binaryEntropy (Q.pmf 1)))) =
    mglFun (invBinaryEntropy (binaryEntropy (Q.pmf 1))) (binaryEntropy (P.pmf 1)) by rfl,
    mglFun_binaryEntropy _ hp.1 hp.2, binaryConv_comm (P.pmf 1),
    ← mglFun_binaryEntropy (P.pmf 1) hq.1 hq.2]
  rw [mglFun, binaryConv_comm]

private theorem bit_entropy_mem (P : ProbDist (ZMod 2)) : shannonEntropy P ∈ Icc (0 : ℝ) 1 := by
  rw [bit_entropy]
  exact ⟨Known.binaryEntropy_nonneg (bit_mass_bounds P).1 (bit_mass_bounds P).2,
    Known.binaryEntropy_le_one (bit_mass_bounds P).1 (bit_mass_bounds P).2⟩

variable {T : Type*} [Fintype T] {n : ℕ}

private theorem mean_mem_unit (w : ProbDist T) (a : T → ℝ) (ha : ∀ t, a t ∈ Icc 0 1) :
    mean w a ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun t _ => mul_nonneg (w.nonneg _) (ha t).1), ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    mul_le_mul_of_nonneg_left (ha t).2 (w.nonneg t))
  simpa only [mean, mul_one, w.sum_one] using h

private theorem bitSumEntropy_jensen (w : ProbDist T) (a : T → ℝ) (ha : ∀ t, a t ∈ Icc 0 1) :
    bitSumEntropy (mean w a) (mean w a) ≤ mean (w.prod w) (fun ts => bitSumEntropy (a ts.1) (a ts.2)) := by
  have hm := mean_mem_unit w a ha
  have hJ (v : ℝ) (hv : v ∈ Icc 0 1) :
      bitSumEntropy (mean w a) v ≤ mean w (fun t => bitSumEntropy (a t) v) :=
    (bitSumEntropy_convex_left hv).map_sum_le (fun t _ => w.nonneg t) w.sum_one (fun t _ => ha t)
  refine (hJ _ hm).trans ?_
  unfold mean
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [ProbDist.prod, mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (w.nonneg t)
  simpa only [bitSumEntropy_comm (a t) (mean w a), bitSumEntropy_comm (a t), mean] using hJ _ (ha t)

theorem marginalDistance_le_bernoulli (w : ProbDist T) (K : T → ProbDist (Word n)) :
    marginalDistance w K ≤ bernoulliConstant * marginalDoubling w K := by
  let a (i : Fin n) (t : T) := shannonEntropy ((K t).map (fun x => x i))
  let s := conditionalMarginalEntropy w K
  have hs (i : Fin n) : s i ∈ Icc 0 1 := mean_mem_unit w (a i) (fun _ => bit_entropy_mem _)
  have h (i : Fin n) :
      2 * bernoulliGain (1 / 2) * min (s i) (1 - s i) ≤
        mean (w.prod w) (fun ts => shannonEntropy ((xorLaw (K ts.1) (K ts.2)).map (fun x => x i))) - s i := by
    have hJ := bitSumEntropy_jensen w (a i) (fun _ => bit_entropy_mem _)
    simp_rw [xorLaw_coord, bit_xor_entropy]
    exact (bernoulliGain_secant (hs i)).trans (sub_le_sub_right hJ _)
  have hg := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hg
  unfold marginalDistance marginalDoubling bernoulliConstant
  change (∑ i, min (s i) (1 - s i)) / 2 ≤ 1 / (4 * bernoulliGain (1 / 2)) * _
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith [bernoulliGain_half_pos])]
  nlinarith

/-- A nonasymptotic bound usable with any finite latent representation. -/
theorem nearestDistance_le_bernoulli (w : ProbDist T) (K : T → ProbDist (Word n)) :
    nearestDistance (mixture w K) ≤ bernoulliConstant * doubling (mixture w K) +
      (bernoulliConstant + 1 / 2) * latentError w K := by
  have hm := (abs_le.mp (nearestDistance_latent_bound w K)).2
  have hd := (abs_le.mp (doubling_latent_bound w K)).1
  have hd' := mul_le_mul_of_nonneg_left (show marginalDoubling w K ≤
    doubling (mixture w K) + latentError w K by linarith) bernoulliConstant_pos.le
  linarith [marginalDistance_le_bernoulli w K]

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``sum_bit,
      ``bit_mass_bounds,
      ``bit_entropy,
      ``bit_xor_mass,
      ``bit_xor_entropy,
      ``marginalDistance_le_bernoulli,
      ``nearestDistance_le_bernoulli] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingExchangeable
