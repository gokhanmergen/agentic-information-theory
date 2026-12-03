import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.UniformNormalizer
import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.UniformCountLimit
import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.RationalEnclosures
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Occupancy on the proportional uniform-support test

The test uses 6m samples from the first 5m symbols of a 12m-symbol
alphabet. The exact occupied fraction has an explicit mean and concentrates
sufficiently to replace the random log normalizer uniformly over the offsets.
-/

open scoped BigOperators Topology

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

open InfoTheory.Problems.MinimaxKlLargeAlphabet
open InfoTheory.Solutions.MinimaxKlLargeAlphabet (rationalExpUpper rationalExpUpper_correct)
open Filter

/-- The first 5m symbols of the alphabet of size 2 * (6m). -/
def proportionalSupport (m : ℕ) : Finset (Fin (2 * (6*m))) :=
  Finset.univ.map (Fin.castLEEmb (by omega : 5*m ≤ 2 * (6*m)))

@[simp] theorem proportionalSupport_card (m : ℕ) :
    (proportionalSupport m).card = 5*m := by simp [proportionalSupport]

theorem proportionalSupport_nonempty {m : ℕ} (hm : 0 < m) :
    (proportionalSupport m).Nonempty :=
  Finset.card_pos.mp (by rw [proportionalSupport_card]; omega)

/-- The uniform probability law on the proportional support. -/
noncomputable def proportionalLaw (m : ℕ) (hm : 0 < m) : ProbDist (Fin (2 * (6*m))) :=
  uniformOnSupport (proportionalSupport m) (proportionalSupport_nonempty hm)

theorem proportionalLaw_pmf_of_mem {m : ℕ} (hm : 0 < m) {a : Fin (2 * (6*m))}
    (ha : a ∈ proportionalSupport m) :
    (proportionalLaw m hm).pmf a = (5 * (m : ℝ))⁻¹ := by
  simp [proportionalLaw, uniformOnSupport, ha, Nat.cast_mul]

/-- Fraction of all alphabet symbols observed at least once. -/
noncomputable def occupiedFraction {k n : ℕ} (x : Fin n → Fin k) : ℝ :=
  ((Finset.univ.image x).card : ℝ) / k

/-- The exact mean of the observed fraction in the proportional test. -/
noncomputable def meanOccupiedFraction (m : ℕ) : ℝ :=
  (5 / 12) * (1 - (1 - (5 * (m : ℝ))⁻¹) ^ (6*m))

theorem occupiedFraction_le_half {n : ℕ} (hn : 0 < n) (x : Fin n → Fin (2*n)) :
    occupiedFraction x ≤ 1/2 := by
  have hcard : (Finset.univ.image x).card ≤ n := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := x)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold occupiedFraction
  rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  linarith only [show ((Finset.univ.image x).card : ℝ) ≤ n by exact_mod_cast hcard]

theorem one_div_two_mul_le_occupiedFraction {n : ℕ} (hn : 0 < n)
    (x : Fin n → Fin (2*n)) : 1/(2*(n : ℝ)) ≤ occupiedFraction x := by
  have hi : (Finset.univ.image x).Nonempty := ⟨x ⟨0, hn⟩,
    Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  unfold occupiedFraction
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_pos.mpr hi)
    (by positivity)

/-- For a sample staying in a specified support, occupied and missing counts
are complementary on that support. -/
theorem occupiedFraction_eq_of_support {k n : ℕ} (S : Finset (Fin k))
    (x : Fin n → Fin k) (hx : ∀ i, x i ∈ S) :
    occupiedFraction x =
      ((S.card : ℝ) - ((S.filter fun a => countOcc x a = 0).card : ℝ)) / (k : ℝ) := by
  have hseen : Finset.univ.image x = S.filter (fun a => countOcc x a ≠ 0) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨i, hi⟩ => ⟨hi ▸ hx i, fun hall => (countOcc_zero_iff x a).mp hall i hi⟩,
      fun ⟨_, h⟩ => ?_⟩
    have hno : ¬ ∀ i, x i ≠ a := fun hall => h ((countOcc_zero_iff x a).mpr hall)
    exact (not_forall.mp hno).imp (fun _ hi => not_not.mp hi)
  unfold occupiedFraction
  rw [hseen]
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun a => countOcc x a = 0)
  have hr : ((S.filter fun a => countOcc x a = 0).card : ℝ) +
      ((S.filter fun a => countOcc x a ≠ 0).card : ℝ) = S.card := by exact_mod_cast h
  congr 1
  linarith

private theorem sampleExpectation_congr_on_uniform {k n : ℕ} (S : Finset (Fin k))
    (hS : S.Nonempty) {f g : (Fin n → Fin k) → ℝ}
    (h : ∀ x, (∀ i, x i ∈ S) → f x = g x) :
    sampleExpectation (uniformOnSupport S hS) f = sampleExpectation (uniformOnSupport S hS) g := by
  unfold sampleExpectation
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∀ i, x i ∈ S
  · rw [h x hx]
  · rw [uniformOnSupport_sample_likelihood, ite_eq_right hx, zero_mul, zero_mul]

private theorem sampleExpectation_const {k n : ℕ} (P : ProbDist (Fin k)) (c : ℝ) :
    sampleExpectation P (fun _ : Fin n → Fin k => c) = c := by
  unfold sampleExpectation
  rw [← Finset.sum_mul, ← Fintype.sum_pow, P.sum_one, one_pow, one_mul]

private theorem sampleExpectation_sub {k n : ℕ} (P : ProbDist (Fin k))
    (f g : (Fin n → Fin k) → ℝ) :
    sampleExpectation P (fun x => f x - g x) = sampleExpectation P f - sampleExpectation P g := by
  simp only [sampleExpectation, mul_sub, Finset.sum_sub_distrib]

private theorem sampleExpectation_div_const {k n : ℕ} (P : ProbDist (Fin k))
    (f : (Fin n → Fin k) → ℝ) (c : ℝ) :
    sampleExpectation P (fun x => f x / c) = sampleExpectation P f / c := by
  simp only [sampleExpectation, mul_div_assoc, Finset.sum_div]

private theorem sampleExpectation_unseenCard {k n : ℕ} (P : ProbDist (Fin k))
    (S : Finset (Fin k)) :
    sampleExpectation P (fun x : Fin n → Fin k =>
        ((S.filter fun a => countOcc x a = 0).card : ℝ)) =
      ∑ a ∈ S, (1 - P.pmf a) ^ n := by
  have hcard (x : Fin n → Fin k) : ((S.filter fun a => countOcc x a = 0).card : ℝ) =
      ∑ a ∈ S, if countOcc x a = 0 then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hcard, sampleExpectation, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => sampleExpectation_unseen P a

private theorem meanOccupiedFraction_eq_of_support {m : ℕ} (hm : 0 < m) :
    meanOccupiedFraction m =
      (((proportionalSupport m).card : ℝ) -
        ∑ a ∈ proportionalSupport m, (1 - (proportionalLaw m hm).pmf a)^(6*m)) /
          ((2 * (6*m) : ℕ) : ℝ) := by
  have hs : (∑ a ∈ proportionalSupport m, (1 - (proportionalLaw m hm).pmf a) ^ (6*m)) =
      ∑ _a ∈ proportionalSupport m, (1 - (5 * (m : ℝ))⁻¹) ^ (6*m) :=
    Finset.sum_congr rfl fun a ha => by rw [proportionalLaw_pmf_of_mem hm ha]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hs, Finset.sum_const, nsmul_eq_mul, proportionalSupport_card]
  push_cast
  unfold meanOccupiedFraction
  field_simp
  ring

theorem proportionalLaw_expected_occupiedFraction {m : ℕ} (hm : 0 < m) :
    sampleExpectation (proportionalLaw m hm)
      (occupiedFraction : (Fin (6*m) → Fin (2 * (6*m))) → ℝ) = meanOccupiedFraction m := by
  calc
    _ = sampleExpectation (proportionalLaw m hm) (fun x =>
        (((proportionalSupport m).card : ℝ) -
          (((proportionalSupport m).filter fun a => countOcc x a = 0).card : ℝ)) /
          ((2*(6*m) : ℕ) : ℝ)) :=
      sampleExpectation_congr_on_uniform _ _ (fun x => occupiedFraction_eq_of_support _ x)
    _ = _ := by
      rw [sampleExpectation_div_const, sampleExpectation_sub, sampleExpectation_const,
        sampleExpectation_unseenCard, ← meanOccupiedFraction_eq_of_support hm]

theorem proportionalLaw_occupiedFraction_variance_le {m : ℕ} (hm : 0 < m) :
    sampleExpectation (proportionalLaw m hm) (fun x : Fin (6*m) → Fin (2 * (6*m)) =>
      (occupiedFraction x - meanOccupiedFraction m)^2) ≤
        5 * (m : ℝ) / (12 * (m : ℝ))^2 := by
  let S := proportionalSupport m
  let P := proportionalLaw m hm
  let C := ((2*(6*m) : ℕ) : ℝ)
  let U (x : Fin (6*m) → Fin (2 * (6*m))) : ℝ :=
    ((S.filter fun a => countOcc x a = 0).card : ℝ)
  let μ : ℝ := ∑ a ∈ S, (1 - P.pmf a)^(6*m)
  have heq (x : Fin (6*m) → Fin (2 * (6*m))) (hx : ∀ i, x i ∈ S) :
      (occupiedFraction x - meanOccupiedFraction m)^2 = (U x - μ)^2 / C^2 := by
    rw [occupiedFraction_eq_of_support S x hx, meanOccupiedFraction_eq_of_support hm]
    change (((S.card : ℝ) - U x) / C - ((S.card : ℝ) - μ) / C)^2 = (U x - μ)^2 / C^2
    rw [← sub_div, div_pow]
    ring
  calc
    _ = sampleExpectation P (fun x => (U x - μ)^2 / C^2) :=
      sampleExpectation_congr_on_uniform S _ heq
    _ = sampleExpectation P (fun x => (U x - μ)^2) / C^2 :=
      sampleExpectation_div_const P _ _
    _ ≤ (S.card : ℝ) / C^2 := div_le_div_of_nonneg_right
      (sampleExpectation_unseenCount_variance_le P S) (sq_nonneg _)
    _ = _ := by dsimp [S, C]; rw [proportionalSupport_card]; push_cast; ring

/-- The exact limiting occupied fraction. -/
noncomputable def limitingOccupiedFraction : ℝ :=
  (5 / 12) * (1 - Real.exp (-(6 / 5)))

theorem meanOccupiedFraction_tendsto :
    Tendsto meanOccupiedFraction atTop (𝓝 limitingOccupiedFraction) := by
  change Tendsto (fun m : ℕ => (5/12 : ℝ) * (1 - (1 - (5*(m : ℝ))⁻¹)^(6*m))) atTop
    (𝓝 ((5/12 : ℝ) * (1 - Real.exp (-(6/5)))))
  simpa only [one_div] using
    (tendsto_const_nhds.sub uniformTest_absence_tendsto).const_mul (5/12 : ℝ)

set_option maxHeartbeats 1200000 in
private theorem limitingOccupiedFraction_strict_bounds :
    (0.29116 : ℝ) < limitingOccupiedFraction ∧ limitingOccupiedFraction < 0.29118 := by
  let lower : ℚ := ∑ j ∈ Finset.range 16, (6/5 : ℚ)^j / j.factorial
  let upper : ℚ := rationalExpUpper (6/5)
  have hL : (lower : ℝ) ≤ Real.exp (6/5) := by
    unfold lower
    push_cast
    exact Real.sum_le_exp_of_nonneg (by norm_num) 16
  have hU : Real.exp (6/5) ≤ (upper : ℝ) := by
    simpa [upper] using rationalExpUpper_correct (6/5) (by norm_num) (by norm_num)
  have hLpos : (0 : ℚ) < lower := by decide +kernel
  have hLpos' : (0 : ℝ) < lower := by exact_mod_cast hLpos
  have hEpos := Real.exp_pos (6/5 : ℝ)
  have hMassHi := (inv_le_inv₀ hEpos hLpos').2 hL
  have hMassLo := (inv_le_inv₀ (hEpos.trans_le hU) hEpos).2 hU
  have hlow : (0.29116 : ℚ) < (5/12) * (1-lower⁻¹) := by decide +kernel
  have hhigh : (5/12 : ℚ) * (1-upper⁻¹) < 0.29118 := by decide +kernel
  have hlo' := (Rat.cast_lt (K := ℝ)).mpr hlow
  have hhi' := (Rat.cast_lt (K := ℝ)).mpr hhigh
  push_cast at hlo' hhi'
  unfold limitingOccupiedFraction
  rw [Real.exp_neg]
  constructor
  · linarith only [hlo', hMassHi]
  · linarith only [hhi', hMassLo]

theorem eventually_meanOccupiedFraction_bounds :
    ∀ᶠ m : ℕ in atTop, 0.29116 ≤ meanOccupiedFraction m ∧
      meanOccupiedFraction m ≤ 0.29118 := by
  filter_upwards [meanOccupiedFraction_tendsto.eventually
    (lt_mem_nhds limitingOccupiedFraction_strict_bounds.1),
    meanOccupiedFraction_tendsto.eventually (gt_mem_nhds limitingOccupiedFraction_strict_bounds.2)]
      with m hlo hhi
  exact ⟨le_of_lt hlo, le_of_lt hhi⟩


theorem proportionalLaw_occupiedFraction_tail_le {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) :
    sampleExpectation (proportionalLaw m hm) (fun x : Fin (6*m) → Fin (2 * (6*m)) =>
      if |occupiedFraction x - meanOccupiedFraction m| ≤ δ then 0 else 1) ≤
        1 / ((m : ℝ) * δ^2) := by
  let P := proportionalLaw m hm
  let dev (x : Fin (6*m) → Fin (2 * (6*m))) := occupiedFraction x - meanOccupiedFraction m
  have hd2 : 0 < δ^2 := pow_pos hδ 2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    _ ≤ sampleExpectation P (fun x => (dev x)^2 / δ^2) := by
      unfold sampleExpectation
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun i _ => P.nonneg _)
      change (if |dev x| ≤ δ then (0 : ℝ) else 1) ≤ _
      split_ifs with h
      · positivity
      · rw [le_div_iff₀ hd2, one_mul]
        have hs := pow_le_pow_left₀ hδ.le (le_of_not_ge h) 2
        rwa [sq_abs] at hs
    _ = sampleExpectation P (fun x => (dev x)^2) / δ^2 :=
      sampleExpectation_div_const P _ _
    _ ≤ (5 * (m : ℝ) / (12 * (m : ℝ))^2) / δ^2 :=
      div_le_div_of_nonneg_right (proportionalLaw_occupiedFraction_variance_le hm) hd2.le
    _ ≤ (1 / (m : ℝ)) / δ^2 := by
      apply div_le_div_of_nonneg_right _ hd2.le
      rw [div_le_div_iff₀ (by positivity) hm']
      nlinarith only [sq_nonneg (m : ℝ)]
    _ = _ := by rw [div_div]

/-- Under the uniform law the random normalizer is an affine function of the
occupied fraction, even though some histories lie outside the true support. -/
theorem proportionalLaw_expected_log_normalizer_eq {m : ℕ} (hm : 0 < m) (u v : ℝ) :
    sampleExpectation (proportionalLaw m hm)
        (fun x : Fin (6*m) → Fin (2 * (6*m)) =>
          Real.log (twoOffsetMass u v x / ((6*m : ℕ) : ℝ))) =
      sampleExpectation (proportionalLaw m hm) (fun x : Fin (6*m) → Fin (2 * (6*m)) =>
        Real.log (offsetNormalizer u v (occupiedFraction x))) := by
  refine sampleExpectation_congr_on_uniform (proportionalSupport m) _ fun x hx => ?_
  congr 1
  rw [twoOffsetMass_eq_of_support _ u v x hx, occupiedFraction_eq_of_support _ x hx,
    offsetNormalizer]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast
  field_simp
  ring

private theorem tail_log_cost_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => Real.log (12 * (m : ℝ)) / ((m : ℝ) * δ^2)) atTop (𝓝 0) := by
  have hscale : Tendsto (fun m : ℕ => 12 * (m : ℝ)) atTop atTop :=
    tendsto_atTop_mono
      (fun m => by nlinarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hscale).const_mul (12 / δ^2)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  dsimp only [Function.comp_apply, id]
  field_simp

/-- A deterministic normalizer at the exact mean gives a uniform lower bound
on the random log normalizer, to arbitrary eventual additive precision. -/
theorem eventually_uniform_log_normalizer_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ hm : 0 < m, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      Real.log (offsetNormalizer u v (meanOccupiedFraction m)) - ε ≤
        sampleExpectation (proportionalLaw m hm)
          (fun x : Fin (6*m) → Fin (2 * (6*m)) =>
            Real.log (twoOffsetMass u v x / ((6*m : ℕ) : ℝ))) := by
  let δ : ℝ := min (1/8) (ε/16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδcap : δ ≤ 1/8 := min_le_left _ _
  have hδeps : δ ≤ ε/16 := min_le_right _ _
  have hδsmall : δ < 1/4 := by linarith
  have hgood_log : -ε/2 ≤ Real.log (1-4*δ) := by
    have ht : 0 < 1-4*δ := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at h
    have hInv : (1-4*δ)⁻¹ - 1 ≤ 8*δ := by
      rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ ht]
      nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1-8*δ by linarith)]
    linarith only [h, hInv, hδeps]
  filter_upwards [eventually_meanOccupiedFraction_bounds,
    (tail_log_cost_tendsto hδ).eventually (gt_mem_nhds (by positivity : 0 < ε/2))]
    with m hw htail
  intro hm u v hu hv
  let P := proportionalLaw m hm
  let p (x : Fin (6*m) → Fin (2 * (6*m))) : ℝ := ∏ i, P.pmf (x i)
  let w := meanOccupiedFraction m
  have h₁ : 1/4 ≤ w := by linarith only [hw.1]
  have h₂ : w ≤ 1/2 := by linarith only [hw.2]
  have hn : 0 < 6*m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hprob : ∑ x, p x = 1 := by dsimp only [p]; rw [← Fintype.sum_pow, P.sum_one, one_pow]
  have hp (x : Fin (6*m) → Fin (2 * (6*m))) : 0 ≤ p x :=
    Finset.prod_nonneg fun i _ => P.nonneg _
  have hnorm := expected_log_offsetNormalizer_ge p occupiedFraction hp hprob hn hu hv h₁ h₂
    hδ.le hδsmall (one_div_two_mul_le_occupiedFraction hn) (occupiedFraction_le_half hn)
  have htailProb : (∑ x, if |occupiedFraction x-w| ≤ δ then 0 else p x) ≤
      1 / ((m : ℝ) * δ^2) := by
    simpa only [sampleExpectation, w, p, P, mul_ite, mul_zero, mul_one] using
      proportionalLaw_occupiedFraction_tail_le hm hδ
  have hmn : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbadlog_eq : Real.log (1/(2*((6*m : ℕ) : ℝ))) = -Real.log (12*(m : ℝ)) := by
    rw [one_div, Real.log_inv]
    push_cast
    congr 2
    ring
  have hbadlog : Real.log (1/(2*((6*m : ℕ) : ℝ))) ≤ 0 := by
    rw [hbadlog_eq]
    exact neg_nonpos.mpr (Real.log_nonneg (by linarith only [hmn]))
  have hcost : Real.log (1/(2*((6*m : ℕ) : ℝ))) *
      (∑ x, if |occupiedFraction x-w| ≤ δ then 0 else p x) ≥ -ε/2 := by
    have h := mul_le_mul_of_nonpos_left htailProb hbadlog
    rw [hbadlog_eq] at h
    change Real.log (12 * (m : ℝ)) / ((m : ℝ) * δ^2) < ε/2 at htail
    rw [mul_one_div, neg_div] at h
    rw [hbadlog_eq]
    linarith only [h, htail]
  rw [proportionalLaw_expected_log_normalizer_eq hm]
  change _ ≤ ∑ x, p x * Real.log (offsetNormalizer u v (occupiedFraction x))
  linarith only [hnorm, hcost, hgood_log]

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
