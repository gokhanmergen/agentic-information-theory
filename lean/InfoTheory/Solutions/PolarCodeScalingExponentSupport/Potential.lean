import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Index
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.BitEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite entropy-potential criterion for the exact fixed-kernel SC guarantee. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

/-- The usual symmetric entropy potential used to measure polarization. -/
noncomputable def entropyPotential (α h : ℝ) : ℝ := (h * (1 - h)) ^ α

theorem entropyPotential_nonneg (α h : ℝ) (hh : h ∈ Set.Icc 0 1) :
    0 ≤ entropyPotential α h :=
  Real.rpow_nonneg (mul_nonneg hh.1 (sub_nonneg.mpr hh.2)) _

private theorem middleEntropy_le_potential (α h t : ℝ)
    (hα : 0 ≤ α) (ht : 0 < t) (ht₁ : t ≤ 1 / 2) (h₀ : t ≤ h) (h₁ : h ≤ 1 - t) :
    1 ≤ (2 / t) ^ α * entropyPotential α h := by
  have h₀' : 0 ≤ h := ht.le.trans h₀
  have h₁' : 0 ≤ 1 - h := by linarith
  have hm : t / 2 ≤ h * (1 - h) := by
    by_cases hhalf : h ≤ 1 / 2
    · have hh : (1 / 2 : ℝ) ≤ 1 - h := by linarith
      have hle := mul_le_mul h₀ hh (by norm_num : (0 : ℝ) ≤ 1 / 2) h₀'
      linarith
    · have hh : (1 / 2 : ℝ) ≤ h := le_of_lt (lt_of_not_ge hhalf)
      have hb : t ≤ 1 - h := by linarith
      have hle := mul_le_mul hh hb ht.le h₀'
      linarith
  have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ t / 2) hm hα
  calc
    _ = (2 / t) ^ α * (t / 2) ^ α := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) / t) (by positivity : 0 ≤ t / 2)]
      rw [show (2 / t) * (t / 2) = 1 by field_simp, Real.one_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

private theorem capacity_le_indicator_add_potential (α t h : ℝ) (hα : 0 ≤ α)
    (ht : 0 < t) (ht₁ : t ≤ 1 / 2) (hh : h ∈ Set.Icc 0 1) :
    1 - h ≤ (if h ≤ t then (1 : ℝ) else 0) + t + (2 / t) ^ α * entropyPotential α h := by
  have hpot : 0 ≤ (2 / t) ^ α * entropyPotential α h :=
    mul_nonneg (by positivity) (entropyPotential_nonneg α h hh)
  by_cases hlo : h ≤ t
  · rw [ite_eq_left hlo]
    linarith [hh.1]
  rw [ite_eq_right hlo, zero_add]
  by_cases hhi : 1 - t ≤ h
  · linarith
  · have hm := middleEntropy_le_potential α h t hα ht ht₁ (le_of_not_ge hlo) (le_of_not_ge hhi)
    linarith [hh.1]

/-- The fraction of low-entropy leaves controls the average symmetric
capacity up to the threshold and the average entropy potential. -/
theorem polar_good_fraction_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : ι → ℝ) (hH : ∀ i, H i ∈ Set.Icc 0 1)
    (α t : ℝ) (hα : 0 ≤ α) (ht : 0 < t) (ht₁ : t ≤ 1 / 2) :
    (∑ i, (1 - H i)) / (Fintype.card ι : ℝ) - t -
        (2 / t) ^ α * ((∑ i, entropyPotential α (H i)) / (Fintype.card ι : ℝ)) ≤
      ((Finset.univ.filter (fun i => H i ≤ t)).card : ℝ) / (Fintype.card ι : ℝ) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    capacity_le_indicator_add_potential α t (H i) hα ht ht₁ (hH i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_filter] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hs := div_le_div_of_nonneg_right h hn.le
  change (∑ i, (1 - H i)) / n ≤
    (((Finset.univ.filter (fun i => H i ≤ t)).card : ℝ) + n * t +
      (2 / t) ^ α * (∑ i, entropyPotential α (H i))) / n at hs
  rw [add_div, add_div, mul_div_cancel_left₀ _ hn.ne', mul_div_assoc] at hs
  linarith only [hs]

/-- A fixed-depth SC code chosen by an entropy threshold has the exact
zero-frozen error bound and the potential-controlled rate. -/
theorem polarSC_code_of_entropyPotential {ℓ m : ℕ} (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (α t : ℝ) (hα : 0 ≤ α) (ht : 0 < t) (ht₁ : t ≤ 1 / 2) :
    let H := polarBitEntropy (m := m) hℓ G p hp₀ hp₁
    let N := ((ℓ ^ m : ℕ) : ℝ)
    ∃ A : Finset (Fin m → Fin ℓ),
      (∑ i, (1 - H i)) / N - t - (2 / t) ^ α * ((∑ i, entropyPotential α (H i)) / N)
            ≤ (A.card : ℝ) / N ∧
      polarSCBlockError ℓ m hℓ G A p hp₀ hp₁ (scDecoder ℓ m hℓ G p hp₀ hp₁) ≤ N * t / 2 := by
  classical
  dsimp only
  let H := polarBitEntropy (m := m) hℓ G p hp₀ hp₁
  let S : Finset (Fin (ℓ ^ m)) := Finset.univ.filter (fun i => H i ≤ t)
  let e := polarIndexEquiv ℓ m hℓ
  let A := S.map e.toEmbedding
  letI : NeZero (ℓ ^ m) := ⟨(pow_pos hℓ m).ne'⟩
  refine ⟨A, ?_, ?_⟩
  · rw [Finset.card_map]
    simpa only [S, Fintype.card_fin] using
      (polar_good_fraction_bound H (polarBitEntropy_mem_interval hℓ G p hp₀ hp₁) α t hα ht ht₁)
  have hS : Finset.univ.filter (fun (i : Fin (ℓ ^ m)) => polarIdx ℓ m hℓ i ∈ A) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_map]
    constructor
    · rintro ⟨j, hj, hji⟩
      exact e.injective hji ▸ hj
    · intro hi
      exact ⟨i, hi, rfl⟩
  refine (polarSCBlockError_le_sum_uniformBitError hℓ G p hp₀ hp₁ A).trans ?_
  rw [hS]
  calc
    _ ≤ ∑ i ∈ S, t / 2 :=
      Finset.sum_le_sum fun i hi => (polarUniformBitError_le_half_entropy hℓ G p hp₀ hp₁ i).trans
        (div_le_div_of_nonneg_right (Finset.mem_filter.mp hi).2 (by norm_num))
    _ ≤ ((ℓ ^ m : ℕ) : ℝ) * t / 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      have hcard : S.card ≤ ℓ ^ m := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (Finset.card_le_card (Finset.subset_univ S))
      gcongr

set_option maxHeartbeats 600000 in
/-- The frozen scaling proposition follows from the corresponding
all-depth mean entropy and potential estimates for one fixed matrix.
This is a criterion on the exact frozen bit-channels. -/
theorem frozen_polarScaling_of_entropyPotential (p ε η : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1 / 2)
    (hε : 0 < ε) (hη : 0 < η) (hη₁ : η < 1)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (α : ℝ) (hα : 0 ≤ α)
    (hProfile : ∀ m : ℕ, 1 ≤ m →
      let H := polarBitEntropy (m := m) (show 0 < ℓ by omega) G p hp₀.le (by linarith)
      let N := ((ℓ ^ m : ℕ) : ℝ)
      1 - binaryEntropy p ≤ (∑ i, (1 - H i)) / N ∧
        (∑ i, entropyPotential α (H i)) / N ≤ N ^ (-(α + 1 / (2 + ε)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ A : Finset (Fin m → Fin ℓ),
        (1 - binaryEntropy p) - c * ((ℓ ^ m : ℕ) : ℝ) ^ (-(1 : ℝ) / (2 + ε)) ≤
          (A.card : ℝ) / ((ℓ ^ m : ℕ) : ℝ) ∧
        polarSCBlockError ℓ m (by omega : 0 < ℓ) G A p hp₀.le (by linarith)
          (scDecoder ℓ m (by omega : 0 < ℓ) G p hp₀.le (by linarith)) ≤ η := by
  let θ := 1 / (2 + ε)
  let c := η + (2 / η) ^ α
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, fun m hm => ?_⟩
  let N := ((ℓ ^ m : ℕ) : ℝ)
  have hN : 2 ≤ N := by
    dsimp [N]
    exact_mod_cast hℓ.trans (le_self_pow₀ (by omega : 1 ≤ ℓ) (by omega : m ≠ 0))
  have hN₀ : 0 < N := by linarith
  let t := η / N
  have ht : 0 < t := div_pos hη hN₀
  have ht₁ : t ≤ 1 / 2 := (div_le_iff₀ hN₀).mpr (by linarith)
  obtain ⟨A, hrate, herr⟩ := polarSC_code_of_entropyPotential (m := m) (by omega : 0 < ℓ)
    G p hp₀.le (by linarith) α t hα ht ht₁
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨hcapacity, hpot⟩ := hProfile m hm
    have hcoef : 0 ≤ (2 / t) ^ α := by positivity
    have hprod := mul_le_mul_of_nonneg_left hpot hcoef
    have hscale : (2 / t) ^ α * N ^ (-(α + θ)) = (2 / η) ^ α * N ^ (-θ) := by
      have hmul : (2 : ℝ) / t = (2 / η) * N := by dsimp [t]; field_simp
      rw [hmul, Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) / η) hN₀.le, mul_assoc,
        ← Real.rpow_add hN₀, show α + -(α + θ) = -θ by ring]
    change _ ≤ (2 / t) ^ α * N ^ (-(α + θ)) at hprod
    rw [hscale] at hprod
    have hθ : θ ≤ 1 := by dsimp [θ]; apply (div_le_iff₀ (by positivity)).mpr; linarith
    have htN : t ≤ η * N ^ (-θ) := by
      have hpow : N ^ (-1 : ℝ) ≤ N ^ (-θ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_neg_one] at hpow
      simpa [t, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hpow hη.le
    have hneg : -(1 : ℝ) / (2 + ε) = -θ := by simp [θ, neg_div]
    rw [hneg]
    change 1 - binaryEntropy p - c * N ^ (-θ) ≤ _
    dsimp only [c]
    rw [add_mul]
    linarith only [hrate, hcapacity, hprod, htN]
  · refine herr.trans ?_
    change N * (η / N) / 2 ≤ η
    rw [mul_div_cancel₀ η hN₀.ne']
    linarith

run_cmd do
  for decl in [``polar_good_fraction_bound, ``polarSC_code_of_entropyPotential,
      ``frozen_polarScaling_of_entropyPotential] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
