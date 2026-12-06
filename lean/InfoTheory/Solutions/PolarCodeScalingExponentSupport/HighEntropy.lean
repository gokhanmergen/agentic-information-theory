import InfoTheory.Solutions.PolarCodeScalingExponentSupport.LabeledPrefix
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.HammingTails
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.WalshEndpoint

/-! The high-entropy estimate for the inverse-kernel column test. -/

open scoped BigOperators Matrix

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Bridge

namespace ReliabilityLabels

variable {L : Type} [Fintype L]

/-- The matrix of the map from physical noise to a prefix of raw noise. -/
def prefixMatrix {ℓ k : ℕ} (K : Fin ℓ → Fin ℓ → ZMod 2) (hk : k ≤ ℓ) :
    Matrix (Fin ℓ) (Fin k) (ZMod 2) :=
  fun i j => K i (Fin.castLE hk j)

/-- A law on a subset of raw noise coordinates is the pushforward by
the corresponding columns of the inverse matrix. -/
theorem prefix_noise_map {ℓ k : ℕ} (R : ReliabilityLabels L) (K : Fin ℓ → Fin ℓ → ZMod 2)
    (hk : k ≤ ℓ) (ls : Fin ℓ → L) :
    (R.rawNoise K ls).map (restrictWord hk) =
      (R.physicalNoise ls).map (fun x => x ᵥ* prefixMatrix K hk) := by
  rw [rawNoise, Bridge.map_comp_eq]
  rfl

/-- Mean squared crossover bias, with the averaging over labels performed
before taking any power. -/
noncomputable def averageSquaredBias (R : ReliabilityLabels L) : ℝ :=
  ∑ l, R.law.pmf l * ((R.noise l).pmf 0 - (R.noise l).pmf 1) ^ 2

theorem averageSquaredBias_nonneg (R : ReliabilityLabels L) : 0 ≤ R.averageSquaredBias :=
  Finset.sum_nonneg fun l _ => mul_nonneg (R.law.nonneg _) (sq_nonneg _)

theorem averageSquaredBias_le_entropy_deficit (R : ReliabilityLabels L) :
    R.averageSquaredBias ≤ 2 * Real.log 2 * (1 - R.channel.entropy) := by
  unfold averageSquaredBias
  rw [entropy_channel]
  have h (l : L) : shannonEntropy (R.noise l) = binaryEntropy (R.crossover l) := by
    unfold shannonEntropy
    rw [zmodTwo_sum, noise_zero, noise_one, binaryEntropy, add_comm]
  have hp := Finset.sum_le_sum
    (s := (Finset.univ : Finset L)) fun l _ => mul_le_mul_of_nonneg_left
      (binary_squared_bias_le_deficit (R.noise l)) (R.law.nonneg l)
  simp_rw [h] at hp
  refine hp.trans_eq ?_
  have he (l : L) :
      R.law.pmf l * (2 * Real.log 2 * (1 - binaryEntropy (R.crossover l))) =
        (2 * Real.log 2) * (R.law.pmf l - R.law.pmf l * binaryEntropy (R.crossover l)) := by ring
  simp_rw [he, ← Finset.mul_sum, Finset.sum_sub_distrib, R.law.sum_one]

/-- The entropy deficit of the raw noise prefix is controlled by the
nonzero combinations of the retained inverse-kernel columns. -/
theorem labelPrefix_deficit_le_weight_sum {ℓ k : ℕ} (R : ReliabilityLabels L)
    (K : Fin ℓ → Fin ℓ → ZMod 2) (hk : k ≤ ℓ) :
    (k : ℝ) - R.labelPrefixEntropy K hk ≤
      (∑ a ∈ Finset.univ.erase (0 : Fin k → ZMod 2),
        R.averageSquaredBias ^ binaryWeight (prefixMatrix K hk *ᵥ a)) / Real.log 2 := by
  classical
  let w (ls : Fin ℓ → L) := (R.labelWordLaw ℓ).pmf ls
  let A := Finset.univ.erase (0 : Fin k → ZMod 2)
  let M := prefixMatrix K hk
  let B (l : L) := (R.noise l).pmf 0 - (R.noise l).pmf 1
  let cost (ls : Fin ℓ → L) (a : Fin k → ZMod 2) :=
    ∏ i, if (M *ᵥ a) i = 0 then 1 else B (ls i) ^ 2
  have hlog : log2 (Fintype.card (Fin k → ZMod 2) : ℝ) = k := by
    simp only [Fintype.card_pi_const, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      Nat.cast_ofNat, log2, Real.log_pow]
    exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have he (ls : Fin ℓ → L) :
      (k : ℝ) - shannonEntropy ((R.rawNoise K ls).map (restrictWord hk)) ≤
        (∑ a ∈ A, cost ls a) / Real.log 2 := by
    rw [prefix_noise_map, ← hlog]
    exact entropy_deficit_le_independent_hash (R.physicalNoise ls) (fun i => R.noise (ls i))
      (fun _ => rfl) M
  have hw : ∑ ls, w ls = 1 := (R.labelWordLaw ℓ).sum_one
  have hsum (a : Fin k → ZMod 2) :
      (∑ ls, w ls * cost ls a) = R.averageSquaredBias ^ binaryWeight (M *ᵥ a) :=
    squared_bias_product_average R.law B (M *ᵥ a)
  unfold labelPrefixEntropy
  calc
    _ = ∑ ls, w ls * ((k : ℝ) - shannonEntropy ((R.rawNoise K ls).map (restrictWord hk))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
      rfl
    _ ≤ ∑ ls, w ls * ((∑ a ∈ A, cost ls a) / Real.log 2) :=
      Finset.sum_le_sum fun ls _ => mul_le_mul_of_nonneg_left (he ls) ((R.labelWordLaw ℓ).nonneg ls)
    _ = _ := by
      simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hsum]
      rfl

/-- A large inverse-column distance forces high prefix entropy near the
maximal-entropy endpoint. -/
theorem labelPrefix_deficit_le_of_column_distance {ℓ k D : ℕ} (R : ReliabilityLabels L)
    (K : Fin ℓ → Fin ℓ → ZMod 2) (hk : k ≤ ℓ)
    (hinj : Function.Injective ((prefixMatrix K hk) *ᵥ ·))
    (hsmall : (ℓ : ℝ) * R.averageSquaredBias ≤ 1 / 2)
    (hD : ∀ a : Fin k → ZMod 2, a ≠ 0 → D ≤ binaryWeight (prefixMatrix K hk *ᵥ a)) :
    (k : ℝ) - R.labelPrefixEntropy K hk ≤
      (2 * ((ℓ : ℝ) * R.averageSquaredBias) ^ D) / Real.log 2 := by
  classical
  let A := Finset.univ.erase (0 : Fin k → ZMod 2)
  let e : (Fin k → ZMod 2) ↪ (Fin ℓ → ZMod 2) := ⟨(prefixMatrix K hk *ᵥ ·), hinj⟩
  have hdist : ∀ x ∈ A.map e, D ≤ binaryWeight x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    exact hD a (Finset.mem_erase.mp ha).1
  have h := binaryWeight_geometric_tail (A.map e) D R.averageSquaredBias
    R.averageSquaredBias_nonneg (by simpa only [Fintype.card_fin] using hsmall) hdist
  rw [Finset.sum_map, Fintype.card_fin] at h
  exact (labelPrefix_deficit_le_weight_sum R K hk).trans
    (div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)

end ReliabilityLabels

run_cmd do
  for decl in [``ReliabilityLabels.labelPrefix_deficit_le_weight_sum,
      ``ReliabilityLabels.labelPrefix_deficit_le_of_column_distance] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
