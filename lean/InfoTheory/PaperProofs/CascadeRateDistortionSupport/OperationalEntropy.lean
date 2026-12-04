import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Known.Operational
import InfoTheory.Problems.CascadeRateDistortionSideInfo

/-!
# The operational necessity of the finite-block entropy bounds

The deterministic maps of an operational code themselves give the forward
implication in the multi-letter characterization. The finite source law,
message sizes including the floor, and average distortion are unchanged.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.CascadeRateDistortionSideInfo

namespace InfoTheory.PaperProofs.CascadeRateDistortion

private theorem log2_cascade_message_count_le {t : ℝ} (ht : 0 ≤ t) :
    log2 (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) ≤ t := by
  have hlarge : 1 ≤ (2 : ℝ) ^ t := Real.one_le_rpow (by norm_num) ht
  have hmax : (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) ≤ (2 : ℝ) ^ t := by
    rw [Nat.cast_max]
    exact max_le hlarge (Nat.floor_le (by positivity))
  have hpos : 0 < (Nat.max 1 (Nat.floor ((2 : ℝ) ^ t)) : ℝ) := by positivity
  have hlog := Real.log_le_log hpos hmax
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  rw [log2, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact hlog

/-- An operationally achievable rate pair admits a deterministic block
witness at every positive tolerance, with conditional first-message entropy
and unconditional reconstruction entropy as the two rates. -/
theorem cascade_achievable_entropy_witness {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (P : ProbDist (X × Y)) (d : Distortion X Z) {R₁ R₂ D : ℝ}
    (h : IsCascadeAchievable P d R₁ R₂ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ), 0 < n ∧ ∃ (m : ℕ) (f₁ : (Fin n → X) → Fin m)
      (f₂ : Fin m → (Fin n → Y) → (Fin n → Z)),
      let Pn : ProbDist (Fin n → X × Y) := piProdDist fun _ => P
      let xf := fun xy : Fin n → X × Y => fun i => (xy i).1
      let yf := fun xy : Fin n → X × Y => fun i => (xy i).2
      let g := fun xy => f₂ (f₁ (xf xy)) (yf xy)
      (∑ xy, Pn.pmf xy * ((1 / (n : ℝ)) * ∑ i, d.dist (xf xy i) (g xy i))) ≤ D + ε ∧
      condEntropy (Pn.map fun xy => (f₁ (xf xy), yf xy)) / n ≤ R₁ + ε ∧
      shannonEntropy (Pn.map g) / n ≤ R₂ + ε := by
  classical
  obtain ⟨n, hn, hcode⟩ := h.2.2 ε hε
  let m₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₁ + ε))))
  let m₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R₂ + ε))))
  haveI : Nonempty (Fin m₁) := Fin.pos_iff_nonempty.mp (by dsimp [m₁]; positivity)
  haveI : Nonempty (Fin m₂) := Fin.pos_iff_nonempty.mp (by dsimp [m₂]; positivity)
  obtain ⟨enc₁, enc₂, dec, hD⟩ := hcode n le_rfl
  refine ⟨n, hn, m₁, enc₁, fun u ys => dec (enc₂ u ys), hD, ?_, ?_⟩
  · let P₁ := (piProdDist fun _ : Fin n => P).map fun xy =>
      (enc₁ (fun i => (xy i).1), fun i : Fin n => (xy i).2)
    have hH : condEntropy P₁ ≤ (n : ℝ) * (R₁ + ε) := calc
      condEntropy P₁ ≤ shannonEntropy P₁.fst := condEntropy_le_entropy_fst P₁
      _ ≤ log2 (m₁ : ℝ) := by simpa only [Fintype.card_fin] using
        shannonEntropy_le_log2_card P₁.fst
      _ ≤ _ := log2_cascade_message_count_le
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg h.1 hε.le))
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).2 (by simpa only [mul_comm] using hH)
  · let P₂ := (piProdDist fun _ : Fin n => P).map fun xy =>
      enc₂ (enc₁ (fun i => (xy i).1)) (fun i => (xy i).2)
    have hmap : P₂.map dec = (piProdDist fun _ : Fin n => P).map (fun xy =>
        dec (enc₂ (enc₁ (fun i => (xy i).1)) (fun i => (xy i).2))) := by
      dsimp only [P₂]
      rw [map_comp_eq]
      rfl
    rw [← hmap]
    have hH : shannonEntropy (P₂.map dec) ≤ (n : ℝ) * (R₂ + ε) := calc
      shannonEntropy (P₂.map dec) ≤ shannonEntropy P₂ := shannonEntropy_map_le dec P₂
      _ ≤ log2 (m₂ : ℝ) := by simpa only [Fintype.card_fin] using shannonEntropy_le_log2_card P₂
      _ ≤ _ := log2_cascade_message_count_le
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg h.2.1 hε.le))
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).2 (by simpa only [mul_comm] using hH)

end InfoTheory.PaperProofs.CascadeRateDistortion
