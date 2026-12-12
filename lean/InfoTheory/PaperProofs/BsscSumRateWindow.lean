import InfoTheory.PaperProofs.BsscRtdMartonPoint

/-!
# A machine-checked sum-rate window for the BSSC

This module works with the frozen objects of `InfoTheory.Problems.BinarySkewSymmetricBc`.

## Cooperative (full-cooperation) outer bound for every DM-BC
* `sum_le_capacity_of_isBCAchievable`, `bcCapacityRegion_subset_sum_le` — for every two-receiver
  DM-BC `W : DMC X (Y₁ × Y₂)`, every point of the frozen operational capacity region satisfies
  `R₁ + R₂ ≤ C(W)`, the capacity of the channel to the two receivers taken jointly
  (El Gamal–Kim §5.1). The proof turns a broadcast code into a point-to-point code with
  message set `Fin M₁ × Fin M₂` and applies the Fano weak converse.

## The BSSC
* `bssc_joint_capacity` — the joint channel `X → (Y₁, Y₂)` of the BSSC has capacity exactly
  `1/2` (it is a binary erasure channel with erasure probability `1/2` in disguise:
  `I(X; Y₁Y₂) = h(P(X=1))/2`).
* `bsscSumCapacity_le_half`, `bsscMartonSumRate_le_half` — both sides of the frozen statement
  are at most `1/2`, improving the box bound `2 log₂(5/4) ≈ 0.6439`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BsscSumRateWindow

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.BinarySkewSymmetricBc

/-! ### Cooperative sum-rate converse for a general DM-BC -/

section Cooperative

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- The broadcast average error equals the point-to-point error of the joint code with message
set `Fin M₁ × Fin M₂` and decoder `y ↦ (dec₁ y₁, dec₂ y₂)`. -/
lemma bc_err_eq_estErrorProb (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ} (h1 : 0 < M₁)
    (h2 : 0 < M₂) (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
    (dec₂ : (Fin n → Y₂) → Fin M₂) :
    haveI : Nonempty (Fin M₁ × Fin M₂) := ⟨(⟨0, h1⟩, ⟨0, h2⟩)⟩
    estErrorProb ((dmcPrecomp (W.power n) (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint
        ProbDist.uniform) (fun y => (dec₁ (fun i => (y i).1), dec₂ (fun i => (y i).2))) =
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
          then (W.power n).trans (enc m₁ m₂) y else 0 := by
  classical
  unfold estErrorProb dmcPrecomp DMC.joint ProbDist.uniform
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  push_cast
  by_cases h : dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
  · have h' : ((dec₁ (fun i => (y i).1), dec₂ (fun i => (y i).2)) : Fin M₁ × Fin M₂) ≠
        (m₁, m₂) := by
      intro he; simp only [Prod.mk.injEq] at he; tauto
    rw [if_pos h', if_pos h]
  · have h' : ¬ (((dec₁ (fun i => (y i).1), dec₂ (fun i => (y i).2)) : Fin M₁ × Fin M₂) ≠
        (m₁, m₂)) := by
      push Not at h ⊢; rw [h.1, h.2]
    rw [if_neg h', if_neg h, mul_zero]

/-- `y / 2 ≤ max 1 ⌊y⌋₊` for `y ≥ 1`. -/
lemma half_le_max_one_floor {y : ℝ} (_hy : 1 ≤ y) : y / 2 ≤ ((Nat.max 1 ⌊y⌋₊ : ℕ) : ℝ) := by
  have hfl : y - 1 < (⌊y⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one y]
  have h1 : (1 : ℝ) ≤ ((Nat.max 1 ⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 _
  have h2 : (⌊y⌋₊ : ℝ) ≤ ((Nat.max 1 ⌊y⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 _
  rcases le_or_gt y 2 with hy2 | hy2 <;> linarith

/-- **Fano for the joint code.** A broadcast code with joint error `≤ δ` gives
`(1 - δ) log₂(M₁ M₂) ≤ 1 + n C(W)`. -/
lemma joint_fano (W : BroadcastChannel X Y₁ Y₂) {n M₁ M₂ : ℕ} (h1 : 0 < M₁) (h2 : 0 < M₂)
    (hM : 2 ≤ M₁ * M₂) (enc : Fin M₁ → Fin M₂ → Fin n → X) (dec₁ : (Fin n → Y₁) → Fin M₁)
    (dec₂ : (Fin n → Y₂) → Fin M₂) {δ : ℝ} (_hδ : δ ≤ 1)
    (herr : ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          (if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
          then (W.power n).trans (enc m₁ m₂) y else 0) ≤ δ) :
    (1 - δ) * log2 ((M₁ : ℝ) * (M₂ : ℝ)) ≤ 1 + (n : ℝ) * W.capacity := by
  have : Nonempty (Fin M₁ × Fin M₂) := ⟨(⟨0, h1⟩, ⟨0, h2⟩)⟩
  have hcardT : 2 ≤ Fintype.card (Fin M₁ × Fin M₂) := by simpa using hM
  have hfano := dmc_blockCode_weak_converse W n hcardT
    (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)
    (fun y => (dec₁ (fun i => (y i).1), dec₂ (fun i => (y i).2)))
  dsimp only at hfano
  have hE := bc_err_eq_estErrorProb W h1 h2 enc dec₁ dec₂
  have hPe0 := estErrorProb_nonneg ((dmcPrecomp (W.power n)
    (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint ProbDist.uniform)
    (fun y => (dec₁ (fun i => (y i).1), dec₂ (fun i => (y i).2)))
  have hPe1 := estErrorProb_le_one ((dmcPrecomp (W.power n)
    (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint ProbDist.uniform)
    (fun y => (dec₁ (fun i => (y i).1), dec₂ (fun i => (y i).2)))
  generalize estErrorProb ((dmcPrecomp (W.power n)
    (fun m : Fin M₁ × Fin M₂ => enc m.1 m.2)).joint ProbDist.uniform)
    (fun y => (dec₁ (fun i => (y i).1), dec₂ (fun i => (y i).2))) = Pe at hfano hE hPe0 hPe1
  have hPe : Pe ≤ δ := hE ▸ herr
  simp only [Fintype.card_prod, Fintype.card_fin] at hfano
  push_cast at hfano
  have hbin : binaryEntropy Pe ≤ 1 := binaryEntropy_le_one hPe0 hPe1
  have hMr : (2 : ℝ) ≤ ((M₁ : ℝ) * (M₂ : ℝ)) := by exact_mod_cast hM
  have hlog1 : log2 ((M₁ : ℝ) * (M₂ : ℝ) - 1) ≤ log2 ((M₁ : ℝ) * (M₂ : ℝ)) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
      (Real.log_pos (by norm_num)).le
  have hL0 : 0 ≤ log2 ((M₁ : ℝ) * (M₂ : ℝ)) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
  have hmul : Pe * log2 ((M₁ : ℝ) * (M₂ : ℝ) - 1) ≤ Pe * log2 ((M₁ : ℝ) * (M₂ : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog1 hPe0
  have h3 : (1 - δ) * log2 ((M₁ : ℝ) * (M₂ : ℝ)) ≤ (1 - Pe) * log2 ((M₁ : ℝ) * (M₂ : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hL0
  linarith

/-- **Cooperative sum-rate converse.** Every operationally achievable rate pair of a DM-BC
satisfies `R₁ + R₂ ≤ C(W)`, where `C(W)` is the capacity of `X → (Y₁, Y₂)`. -/
theorem sum_le_capacity_of_isBCAchievable (W : BroadcastChannel X Y₁ Y₂) {R₁ R₂ : ℝ}
    (h : IsBCAchievable W R₁ R₂) : R₁ + R₂ ≤ W.capacity := by
  classical
  obtain ⟨hR₁, hR₂, hach⟩ := h
  by_contra hlt
  push Not at hlt
  -- `X` is nonempty (a code of positive length exists)
  have hX : Nonempty X := by
    obtain ⟨N, hN⟩ := hach 1 one_pos
    have hc := hN (max N 1) (le_max_left _ _)
    dsimp only at hc
    obtain ⟨enc, _, _, _⟩ := hc
    exact ⟨enc ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩
      ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩
      ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)⟩⟩
  have hcap0 : 0 ≤ W.capacity :=
    le_trans (mutualInfo_nonneg _) (dmc_mutualInfo_le_capacity W ProbDist.uniform)
  set R := R₁ + R₂ with hRdef
  set Δ := R - W.capacity with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; linarith
  have hRpos : 0 < R := by linarith
  set δ : ℝ := min (1 / 2) (Δ / (4 * R)) with hδdef
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδR : δ * R ≤ Δ / 4 := by
    have h1 : δ ≤ Δ / (4 * R) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hRpos.le
    have h3 : Δ / (4 * R) * R = Δ / 4 := by field_simp
    linarith
  obtain ⟨N₁, hN₁⟩ := hach δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (3 / R) (12 / Δ))
  set n : ℕ := max (max N₁ N₂) 1 with hndef
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1)
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_ge : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_max_left _ 1)
  have hN₂n : (N₂ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N₁ N₂) (le_max_left _ 1)
  have hnR : 3 ≤ (n : ℝ) * R := by
    have : 3 / R < n := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₂ hN₂n)
    rw [div_lt_iff₀ hRpos] at this; linarith
  have hnΔ : 12 < (n : ℝ) * Δ := by
    have : 12 / Δ < n := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₂ hN₂n)
    rw [div_lt_iff₀ hΔ] at this; linarith
  have hc := hN₁ n hn_ge
  dsimp only at hc
  obtain ⟨enc, dec₁, dec₂, herr⟩ := hc
  have hF := fun hc2 => joint_fano W (n := n) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hc2 enc dec₁ dec₂
    (by linarith : δ ≤ 1) herr
  clear herr enc dec₁ dec₂
  set M₁ := Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊ with hM₁
  set M₂ := Nat.max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ with hM₂
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  -- size of the joint message set
  have hp₁ : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hn_r.le hR₁)
  have hp₂ : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hn_r.le hR₂)
  have hb₁ := half_le_max_one_floor hp₁
  have hb₂ := half_le_max_one_floor hp₂
  have hprod : (2 : ℝ) ^ ((n : ℝ) * R - 2) ≤ ((M₁ * M₂ : ℕ) : ℝ) := by
    have e : (2 : ℝ) ^ ((n : ℝ) * R - 2) =
        (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 * ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2) := by
      rw [Real.rpow_sub (by norm_num), hRdef, mul_add, Real.rpow_add (by norm_num)]
      norm_num; ring
    rw [e]; push_cast
    exact mul_le_mul hb₁ hb₂ (by positivity) (by positivity)
  have hcard2 : 2 ≤ M₁ * M₂ := by
    have h8 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R - 2) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have : (2 : ℝ) ≤ ((M₁ * M₂ : ℕ) : ℝ) := le_trans h8 hprod
    exact_mod_cast this
  have hlogM : (n : ℝ) * R - 2 ≤ log2 ((M₁ * M₂ : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R - 2) := by positivity
    have hl := Real.log_le_log hpos hprod
    rw [Real.log_rpow (by norm_num)] at hl
    unfold log2
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    exact hl
  have hF' := hF hcard2
  push_cast at hlogM
  have hkey : (1 - δ) * ((n : ℝ) * R - 2) ≤ 1 + (n : ℝ) * W.capacity :=
    le_trans (mul_le_mul_of_nonneg_left hlogM (by linarith)) hF'
  have hδnR : δ * ((n : ℝ) * R) ≤ (n : ℝ) * Δ / 4 := by
    have := mul_le_mul_of_nonneg_left hδR hn_r.le
    nlinarith
  have hexp : (n : ℝ) * Δ = (n : ℝ) * R - (n : ℝ) * W.capacity := by rw [hΔdef]; ring
  nlinarith

/-- **Cooperative outer bound** on the frozen capacity region:
`C_BC(W) ⊆ {(R₁, R₂) : R₁ + R₂ ≤ C(X → (Y₁, Y₂))}`. -/
theorem bcCapacityRegion_subset_sum_le (W : BroadcastChannel X Y₁ Y₂) :
    bcCapacityRegion W ⊆ {p : ℝ × ℝ | p.1 + p.2 ≤ W.capacity} := by
  refine closure_minimal (fun p hp => sum_le_capacity_of_isBCAchievable W hp) ?_
  exact isClosed_le (continuous_fst.add continuous_snd) continuous_const

end Cooperative

/-! ### The BSSC joint channel has capacity `1/2` -/

/-- `-(p/2) log₂(p/2) = p/2 + (-p log₂ p)/2` for `p ≥ 0`. -/
lemma negPLogP_div_two {p : ℝ} (hp : 0 ≤ p) : negPLogP (p / 2) = p / 2 + negPLogP p / 2 := by
  rcases eq_or_lt_of_le hp with h0 | hpos
  · subst h0; simp [negPLogP]
  · unfold negPLogP log2
    rw [if_neg (by linarith), if_neg (by linarith), Real.log_div hpos.ne' (by norm_num)]
    have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    ring

lemma negPLogP_mul_half {p : ℝ} (hp : 0 ≤ p) :
    negPLogP (p * (1 / 2)) = p / 2 + negPLogP p / 2 := by
  rw [show p * (1 / 2) = p / 2 by ring]; exact negPLogP_div_two hp

/-- `I(X; Y₁Y₂) = h(P(X = 1)) / 2` on the BSSC. -/
theorem bssc_joint_mutualInfo (P : ProbDist Bool) :
    binarySkewSymmetricBC.mutualInfo P = binaryEntropy (P.pmf true) / 2 := by
  have hs : P.pmf true + P.pmf false = 1 := by rw [← Fintype.sum_bool]; exact P.sum_one
  have hf : P.pmf false = 1 - P.pmf true := by linarith
  have ht0 := P.nonneg true
  have hf0 := P.nonneg false
  rw [mutualInfo_eq_entropy_output_sub]
  unfold shannonEntropy
  simp only [joint_snd_pmf, Fintype.sum_bool, Fintype.sum_prod_type, binarySkewSymmetricBC]
  norm_num
  rw [show P.pmf true * (1 / 2) + P.pmf false * (1 / 2) = 1 / 2 by linarith,
    Known.Certificates.BinarySkewSymmetricBc.negPLogP_half, negPLogP_mul_half ht0,
    negPLogP_mul_half hf0, Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero]
  unfold binaryEntropy
  rw [← hf]
  linarith

/-- **Joint capacity of the BSSC**: `C(X → (Y₁, Y₂)) = 1/2`. -/
theorem bssc_joint_capacity : binarySkewSymmetricBC.capacity = 1 / 2 := by
  refine capacity_eq_of_le_of_eq _ (fun P => ?_) (ProbDist.bernoulli (1 / 2) (by norm_num)
    (by norm_num)) ?_
  · rw [bssc_joint_mutualInfo]
    have hs : P.pmf true + P.pmf false = 1 := by rw [← Fintype.sum_bool]; exact P.sum_one
    have := binaryEntropy_le_one (P.nonneg true) (by linarith [P.nonneg false])
    linarith
  · rw [bssc_joint_mutualInfo]
    simp only [ProbDist.bernoulli]
    unfold binaryEntropy
    norm_num
    rw [Known.Certificates.BinarySkewSymmetricBc.negPLogP_half]

/-- **The operational BSSC sum capacity is at most `1/2`.** -/
theorem bsscSumCapacity_le_half : bsscSumCapacity ≤ 1 / 2 := by
  unfold bsscSumCapacity
  refine csSup_le ⟨_, _, Known.Certificates.BroadcastChannel.martonInnerBound_subset_bcCapacityRegion' _
    BsscRtdMartonPoint.rtd_mem_martonInnerBound, rfl⟩ ?_
  rintro s ⟨p, hp, rfl⟩
  have := bcCapacityRegion_subset_sum_le binarySkewSymmetricBC hp
  simpa [bssc_joint_capacity] using this

/-- **Marton's BSSC sum rate is at most `1/2`.** -/
theorem bsscMartonSumRate_le_half : bsscMartonSumRate ≤ 1 / 2 :=
  BsscRtdMartonPoint.bsscMartonSumRate_le_bsscSumCapacity.trans bsscSumCapacity_le_half

/-! ### A near-optimal randomized-time-division point (`a = 3/19`) -/

/-- `W` uniform; `W = 0 ⇒ X ~ Bern(3/19), U = X, V = 0`; `W = 1 ⇒ X ~ Bern(16/19), U = 0, V = X`. -/
noncomputable def rtd319 : ProbDist (Fin 2 × Fin 2 × Fin 2 × Bool) where
  pmf := fun t =>
    if t.1 = 0 then
      (if t.2.2.1 = 0 ∧ t.2.1 = (if t.2.2.2 then 1 else 0) then
        (if t.2.2.2 then 3 / 38 else 8 / 19) else 0)
    else
      (if t.2.1 = 0 ∧ t.2.2.1 = (if t.2.2.2 then 1 else 0) then
        (if t.2.2.2 then 8 / 19 else 3 / 38) else 0)
  nonneg := fun t => by
    rcases t with ⟨w, u, v, x⟩
    fin_cases w <;> fin_cases u <;> fin_cases v <;> cases x <;> simp <;> norm_num
  sum_one := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

open BsscRtdMartonPoint (negPLogP_of_pos L3 L5 l2 nl_quarter nl_three_quarters)

noncomputable abbrev L7 : ℝ := Real.log 7 / Real.log 2
noncomputable abbrev L11 : ℝ := Real.log 11 / Real.log 2
noncomputable abbrev L19 : ℝ := Real.log 19 / Real.log 2

lemma nl_3_76 : negPLogP (3 / 76) = 3 / 76 * (2 + L19 - L3) := by
  rw [negPLogP_of_pos (by norm_num), show (3 / 76 : ℝ) = 3 / (2 ^ 2 * 19) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  field_simp [l2]
  ring

lemma nl_35_76 : negPLogP (35 / 76) = 35 / 76 * (2 + L19 - L5 - L7) := by
  rw [negPLogP_of_pos (by norm_num), show (35 / 76 : ℝ) = (5 * 7) / (2 ^ 2 * 19) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  field_simp [l2]
  ring

lemma nl_8_19 : negPLogP (8 / 19) = 8 / 19 * (L19 - 3) := by
  rw [negPLogP_of_pos (by norm_num), show (8 / 19 : ℝ) = 2 ^ 3 / 19 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  field_simp [l2]
  ring

lemma nl_11_38 : negPLogP (11 / 38) = 11 / 38 * (1 + L19 - L11) := by
  rw [negPLogP_of_pos (by norm_num), show (11 / 38 : ℝ) = 11 / (2 * 19) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  field_simp [l2]
  ring

lemma nl_4_19 : negPLogP (4 / 19) = 4 / 19 * (L19 - 2) := by
  rw [negPLogP_of_pos (by norm_num), show (4 / 19 : ℝ) = 2 ^ 2 / 19 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow]
  field_simp [l2]
  ring

lemma nl_3_38 : negPLogP (3 / 38) = 3 / 38 * (1 + L19 - L3) := by
  rw [negPLogP_of_pos (by norm_num), show (3 / 38 : ℝ) = 3 / (2 * 19) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  field_simp [l2]
  ring

/-- Receiver-1 rate `I(W,U; Y₁) = 97/38 - (3/4) L₃ + (11/38) L₁₁ - (1/2) L₁₉ ≈ 0.24136`. -/
noncomputable def rate319₁ : ℝ := 97 / 38 - 3 / 4 * L3 + 11 / 38 * L11 - 1 / 2 * L19

/-- Receiver-2 rate `I(V; Y₂ | W) = 8/19 - (3/76) L₃ - (35/76)(L₅ + L₇) + (1/2) L₁₉ ≈ 0.12028`. -/
noncomputable def rate319₂ : ℝ :=
  8 / 19 - 3 / 76 * L3 - 35 / 76 * L5 - 35 / 76 * L7 + 1 / 2 * L19

/-- The RTD sum rate at `a = 3/19`, `S(3/19) = h(1/4) + h(3/38)/2 - h(8/19)/2 - 3/19 ≈ 0.3616426312`. -/
noncomputable def rtdSum319 : ℝ :=
  113 / 38 - 15 / 19 * L3 - 35 / 76 * L5 - 35 / 76 * L7 + 11 / 38 * L11

lemma rate319_sum : rate319₁ + rate319₂ = rtdSum319 := by
  unfold rate319₁ rate319₂ rtdSum319; ring

/-- Transfer of a prime-power integer inequality to the base-2 logarithms. -/
lemma L_lt_of_nat_lt (a3 a5 a7 a11 a19 b2 b3 b5 b7 b11 b19 : ℕ)
    (h : 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 19 ^ a19 <
      2 ^ b2 * 3 ^ b3 * 5 ^ b5 * 7 ^ b7 * 11 ^ b11 * 19 ^ b19) :
    (a3 : ℝ) * L3 + a5 * L5 + a7 * L7 + a11 * L11 + a19 * L19 <
      b2 + b3 * L3 + b5 * L5 + b7 * L7 + b11 * L11 + b19 * L19 := by
  have h' := (Nat.cast_lt (α := ℝ)).mpr h
  push_cast at h'
  have h2 := Real.log_lt_log (by positivity) h'
  simp only [Real.log_mul, Real.log_pow, ne_eq, pow_eq_zero_iff', OfNat.ofNat_ne_zero,
    false_and, not_false_eq_true, mul_eq_zero, or_self] at h2
  have hl := Known.Certificates.BinarySkewSymmetricBc.log_two_pos
  have lhs : ((a3 : ℝ) * L3 + a5 * L5 + a7 * L7 + a11 * L11 + a19 * L19) * Real.log 2 =
      a3 * Real.log 3 + a5 * Real.log 5 + a7 * Real.log 7 + a11 * Real.log 11 +
        a19 * Real.log 19 := by
    simp only [L3, L5, L7, L11, L19]; field_simp
  have rhs : ((b2 : ℝ) + b3 * L3 + b5 * L5 + b7 * L7 + b11 * L11 + b19 * L19) * Real.log 2 =
      b2 * Real.log 2 + b3 * Real.log 3 + b5 * Real.log 5 + b7 * Real.log 7 +
        b11 * Real.log 11 + b19 * Real.log 19 := by
    simp only [L3, L5, L7, L11, L19]; field_simp
  refine lt_of_mul_lt_mul_right ?_ hl.le
  rw [lhs, rhs]
  linarith

/-- `76 · rate₂ > 0`: `3³ 5³⁵ 7³⁵ < 2³² 19³⁸`. -/
lemma rate319₂_pos : 0 < rate319₂ := by
  have h := L_lt_of_nat_lt 3 35 35 0 0 32 0 0 0 0 38 (by norm_num)
  unfold rate319₂; push_cast at h; linarith

/-- `76 · rate₁ > 0`: `3⁵⁷ 19³⁸ < 2¹⁹⁴ 11²²`. -/
lemma rate319₁_pos : 0 < rate319₁ := by
  have h := L_lt_of_nat_lt 57 0 0 0 38 194 0 0 0 22 0 (by norm_num)
  unfold rate319₁; push_cast at h; linarith

/-- `76 (rate₁ - rate₂) > 0`: `3⁵⁴ 19⁷⁶ < 2¹⁶² 5³⁵ 7³⁵ 11²²`. -/
lemma rate319₂_lt_rate319₁ : rate319₂ < rate319₁ := by
  have h := L_lt_of_nat_lt 54 0 0 0 76 162 0 35 35 22 0 (by norm_num)
  unfold rate319₁ rate319₂; push_cast at h; linarith

/-- **The `a = 3/19` RTD rate pair lies in the frozen Marton region of the BSSC.** -/
theorem rtd319_mem_martonInnerBound :
    (rate319₁, rate319₂) ∈ martonInnerBound binarySkewSymmetricBC := by
  have h1 := rate319₁_pos; have h2 := rate319₂_pos; have h12 := rate319₂_lt_rate319₁
  refine subset_closure ⟨h1.le, h2.le, 2, 2, 2, rtd319, ?_⟩
  simp only []
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [mutualInfo, condMutualInfo, shannonEntropy, ProbDist.map, ProbDist.fst,
      ProbDist.snd, rtd319, binarySkewSymmetricBC, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
    rw [Bridge.negPLogP_zero]
    simp only [Known.Certificates.BinarySkewSymmetricBc.negPLogP_half, nl_quarter,
      nl_three_quarters, nl_3_76, nl_35_76, nl_8_19, nl_11_38, nl_4_19, nl_3_38]
    simp only [rate319₁, rate319₂] at h12 ⊢
    linarith

/-- The target `r = 77040 / 213028 ≈ 0.36164260097`: `76 r = 77040 / 2803`. -/
lemma big_ineq : (3 : ℕ) ^ 168180 * 5 ^ 98105 * 7 ^ 98105 * 11 ^ 0 * 19 ^ 0 <
    2 ^ 556438 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 61666 * 19 ^ 0 := by
  decide +kernel

/-- `S(3/19) > 77040 / 213028 > 0.3616426`. -/
theorem rtdSum319_gt : (77040 / 213028 : ℝ) < rtdSum319 := by
  have h := L_lt_of_nat_lt 168180 98105 98105 0 0 556438 0 0 0 61666 0 big_ineq
  unfold rtdSum319; push_cast at h; linarith

/-- **Lean-certified Marton lower bound:** `0.3616426 < bsscMartonSumRate`. -/
theorem bsscMartonSumRate_gt : (3616426 / 10000000 : ℝ) < bsscMartonSumRate := by
  have hle : rtdSum319 ≤ bsscMartonSumRate := by
    unfold bsscMartonSumRate
    refine le_csSup ⟨2 * log2 (5 / 4), fun s hs => ?_⟩ ⟨(rate319₁, rate319₂), ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hs
      exact Known.Certificates.BinarySkewSymmetricBc.sum_le_of_mem_box
        (Known.Certificates.BroadcastChannel.martonInnerBound_subset_box _ hp)
    · exact rtd319_mem_martonInnerBound
    · exact rate319_sum.symm
  have := rtdSum319_gt
  linarith

/-- **The machine-checked BSSC window:** both sides of the frozen statement lie in
`(0.3616426, 1/2]`. -/
theorem bssc_window :
    (3616426 / 10000000 : ℝ) < bsscMartonSumRate ∧ bsscMartonSumRate ≤ bsscSumCapacity ∧
      bsscSumCapacity ≤ 1 / 2 :=
  ⟨bsscMartonSumRate_gt, BsscRtdMartonPoint.bsscMartonSumRate_le_bsscSumCapacity,
    bsscSumCapacity_le_half⟩

end InfoTheory.PaperProofs.BsscSumRateWindow

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BsscSumRateWindow.sum_le_capacity_of_isBCAchievable,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bcCapacityRegion_subset_sum_le,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bssc_joint_capacity,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bsscSumCapacity_le_half,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bsscMartonSumRate_le_half,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.rtd319_mem_martonInnerBound,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.rtdSum319_gt,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bsscMartonSumRate_gt,
      ``InfoTheory.PaperProofs.BsscSumRateWindow.bssc_window] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
