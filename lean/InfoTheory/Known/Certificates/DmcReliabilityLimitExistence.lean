import InfoTheory.Problems.DmcReliabilityLimitExistence
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.DmcReliabilityLimitExistence`

The frozen statement asks whether for every strictly positive DMC `W` (`W(y|x) > 0`) and every
rate `0 < R < C(W)`, the lower (liminf) reliability function `reliabilityFunction W R` equals
the upper (limsup) reliability function `upperReliabilityFunction W R`.

## Certified (about exactly these objects)
* `dmcMinError_ge_half_pow` — for any channel with uniform lower bound `0 < c ≤ W(y|x)` and
  `2 ≤ M`, `dmcMinError W n M ≥ (1 / 2) * c ^ n`.
* `upperReliabilitySet_bddAbove`, `upperReliabilityFunction_le_neg_logb` — for every strictly
  positive DMC `W` and `R > 0`, the defining set of `upperReliabilityFunction W R` is bounded
  above by `-Real.logb 2 c` (for any `0 < c ≤ min W`), so both `reliabilityFunction W R` and
  `upperReliabilityFunction W R` are genuine finite suprema bounded by `-Real.logb 2 minW`.
* `reliabilityFunction_nonneg`, `reliabilityFunction_le_upperReliabilityFunction` —
  `0 ≤ reliabilityFunction W R ≤ upperReliabilityFunction W R` for every strictly positive DMC
  and `R > 0`.
* `dmcMinError_mono`, `reliabilityFunction_antitone`, `upperReliabilityFunction_antitone` —
  antitonicity of both `reliabilityFunction` and `upperReliabilityFunction` in `R > 0`.
* `bscQuarterFin2_isPositive`, `bscQuarterFin2_bounds` — explicit positive channel verification
  on `BSC(1/4)` cast to `Fin 2`, giving `0 ≤ E(R) ≤ Ē(R) ≤ -log₂(1/4) = 2`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.DmcReliabilityLimitExistence

open InfoTheory InfoTheory.Problems.DmcReliabilityLimitExistence

section Helpers

variable {α β : Type*} [Fintype α] [Fintype β]

private lemma exists_pos_lower [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive) :
    ∃ c > 0, ∀ x y, c ≤ W.trans x y := by
  obtain ⟨xy, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (α × β))
    (fun xy => W.trans xy.1 xy.2) Finset.univ_nonempty
  exact ⟨_, hW xy.1 xy.2, fun x y => hmin (x, y) (Finset.mem_univ _)⟩

private lemma dmcAvgError_nonneg [DecidableEq β] (W : DMC α β) (n M : ℕ)
    (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M) :
    0 ≤ dmcAvgError W n M enc dec := by
  unfold dmcAvgError
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun y _ => ?_)
    split_ifs
    · exact (W.power n).nonneg _ _
    · exact le_rfl

private lemma dmcAvgError_le_one [DecidableEq β] (W : DMC α β) (n M : ℕ)
    (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M) :
    dmcAvgError W n M enc dec ≤ 1 := by
  unfold dmcAvgError
  split_ifs with hM
  · exact zero_le_one
  · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hinner : ∀ m : Fin M,
        ∑ y : Fin n → β, (if dec y ≠ m then (W.power n).trans (enc m) y else 0) ≤ 1 := by
      intro m
      calc ∑ y : Fin n → β, (if dec y ≠ m then (W.power n).trans (enc m) y else 0)
          ≤ ∑ y : Fin n → β, (W.power n).trans (enc m) y :=
            Finset.sum_le_sum fun y _ => by
              split_ifs
              · exact le_rfl
              · exact (W.power n).nonneg _ _
        _ = 1 := (W.power n).sum_one (enc m)
    calc ((1 : ℝ) / (M : ℝ)) *
          ∑ m : Fin M, ∑ y : Fin n → β, (if dec y ≠ m then (W.power n).trans (enc m) y else 0)
        ≤ ((1 : ℝ) / (M : ℝ)) * ∑ _m : Fin M, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hinner m) (by positivity)
      _ = 1 := by simp [hMpos.ne']

private lemma dmcMinError_le_one [DecidableEq β] (W : DMC α β) (n M : ℕ) :
    dmcMinError W n M ≤ 1 := by
  by_cases hne : ({ e : ℝ | ∃ (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M),
      e = dmcAvgError W n M enc dec }).Nonempty
  · rcases hne with ⟨e, enc, dec, rfl⟩
    have hbdd : BddBelow { e : ℝ | ∃ (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M),
        e = dmcAvgError W n M enc dec } :=
      ⟨0, by rintro _ ⟨enc', dec', rfl⟩; exact dmcAvgError_nonneg W n M enc' dec'⟩
    exact le_trans (csInf_le hbdd ⟨enc, dec, rfl⟩) (dmcAvgError_le_one W n M enc dec)
  · unfold dmcMinError
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    exact zero_le_one

private lemma zero_mem_reliabilitySet [DecidableEq β] (W : DMC α β) (R : ℝ) :
    (0 : ℝ) ∈ { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (0 - ε)) := by
    rw [show -(n : ℝ) * (0 - ε) = (n : ℝ) * ε by ring]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hε.le)
  exact le_trans (dmcMinError_le_one W n _) h1

private lemma reliabilitySet_subset_upperReliabilitySet [DecidableEq β] (W : DMC α β) (R : ℝ) :
    { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } ⊆
    { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
  intro E hE ε hε N
  obtain ⟨N₀, hN₀⟩ := hE ε hε
  exact ⟨max N N₀, le_max_left _ _, hN₀ (max N N₀) (le_max_right _ _)⟩

/-- Lower bound `dmcMinError W n M ≥ (1 / 2) * c ^ n` whenever `2 ≤ M` and every channel
    transition satisfies `0 < c ≤ W(y | x)`. -/
theorem dmcMinError_ge_half_pow [Nonempty α] [Nonempty β] [DecidableEq β]
    (W : DMC α β) {c : ℝ} (hc : 0 < c) (hcle : ∀ x y, c ≤ W.trans x y)
    {n M : ℕ} (hM : 2 ≤ M) :
    (1 / 2 : ℝ) * c ^ n ≤ dmcMinError W n M := by
  have hMpos : 0 < M := by omega
  have hMne : M ≠ 0 := by omega
  have hSne : { e : ℝ | ∃ (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M),
      e = dmcAvgError W n M enc dec }.Nonempty :=
    ⟨_, fun _ _ => Classical.arbitrary α, fun _ => ⟨0, hMpos⟩, rfl⟩
  refine le_csInf hSne ?_
  rintro _ ⟨enc, dec, rfl⟩
  unfold dmcAvgError
  simp only [hMne, ↓reduceIte]
  have hpow_ge : ∀ (m : Fin M) (y : Fin n → β), c ^ n ≤ (W.power n).trans (enc m) y := by
    intro m y
    calc c ^ n
        = ∏ _i : Fin n, c := by simp
      _ ≤ ∏ i : Fin n, W.trans (enc m i) (y i) :=
          Finset.prod_le_prod₀ (fun _ _ => hc.le) (fun i _ => hcle _ _)
      _ = (W.power n).trans (enc m) y := rfl
  have hcard_y : (1 : ℝ) ≤ (Fintype.card (Fin n → β) : ℝ) := by
    have : Nonempty (Fin n → β) := ⟨fun _ => Classical.arbitrary β⟩
    exact_mod_cast Fintype.card_pos (α := Fin n → β)
  have hsum_ge : ((M - 1 : ℕ) : ℝ) * c ^ n ≤
      ∑ m : Fin M, ∑ y : Fin n → β,
        if dec y ≠ m then (W.power n).trans (enc m) y else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin n → β,
        ((M - 1 : ℕ) : ℝ) * c ^ n ≤
          ∑ m : Fin M, if dec y ≠ m then (W.power n).trans (enc m) y else 0 := by
      intro y
      calc ((M - 1 : ℕ) : ℝ) * c ^ n
          = ∑ _m ∈ Finset.univ.erase (dec y), c ^ n := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ m : Fin M, if dec y ≠ m then c ^ n else 0 := by
            rw [← Finset.sum_filter]
            congr 1; ext m; simp [Finset.mem_erase, ne_comm]
        _ ≤ ∑ m : Fin M, if dec y ≠ m then (W.power n).trans (enc m) y else 0 :=
            Finset.sum_le_sum fun m _ => by split_ifs; exact hpow_ge m y; exact le_rfl
    calc ((M - 1 : ℕ) : ℝ) * c ^ n
        = 1 * (((M - 1 : ℕ) : ℝ) * c ^ n) := (one_mul _).symm
      _ ≤ (Fintype.card (Fin n → β) : ℝ) * (((M - 1 : ℕ) : ℝ) * c ^ n) :=
          mul_le_mul_of_nonneg_right hcard_y (by positivity)
      _ = ∑ _y : Fin n → β, ((M - 1 : ℕ) : ℝ) * c ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ y : Fin n → β, ∑ m : Fin M,
            if dec y ≠ m then (W.power n).trans (enc m) y else 0 :=
          Finset.sum_le_sum fun y _ => hinner y
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hhalf : (1 / 2 : ℝ) ≤ ((1 : ℝ) / (M : ℝ)) * ((M - 1 : ℕ) : ℝ) := by
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [hcast, one_div_mul_eq_div, le_div_iff₀ hM_r]
    linarith
  calc (1 / 2 : ℝ) * c ^ n
      ≤ (((1 : ℝ) / (M : ℝ)) * ((M - 1 : ℕ) : ℝ)) * c ^ n :=
        mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = ((1 : ℝ) / (M : ℝ)) * (((M - 1 : ℕ) : ℝ) * c ^ n) := by ring
    _ ≤ ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M, ∑ y : Fin n → β,
          if dec y ≠ m then (W.power n).trans (enc m) y else 0 :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Every element of the defining set of `upperReliabilityFunction W R` is at most
    `-Real.logb 2 c` whenever `0 < c ≤ W(y | x)` and `0 < R`. -/
theorem upperReliabilitySet_le_neg_logb [Nonempty α] [Nonempty β] [DecidableEq β]
    (W : DMC α β) {c : ℝ} (hc : 0 < c) (hcle : ∀ x y, c ≤ W.trans x y)
    {R : ℝ} (hR : 0 < R) :
    ∀ E ∈ { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) },
      E ≤ -Real.logb 2 c := by
  intro E hE
  by_contra hgt
  push Not at hgt
  set δ := E - (-Real.logb 2 c) with hδ
  have hδpos : 0 < δ := sub_pos.mpr hgt
  set ε := δ / 3
  have hεpos : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  obtain ⟨n, hn, hmin_le⟩ := hE ε hεpos (max N₀ 1)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_pos hn_r hR)
  have hM_ge2 : 2 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) := by
    by_contra hlt
    push Not at hlt
    have hle1 : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ hlt
    linarith [Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R))]
  have hle : (1 / 2 : ℝ) * c ^ n ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) :=
    le_trans (dmcMinError_ge_half_pow W hc hcle hM_ge2) hmin_le
  have hlog_mono :
      Real.logb 2 ((1 / 2 : ℝ) * c ^ n) ≤ Real.logb 2 ((2 : ℝ) ^ (-(n : ℝ) * (E - ε))) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hle
  have hlhs : Real.logb 2 ((1 / 2 : ℝ) * c ^ n) = -1 + (n : ℝ) * Real.logb 2 c := by
    rw [Real.logb_mul (by norm_num) (pow_pos hc n).ne', Real.logb_pow]
    have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    rw [hhalf]
  have hrhs : Real.logb 2 ((2 : ℝ) ^ (-(n : ℝ) * (E - ε))) = -(n : ℝ) * (E - ε) := by
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlhs, hrhs] at hlog_mono
  have hinv : 1 / (n : ℝ) < ε := by
    have hlt : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN₀)
    rw [div_lt_iff₀ hn_r]
    have := (div_lt_iff₀ hεpos).mp hlt
    linarith
  have hdiv : E - ε ≤ 1 / (n : ℝ) - Real.logb 2 c := by
    have h1 : (n : ℝ) * (E - ε) ≤ 1 - (n : ℝ) * Real.logb 2 c := by linarith
    have hn_cancel : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_r.ne'
    have h2 : (n : ℝ) * (E - ε) ≤ (n : ℝ) * (1 / (n : ℝ) - Real.logb 2 c) := by nlinarith
    exact le_of_mul_le_mul_left h2 hn_r
  dsimp only [ε, δ] at hinv hdiv
  linarith

/-- The defining set of `upperReliabilityFunction W R` is bounded above whenever `W` is strictly
    positive and `R > 0`. -/
theorem upperReliabilitySet_bddAbove [Nonempty α] [Nonempty β] [DecidableEq β]
    (W : DMC α β) (hW : W.IsPositive) {R : ℝ} (hR : 0 < R) :
    BddAbove { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
  obtain ⟨c, hc, hcle⟩ := exists_pos_lower W hW
  exact ⟨-Real.logb 2 c, upperReliabilitySet_le_neg_logb W hc hcle hR⟩

/-- Explicit finite upper bound `upperReliabilityFunction W R ≤ -Real.logb 2 c` for any positive
    lower bound `c ≤ W(y | x)` and rate `R > 0`. -/
theorem upperReliabilityFunction_le_neg_logb [Nonempty α] [Nonempty β] [DecidableEq β]
    (W : DMC α β) {c : ℝ} (hc : 0 < c) (hcle : ∀ x y, c ≤ W.trans x y)
    {R : ℝ} (hR : 0 < R) :
    upperReliabilityFunction W R ≤ -Real.logb 2 c := by
  have hne : ({ E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, reliabilitySet_subset_upperReliabilitySet W R (zero_mem_reliabilitySet W R)⟩
  exact csSup_le hne (upperReliabilitySet_le_neg_logb W hc hcle hR)

/-- `0 ≤ reliabilityFunction W R` for every strictly positive DMC `W` and rate `R > 0`. -/
theorem reliabilityFunction_nonneg [Nonempty α] [Nonempty β] [DecidableEq β]
    (W : DMC α β) (hW : W.IsPositive) {R : ℝ} (hR : 0 < R) :
    0 ≤ reliabilityFunction W R := by
  have hbdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } :=
    (upperReliabilitySet_bddAbove W hW hR).mono (reliabilitySet_subset_upperReliabilitySet W R)
  exact le_csSup hbdd (zero_mem_reliabilitySet W R)

/-- `reliabilityFunction W R ≤ upperReliabilityFunction W R` for every strictly positive DMC `W`
    and rate `R > 0`. -/
theorem reliabilityFunction_le_upperReliabilityFunction [Nonempty α] [Nonempty β] [DecidableEq β]
    (W : DMC α β) (hW : W.IsPositive) {R : ℝ} (hR : 0 < R) :
    reliabilityFunction W R ≤ upperReliabilityFunction W R := by
  have hne : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, zero_mem_reliabilitySet W R⟩
  exact csSup_le_csSup (upperReliabilitySet_bddAbove W hW hR) hne
    (reliabilitySet_subset_upperReliabilitySet W R)

/-! ### Monotonicity of `dmcMinError`, `reliabilityFunction`, and `upperReliabilityFunction` -/

/-- Monotonicity of minimum average error probability in the codebook size: for `1 ≤ M₁ ≤ M₂`,
    `dmcMinError W n M₁ ≤ dmcMinError W n M₂` (via averaging over all `M₁`-element subcodes). -/
theorem dmcMinError_mono [DecidableEq β] (W : DMC α β) (n : ℕ) {M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₁M₂ : M₁ ≤ M₂) :
    dmcMinError W n M₁ ≤ dmcMinError W n M₂ := by
  classical
  have hM₁pos : 0 < M₁ := by omega
  have hM₂pos : 0 < M₂ := by omega
  have hM₁ne : M₁ ≠ 0 := by omega
  have hM₂ne : M₂ ≠ 0 := by omega
  by_cases hne₂ : ({ e : ℝ | ∃ (enc : Fin M₂ → Fin n → α) (dec : (Fin n → β) → Fin M₂),
      e = dmcAvgError W n M₂ enc dec }).Nonempty
  · have hbdd₁ : BddBelow { e : ℝ | ∃ (enc : Fin M₁ → Fin n → α) (dec : (Fin n → β) → Fin M₁),
        e = dmcAvgError W n M₁ enc dec } :=
      ⟨0, by rintro _ ⟨enc, dec, rfl⟩; exact dmcAvgError_nonneg W n M₁ enc dec⟩
    refine le_csInf hne₂ ?_
    rintro _ ⟨enc, dec, rfl⟩
    let f : Fin M₂ → ℝ := fun m =>
      ∑ y : Fin n → β, if dec y ≠ m then (W.power n).trans (enc m) y else 0
    let P : Finset (Finset (Fin M₂)) := (Finset.univ : Finset (Fin M₂)).powersetCard M₁
    have hPcard_pos : 0 < P.card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hM₁M₂
    have hPne : P.Nonempty := Finset.card_pos.mp hPcard_pos
    let cnt : Fin M₂ → ℕ := fun m => (P.filter (fun S => m ∈ S)).card
    let m₀ : Fin M₂ := ⟨0, hM₂pos⟩
    have hcnt_eq : ∀ m : Fin M₂, cnt m = cnt m₀ := by
      intro m
      refine Finset.card_bij (fun S _ => S.map (Equiv.swap m m₀).toEmbedding) ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter] at hS ⊢
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_powersetCard] at hS ⊢
          exact ⟨Finset.subset_univ _, by simp [hS.1.2]⟩
        · exact Finset.mem_map.mpr ⟨m, hS.2, by simp⟩
      · intro S₁ _ S₂ _ h
        exact Finset.map_injective _ h
      · intro T hT
        rw [Finset.mem_filter] at hT
        refine ⟨T.map (Equiv.swap m m₀).toEmbedding, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_powersetCard] at hT ⊢
            exact ⟨Finset.subset_univ _, by simp [hT.1.2]⟩
          · exact Finset.mem_map.mpr ⟨m₀, hT.2, by simp⟩
        · ext x
          simp only [Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
            simpa using hw
          · intro hx
            exact ⟨Equiv.swap m m₀ x, ⟨x, hx, rfl⟩, by simp⟩
    have hcnt_sum : ∑ m : Fin M₂, cnt m = P.card * M₁ := by
      calc ∑ m : Fin M₂, cnt m
          = ∑ m : Fin M₂, ∑ S ∈ P, if m ∈ S then 1 else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            exact Finset.card_filter _ _
        _ = ∑ S ∈ P, ∑ m : Fin M₂, if m ∈ S then 1 else 0 := Finset.sum_comm
        _ = ∑ S ∈ P, S.card := by
            refine Finset.sum_congr rfl fun S _ => ?_
            simp
        _ = ∑ _S ∈ P, M₁ := Finset.sum_congr rfl fun S hS => (Finset.mem_powersetCard.mp hS).2
        _ = P.card * M₁ := by simp
    have hcnt_rel : (M₂ : ℝ) * (cnt m₀ : ℝ) = (P.card : ℝ) * (M₁ : ℝ) := by
      have h1 : M₂ * cnt m₀ = P.card * M₁ := by
        rw [← hcnt_sum]
        calc M₂ * cnt m₀ = ∑ _m : Fin M₂, cnt m₀ := by simp
          _ = ∑ m : Fin M₂, cnt m := Finset.sum_congr rfl fun m _ => (hcnt_eq m).symm
      exact_mod_cast h1
    have hsum_P : ∑ S ∈ P, ∑ m ∈ S, f m = (cnt m₀ : ℝ) * ∑ m : Fin M₂, f m := by
      calc ∑ S ∈ P, ∑ m ∈ S, f m
          = ∑ S ∈ P, ∑ m : Fin M₂, if m ∈ S then f m else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext m; simp
        _ = ∑ m : Fin M₂, ∑ S ∈ P, if m ∈ S then f m else 0 := Finset.sum_comm
        _ = ∑ m : Fin M₂, (cnt m : ℝ) * f m := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ m : Fin M₂, (cnt m₀ : ℝ) * f m :=
            Finset.sum_congr rfl fun m _ => by rw [hcnt_eq m]
        _ = (cnt m₀ : ℝ) * ∑ m : Fin M₂, f m := by rw [← Finset.mul_sum]
    have hM₁_r : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁ne
    have hM₂_r : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂ne
    have havg_eq :
        ∑ S ∈ P, ((1 : ℝ) / (M₁ : ℝ)) * (∑ m ∈ S, f m) =
          (P.card : ℝ) * (((1 : ℝ) / (M₂ : ℝ)) * ∑ m : Fin M₂, f m) := by
      rw [← Finset.mul_sum, hsum_P]
      have hrat : (cnt m₀ : ℝ) / (M₁ : ℝ) = (P.card : ℝ) / (M₂ : ℝ) := by
        rw [div_eq_div_iff hM₁_r hM₂_r]
        linarith
      calc ((1 : ℝ) / (M₁ : ℝ)) * ((cnt m₀ : ℝ) * ∑ m : Fin M₂, f m)
          = ((cnt m₀ : ℝ) / (M₁ : ℝ)) * ∑ m : Fin M₂, f m := by ring
        _ = ((P.card : ℝ) / (M₂ : ℝ)) * ∑ m : Fin M₂, f m := by rw [hrat]
        _ = (P.card : ℝ) * (((1 : ℝ) / (M₂ : ℝ)) * ∑ m : Fin M₂, f m) := by ring
    have hexists_S : ∃ S ∈ P,
        ((1 : ℝ) / (M₁ : ℝ)) * (∑ m ∈ S, f m) ≤
          ((1 : ℝ) / (M₂ : ℝ)) * ∑ m : Fin M₂, f m := by
      by_contra hno
      push Not at hno
      have hlt :
          (P.card : ℝ) * (((1 : ℝ) / (M₂ : ℝ)) * ∑ m : Fin M₂, f m) <
            ∑ S ∈ P, ((1 : ℝ) / (M₁ : ℝ)) * (∑ m ∈ S, f m) := by
        calc (P.card : ℝ) * (((1 : ℝ) / (M₂ : ℝ)) * ∑ m : Fin M₂, f m)
            = ∑ _S ∈ P, (((1 : ℝ) / (M₂ : ℝ)) * ∑ m : Fin M₂, f m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ S ∈ P, ((1 : ℝ) / (M₁ : ℝ)) * (∑ m ∈ S, f m) :=
              Finset.sum_lt_sum_of_nonempty hPne hno
      linarith
    obtain ⟨S, hSP, hSle⟩ := hexists_S
    have hScard : S.card = M₁ := (Finset.mem_powersetCard.mp hSP).2
    let φ : Fin M₁ ≃ S := (S.equivFin.trans (finCongr hScard)).symm
    let enc' : Fin M₁ → Fin n → α := fun m => enc (φ m).1
    let dec' : (Fin n → β) → Fin M₁ := fun y =>
      if h : dec y ∈ S then φ.symm ⟨dec y, h⟩ else ⟨0, hM₁pos⟩
    have herr_le : dmcAvgError W n M₁ enc' dec' ≤ dmcAvgError W n M₂ enc dec := by
      unfold dmcAvgError
      simp only [hM₁ne, hM₂ne, ↓reduceIte]
      have hper : ∀ m : Fin M₁,
          (∑ y : Fin n → β, if dec' y ≠ m then (W.power n).trans (enc' m) y else 0) ≤
            f (φ m).1 := by
        intro m
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases h1 : dec' y ≠ m
        · have h2 : dec y ≠ (φ m).1 := by
            intro heq
            apply h1
            have hmem : dec y ∈ S := heq ▸ (φ m).2
            simp only [dec', hmem, ↓reduceDIte]
            have hsub : (⟨dec y, hmem⟩ : S) = φ m := Subtype.ext heq
            rw [hsub, Equiv.symm_apply_apply]
          simp [h1, h2, enc']
        · simp only [h1, ↓reduceIte]
          split_ifs
          · exact (W.power n).nonneg _ _
          · exact le_rfl
      have hsum_eq : ∑ m : Fin M₁, f (φ m).1 = ∑ m ∈ S, f m := by
        rw [Fintype.sum_equiv φ (fun m => f (φ m).1) (fun x => f x.1) (fun _ => rfl)]
        exact Finset.sum_coe_sort S f
      calc ((1 : ℝ) / (M₁ : ℝ)) *
            ∑ m : Fin M₁, ∑ y : Fin n → β,
              (if dec' y ≠ m then (W.power n).trans (enc' m) y else 0)
          ≤ ((1 : ℝ) / (M₁ : ℝ)) * ∑ m : Fin M₁, f (φ m).1 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hper m) (by positivity)
        _ = ((1 : ℝ) / (M₁ : ℝ)) * ∑ m ∈ S, f m := by rw [hsum_eq]
        _ ≤ ((1 : ℝ) / (M₂ : ℝ)) * ∑ m : Fin M₂, f m := hSle
    exact le_trans (csInf_le hbdd₁ ⟨enc', dec', rfl⟩) herr_le
  · -- If no `(n, M₂)` code exists (only possible when `α` is empty and `n ≥ 1`), then no `(n, M₁)`
    -- code exists either (since `M₁ ≥ 1`), so both sides equal `sInf ∅ = 0`.
    have hne₁ : ¬ ({ e : ℝ | ∃ (enc : Fin M₁ → Fin n → α) (dec : (Fin n → β) → Fin M₁),
        e = dmcAvgError W n M₁ enc dec }).Nonempty := by
      rintro ⟨_, enc₁, dec₁, rfl⟩
      apply hne₂
      exact ⟨_, fun _ => enc₁ ⟨0, hM₁pos⟩, fun y => Fin.castLE hM₁M₂ (dec₁ y), rfl⟩
    unfold dmcMinError
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne₂]

/-- Antitonicity of `reliabilityFunction W R` in `R > 0` for strictly positive DMCs. -/
theorem reliabilityFunction_antitone [Nonempty α] [Nonempty β] [DecidableEq β]
    (W : DMC α β) (hW : W.IsPositive) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    reliabilityFunction W R₂ ≤ reliabilityFunction W R₁ := by
  have hsub :
      { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } ⊆
      { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
    intro E hE ε hε
    obtain ⟨N, hN⟩ := hE ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hM₁ : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁)) :=
      Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R₁) := by positivity
        have hle := Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R₁))
        rw [h0, Nat.cast_zero] at hle
        linarith)
    have hMle : Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁)) ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂)) :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)))
    exact le_trans (dmcMinError_mono W n hM₁ hMle) (hN n hn)
  have hbdd₁ : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } :=
    (upperReliabilitySet_bddAbove W hW hR₁).mono (reliabilitySet_subset_upperReliabilitySet W R₁)
  have hne₂ : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, zero_mem_reliabilitySet W R₂⟩
  exact csSup_le_csSup hbdd₁ hne₂ hsub

/-- Antitonicity of `upperReliabilityFunction W R` in `R > 0` for strictly positive DMCs. -/
theorem upperReliabilityFunction_antitone [Nonempty α] [Nonempty β] [DecidableEq β]
    (W : DMC α β) (hW : W.IsPositive) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    upperReliabilityFunction W R₂ ≤ upperReliabilityFunction W R₁ := by
  have hsub :
      { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } ⊆
      { E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
        dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
    intro E hE ε hε N
    obtain ⟨n, hn, hle⟩ := hE ε hε N
    have hM₁ : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁)) :=
      Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R₁) := by positivity
        have hle0 := Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R₁))
        rw [h0, Nat.cast_zero] at hle0
        linarith)
    have hMle : Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₁)) ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂)) :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)))
    exact ⟨n, hn, le_trans (dmcMinError_mono W n hM₁ hMle) hle⟩
  have hne₂ : ({ E : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂))) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, reliabilitySet_subset_upperReliabilitySet W R₂ (zero_mem_reliabilitySet W R₂)⟩
  exact csSup_le_csSup (upperReliabilitySet_bddAbove W hW hR₁) hne₂ hsub

end Helpers

/-! ### Explicit positive channel verification (`BSC(1/4)` on `Fin 2`) -/

/-- Binary symmetric channel `BSC(1/4)` cast to `Fin 2`. -/
noncomputable def bscQuarterFin2 : DMC (Fin 2) (Fin 2) where
  trans := fun x y => if x = y then 3 / 4 else 1 / 4
  nonneg := fun x y => by split_ifs <;> norm_num
  sum_one := fun x => by fin_cases x <;> simp <;> norm_num

theorem bscQuarterFin2_isPositive : bscQuarterFin2.IsPositive := by
  intro x y
  unfold bscQuarterFin2
  dsimp only
  split_ifs <;> norm_num

/-- On `BSC(1/4)` (cast to `Fin 2`), for every `R > 0`,
    `0 ≤ reliabilityFunction ≤ upperReliabilityFunction ≤ -log₂(1/4) = 2`. -/
theorem bscQuarterFin2_bounds {R : ℝ} (hR : 0 < R) :
    0 ≤ reliabilityFunction bscQuarterFin2 R ∧
    reliabilityFunction bscQuarterFin2 R ≤ upperReliabilityFunction bscQuarterFin2 R ∧
    upperReliabilityFunction bscQuarterFin2 R ≤ 2 := by
  have hcle : ∀ x y : Fin 2, (1 / 4 : ℝ) ≤ bscQuarterFin2.trans x y := by
    intro x y; unfold bscQuarterFin2; dsimp only; split_ifs <;> norm_num
  have hlog : -Real.logb 2 (1 / 4 : ℝ) = 2 := by
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  refine ⟨reliabilityFunction_nonneg bscQuarterFin2 bscQuarterFin2_isPositive hR,
    reliabilityFunction_le_upperReliabilityFunction bscQuarterFin2 bscQuarterFin2_isPositive hR,
    ?_⟩
  rw [← hlog]
  exact upperReliabilityFunction_le_neg_logb bscQuarterFin2 (by norm_num) hcle hR

end InfoTheory.Known.Certificates.DmcReliabilityLimitExistence
