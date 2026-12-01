import InfoTheory.Problems.MacNoncausalCommonState
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.MacNoncausalCommonState`

The frozen statement asks whether the sum-capacity
`C_sum(Ps, W) = macCommonStateSumCapacity Ps W` of a two-sender DM-MAC with i.i.d. state
`S ~ Ps` known noncausally at both encoders is algorithmically computable from rational
weights `(ws, v)`.

## Certified (about exactly these objects)
* `isMacStateAchievable_zero_zero` — `(0, 0)` is always achievable (when `X₁, X₂` are nonempty),
  so `macCommonStateCapacityRegion Ps W` is nonempty and contains `(0, 0)`.
* `macStateSuccess_le` — elementary counting converse: for any `(n, M₁, M₂)` code with
  `M₁ > 0, M₂ > 0`, the average success probability `1 - P_e` is at most `|Y|ⁿ / (M₁ · M₂)`.
* `sum_le_of_isMacStateAchievable`, `sum_le_of_mem_macCommonStateCapacityRegion` — hence every
  rate pair in `macCommonStateCapacityRegion Ps W` satisfies `R₁ + R₂ ≤ log₂ |Y|`.
* `macCommonStateSumCapacity_nonneg`, `macCommonStateSumCapacity_le` — `0 ≤ C_sum(Ps, W) ≤ log₂ |Y|`
  (so `macCommonStateSumCapacity` is a genuine supremum, not a junk value).
* `instance_bounds` — `0 ≤ C_sum(stateOfWeights ws hws, macStateOfWeights v hv) ≤ log₂ kY` for
  every rational instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.MacNoncausalCommonState

open InfoTheory InfoTheory.Problems.MacNoncausalCommonState

private lemma trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) (y : β) :
    W.trans x y ≤ 1 := by
  rw [← W.sum_one x]
  exact Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

variable {S X₁ X₂ Y : Type*} [Fintype S] [Fintype X₁] [Fintype X₂] [Fintype Y]

private lemma stateProd_sum_one (Ps : ProbDist S) (n : ℕ) :
    ∑ s : Fin n → S, ∏ i : Fin n, Ps.pmf (s i) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => Ps.sum_one

omit [Fintype S] in
private lemma macCondProd_sum_one (W : S → MACChannel X₁ X₂ Y) {n : ℕ}
    (s : Fin n → S) (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    ∑ y : Fin n → Y, ∏ i : Fin n, (W (s i)).trans (x₁ i, x₂ i) (y i) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => (W (s i)).sum_one (x₁ i, x₂ i)

omit [Fintype S] in
private lemma macCondProd_le_one (W : S → MACChannel X₁ X₂ Y) {n : ℕ}
    (s : Fin n → S) (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) :
    ∏ i : Fin n, (W (s i)).trans (x₁ i, x₂ i) (y i) ≤ 1 := by
  calc ∏ i : Fin n, (W (s i)).trans (x₁ i, x₂ i) (y i)
      ≤ ∏ _i : Fin n, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => (W (s i)).nonneg _ _)
          (fun i _ => trans_le_one (W (s i)) _ _)
    _ = 1 := by simp

/-- `(0, 0)` is achievable whenever `X₁` and `X₂` are nonempty. -/
theorem isMacStateAchievable_zero_zero [Nonempty X₁] [Nonempty X₂]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) :
    IsMacStateAchievable Ps W 0 0 := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0))) = 1 := by simp
  rw [hM]
  let enc10 : Fin 1 → (Fin n → S) → Fin n → X₁ := fun _ _ _ => Classical.arbitrary X₁
  let enc20 : Fin 1 → (Fin n → S) → Fin n → X₂ := fun _ _ _ => Classical.arbitrary X₂
  let dec0 : (Fin n → Y) → Fin 1 × Fin 1 := fun _ => (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)
  refine ⟨enc10, enc20, dec0, ?_⟩
  have herr : macStateAvgError Ps W enc10 enc20 dec0 = 0 := by
    unfold macStateAvgError
    simp only [one_ne_zero, or_self, ↓reduceIte]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ =>
      Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ?_))
    have hm : dec0 y = (m₁, m₂) := Subsingleton.elim _ _
    simp [hm]
  rw [herr]
  exact hε.le

/-- **Elementary counting converse.** For any `(n, M₁, M₂)` code with `M₁ > 0, M₂ > 0`,
    the average success probability `1 - P_e` is at most `|Y|ⁿ / (M₁ · M₂)`. -/
theorem macStateSuccess_le (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) {n M₁ M₂ : ℕ}
    (hM1 : 0 < M₁) (hM2 : 0 < M₂)
    (enc₁ : Fin M₁ → (Fin n → S) → Fin n → X₁)
    (enc₂ : Fin M₂ → (Fin n → S) → Fin n → X₂)
    (dec : (Fin n → Y) → Fin M₁ × Fin M₂) :
    1 - macStateAvgError Ps W enc₁ enc₂ dec ≤
      (Fintype.card Y : ℝ) ^ n / ((M₁ * M₂ : ℕ) : ℝ) := by
  classical
  have hM1ne : M₁ ≠ 0 := hM1.ne'
  have hM2ne : M₂ ≠ 0 := hM2.ne'
  have hMpos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by positivity
  have herr : macStateAvgError Ps W enc₁ enc₂ dec =
      1 - ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ s : Fin n → S,
          (∏ i : Fin n, Ps.pmf (s i)) *
            ∑ y : Fin n → Y,
              if dec y = (m₁, m₂)
              then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
              else 0 := by
    unfold macStateAvgError
    simp only [hM1ne, hM2ne, or_self, ↓reduceIte]
    have hinner : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂) (s : Fin n → S),
        (∑ y : Fin n → Y,
          if dec y ≠ (m₁, m₂)
          then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
          else 0) =
        1 - ∑ y : Fin n → Y,
          if dec y = (m₁, m₂)
          then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
          else 0 := by
      intro m₁ m₂ s
      rw [← macCondProd_sum_one W s (enc₁ m₁ s) (enc₂ m₂ s), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : dec y = (m₁, m₂) <;> simp [h]
    simp_rw [hinner, mul_sub, mul_one, Finset.sum_sub_distrib, stateProd_sum_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [mul_sub]
    have hcast : ((M₁ : ℝ) * (M₂ : ℝ)) = ((M₁ * M₂ : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, one_div_mul_cancel hMpos.ne']
  have hfixed_s : ∀ s : Fin n → S,
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y,
        if dec y = (m₁, m₂)
        then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
        else 0) ≤ (Fintype.card Y : ℝ) ^ n := by
    intro s
    calc (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y,
            if dec y = (m₁, m₂)
            then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
            else 0)
        = ∑ m₁ : Fin M₁, ∑ y : Fin n → Y, ∑ m₂ : Fin M₂,
            if dec y = (m₁, m₂)
            then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
            else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y : Fin n → Y, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            if dec y = (m₁, m₂)
            then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
            else 0 := Finset.sum_comm
      _ = ∑ y : Fin n → Y,
            ∏ i : Fin n, (W (s i)).trans (enc₁ (dec y).1 s i, enc₂ (dec y).2 s i) (y i) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hpair : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
              (dec y = (m₁, m₂)) ↔ ((dec y).1 = m₁ ∧ (dec y).2 = m₂) := by
            intro m₁ m₂; exact Prod.ext_iff
          simp_rw [hpair]
          have h1 : ∀ m₁ : Fin M₁,
              (∑ m₂ : Fin M₂,
                if (dec y).1 = m₁ ∧ (dec y).2 = m₂
                then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
                else 0) =
              if (dec y).1 = m₁
              then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ (dec y).2 s i) (y i)
              else 0 := by
            intro m₁
            by_cases hm1 : (dec y).1 = m₁ <;> simp [hm1]
          simp_rw [h1]
          simp
      _ ≤ ∑ _y : Fin n → Y, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => macCondProd_le_one W s _ _ y
      _ = (Fintype.card Y : ℝ) ^ n := by simp
  have hsum_le :
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ s : Fin n → S,
        (∏ i : Fin n, Ps.pmf (s i)) *
          ∑ y : Fin n → Y,
            if dec y = (m₁, m₂)
            then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
            else 0) ≤ (Fintype.card Y : ℝ) ^ n := by
    calc (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ s : Fin n → S,
            (∏ i : Fin n, Ps.pmf (s i)) *
              ∑ y : Fin n → Y,
                if dec y = (m₁, m₂)
                then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
                else 0)
        = ∑ m₁ : Fin M₁, ∑ s : Fin n → S, ∑ m₂ : Fin M₂,
            (∏ i : Fin n, Ps.pmf (s i)) *
              ∑ y : Fin n → Y,
                if dec y = (m₁, m₂)
                then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
                else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s : Fin n → S, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            (∏ i : Fin n, Ps.pmf (s i)) *
              ∑ y : Fin n → Y,
                if dec y = (m₁, m₂)
                then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
                else 0 := Finset.sum_comm
      _ = ∑ s : Fin n → S, (∏ i : Fin n, Ps.pmf (s i)) *
            ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y,
              if dec y = (m₁, m₂)
              then ∏ i : Fin n, (W (s i)).trans (enc₁ m₁ s i, enc₂ m₂ s i) (y i)
              else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp_rw [← Finset.mul_sum]
      _ ≤ ∑ s : Fin n → S, (∏ i : Fin n, Ps.pmf (s i)) * (Fintype.card Y : ℝ) ^ n := by
          refine Finset.sum_le_sum fun s _ => ?_
          exact mul_le_mul_of_nonneg_left (hfixed_s s)
            (Finset.prod_nonneg fun i _ => Ps.nonneg (s i))
      _ = (∑ s : Fin n → S, ∏ i : Fin n, Ps.pmf (s i)) * (Fintype.card Y : ℝ) ^ n := by
          rw [← Finset.sum_mul]
      _ = (Fintype.card Y : ℝ) ^ n := by rw [stateProd_sum_one, one_mul]
  rw [herr, sub_sub_cancel, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_le hMpos.le

/-- Every achievable rate pair satisfies `R₁ + R₂ ≤ log₂ |Y|`. -/
theorem sum_le_of_isMacStateAchievable [Nonempty Y]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) {R₁ R₂ : ℝ}
    (h : IsMacStateAchievable Ps W R₁ R₂) :
    R₁ + R₂ ≤ log2 (Fintype.card Y : ℝ) := by
  rcases h with ⟨hR1, hR2, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN⟩
  have hforn : ∀ n : ℕ, max N 1 ≤ n →
      (n : ℝ) * (R₁ + R₂) - 3 ≤ (n : ℝ) * log2 (Fintype.card Y : ℝ) := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    rcases hN n hnN with ⟨enc₁, enc₂, dec, herr⟩
    have hM1pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM2pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hsucc := macStateSuccess_le Ps W hM1pos hM2pos enc₁ enc₂ dec
    have hhalf : (1 / 2 : ℝ) ≤ (Fintype.card Y : ℝ) ^ n / ((M₁ * M₂ : ℕ) : ℝ) := by linarith
    have hMprod_pos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by positivity
    have hMprod_le : ((M₁ * M₂ : ℕ) : ℝ) ≤ 2 * (Fintype.card Y : ℝ) ^ n := by
      have := (le_div_iff₀ hMprod_pos).mp hhalf
      linarith
    have hMge : ∀ R : ℝ, 0 ≤ R →
        (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
      intro R hR
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤
          (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
        exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 <;> linarith
    have hlb : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) / 4 ≤ ((M₁ * M₂ : ℕ) : ℝ) := by
      have h1 := hMge R₁ hR1
      have h2 := hMge R₂ hR2
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hpow : (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * R₂) =
          (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) := by
        rw [← Real.rpow_add (by norm_num), mul_add]
      have hcast : (M₁ : ℝ) * (M₂ : ℝ) = ((M₁ * M₂ : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hmul
      calc (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) / 4
          = ((2 : ℝ) ^ ((n : ℝ) * R₁) / 2) * ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2) := by
            rw [← hpow]; ring
        _ ≤ ((M₁ * M₂ : ℕ) : ℝ) := hmul
    have hineq : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) ≤ 8 * (Fintype.card Y : ℝ) ^ n := by linarith
    have hcardpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
    have hlog := log2_mono (by positivity) hineq
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hlhs : log2 ((2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂))) = (n : ℝ) * (R₁ + R₂) := by
      unfold log2
      rw [Real.log_rpow (by norm_num)]
      field_simp
    have hlog8 : log2 8 = 3 := by
      unfold log2
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]
      push_cast
      field_simp
    have hrhs : log2 (8 * (Fintype.card Y : ℝ) ^ n) = 3 + (n : ℝ) * log2 (Fintype.card Y : ℝ) := by
      unfold log2 at hlog8 ⊢
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, mul_div_assoc]
      linarith
    rw [hlhs, hrhs] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  set δ := (R₁ + R₂) - log2 (Fintype.card Y : ℝ) with hδ
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
  set n := max (max N 1) m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (max N 1) m
  have h3lt : 3 < (n : ℝ) * δ := by
    have : 3 / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

theorem sum_le_of_mem_macCommonStateCapacityRegion [Nonempty Y]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) {p : ℝ × ℝ}
    (hp : p ∈ macCommonStateCapacityRegion Ps W) :
    p.1 + p.2 ≤ log2 (Fintype.card Y : ℝ) := by
  have hclosed : IsClosed { q : ℝ × ℝ | q.1 + q.2 ≤ log2 (Fintype.card Y : ℝ) } :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have hsub : { q : ℝ × ℝ | IsMacStateAchievable Ps W q.1 q.2 } ⊆
      { q : ℝ × ℝ | q.1 + q.2 ≤ log2 (Fintype.card Y : ℝ) } :=
    fun _ hq => sum_le_of_isMacStateAchievable Ps W hq
  exact closure_minimal hsub hclosed hp

theorem macCommonStateSumCapacity_nonneg [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) :
    0 ≤ macCommonStateSumCapacity Ps W := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ macCommonStateCapacityRegion Ps W :=
    subset_closure (isMacStateAchievable_zero_zero Ps W)
  have hbdd : BddAbove { s : ℝ | ∃ p ∈ macCommonStateCapacityRegion Ps W, s = p.1 + p.2 } :=
    ⟨log2 (Fintype.card Y : ℝ),
      fun _ ⟨_, hp, hEq⟩ => hEq ▸ sum_le_of_mem_macCommonStateCapacityRegion Ps W hp⟩
  exact le_csSup hbdd ⟨(0, 0), h00, by norm_num⟩

theorem macCommonStateSumCapacity_le [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (Ps : ProbDist S) (W : S → MACChannel X₁ X₂ Y) :
    macCommonStateSumCapacity Ps W ≤ log2 (Fintype.card Y : ℝ) := by
  have hne : ({ s : ℝ | ∃ p ∈ macCommonStateCapacityRegion Ps W, s = p.1 + p.2 }).Nonempty :=
    ⟨0, (0, 0), subset_closure (isMacStateAchievable_zero_zero Ps W), by norm_num⟩
  exact csSup_le hne fun _ ⟨_, hp, hEq⟩ => hEq ▸ sum_le_of_mem_macCommonStateCapacityRegion Ps W hp

/-- Bounds for every rational state-dependent DM-MAC instance quantified in `Statement`. -/
theorem instance_bounds {kS kX₁ kX₂ kY : ℕ} (ws : Fin kS → ℕ)
    (v : Fin kS → Fin kX₁ → Fin kX₂ → Fin kY → ℕ)
    (hws : 0 < ∑ s : Fin kS, ws s)
    (hv : ∀ s x₁ x₂, 0 < ∑ y : Fin kY, v s x₁ x₂ y)
    (hkX1 : 0 < kX₁) (hkX2 : 0 < kX₂) :
    0 ≤ macCommonStateSumCapacity (stateOfWeights ws hws) (macStateOfWeights v hv) ∧
      macCommonStateSumCapacity (stateOfWeights ws hws) (macStateOfWeights v hv) ≤
        log2 (kY : ℝ) := by
  have hkS : 0 < kS := by
    rcases Nat.eq_zero_or_pos kS with h | h
    · subst h; simp at hws
    · exact h
  have hkY : 0 < kY := by
    have := hv ⟨0, hkS⟩ ⟨0, hkX1⟩ ⟨0, hkX2⟩
    rcases Nat.eq_zero_or_pos kY with h | h
    · subst h; simp at this
    · exact h
  have : Nonempty (Fin kX₁) := ⟨⟨0, hkX1⟩⟩
  have : Nonempty (Fin kX₂) := ⟨⟨0, hkX2⟩⟩
  have : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  refine ⟨macCommonStateSumCapacity_nonneg _ _, ?_⟩
  simpa using macCommonStateSumCapacity_le (stateOfWeights ws hws) (macStateOfWeights v hv)

end InfoTheory.Known.Certificates.MacNoncausalCommonState
