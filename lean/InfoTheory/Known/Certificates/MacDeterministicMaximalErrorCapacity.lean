import InfoTheory.Problems.MacDeterministicMaximalErrorCapacity
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.MacDeterministicMaximalErrorCapacity`

The frozen statement asks whether the directional maximal-error ray capacity
`macMaxErrorRayCapacity W α β` of a two-user discrete memoryless multiple-access channel (DM-MAC)
is algorithmically computable from rational transition weights and a rational ray
`(α, β) ∈ ℚ_≥0² \ {(0, 0)}`.

## Certified (about exactly these objects)
* `isMacMaxErrorAchievable_zero` — `(0, 0)` is always achievable whenever `X₁, X₂` are nonempty.
* `macMaxError_le_log_card` — every achievable maximal-error pair `(R₁, R₂)` satisfies
  `R₁ ≤ Real.logb 2 |X₁|`, `R₂ ≤ Real.logb 2 |X₂|`, and `R₁ + R₂ ≤ Real.logb 2 |Y|`.
* `macMaxErrorRayCapacity_nonneg`, `macMaxErrorRayCapacity_le` — whenever `0 ≤ α`, `0 ≤ β`,
  and `0 < α + β`,
  `0 ≤ macMaxErrorRayCapacity W α β ≤ (Real.logb 2 |X₁| + Real.logb 2 |X₂|) / (α + β)`.
* `noiselessBoolMac`, `isMacMaxErrorAchievable_noiselessBoolMac`,
  `macMaxErrorRayCapacity_noiselessBoolMac` — exact evaluation on the noiseless 2-user binary
  product MAC: `(1, 1)` is achievable and `macMaxErrorRayCapacity noiselessBoolMac 1 1 = 1`.
* `instance_bounds` — finite bounds for every rational instance quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity

open InfoTheory InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

private lemma trans_le_one {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) (x : α) (y : β) :
    W.trans x y ≤ 1 := by
  rw [← W.sum_one x]
  exact Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

private lemma power_trans_le_one {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (n : ℕ) (x : Fin n → α) (y : Fin n → β) :
    (W.power n).trans x y ≤ 1 := by
  calc (W.power n).trans x y
      = ∏ i : Fin n, W.trans (x i) (y i) := rfl
    _ ≤ ∏ _i : Fin n, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => W.nonneg _ _) (fun _ _ => trans_le_one W _ _)
    _ = 1 := by simp

/-- Rate pair `(0, 0)` is always achievable under maximal error whenever `X₁, X₂` are nonempty. -/
theorem isMacMaxErrorAchievable_zero [Nonempty X₁] [Nonempty X₂] (W : DMC (X₁ × X₂) Y) :
    IsMacMaxErrorAchievable W 0 0 := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ)))) = 1 := by simp
  dsimp only
  rw [hM]
  refine ⟨fun _ _ => Classical.arbitrary X₁, fun _ _ => Classical.arbitrary X₂,
    fun _ => (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩), fun m₁ m₂ => ?_⟩
  have herr : macMsgPairError W n 1 1 (fun _ _ => Classical.arbitrary X₁)
      (fun _ _ => Classical.arbitrary X₂)
      (fun _ => (⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩)) m₁ m₂ = 0 := by
    unfold macMsgPairError
    refine Finset.sum_eq_zero fun _ _ => ?_
    have hpair : ((⟨0, Nat.zero_lt_one⟩ : Fin 1), (⟨0, Nat.zero_lt_one⟩ : Fin 1)) = (m₁, m₂) :=
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [hpair]
    simp
  rw [herr]
  exact hε.le

/-- Helper: `2^(n R) / 2 ≤ max 1 ⌊2^(n R)⌋`. -/
private lemma half_rpow_le_max_floor (n : ℕ) (R : ℝ) :
    (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℝ) := by
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
    Nat.sub_one_lt_floor _
  have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast le_max_right 1 _
  have h1_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
  by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 <;> linarith

/-- Helper: if `c * 2^(n * R) ≤ K ^ n` for all `n ≥ N` with `c > 0`,
    then `R ≤ Real.logb 2 K`. -/
private lemma rate_le_logb_of_eventually_pow {R c K : ℝ} (hc : 0 < c)
    {N : ℕ} (hbound : ∀ n ≥ N, c * (2 : ℝ) ^ ((n : ℝ) * R) ≤ K ^ n) :
    R ≤ Real.logb 2 K := by
  by_contra hgt
  push Not at hgt
  set δ := R - Real.logb 2 K
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt ((-Real.logb 2 c) / δ)
  set n := max N m
  have hnN : N ≤ n := le_max_left _ _
  have hnm : m ≤ n := le_max_right _ _
  have hineq := hbound n hnN
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hineq
  rw [Real.logb_mul hc.ne' (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at hlog
  have hlt : -Real.logb 2 c < (n : ℝ) * δ := by
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
    have : (-Real.logb 2 c) / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

/-- **Elementary converses for deterministic maximal-error MAC codes:** every achievable rate
    pair `(R₁, R₂)` satisfies `R₁ ≤ log₂ |X₁|`, `R₂ ≤ log₂ |X₂|`, and `R₁ + R₂ ≤ log₂ |Y|`. -/
theorem macMaxError_le_log_card [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : DMC (X₁ × X₂) Y) {R₁ R₂ : ℝ} (h : IsMacMaxErrorAchievable W R₁ R₂) :
    R₁ ≤ Real.logb 2 (Fintype.card X₁ : ℝ) ∧
    R₂ ≤ Real.logb 2 (Fintype.card X₂ : ℝ) ∧
    R₁ + R₂ ≤ Real.logb 2 (Fintype.card Y : ℝ) := by
  rcases h with ⟨_hR₁, _hR₂, hach⟩
  rcases hach (1 / 4) (by norm_num) with ⟨N, hN⟩
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `R₁ ≤ log₂ |X₁|` via injectivity of `f₁`
    refine rate_le_logb_of_eventually_pow (c := 1 / 2) (by norm_num) (N := N) fun n hn => ?_
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    have hM₂pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    rcases hN n hn with ⟨f₁, f₂, dec, herr⟩
    have hinj : Function.Injective f₁ := by
      intro m₁ m₁' heq
      by_contra hne
      let m₂ : Fin M₂ := ⟨0, hM₂pos⟩
      have h1 := herr m₁ m₂
      have h2 := herr m₁' m₂
      have hsum_one : ∑ y : Fin n → Y, (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) = 1 :=
        (W.power n).sum_one (fun i => (f₁ m₁ i, f₂ m₂ i))
      have hsum_le : (1 : ℝ) ≤ macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ +
          macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁' m₂ := by
        rw [← hsum_one]
        unfold macMsgPairError
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have htrans_eq : (∏ i : Fin n, W.trans (f₁ m₁' i, f₂ m₂ i) (y i)) =
            (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) := by rw [heq]
        rw [htrans_eq]
        have hnn : 0 ≤ ∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i) :=
          Finset.prod_nonneg fun i _ => W.nonneg _ _
        by_cases hdec : dec y = (m₁, m₂)
        · simp [hdec, hne]
        · by_cases hdec' : dec y = (m₁', m₂)
          · simp [hdec', Ne.symm hne]
          · simp [hdec, hdec', hnn]
      linarith
    have hcard_le : M₁ ≤ (Fintype.card X₁) ^ n := by
      simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective f₁ hinj
    have hM₁_real : (M₁ : ℝ) ≤ (Fintype.card X₁ : ℝ) ^ n := by exact_mod_cast hcard_le
    have hhalf := half_rpow_le_max_floor n R₁
    linarith
  · -- 2. `R₂ ≤ log₂ |X₂|` via injectivity of `f₂`
    refine rate_le_logb_of_eventually_pow (c := 1 / 2) (by norm_num) (N := N) fun n hn => ?_
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    have hM₁pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    rcases hN n hn with ⟨f₁, f₂, dec, herr⟩
    have hinj : Function.Injective f₂ := by
      intro m₂ m₂' heq
      by_contra hne
      let m₁ : Fin M₁ := ⟨0, hM₁pos⟩
      have h1 := herr m₁ m₂
      have h2 := herr m₁ m₂'
      have hsum_one : ∑ y : Fin n → Y, (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) = 1 :=
        (W.power n).sum_one (fun i => (f₁ m₁ i, f₂ m₂ i))
      have hsum_le : (1 : ℝ) ≤ macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ +
          macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂' := by
        rw [← hsum_one]
        unfold macMsgPairError
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have htrans_eq : (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂' i) (y i)) =
            (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) := by rw [heq]
        rw [htrans_eq]
        have hnn : 0 ≤ ∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i) :=
          Finset.prod_nonneg fun i _ => W.nonneg _ _
        by_cases hdec : dec y = (m₁, m₂)
        · simp [hdec, hne]
        · by_cases hdec' : dec y = (m₁, m₂')
          · simp [hdec', Ne.symm hne]
          · simp [hdec, hdec', hnn]
      linarith
    have hcard_le : M₂ ≤ (Fintype.card X₂) ^ n := by
      simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective f₂ hinj
    have hM₂_real : (M₂ : ℝ) ≤ (Fintype.card X₂ : ℝ) ^ n := by exact_mod_cast hcard_le
    have hhalf := half_rpow_le_max_floor n R₂
    linarith
  · -- 3. `R₁ + R₂ ≤ log₂ |Y|` via disjoint decoding regions
    refine rate_le_logb_of_eventually_pow (c := 3 / 16) (by norm_num) (N := N) fun n hn => ?_
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    rcases hN n hn with ⟨f₁, f₂, dec, herr⟩
    have hterm : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
        1 - macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ =
          ∑ y : Fin n → Y,
            if dec y = (m₁, m₂) then (W.power n).trans (fun i => (f₁ m₁ i, f₂ m₂ i)) y else 0 := by
      intro m₁ m₂
      unfold macMsgPairError
      have hsum1 : ∑ y : Fin n → Y, (W.power n).trans (fun i => (f₁ m₁ i, f₂ m₂ i)) y = 1 :=
        (W.power n).sum_one (fun i => (f₁ m₁ i, f₂ m₂ i))
      rw [← hsum1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      change (W.power n).trans (fun i => (f₁ m₁ i, f₂ m₂ i)) y -
          (if dec y ≠ (m₁, m₂) then (W.power n).trans (fun i => (f₁ m₁ i, f₂ m₂ i)) y else 0) = _
      by_cases hdec : dec y = (m₁, m₂) <;> simp [hdec]
    have hsucc_le : ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (1 - macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂) ≤ (Fintype.card Y : ℝ) ^ n := by
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type']
      calc ∑ p : Fin M₁ × Fin M₂, ∑ y : Fin n → Y,
            (if dec y = p then (W.power n).trans (fun i => (f₁ p.1 i, f₂ p.2 i)) y else 0)
          = ∑ y : Fin n → Y, ∑ p : Fin M₁ × Fin M₂,
              (if dec y = p then (W.power n).trans (fun i => (f₁ p.1 i, f₂ p.2 i)) y else 0) :=
            Finset.sum_comm
        _ = ∑ y : Fin n → Y, (W.power n).trans (fun i => (f₁ (dec y).1 i, f₂ (dec y).2 i)) y := by
            refine Finset.sum_congr rfl fun y _ => by simp
        _ ≤ ∑ _y : Fin n → Y, (1 : ℝ) :=
            Finset.sum_le_sum fun y _ => power_trans_le_one W n _ y
        _ = (Fintype.card Y : ℝ) ^ n := by simp
    have hlow : (3 / 4 : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) ≤
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (1 - macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂) := by
      calc (3 / 4 : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)
          = ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, (3 / 4 : ℝ) := by simp; ring
        _ ≤ ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (1 - macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂) :=
            Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => by
              have := herr m₁ m₂; linarith
    have hprod_ge : ((2 : ℝ) ^ ((n : ℝ) * R₁) / 2) * ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2) ≤
        (M₁ : ℝ) * (M₂ : ℝ) :=
      mul_le_mul (half_rpow_le_max_floor n R₁) (half_rpow_le_max_floor n R₂)
        (by positivity) (Nat.cast_nonneg M₁)
    have hrpow_add : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) =
        (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * R₂) := by
      rw [mul_add, Real.rpow_add (by norm_num)]
    rw [hrpow_add]
    nlinarith

/-- Finite upper bound on the directional ray capacity `macMaxErrorRayCapacity W α β`. -/
theorem macMaxErrorRayCapacity_le [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : DMC (X₁ × X₂) Y) {α β : ℝ} (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (hsum : 0 < α + β) :
    macMaxErrorRayCapacity W α β ≤
      (Real.logb 2 (Fintype.card X₁ : ℝ) + Real.logb 2 (Fintype.card X₂ : ℝ)) / (α + β) := by
  unfold macMaxErrorRayCapacity
  have hne : ({ t : ℝ | 0 ≤ t ∧ IsMacMaxErrorAchievable W (t * α) (t * β) }).Nonempty :=
    ⟨0, le_rfl, by simpa using isMacMaxErrorAchievable_zero W⟩
  refine csSup_le hne ?_
  rintro t ⟨_ht, hach⟩
  have hcards := macMaxError_le_log_card W hach
  have hlin : t * (α + β) ≤
      Real.logb 2 (Fintype.card X₁ : ℝ) + Real.logb 2 (Fintype.card X₂ : ℝ) := by
    have := hcards.1
    have := hcards.2.1
    linarith
  exact (le_div_iff₀ hsum).mpr hlin

/-- Nonnegativity of `macMaxErrorRayCapacity W α β` along any nonnegative nonzero ray. -/
theorem macMaxErrorRayCapacity_nonneg [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : DMC (X₁ × X₂) Y) {α β : ℝ} (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (hsum : 0 < α + β) :
    0 ≤ macMaxErrorRayCapacity W α β := by
  unfold macMaxErrorRayCapacity
  have hbdd : BddAbove { t : ℝ | 0 ≤ t ∧ IsMacMaxErrorAchievable W (t * α) (t * β) } := by
    refine ⟨(Real.logb 2 (Fintype.card X₁ : ℝ) + Real.logb 2 (Fintype.card X₂ : ℝ)) / (α + β), ?_⟩
    rintro t ⟨_ht, hach⟩
    have hcards := macMaxError_le_log_card W hach
    have hlin : t * (α + β) ≤
        Real.logb 2 (Fintype.card X₁ : ℝ) + Real.logb 2 (Fintype.card X₂ : ℝ) := by
      have := hcards.1
      have := hcards.2.1
      linarith
    exact (le_div_iff₀ hsum).mpr hlin
  exact le_csSup hbdd ⟨le_rfl, by simpa using isMacMaxErrorAchievable_zero W⟩

/-- The noiseless two-user binary product MAC `Y = (X₁, X₂)`. -/
def noiselessBoolMac : DMC (Bool × Bool) (Bool × Bool) where
  trans := fun x y => if y = x then 1 else 0
  nonneg := fun _ _ => by split_ifs <;> norm_num
  sum_one := fun x => by simp

/-- On the noiseless binary product MAC, rate pair `(1, 1)` is achievable with zero error. -/
theorem isMacMaxErrorAchievable_noiselessBoolMac :
    IsMacMaxErrorAchievable noiselessBoolMac 1 1 := by
  refine ⟨by norm_num, by norm_num, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  have hM : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (1 : ℝ)))) = 2 ^ n := by
    have hpow : (2 : ℝ) ^ ((n : ℝ) * (1 : ℝ)) = ((2 ^ n : ℕ) : ℝ) := by
      rw [mul_one, Real.rpow_natCast]
      push_cast
      rfl
    rw [hpow, Nat.floor_natCast]
    exact max_eq_right (Nat.one_le_two_pow)
  dsimp only
  rw [hM]
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  let e : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
  refine ⟨fun m => e.symm m, fun m => e.symm m,
    fun y => (e (fun i => (y i).1), e (fun i => (y i).2)), fun m₁ m₂ => ?_⟩
  have herr : macMsgPairError noiselessBoolMac n (2 ^ n) (2 ^ n)
      (fun m => e.symm m) (fun m => e.symm m)
      (fun y => (e (fun i => (y i).1), e (fun i => (y i).2))) m₁ m₂ = 0 := by
    unfold macMsgPairError
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hdec
    · have hex : ∃ i : Fin n, y i ≠ (e.symm m₁ i, e.symm m₂ i) := by
        by_contra hall
        push Not at hall
        have h1 : (fun i => (y i).1) = e.symm m₁ := funext fun i => by rw [hall i]
        have h2 : (fun i => (y i).2) = e.symm m₂ := funext fun i => by rw [hall i]
        apply hdec
        simp [h1, h2]
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [noiselessBoolMac, hi₀]
    · rfl
  rw [herr]
  exact hε.le

/-- **Exact evaluation:** the symmetric maximal-error ray capacity of the noiseless binary
    product MAC equals `1`. -/
theorem macMaxErrorRayCapacity_noiselessBoolMac :
    macMaxErrorRayCapacity noiselessBoolMac 1 1 = 1 := by
  refine le_antisymm ?_ ?_
  · have hle := macMaxErrorRayCapacity_le noiselessBoolMac
      (α := 1) (β := 1) (by norm_num) (by norm_num) (by norm_num)
    have hcard : Fintype.card Bool = 2 := by decide
    rw [hcard] at hle
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
    norm_num [hlog2] at hle
    exact hle
  · unfold macMaxErrorRayCapacity
    have hbdd : BddAbove { t : ℝ | 0 ≤ t ∧
        IsMacMaxErrorAchievable noiselessBoolMac (t * 1) (t * 1) } := by
      refine ⟨1, ?_⟩
      rintro t ⟨_ht, hach⟩
      have hcards := macMaxError_le_log_card noiselessBoolMac hach
      have h1 := hcards.1
      have hcard : Fintype.card Bool = 2 := by decide
      rw [hcard] at h1
      have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
      norm_num [hlog2] at h1
      exact h1
    exact le_csSup hbdd ⟨by norm_num, by simpa using isMacMaxErrorAchievable_noiselessBoolMac⟩

/-- Bounds for every rational DM-MAC instance quantified in `Statement`. -/
theorem instance_bounds {k₁ k₂ kY aNum aDen bNum bDen : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkY : 0 < kY)
    (hab : 0 < aNum + bNum) (haDen : 0 < aDen) (hbDen : 0 < bDen) :
    let α := (aNum : ℝ) / (aDen : ℝ)
    let β := (bNum : ℝ) / (bDen : ℝ)
    0 ≤ macMaxErrorRayCapacity (macOfWeights v hv) α β ∧
      macMaxErrorRayCapacity (macOfWeights v hv) α β ≤
        (Real.logb 2 (k₁ : ℝ) + Real.logb 2 (k₂ : ℝ)) / (α + β) := by
  intro α β
  have : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  have : Nonempty (Fin k₂) := ⟨⟨0, hk₂⟩⟩
  have : Nonempty (Fin kY) := ⟨⟨0, hkY⟩⟩
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hsum : 0 < α + β := by
    by_cases ha : 0 < aNum
    · have : 0 < α := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr haDen)
      linarith
    · have hb : 0 < bNum := by omega
      have : 0 < β := div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hbDen)
      linarith
  refine ⟨macMaxErrorRayCapacity_nonneg (macOfWeights v hv) hα hβ hsum, ?_⟩
  simpa using macMaxErrorRayCapacity_le (macOfWeights v hv) hα hβ hsum

end InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity
