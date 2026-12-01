import InfoTheory.Problems.MultiReceiverWiretapChannel
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.MultiReceiverWiretapChannel`

The frozen statement asks whether the common secrecy capacity `C_s(W) = mrWiretapCapacity W`
of a three-receiver discrete memoryless wiretap channel `p(y₁, y₂, z | x)` (two legitimate
receivers `Y₁, Y₂` and one eavesdropper `Z`) is algorithmically computable from rational
transition weights `v`.

## Certified (about exactly these objects)
* `mutualInfo_of_subsingleton_left` — for any joint distribution on `α × β` where `α` is a
  nonempty subsingleton (in particular `Fin 1`), `I(A; B) = 0`.
* `isMRWTAchievable_zero` — secrecy rate `R = 0` is always achievable (when `X` is nonempty)
  with zero decoding error and zero eavesdropper leakage.
* `mrwtSuccess_le` — elementary counting converse at legitimate receiver 1: any `(n, M)`
  stochastic wiretap code has joint success probability `1 - P_e ≤ |Y₁|ⁿ / M`.
* `le_log2_card_of_isMRWTAchievable`, `mrWiretapCapacity_nonneg`, `mrWiretapCapacity_le` —
  hence every achievable secrecy rate satisfies `R ≤ log₂ |Y₁|`, and
  `0 ≤ C_s(W) ≤ log₂ |Y₁|` (certifying `mrWiretapCapacity` is a genuine supremum).
* `instance_bounds` — `0 ≤ C_s(mrwtOfWeights v hv) ≤ log₂ kY₁` for every rational instance
  quantified in `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.MultiReceiverWiretapChannel

open InfoTheory InfoTheory.Problems.MultiReceiverWiretapChannel

private lemma log2_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : log2 a ≤ log2 b := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

/-- Mutual information vanishes whenever the left alphabet is a nonempty subsingleton. -/
theorem mutualInfo_of_subsingleton_left {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Subsingleton α] (P : ProbDist (α × β)) :
    mutualInfo P = 0 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hfst_pmf : P.fst.pmf a₀ = 1 := by
    have hsum : ∑ a : α, P.fst.pmf a = P.fst.pmf a₀ := by
      rw [Fintype.sum_subsingleton _ a₀]
    rw [← hsum, P.fst.sum_one]
  have hHfst : shannonEntropy P.fst = 0 := by
    unfold shannonEntropy
    rw [Fintype.sum_subsingleton _ a₀, hfst_pmf]
    unfold negPLogP log2
    simp
  have hHjoint : shannonEntropy P = shannonEntropy P.snd := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ a₀]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    dsimp [ProbDist.snd]
    rw [Fintype.sum_subsingleton _ a₀]
  unfold mutualInfo
  linarith

variable {X Y₁ Y₂ Z : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z]

/-- Secrecy rate `R = 0` is always achievable whenever `X` is nonempty. -/
theorem isMRWTAchievable_zero [Nonempty X] (W : MRWiretapChannel X Y₁ Y₂ Z) :
    IsMRWTAchievable W 0 := by
  classical
  refine ⟨le_rfl, fun ε hε => ⟨1, le_rfl, fun n _ => ?_⟩⟩
  dsimp only
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * 0)))
  have hM : M = 1 := by
    dsimp [M]; rw [mul_zero, Real.rpow_zero, Nat.floor_one]; rfl
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
  have : Subsingleton (Fin M) := ⟨fun a b => Fin.ext (by omega)⟩
  let x₀ : Fin n → X := fun _ => Classical.arbitrary X
  let δx₀ : ProbDist (Fin n → X) :=
    { pmf := fun x => if x = x₀ then 1 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      sum_one := by simp }
  let enc0 : Fin M → ProbDist (Fin n → X) := fun _ => δx₀
  let dec10 : (Fin n → Y₁) → Fin M := fun _ => ⟨0, hMpos⟩
  let dec20 : (Fin n → Y₂) → Fin M := fun _ => ⟨0, hMpos⟩
  refine ⟨enc0, dec10, dec20, ?_, ?_⟩
  · have herr : mrwtAvgError W hMpos enc0 dec10 dec20 = 0 := by
      unfold mrwtAvgError
      refine Finset.sum_eq_zero fun my _ => ?_
      have h1 : dec10 (fun i => (my.2 i).1) = my.1 := Subsingleton.elim _ _
      have h2 : dec20 (fun i => (my.2 i).2.1) = my.1 := Subsingleton.elim _ _
      simp [h1, h2]
    rw [herr]
    exact hε.le
  · have hleak : mrwtLeakage W hMpos enc0 = 0 := by
      unfold mrwtLeakage
      rw [mutualInfo_of_subsingleton_left, mul_zero]
    rw [hleak]
    exact hε.le

/-- **Elementary counting converse at receiver 1.** For any `(n, M)` stochastic wiretap code with
    `M > 0`, the joint decoding success probability `1 - P_e` is at most `|Y₁|ⁿ / M`. -/
theorem mrwtSuccess_le (W : MRWiretapChannel X Y₁ Y₂ Z) {n M : ℕ} (hM : 0 < M)
    (enc : Fin M → ProbDist (Fin n → X))
    (dec₁ : (Fin n → Y₁) → Fin M) (dec₂ : (Fin n → Y₂) → Fin M) :
    1 - mrwtAvgError W hM enc dec₁ dec₂ ≤ (Fintype.card Y₁ : ℝ) ^ n / (M : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcompl : 1 - mrwtAvgError W hM enc dec₁ dec₂ =
      ∑ my : Fin M × (Fin n → Y₁ × Y₂ × Z),
        if dec₁ (fun i => (my.2 i).1) = my.1 ∧ dec₂ (fun i => (my.2 i).2.1) = my.1
        then (mrwtJoint W hM enc).pmf my else 0 := by
    unfold mrwtAvgError
    rw [← (mrwtJoint W hM enc).sum_one, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun my _ => ?_
    by_cases h1 : dec₁ (fun i => (my.2 i).1) = my.1 <;>
      by_cases h2 : dec₂ (fun i => (my.2 i).2.1) = my.1 <;> simp [h1, h2]
  have hle1 : 1 - mrwtAvgError W hM enc dec₁ dec₂ ≤
      ∑ my : Fin M × (Fin n → Y₁ × Y₂ × Z),
        if dec₁ (fun i => (my.2 i).1) = my.1 then (mrwtJoint W hM enc).pmf my else 0 := by
    rw [hcompl]
    refine Finset.sum_le_sum fun my _ => ?_
    by_cases h1 : dec₁ (fun i => (my.2 i).1) = my.1 <;>
      by_cases h2 : dec₂ (fun i => (my.2 i).2.1) = my.1
    · simp [h1, h2]
    · simp [h1, h2, (mrwtJoint W hM enc).nonneg my]
    · simp [h1, h2]
    · simp [h1, h2]
  let q : Fin M → (Fin n → Y₁ × Y₂ × Z) → ℝ :=
    fun m y => ∑ x : Fin n → X, (enc m).pmf x * (W.power n).trans x y
  have hq_nonneg : ∀ m y, 0 ≤ q m y := fun m y =>
    Finset.sum_nonneg fun x _ => mul_nonneg ((enc m).nonneg x) ((W.power n).nonneg x y)
  have hq_sum_one : ∀ m, ∑ y : Fin n → Y₁ × Y₂ × Z, q m y = 1 := by
    intro m
    dsimp [q]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (W.power n).sum_one, mul_one, (enc m).sum_one]
  let proj₁ : (Fin n → Y₁ × Y₂ × Z) → (Fin n → Y₁) := fun y i => (y i).1
  have hsum_eq :
      (∑ my : Fin M × (Fin n → Y₁ × Y₂ × Z),
        if dec₁ (fun i => (my.2 i).1) = my.1 then (mrwtJoint W hM enc).pmf my else 0) =
      ((1 : ℝ) / (M : ℝ)) *
        ∑ y : Fin n → Y₁ × Y₂ × Z, q (dec₁ (proj₁ y)) y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcollapse : ∀ y : Fin n → Y₁ × Y₂ × Z,
        (∑ m : Fin M, if dec₁ (fun i => (y i).1) = m then (mrwtJoint W hM enc).pmf (m, y) else 0) =
        ((1 : ℝ) / (M : ℝ)) * q (dec₁ (proj₁ y)) y := by
      intro y
      rw [Finset.sum_ite_eq Finset.univ (dec₁ (fun i => (y i).1))]
      simp only [Finset.mem_univ, ↓reduceIte]
      rfl
    simp_rw [hcollapse, ← Finset.mul_sum]
  have hsum_le :
      (∑ y : Fin n → Y₁ × Y₂ × Z, q (dec₁ (proj₁ y)) y) ≤
      (Fintype.card Y₁ : ℝ) ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj₁) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc (∑ y₁ : Fin n → Y₁,
            ∑ y ∈ Finset.univ.filter (fun y => proj₁ y = y₁), q (dec₁ (proj₁ y)) y)
        = ∑ y₁ : Fin n → Y₁,
            ∑ y ∈ Finset.univ.filter (fun y => proj₁ y = y₁), q (dec₁ y₁) y := by
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2]
      _ ≤ ∑ y₁ : Fin n → Y₁, ∑ y : Fin n → Y₁ × Y₂ × Z, q (dec₁ y₁) y :=
          Finset.sum_le_sum fun y₁ _ =>
            Finset.sum_le_univ_sum_of_nonneg (fun y => hq_nonneg (dec₁ y₁) y)
      _ = ∑ _y₁ : Fin n → Y₁, (1 : ℝ) :=
          Finset.sum_congr rfl fun y₁ _ => hq_sum_one (dec₁ y₁)
      _ = (Fintype.card Y₁ : ℝ) ^ n := by simp
  calc 1 - mrwtAvgError W hM enc dec₁ dec₂
      ≤ ((1 : ℝ) / (M : ℝ)) * ∑ y : Fin n → Y₁ × Y₂ × Z, q (dec₁ (proj₁ y)) y := by
        rw [← hsum_eq]; exact hle1
    _ ≤ ((1 : ℝ) / (M : ℝ)) * (Fintype.card Y₁ : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (Fintype.card Y₁ : ℝ) ^ n / (M : ℝ) := by ring

/-- Every achievable secrecy rate satisfies `R ≤ log₂ |Y₁|`. -/
theorem le_log2_card_of_isMRWTAchievable [Nonempty Y₁] (W : MRWiretapChannel X Y₁ Y₂ Z)
    {R : ℝ} (h : IsMRWTAchievable W R) :
    R ≤ log2 (Fintype.card Y₁ : ℝ) := by
  rcases h with ⟨hR, hach⟩
  rcases hach (1 / 2) (by norm_num) with ⟨N, hN1, hN⟩
  have hforn : ∀ n : ℕ, N ≤ n →
      (n : ℝ) * R - 2 ≤ (n : ℝ) * log2 (Fintype.card Y₁ : ℝ) := by
    intro n hn
    set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
    have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    rcases hN n hn with ⟨enc, dec₁, dec₂, herr, _⟩
    have hsucc := mrwtSuccess_le W hMpos enc dec₁ dec₂
    have hhalf : (1 / 2 : ℝ) ≤ (Fintype.card Y₁ : ℝ) ^ n / (M : ℝ) := by linarith
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
    have hM_le : (M : ℝ) ≤ 2 * (Fintype.card Y₁ : ℝ) ^ n := by
      have := (le_div_iff₀ hMposR).mp hhalf
      linarith
    have hMge : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M : ℝ) := by
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2
      · linarith
      · linarith
    have hineq : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 4 * (Fintype.card Y₁ : ℝ) ^ n := by linarith
    have hcardpos : (0 : ℝ) < (Fintype.card Y₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hlog := log2_mono (by positivity) hineq
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hlhs : log2 ((2 : ℝ) ^ ((n : ℝ) * R)) = (n : ℝ) * R := by
      unfold log2
      rw [Real.log_rpow (by norm_num)]
      field_simp
    have hlog4 : log2 4 = 2 := by
      unfold log2
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      field_simp
    have hrhs : log2 (4 * (Fintype.card Y₁ : ℝ) ^ n) =
        2 + (n : ℝ) * log2 (Fintype.card Y₁ : ℝ) := by
      unfold log2 at hlog4 ⊢
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_div, mul_div_assoc]
      linarith
    rw [hlhs, hrhs] at hlog
    linarith
  by_contra hgt
  push Not at hgt
  set δ := R - log2 (Fintype.card Y₁ : ℝ)
  have hδpos : 0 < δ := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  set n := max N m
  have h1 := hforn n (le_max_left _ _)
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N m
  have h2lt : 2 < (n : ℝ) * δ := by
    have : 2 / δ < (n : ℝ) := lt_of_lt_of_le hm hmn
    exact (div_lt_iff₀ hδpos).mp this
  linarith

theorem mrWiretapCapacity_nonneg [Nonempty X] [Nonempty Y₁]
    (W : MRWiretapChannel X Y₁ Y₂ Z) :
    0 ≤ mrWiretapCapacity W := by
  have hbdd : BddAbove { R : ℝ | IsMRWTAchievable W R } :=
    ⟨log2 (Fintype.card Y₁ : ℝ), fun _ hR => le_log2_card_of_isMRWTAchievable W hR⟩
  exact le_csSup hbdd (isMRWTAchievable_zero W)

theorem mrWiretapCapacity_le [Nonempty X] [Nonempty Y₁]
    (W : MRWiretapChannel X Y₁ Y₂ Z) :
    mrWiretapCapacity W ≤ log2 (Fintype.card Y₁ : ℝ) := by
  have hne : ({ R : ℝ | IsMRWTAchievable W R }).Nonempty :=
    ⟨0, isMRWTAchievable_zero W⟩
  exact csSup_le hne fun _ hR => le_log2_card_of_isMRWTAchievable W hR

/-- Bounds for every rational three-receiver wiretap channel instance quantified in `Statement`. -/
theorem instance_bounds {kX kY₁ kY₂ kZ : ℕ}
    (v : Fin kX → Fin kY₁ → Fin kY₂ → Fin kZ → ℕ)
    (hv : ∀ x, 0 < ∑ y₁, ∑ y₂, ∑ z, v x y₁ y₂ z) (hkX : 0 < kX) :
    0 ≤ mrWiretapCapacity (mrwtOfWeights v hv) ∧
      mrWiretapCapacity (mrwtOfWeights v hv) ≤ log2 (kY₁ : ℝ) := by
  have : Nonempty (Fin kX) := ⟨⟨0, hkX⟩⟩
  have hkY₁ : 0 < kY₁ := by
    have := hv ⟨0, hkX⟩
    rcases Nat.eq_zero_or_pos kY₁ with h | h
    · subst h; simp at this
    · exact h
  have : Nonempty (Fin kY₁) := ⟨⟨0, hkY₁⟩⟩
  refine ⟨mrWiretapCapacity_nonneg _, ?_⟩
  simpa using mrWiretapCapacity_le (mrwtOfWeights v hv)

end InfoTheory.Known.Certificates.MultiReceiverWiretapChannel
