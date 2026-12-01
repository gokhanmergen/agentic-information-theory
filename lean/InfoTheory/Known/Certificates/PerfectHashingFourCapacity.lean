import InfoTheory.Problems.PerfectHashingFourCapacity
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.PerfectHashingFourCapacity`

The frozen statement is `fourHashRate < 6/19`, where `fourHashRate` is the `sInf` of all
eventual upper bounds `r` on the rates `log₂|C|/n` of nonempty 4-hash codes `C ⊆ {0,1,2,3}^n`
(a `limsup`-style definition of `R₄`).  The docstring claims `0.0495860 ≤ R₄ ≤ 6/19`.

## Certified (about exactly these objects)
* `isFourHashCode_iff_listDecodable` — **channel interpretation.**  `IsFourHashCode n C` holds
  iff every output sequence `v ∈ {0,1,2,3}^n` of Elias's `4/3` channel (input symbol `c i` can
  produce any output symbol `≠ c i`) is compatible with at most `3` codewords of `C`, i.e. `C`
  is a zero-error code for list decoding with list size `3`.
* `card_le_of_isFourHashCode` — **elementary counting bound** `3^n · |C| ≤ 3 · 4^n`, i.e.
  `|C| ≤ 3 (4/3)^n` (the `q = k = 4` case of `|C| ≤ (k-1)(q/(k-1))^n`; proof: discard the
  codewords with a chosen first symbol, then delete the first coordinate).
* `rate_le` — `log₂|C|/n ≤ log₂(4/3) + 2/n` for nonempty 4-hash `C`, `n ≥ 1`.
* `capSet_nonempty`, `capSet_bddBelow` — the `sInf` is over a nonempty set bounded below (by
  `0`), so `fourHashRate` is not a junk value.
* `fourHashRate_nonneg`, `fourHashRate_le` — `0 ≤ fourHashRate ≤ log₂(4/3)`.
* `six_nineteenths_lt_log2_four_thirds` — `6/19 < log₂(4/3)`: the elementary bound does not
  decide `Statement`.
* **Regression** (exact small values of the maximum size `M(n)`): `regression_M1` (`M(1) = 4`)
  and `regression_M2` (`M(2) = 4`).  The upper bound `M(2) ≤ 4` (`card_le_four_of_length_two`)
  uses that removing one of five symbols of `{0,1,2,3}` leaves four distinct symbols for at most
  two choices of the removed one (`card_sepOut_le`, by `decide`).  `M(2) = M(1)` shows that
  4-hash codes are not closed under concatenation, which is why the rate is a `limsup`.

## Not certified
* Every bound sharper than `log₂(4/3)`: Fredman–Komlós `3/8` (1984), Arikan `0.3512` (1994),
  Dalai–Guruswami–Radhakrishnan `6/19` (2020).
* Every positive lower bound, including the random-coding bound `(1/3) log₂(32/29)` and the
  Xing–Yuan bound `0.0495860` (2023).
* `Statement` itself (strict improvement of `6/19`), which is open.
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.PerfectHashingFourCapacity

open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

/-! ### Channel interpretation: zero-error list-of-3 codes for the `4/3` channel -/

/-- Four pairwise-distinct symbols of `Fin 4` exhaust the alphabet. -/
private lemma eq_of_four_distinct :
    ∀ a b c d s : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      s = a ∨ s = b ∨ s = c ∨ s = d := by
  decide

/-- If four symbols of `Fin 4` are not pairwise distinct, some symbol avoids all of them. -/
private lemma exists_avoid :
    ∀ a b c d : Fin 4, ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      ∃ s : Fin 4, s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ s ≠ d := by
  decide

/-- **Channel interpretation.**  `C` is a 4-hash code iff, for Elias's `4/3` channel (input
    symbol `c i` can produce every output symbol other than `c i`), every output sequence `v` is
    compatible with at most three codewords: zero-error list decoding with list size `3`. -/
theorem isFourHashCode_iff_listDecodable (n : ℕ) (C : Finset (Fin n → Fin 4)) :
    IsFourHashCode n C ↔
      ∀ v : Fin n → Fin 4, (C.filter (fun c => ∀ i, c i ≠ v i)).card ≤ 3 := by
  classical
  constructor
  · intro hC v
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx⟩ : (C.filter (fun c => ∀ i, c i ≠ v i)).Nonempty :=
      Finset.card_pos.1 (by omega)
    have h2 : 2 < ((C.filter (fun c => ∀ i, c i ≠ v i)).erase x).card := by
      have := Finset.card_erase_add_one hx
      omega
    obtain ⟨y, hy, z, hz, w, hw, hyz, hyw, hzw⟩ := Finset.two_lt_card.1 h2
    simp only [Finset.mem_erase, Finset.mem_filter] at hx hy hz hw
    obtain ⟨i, h1, h2, h3, h4, h5, h6⟩ :=
      hC x hx.1 y hy.2.1 z hz.2.1 w hw.2.1 (Ne.symm hy.1) (Ne.symm hz.1) (Ne.symm hw.1)
        hyz hyw hzw
    rcases eq_of_four_distinct _ _ _ _ (v i) h1 h2 h3 h4 h5 h6 with h | h | h | h
    · exact hx.2 i h.symm
    · exact hy.2.2 i h.symm
    · exact hz.2.2 i h.symm
    · exact hw.2.2 i h.symm
  · intro h x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
    by_contra hno
    have hno' : ∀ i : Fin n,
        ¬ (x i ≠ y i ∧ x i ≠ z i ∧ x i ≠ w i ∧ y i ≠ z i ∧ y i ≠ w i ∧ z i ≠ w i) :=
      fun i hi => hno ⟨i, hi⟩
    choose v hv using fun i => exists_avoid _ _ _ _ (hno' i)
    have hxF : x ∈ C.filter (fun c => ∀ i, c i ≠ v i) :=
      Finset.mem_filter.2 ⟨hx, fun i => (hv i).1.symm⟩
    have h2 : 2 < ((C.filter (fun c => ∀ i, c i ≠ v i)).erase x).card := by
      refine Finset.two_lt_card.2 ⟨y, ?_, z, ?_, w, ?_, hyz, hyw, hzw⟩
      · exact Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_filter.2 ⟨hy, fun i => (hv i).2.1.symm⟩⟩
      · exact Finset.mem_erase.2
          ⟨Ne.symm hxz, Finset.mem_filter.2 ⟨hz, fun i => (hv i).2.2.1.symm⟩⟩
      · exact Finset.mem_erase.2
          ⟨Ne.symm hxw, Finset.mem_filter.2 ⟨hw, fun i => (hv i).2.2.2.symm⟩⟩
    have := Finset.card_erase_add_one hxF
    have := h v
    omega

/-! ### The elementary counting bound `|C| ≤ 3 (4/3)^n` -/

private lemma not_sep_avoiding (a x y z w : Fin 4) (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a)
    (hw : w ≠ a) : ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rcases eq_of_four_distinct x y z w a h1 h2 h3 h4 h5 h6 with h | h | h | h
  exacts [hx h.symm, hy h.symm, hz h.symm, hw h.symm]

/-- Codewords whose first symbol avoids `a`. -/
private def avoid {n : ℕ} (C : Finset (Fin (n + 1) → Fin 4)) (a : Fin 4) :
    Finset (Fin (n + 1) → Fin 4) :=
  C.filter (fun x => x 0 ≠ a)

/-- In `avoid C a`, no four distinct codewords are separated at coordinate `0` (only three
symbols are available there), so any separating coordinate is a successor. -/
private lemma sep_succ {n : ℕ} {C : Finset (Fin (n + 1) → Fin 4)}
    (hC : IsFourHashCode (n + 1) C) {a : Fin 4} {x y z w : Fin (n + 1) → Fin 4}
    (hx : x ∈ avoid C a) (hy : y ∈ avoid C a) (hz : z ∈ avoid C a) (hw : w ∈ avoid C a)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ j : Fin n, x j.succ ≠ y j.succ ∧ x j.succ ≠ z j.succ ∧ x j.succ ≠ w j.succ ∧
      y j.succ ≠ z j.succ ∧ y j.succ ≠ w j.succ ∧ z j.succ ≠ w j.succ := by
  simp only [avoid, Finset.mem_filter] at hx hy hz hw
  obtain ⟨i, hi⟩ := hC x hx.1 y hy.1 z hz.1 w hw.1 hxy hxz hxw hyz hyw hzw
  cases i using Fin.cases with
  | zero => exact absurd hi (not_sep_avoiding a _ _ _ _ hx.2 hy.2 hz.2 hw.2)
  | succ j => exact ⟨j, hi⟩

/-- Each `avoid C a` has at most `3 (4/3)^n` words, given the bound in length `n`. -/
private lemma avoid_bound {n : ℕ}
    (ih : ∀ C : Finset (Fin n → Fin 4), IsFourHashCode n C → 3 ^ n * C.card ≤ 3 * 4 ^ n)
    {C : Finset (Fin (n + 1) → Fin 4)} (hC : IsFourHashCode (n + 1) C) (a : Fin 4) :
    3 ^ n * (avoid C a).card ≤ 3 * 4 ^ n := by
  classical
  by_cases hsmall : (avoid C a).card ≤ 3
  · calc 3 ^ n * (avoid C a).card ≤ 3 ^ n * 3 := Nat.mul_le_mul_left _ hsmall
      _ ≤ 4 ^ n * 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) n)
      _ = 3 * 4 ^ n := mul_comm _ _
  push Not at hsmall
  have hinj : Set.InjOn (fun x : Fin (n + 1) → Fin 4 => Fin.tail x) (avoid C a : Set _) := by
    intro x hx y hy hxy
    by_contra hne
    have hcard : 1 < (((avoid C a).erase x).erase y).card := by
      have h1 := Finset.card_erase_of_mem (Finset.mem_coe.1 hx)
      have h2 : ((avoid C a).erase x).card - 1 ≤ (((avoid C a).erase x).erase y).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.1 hcard
    simp only [Finset.mem_erase] at hz hw
    obtain ⟨hzy, hzx, hz⟩ := hz
    obtain ⟨hwy, hwx, hw⟩ := hw
    obtain ⟨j, hj, -, -, -, -, -⟩ := sep_succ hC (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hy) hz hw
      hne (Ne.symm hzx) (Ne.symm hwx) (Ne.symm hzy) (Ne.symm hwy) hzw
    exact hj (congrFun hxy j)
  have himg : IsFourHashCode n ((avoid C a).image Fin.tail) := by
    intro x' hx' y' hy' z' hz' w' hw' hxy hxz hxw hyz hyw hzw
    simp only [Finset.mem_image] at hx' hy' hz' hw'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨y, hy, rfl⟩ := hy'
    obtain ⟨z, hz, rfl⟩ := hz'
    obtain ⟨w, hw, rfl⟩ := hw'
    have hxy' : x ≠ y := by rintro rfl; exact hxy rfl
    have hxz' : x ≠ z := by rintro rfl; exact hxz rfl
    have hxw' : x ≠ w := by rintro rfl; exact hxw rfl
    have hyz' : y ≠ z := by rintro rfl; exact hyz rfl
    have hyw' : y ≠ w := by rintro rfl; exact hyw rfl
    have hzw' : z ≠ w := by rintro rfl; exact hzw rfl
    exact sep_succ hC hx hy hz hw hxy' hxz' hxw' hyz' hyw' hzw'
  have := ih _ himg
  rwa [Finset.card_image_of_injOn hinj] at this

/-- **Elementary counting bound** for 4-hash codes: `3^n · |C| ≤ 3 · 4^n`. -/
theorem card_le_of_isFourHashCode :
    ∀ (n : ℕ) (C : Finset (Fin n → Fin 4)), IsFourHashCode n C → 3 ^ n * C.card ≤ 3 * 4 ^ n
  | 0, C, _ => by
    have : C.card ≤ 1 := by
      have := Finset.card_le_univ C
      simpa using this
    simp only [pow_zero, one_mul, mul_one]
    omega
  | n + 1, C, hC => by
    classical
    have ih := card_le_of_isFourHashCode n
    -- `∑_a |avoid C a| = 3 |C|`
    have hsum : ∑ a : Fin 4, (avoid C a).card = 3 * C.card := by
      have hfib : ∑ a : Fin 4, (C.filter (fun x => x 0 = a)).card = C.card :=
        (Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (x 0))).symm
      have hsplit : ∀ a : Fin 4, (avoid C a).card + (C.filter (fun x => x 0 = a)).card
          = C.card := by
        intro a
        rw [avoid, add_comm]
        exact Finset.card_filter_add_card_filter_not _
      have h4 := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin 4)))
        (f := fun a => (avoid C a).card) (g := fun a => (C.filter (fun x => x 0 = a)).card)
      simp only [hsplit, hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at h4
      omega
    have hb := fun a => avoid_bound ih hC a
    calc 3 ^ (n + 1) * C.card = 3 ^ n * (3 * C.card) := by ring
      _ = ∑ a : Fin 4, 3 ^ n * (avoid C a).card := by rw [← hsum, Finset.mul_sum]
      _ ≤ ∑ _a : Fin 4, 3 * 4 ^ n := Finset.sum_le_sum fun a _ => hb a
      _ = 3 * 4 ^ (n + 1) := by simp [Finset.sum_const]; ring

private lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

/-- Rate bound: `log₂|C|/n ≤ log₂(4/3) + 2/n` for nonempty 4-hash `C`, `n ≥ 1`. -/
theorem rate_le {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → Fin 4)} (hne : C.Nonempty)
    (hC : IsFourHashCode n C) :
    log2 (C.card : ℝ) / n ≤ log2 ((4 : ℝ) / 3) + 2 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCpos : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hb : (C.card : ℝ) ≤ 2 ^ 2 * ((4 : ℝ) / 3) ^ n := by
    have h := card_le_of_isFourHashCode n C hC
    have h' : (3 : ℝ) ^ n * C.card ≤ 3 * 4 ^ n := by exact_mod_cast h
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ h3, mul_comm]
    nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) n]
  have hl := log2_le_log2 hCpos hb
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : log2 (2 ^ 2 * ((4 : ℝ) / 3) ^ n) = 2 + n * log2 ((4 : ℝ) / 3) := by
    simp only [log2]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, add_div,
      mul_div_assoc, mul_div_assoc, div_self hL.ne']
    push_cast
    ring
  rw [e] at hl
  rw [div_le_iff₀ hnR, add_mul, div_mul_cancel₀ _ hnR.ne']
  linarith

/-- The set whose `sInf` defines `fourHashRate`. -/
abbrev capSet : Set ℝ :=
  { r : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∀ C : Finset (Fin n → Fin 4), C.Nonempty → IsFourHashCode n C →
      log2 (C.card : ℝ) / (n : ℝ) ≤ r }

/-- `log₂(4/3) + ε` is an eventual rate bound for every `ε > 0`. -/
theorem add_mem_capSet {ε : ℝ} (hε : 0 < ε) : log2 ((4 : ℝ) / 3) + ε ∈ capSet := by
  refine ⟨⌈2 / ε⌉₊ + 1, Nat.succ_pos _, fun n hn C hne hC => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  refine (rate_le hn0 hne hC).trans (add_le_add_right ?_ _)
  have h1 : 2 / ε < n := by
    have := Nat.le_ceil (2 / ε)
    have h2 : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  rw [div_lt_iff₀ hε] at h1
  rw [div_le_iff₀ hnR]
  linarith

theorem capSet_nonempty : capSet.Nonempty := ⟨_, add_mem_capSet one_pos⟩

/-- Every element of the set is `≥ 0` (test against a one-word code). -/
theorem nonneg_of_mem_capSet {r : ℝ} (hr : r ∈ capSet) : 0 ≤ r := by
  obtain ⟨N, hN, h⟩ := hr
  have := h N le_rfl {fun _ => 0} (Finset.singleton_nonempty _) (by
    intro x hx y hy _ _ _ _ hxy _ _ _ _ _
    simp only [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy)
  simpa [log2] using this

theorem capSet_bddBelow : BddBelow capSet := ⟨0, fun _ hr => nonneg_of_mem_capSet hr⟩

/-- `0 ≤ fourHashRate`. -/
theorem fourHashRate_nonneg : 0 ≤ fourHashRate :=
  le_csInf capSet_nonempty fun _ hr => nonneg_of_mem_capSet hr

/-- **Elementary upper bound**: `fourHashRate ≤ log₂(4/3)`. -/
theorem fourHashRate_le : fourHashRate ≤ log2 ((4 : ℝ) / 3) :=
  le_of_forall_pos_le_add fun _ hε => csInf_le capSet_bddBelow (add_mem_capSet hε)

/-- Summary: `0 ≤ fourHashRate ≤ log₂(4/3)`. -/
theorem known_bounds : 0 ≤ fourHashRate ∧ fourHashRate ≤ log2 ((4 : ℝ) / 3) :=
  ⟨fourHashRate_nonneg, fourHashRate_le⟩

/-- `6/19 < log₂(4/3)`: the elementary bound alone does not settle `Statement`. -/
theorem six_nineteenths_lt_log2_four_thirds : (6 : ℝ) / 19 < log2 ((4 : ℝ) / 3) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : Real.log ((2 : ℝ) ^ 6) < Real.log (((4 : ℝ) / 3) ^ 19) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  simp only [log2]
  rw [div_lt_div_iff₀ (by norm_num) hL]
  push_cast at hpow
  linarith

/-! ### Regression: `M(1) = 4` and `M(2) = 4` -/

/-- Decidability of `IsFourHashCode` (built in stages to keep instance search shallow). -/
@[instance_reducible] def decIsFourHashCode (n : ℕ) (C : Finset (Fin n → Fin 4)) :
    Decidable (IsFourHashCode n C) := by
  unfold IsFourHashCode
  have : ∀ x y z w : Fin n → Fin 4, Decidable
      (∃ i : Fin n, x i ≠ y i ∧ x i ≠ z i ∧ x i ≠ w i ∧ y i ≠ z i ∧ y i ≠ w i ∧ z i ≠ w i) :=
    fun x y z w => inferInstance
  have : ∀ x y z w : Fin n → Fin 4, Decidable (x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      ∃ i : Fin n, x i ≠ y i ∧ x i ≠ z i ∧ x i ≠ w i ∧ y i ≠ z i ∧ y i ≠ w i ∧ z i ≠ w i) :=
    fun x y z w => inferInstance
  have : ∀ x y z : Fin n → Fin 4, Decidable (∀ w ∈ C,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      ∃ i : Fin n, x i ≠ y i ∧ x i ≠ z i ∧ x i ≠ w i ∧ y i ≠ z i ∧ y i ≠ w i ∧ z i ≠ w i) :=
    fun x y z => inferInstance
  have : ∀ x y : Fin n → Fin 4, Decidable (∀ z ∈ C, ∀ w ∈ C,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      ∃ i : Fin n, x i ≠ y i ∧ x i ≠ z i ∧ x i ≠ w i ∧ y i ≠ z i ∧ y i ≠ w i ∧ z i ≠ w i) :=
    fun x y => inferInstance
  have : ∀ x : Fin n → Fin 4, Decidable (∀ y ∈ C, ∀ z ∈ C, ∀ w ∈ C,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      ∃ i : Fin n, x i ≠ y i ∧ x i ≠ z i ∧ x i ≠ w i ∧ y i ≠ z i ∧ y i ≠ w i ∧ z i ≠ w i) :=
    fun x => inferInstance
  infer_instance

attribute [local instance] decIsFourHashCode

/-- **Regression**: `M(1) = 4` (the four symbols form a 4-hash code of length `1`). -/
theorem regression_M1 :
    (∃ C : Finset (Fin 1 → Fin 4), IsFourHashCode 1 C ∧ C.card = 4) ∧
      ∀ C : Finset (Fin 1 → Fin 4), IsFourHashCode 1 C → C.card ≤ 4 := by
  refine ⟨⟨{![0], ![1], ![2], ![3]}, by decide, by decide⟩, fun C hC => ?_⟩
  have := card_le_of_isFourHashCode 1 C hC
  omega

/-- The four symbols left after removing index `k` from `h : Fin 5 → Fin 4` are pairwise
    distinct. -/
private def SepOut (h : Fin 5 → Fin 4) (k : Fin 5) : Prop :=
  h (k.succAbove 0) ≠ h (k.succAbove 1) ∧ h (k.succAbove 0) ≠ h (k.succAbove 2) ∧
    h (k.succAbove 0) ≠ h (k.succAbove 3) ∧ h (k.succAbove 1) ≠ h (k.succAbove 2) ∧
    h (k.succAbove 1) ≠ h (k.succAbove 3) ∧ h (k.succAbove 2) ≠ h (k.succAbove 3)

private instance (h : Fin 5 → Fin 4) : DecidablePred (SepOut h) := by
  unfold SepOut; infer_instance

private lemma card_sepOut_le_aux : ∀ a b c d e : Fin 4,
    (Finset.univ.filter (SepOut ![a, b, c, d, e])).card ≤ 2 := by
  decide

/-- Among five symbols of `Fin 4`, removing one leaves four pairwise-distinct symbols for at
    most two choices of the removed index. -/
private lemma card_sepOut_le (h : Fin 5 → Fin 4) :
    (Finset.univ.filter (SepOut h)).card ≤ 2 := by
  have e : h = ![h 0, h 1, h 2, h 3, h 4] := by
    funext i; fin_cases i <;> rfl
  rw [e]
  exact card_sepOut_le_aux _ _ _ _ _

/-- **`M(2) ≤ 4`**: no five words of `{0,1,2,3}^2` form a 4-hash code.  Each of the five
    4-subsets must be separated by one of the two coordinates, but each coordinate separates at
    most two of them. -/
theorem card_le_four_of_length_two (C : Finset (Fin 2 → Fin 4)) (hC : IsFourHashCode 2 C) :
    C.card ≤ 4 := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hSC, hS⟩ := Finset.exists_subset_card_eq (show 5 ≤ C.card by omega)
  let e : Fin 5 → (Fin 2 → Fin 4) := fun k => (S.equivFin.symm (Fin.cast hS.symm k)).1
  have he_mem : ∀ k, e k ∈ C := fun k => hSC (S.equivFin.symm (Fin.cast hS.symm k)).2
  have he_inj : Function.Injective e := by
    intro a b hab
    have h1 := S.equivFin.symm.injective (Subtype.val_injective hab)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hcover : ∀ k : Fin 5, SepOut (fun j => e j 0) k ∨ SepOut (fun j => e j 1) k := by
    intro k
    have hd : ∀ m m' : Fin 4, m ≠ m' → e (k.succAbove m) ≠ e (k.succAbove m') :=
      fun m m' hmm' => he_inj.ne (Fin.succAbove_right_injective.ne hmm')
    obtain ⟨i, hi⟩ := hC _ (he_mem _) _ (he_mem _) _ (he_mem _) _ (he_mem _)
      (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide))
      (hd 1 3 (by decide)) (hd 2 3 (by decide))
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆
      Finset.univ.filter (SepOut (fun j => e j 0)) ∪
        Finset.univ.filter (SepOut (fun j => e j 1)) := by
    intro k _
    rcases hcover k with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := (Finset.card_union_le _ _).trans
    (add_le_add (card_sepOut_le (fun j => e j 0)) (card_sepOut_le (fun j => e j 1)))
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **Regression**: `M(2) = 4`, e.g. `{00, 11, 22, 33}`; no 4-hash code of length `2` has five
    words. -/
theorem regression_M2 :
    (∃ C : Finset (Fin 2 → Fin 4), IsFourHashCode 2 C ∧ C.card = 4) ∧
      ∀ C : Finset (Fin 2 → Fin 4), IsFourHashCode 2 C → C.card ≤ 4 :=
  ⟨⟨{![0, 0], ![1, 1], ![2, 2], ![3, 3]}, by decide, by decide⟩, card_le_four_of_length_two⟩

end InfoTheory.Known.Certificates.PerfectHashingFourCapacity
