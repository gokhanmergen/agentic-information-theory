import InfoTheory.Bridge.ChannelAchievability
import Mathlib.Combinatorics.Pigeonhole
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.SixInput
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.StrongConverse

/-! Erasure decoding of a block code with equal likelihood on each output fiber. -/

open scoped BigOperators Classical
open Topology

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open Problems.ZeroUndetectedErrorCapacity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The erasure decoder returns the candidate exactly when it is the unique
message with positive likelihood. -/
noncomputable def uniqueSupportDecoder (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (y : Fin n → Y) : Option (Fin M) :=
  if h : ∃! m, 0 < (W.power n).trans (enc m) y then some h.choose else none

theorem uniqueSupportDecoder_spec (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X)
    (y : Fin n → Y) (m : Fin M) :
    uniqueSupportDecoder W enc y = some m ↔
      0 < (W.power n).trans (enc m) y ∧
      ∀ m', 0 < (W.power n).trans (enc m') y → m' = m := by
  classical
  unfold uniqueSupportDecoder
  split_ifs with h
  · constructor
    · intro he
      have hm : h.choose = m := Option.some.inj he
      exact hm ▸ h.choose_spec
    · intro hm
      exact congrArg some ((hm.2 _ h.choose_spec.1))
  · constructor
    · intro he
      cases he
    · intro hm
      exact (h ⟨m, hm⟩).elim

theorem uniqueSupportDecoder_isZue (W : DMC X Y) {n M : ℕ} (enc : Fin M → Fin n → X) :
    IsZeroUndetectedErrorCode W n M enc (uniqueSupportDecoder W enc) := by
  intro m m' y hne h
  exact le_antisymm (le_of_not_gt fun hp =>
    hne ((uniqueSupportDecoder_spec W enc y m').mp h |>.2 m hp)) ((W.power n).nonneg _ _)

/-- If all positive likelihoods on an output fiber agree, changing a decoder
to unique-support decoding costs at most twice its total ordinary error. -/
theorem equalLikelihood_total_error_le_two (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M)
    (hflat : ∀ m m' y, 0 < (W.power n).trans (enc m) y →
      0 < (W.power n).trans (enc m') y → (W.power n).trans (enc m) y = (W.power n).trans (enc m') y) :
    (∑ m, zueMsgError W n M enc (uniqueSupportDecoder W enc) m) ≤
      2 * ∑ m, ∑ y, if dec y ≠ m then (W.power n).trans (enc m) y else 0 := by
  classical
  unfold zueMsgError
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun m y => if dec y ≠ m then (W.power n).trans (enc m) y else 0), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  let p (m : Fin M) := (W.power n).trans (enc m) y
  let err (m : Fin M) : ℝ := if dec y ≠ m then p m else 0
  have hnon (m) : 0 ≤ p m := (W.power n).nonneg _ _
  have hen (m) : 0 ≤ err m := by unfold err; split_ifs <;> first | exact hnon m | exact le_rfl
  let d := dec y
  change (∑ m, if uniqueSupportDecoder W enc y ≠ some m then p m else 0) ≤ 2 * ∑ m, err m
  by_cases h : (∃ m, m ≠ d ∧ 0 < p m)
  · obtain ⟨m, hm, hmp⟩ := h
    have hdiag : p d ≤ ∑ i, err i := by
      by_cases hd : 0 < p d
      · calc
          p d = p m := hflat d m y hd hmp
          _ = err m := by simp [err, show dec y ≠ m from Ne.symm hm]
          _ ≤ _ := Finset.single_le_sum (fun i _ => hen i) (Finset.mem_univ m)
      · exact (le_of_not_gt hd).trans (Finset.sum_nonneg fun i _ => hen i)
    have hall : (∑ i, p i) = p d + ∑ i, err i := by
      calc
        _ = ∑ i, ((if d = i then p d else 0) + err i) :=
          Finset.sum_congr rfl (fun i _ => by
            change p i = (if d = i then p d else 0) + if d ≠ i then p i else 0
            by_cases hi : d = i
            · simp [hi]
            · simp [hi])
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    calc
      _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | exact hnon i
      _ = p d + ∑ i, err i := hall
      _ ≤ _ := by linarith
  · push Not at h
    suffices hz : (∑ m, if uniqueSupportDecoder W enc y ≠ some m then p m else 0) = 0 by
      rw [hz]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hen i)
    apply Finset.sum_eq_zero
    intro m _
    by_cases he : m = d
    · subst m
      by_cases hd : 0 < p d
      · have hu := (uniqueSupportDecoder_spec W enc y d).mpr
          ⟨hd, fun j hj => by by_contra hn; exact not_lt_of_ge (h j hn) hj⟩
        simp [hu]
      · simp [le_antisymm (le_of_not_gt hd) (hnon d)]
    · simp [le_antisymm (h m he) (hnon m)]

/-- On a constant-weight shell of the two selected rows, all positive
likelihoods at a received word are equal. -/
theorem sixInputRestricted_equalLikelihood {n : ℕ} {x x' : Fin n → Bool} {y : Fin n → Fin 3}
    (hcard : (Finset.univ.filter (fun i => x i = true)).card =
      (Finset.univ.filter (fun i => x' i = true)).card)
    (hx : 0 < (sixInputRestricted.power n).trans x y)
    (hx' : 0 < (sixInputRestricted.power n).trans x' y) :
    (sixInputRestricted.power n).trans x y = (sixInputRestricted.power n).trans x' y := by
  classical
  let a (z : Fin 3) := if z = 0 then (49/50 : ℝ) else 1/2
  let b (z : Fin 3) := if z = 0 then (1/50 : ℝ) else 1
  let c (v : Bool) := if v = true then (1/50 : ℝ) else 1
  have hf (w : Fin n → Bool) (hw : 0 < (sixInputRestricted.power n).trans w y) :
      (sixInputRestricted.power n).trans w y * (∏ i, b (y i)) =
        (∏ i, a (y i)) * (1/50 : ℝ)^(Finset.univ.filter (fun i => w i = true)).card := by
    have hcoord (i : Fin n) : sixInputRestricted.trans (w i) (y i) * b (y i) =
        a (y i) * c (w i) := by
      have ht : sixInputRestricted.trans (w i) (y i) ≠ 0 := by
        intro hh
        apply hw.ne'
        exact Finset.prod_eq_zero (Finset.mem_univ i) hh
      unfold sixInputRestricted
      by_cases hy : y i = 0
      · cases hi : w i
        · norm_num [sixInputRestricted, sixInputChannel, hi, hy] at ht
        · norm_num [sixInputChannel, a, b, c, hi, hy]
      · cases hi : w i <;> norm_num [sixInputRestricted, sixInputChannel, a, b, c, hi, hy,
          Ne.symm hy]
    change (∏ i, sixInputRestricted.trans (w i) (y i)) * (∏ i, b (y i)) = _
    rw [← Finset.prod_mul_distrib]
    simp_rw [hcoord]
    rw [Finset.prod_mul_distrib]
    simp [c, ← Finset.prod_filter]
  apply mul_right_cancel₀ (M₀ := ℝ) (b := ∏ i, b (y i)) (Finset.prod_ne_zero_iff.mpr ?_)
  · rw [hf x hx, hf x' hx', hcard]
  · intro i hi
    unfold b
    split_ifs <;> norm_num

private theorem card_good_errors {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i)
    {δ : ℝ} (hδ : 0 < δ) (hs : (∑ i, f i) ≤ m * δ) :
    m ≤ 2 * (Finset.univ.filter fun i => f i ≤ 2 * δ).card := by
  classical
  let good := Finset.univ.filter fun i => f i ≤ 2 * δ
  let bad : Finset (Fin m) := Finset.univ \ good
  have hsum : ((bad.card : ℕ) : ℝ) * (2*δ) ≤ ∑ i ∈ bad, f i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (Finset.mem_sdiff.mp hi).2
    exact (not_le.mp (show ¬ f i ≤ 2*δ from fun h => hi' (by simp [good, h]))).le
  have hle := hsum.trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ bad) (fun i _ _ => hf i)).trans hs)
  have hc : 2 * bad.card ≤ m := by
    have hh : (2 * (bad.card : ℝ)) * δ ≤ (m : ℝ) * δ := by
      calc
        _ = (bad.card : ℝ) * (2 * δ) := by ring
        _ ≤ _ := hle
    exact_mod_cast le_of_mul_le_mul_right hh hδ
  have he : bad.card + good.card = m := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
  change m ≤ 2 * good.card
  omega

private noncomputable def ordinaryError (W : DMC X Y) {n m : ℕ}
    (enc : Fin m → Fin n → X) (dec : (Fin n → Y) → Fin m) (i : Fin m) : ℝ :=
  ∑ y, if dec y ≠ i then (W.power n).trans (enc i) y else 0

private theorem ordinaryError_nonneg (W : DMC X Y) {n m : ℕ}
    (enc : Fin m → Fin n → X) (dec : (Fin n → Y) → Fin m) (i : Fin m) :
    0 ≤ ordinaryError W enc dec i :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> first | exact (W.power n).nonneg _ _ | exact le_rfl

private noncomputable def restrictDecoder {n m k : ℕ} (e : Fin k ↪ Fin m) (hk : 0 < k)
    (dec : (Fin n → Y) → Fin m) (y : Fin n → Y) : Fin k :=
  if h : ∃ j, e j = dec y then h.choose else ⟨0,hk⟩

private theorem restricted_ordinaryError_le (W : DMC X Y) {n m k : ℕ} (e : Fin k ↪ Fin m)
    (hk : 0 < k) (enc : Fin m → Fin n → X) (dec : (Fin n → Y) → Fin m) (i : Fin k) :
    ordinaryError W (enc ∘ e) (restrictDecoder e hk dec) i ≤ ordinaryError W enc dec (e i) := by
  classical
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : dec y = e i
  · have hh : ∃ j, e j = dec y := ⟨i, hy.symm⟩
    have hd : restrictDecoder e hk dec y = i := by
      unfold restrictDecoder
      rw [dif_pos hh]
      exact e.injective (hh.choose_spec.trans hy)
    simp [hy, hd]
  · simp only [hy, ne_eq, not_false_eq_true, ite_true]
    split_ifs <;> first | exact le_rfl | exact (W.power n).nonneg _ _

private theorem zueMsgError_restrict_le (W : DMC X Y) {n m k : ℕ} (e : Fin k ↪ Fin m)
    (enc : Fin m → Fin n → X) (i : Fin k) :
    zueMsgError W n k (enc ∘ e) (uniqueSupportDecoder W (enc ∘ e)) i ≤
      zueMsgError W n m enc (uniqueSupportDecoder W enc) (e i) := by
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : uniqueSupportDecoder W enc y = some (e i)
  · obtain ⟨hi, hu⟩ := (uniqueSupportDecoder_spec W enc y (e i)).mp hy
    have hy' := (uniqueSupportDecoder_spec W (enc ∘ e) y i).mpr
      ⟨hi, fun j hj => e.injective (hu (e j) hj)⟩
    simp [hy, hy']
  · simp only [hy, ne_eq, not_false_eq_true, ite_true]
    split_ifs <;> first | exact le_rfl | exact (W.power n).nonneg _ _

private noncomputable def wordWeight {n : ℕ} (w : Fin n → Bool) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => w i = true)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (fun i => w i = true))⟩

/-- An ordinary two-row code loses only a linear factor in size under
constant-weight selection and expurgation to maximal erasure probability. -/
theorem sixInputRestricted_constantWeight_code {n m k : ℕ} (hk : 0 < k)
    (hsize : 4*(n+1)*k < m) {δ : ℝ} (hδ : 0 < δ)
    (enc : Fin m → Fin n → Bool) (dec : (Fin n → Fin 3) → Fin m)
    (herr : dmcAvgError sixInputRestricted n m enc dec ≤ δ) :
    ∃ (enc' : Fin k → Fin n → Bool) (dec' : (Fin n → Fin 3) → Option (Fin k)),
      IsZeroUndetectedErrorCode sixInputRestricted n k enc' dec' ∧
      ∀ i, zueMsgError sixInputRestricted n k enc' dec' i ≤ 8 * δ := by
  classical
  let W := sixInputRestricted
  have hm : 0 < m := (Nat.zero_le _).trans_lt hsize
  have hsum : (∑ i, ordinaryError W enc dec i) ≤ m * δ := by
    have h₀ : 0 < (m : ℝ) := by exact_mod_cast hm
    have h₁ : (∑ i, ordinaryError W enc dec i) / (m : ℝ) ≤ δ := by
      simpa [dmcAvgError, hm.ne', ordinaryError, W, div_eq_mul_inv, mul_comm] using herr
    simpa [mul_comm] using (div_le_iff₀ h₀).mp h₁
  let good := Finset.univ.filter fun i => ordinaryError W enc dec i ≤ 2 * δ
  have hgood : m ≤ 2*good.card := card_good_errors _ (ordinaryError_nonneg W enc dec) hδ hsum
  have hstart : Fintype.card (Fin (n+1)) * (2*k) < good.card := by
    rw [Fintype.card_fin]
    have he : 4*(n+1)*k = 2*((n+1)*(2*k)) := by ring
    rw [he] at hsize
    omega
  obtain ⟨weight, _, hweight⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := good) (t := Finset.univ) (f := fun i => wordWeight (enc i))
    (fun _ _ => Finset.mem_univ _) (by simpa using hstart)
  let shell := good.filter fun i => wordWeight (enc i) = weight
  let l := shell.card
  have hl : 2*k < l := hweight
  have hl₀ : 0 < l := (Nat.zero_le _).trans_lt hl
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin l)
    (s := shell) (by simp [l])
  let shellEnc := enc ∘ e
  let shellDec := restrictDecoder e hl₀ dec
  have mem_shell (i : Fin l) : e i ∈ shell := he ⟨i, rfl⟩
  have hper (i : Fin l) : ordinaryError W shellEnc shellDec i ≤ 2*δ :=
    (restricted_ordinaryError_le W e hl₀ enc dec i).trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp (mem_shell i)).1).2
  have hflat (i j : Fin l) (y : Fin n → Fin 3) :
      0 < (W.power n).trans (shellEnc i) y → 0 < (W.power n).trans (shellEnc j) y →
      (W.power n).trans (shellEnc i) y = (W.power n).trans (shellEnc j) y := by
    have hh (i : Fin l) : wordWeight (shellEnc i) = weight :=
      (Finset.mem_filter.mp (mem_shell i)).2
    exact sixInputRestricted_equalLikelihood (congrArg Fin.val ((hh i).trans (hh j).symm))
  let err (i : Fin l) := zueMsgError W n l shellEnc (uniqueSupportDecoder W shellEnc) i
  have hnon (i : Fin l) : 0 ≤ err i :=
    Finset.sum_nonneg fun y _ => by split_ifs <;> first | exact (W.power n).nonneg _ _ | exact le_rfl
  have htot : (∑ i, err i) ≤ l * (4*δ) := calc
    _ ≤ 2*∑ i, ordinaryError W shellEnc shellDec i :=
      equalLikelihood_total_error_le_two W shellEnc shellDec hflat
    _ ≤ 2 * ∑ _ : Fin l, (2*δ) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hper i) (by norm_num)
    _ = _ := by simp; ring
  let keep := Finset.univ.filter fun i => err i ≤ 2*(4*δ)
  have hkeep : l ≤ 2*keep.card := card_good_errors _ hnon (by positivity) htot
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k) (s := keep) (by simp; omega)
  refine ⟨shellEnc ∘ f, uniqueSupportDecoder W _, uniqueSupportDecoder_isZue W _, fun i => ?_⟩
  have h := (Finset.mem_filter.mp (hf ⟨i, rfl⟩)).2
  calc
    _ ≤ err (f i) := zueMsgError_restrict_le W f shellEnc i
    _ ≤ 2*(4*δ) := h
    _ = _ := by ring

private theorem shell_size_eventually {R R' : ℝ} (hR : 0 ≤ R) (hRR' : R < R') :
    ∀ᶠ n : ℕ in Filter.atTop, 4*(n+1) * max 1 ⌊(2 : ℝ)^((n : ℝ)*R)⌋₊ <
      max 1 ⌊(2 : ℝ)^((n : ℝ)*R')⌋₊ := by
  let r : ℝ := 2^(R-R')
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hRR')
  have hT : Filter.Tendsto (fun n : ℕ => 8*((n : ℝ)+1)*r^n) Filter.atTop (nhds 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hr.le hr').add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr')
    have h' := h.const_mul (8 : ℝ)
    simpa [add_mul, mul_assoc] using h'
  have h := hT.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h] with n hn
  let a : ℝ := 2^((n : ℝ)*R)
  let b : ℝ := 2^((n : ℝ)*R')
  have ha : 1 ≤ a := Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hrn : r^n = a / b := by
    unfold r a b
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hscale : 8*((n : ℝ)+1)*a < b := by
    rw [hrn, ← mul_div_assoc] at hn
    simpa only [one_mul] using (div_lt_iff₀ hb).mp hn
  have hfloor : ((max 1 ⌊a⌋₊ : ℕ) : ℝ) ≤ a := by
    push_cast
    exact max_le ha (Nat.floor_le (by linarith))
  have hsmall : (((4*(n+1)*max 1 ⌊a⌋₊ : ℕ) : ℝ) + 1) < b := by
    have hmul := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ 4*((n : ℝ)+1) by positivity)
    have hge : 1 ≤ 4*((n : ℝ)+1)*a := by
      have hh : 1 ≤ 4*((n : ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_le_mul_of_one_le_of_one_le hh ha
    push_cast at hmul ⊢
    linarith
  have hnat : 4*(n+1)*max 1 ⌊a⌋₊ + 1 ≤ ⌊b⌋₊ :=
    (Nat.le_floor_iff hb.le).mpr (by exact_mod_cast hsmall.le)
  exact (Nat.lt_of_succ_le hnat).trans_le (le_max_right _ _)

/-- The two selected rows of the six-input channel support zero-undetected-error
communication at every nonnegative rate below their Shannon capacity. -/
theorem sixInput_achievable_lt_restricted_capacity {R : ℝ} (hR : 0 ≤ R)
    (hcap : R < sixInputRestricted.capacity) :
    IsZueAchievable sixInputChannel R := by
  classical
  obtain ⟨R', hRR', hRc⟩ := exists_between hcap
  have hSc := Bridge.shannon_channel_coding_achievability sixInputRestricted R'
    (hR.trans hRR'.le) hRc
  refine ⟨hR, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hSc.2 (ε/8) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (shell_size_eventually hR hRR')
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  let m := max 1 ⌊(2 : ℝ)^((n : ℝ)*R')⌋₊
  let k := max 1 ⌊(2 : ℝ)^((n : ℝ)*R)⌋₊
  obtain ⟨enc, dec, hdec⟩ := hN₀ n ((le_max_left _ _).trans hn)
  obtain ⟨enc', dec', hZ, he⟩ := sixInputRestricted_constantWeight_code
    (k := k) (m := m) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (hN₁ n ((le_max_right _ _).trans hn)) (by positivity : 0 < ε/8) enc dec hdec
  refine ⟨fun i j => (enc' i j, 0), dec', ?_, fun i => ?_⟩
  · exact hZ
  · exact (he i).trans (by linarith)

/-- The six-input channel has the same zero-undetected-error capacity as the
ordinary capacity of the binary Z-channel. -/
theorem sixInput_zeroUndetectedErrorCapacity :
    zeroUndetectedErrorCapacity sixInputChannel = sixInputZ.capacity := by
  have hup := zeroUndetectedErrorCapacity_le_thetaCirc sixInputChannel
  rw [sixInput_thetaCirc, ← sixInputZ_capacity] at hup
  apply le_antisymm hup
  have hupper : BddAbove {R : ℝ | IsZueAchievable sixInputChannel R} := by
    obtain ⟨w, hw, hp⟩ := exists_positive_witness sixInputChannel
    exact ⟨witnessCost sixInputChannel w, fun R hR => achievable_le_witnessCost sixInputChannel hw hp hR⟩
  rw [sixInputZ_capacity, ← sixInputRestricted_capacity]
  by_contra! hn
  have hcap : 0 ≤ sixInputRestricted.capacity := Known.capacity_nonneg _
  have hzero : IsZueAchievable sixInputChannel 0 :=
    sixInput_achievable_lt_restricted_capacity le_rfl (by
      by_contra! hneg
      have heq := le_antisymm hneg hcap
      rw [sixInputRestricted_capacity] at heq
      have hpow : 0 < (50 : ℝ)^(-(1/49 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have hlog : 0 < Real.log (1 + (49/50) * (50 : ℝ)^(-(1/49 : ℝ))) :=
        Real.log_pos (by linarith)
      exact (div_pos hlog (Real.log_pos (by norm_num))).ne' heq)
  obtain ⟨R, hR, hlt⟩ := exists_between hn
  have hR0 : 0 ≤ R := (le_csSup hupper hzero).trans hR.le
  have hach := sixInput_achievable_lt_restricted_capacity hR0 hlt
  exact hR.not_ge (le_csSup hupper hach)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
