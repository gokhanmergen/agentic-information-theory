import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.IndexedAchievability
import Mathlib.Data.Nat.Choose.Sum

/-!
# Indexed outer coding at the logarithmic strand length

A finite Gilbert–Varshamov volume estimate suffices because the payload
alphabet grows exponentially in the strand length.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Problems.DnaStorageUnorderedChannel

/-- Maximal-error ordered deletion coding at rate `r`, allowing any smaller
positive message count at sufficiently large lengths. -/
def OrderedDeletionRate (d r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ K : ℕ, 0 < K →
    (K : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * r) →
    ∃ (enc : Fin K → Fin L → Bool) (dec : Trace L → Fin K), ∀ i,
      (∑ y, if dec y ≠ i then deletionProb d (List.ofFn (enc i)) (traceList y) else 0) ≤ ε

/-- A crude but rate-sufficient bound for the outer Hamming ball. -/
theorem outer_ball_volume_le (M q s : ℕ) (hq : 0 < q) :
    (∑ j ∈ Finset.range (s + 1), M.choose j * (q - 1) ^ j) ≤ 2 ^ M * q ^ s := by
  calc
    _ ≤ ∑ j ∈ Finset.range (s + 1), M.choose j * q ^ s := by
      refine Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ?_
      exact (Nat.pow_le_pow_left (Nat.sub_le q 1) j).trans
        (Nat.pow_le_pow_right hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    _ = (∑ j ∈ Finset.range (s + 1), M.choose j) * q ^ s := by rw [Finset.sum_mul]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [← Nat.sum_range_choose]
      by_cases hs : s ≤ M
      · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      · apply le_of_eq
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj
        exact Nat.choose_eq_zero_of_lt (by
          have hj' : ¬ j < M + 1 := fun h => hj (Finset.mem_range.mpr h)
          omega)

/-- The frozen logarithmic strand length exceeds any fixed length eventually. -/
theorem strandLength_eventually_ge {β : ℝ} (hβ : 1 ≤ β) (a : ℕ) :
    ∀ M : ℕ, 2 ^ a ≤ M → a ≤ Nat.floor (β * log2 (M : ℝ)) := by
  intro M hM
  have hlog : (a : ℝ) ≤ log2 (M : ℝ) := by
    unfold log2
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hM)
  apply Nat.le_floor
  exact hlog.trans (le_mul_of_one_le_left (Nat.cast_nonneg a |>.trans hlog) hβ)

private theorem two_rpow_log2_eq {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ log2 x = x := by
  rw [Real.rpow_def_of_pos (by norm_num), log2]
  rw [mul_comm, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hx]

set_option maxHeartbeats 800000 in
/-- A maximal-error ordered deletion code can be turned into a shuffled
code below the ordered rate minus the indexing cost. -/
theorem shuffled_achievable_of_ordered {d β r R : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (hβ : 1 < β) (hR : 0 ≤ R) (hr : R < r - 1 / β) (hordered : OrderedDeletionRate d r) :
    IsShuffledDeletionAchievable d β R := by
  classical
  let r₀ := (R + (r - 1 / β)) / 2
  have hr₀ : R < r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := hR.trans_lt hr₀
  have hβ_pos : 0 < β := by linarith
  have hgap : 0 < r - 1 / β - r₀ := by dsimp [r₀]; linarith
  let τ := (r₀ - R) / (8 * r₀)
  have hτ : 0 < τ := div_pos (sub_pos.mpr hr₀) (by positivity)
  have hτeq : 8 * τ * r₀ = r₀ - R := by dsimp [τ]; field_simp
  have hτ_lt : 4 * τ < 1 := by
    apply (mul_lt_mul_iff_right₀ hr₀_pos).mp
    nlinarith
  have hcut : 0 < (1 - 4 * τ) * r₀ - R := by nlinarith
  refine ⟨hR, fun ε hε => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hordered (τ * ε) (mul_pos hτ hε)
  obtain ⟨A, hA⟩ := exists_nat_ge ((1 + 1 / β) / (r - 1 / β - r₀))
  obtain ⟨B, hB⟩ := exists_nat_ge (1 / ((1 - 4 * τ) * r₀ - R))
  let Lmin := max L₀ (max A B)
  refine ⟨2 ^ Lmin, fun M hM hM₂ => ?_⟩
  intro L K
  let q := Nat.floor ((2 : ℝ) ^ ((L : ℝ) * r) / (M : ℝ))
  let t := Nat.floor (τ * (M : ℝ))
  have hLmin : Lmin ≤ L := strandLength_eventually_ge hβ.le Lmin M hM
  have hL₀' : L₀ ≤ L := (le_max_left _ _).trans hLmin
  have hA' : (A : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show A ≤ L by dsimp [Lmin] at hLmin; omega)
  have hB' : (B : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show B ≤ L by dsimp [Lmin] at hLmin; omega)
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hfloor : log2 (M : ℝ) < ((L : ℝ) + 1) / β := by
    apply (lt_div_iff₀ hβ_pos).2
    rw [mul_comm]
    exact Nat.lt_floor_add_one _
  have hA'' := (div_le_iff₀ hgap).mp (hA.trans hA')
  have hqR : (2 : ℝ) ^ ((L : ℝ) * r₀) ≤ q := by
    have hpow : (2 : ℝ) ^ ((L : ℝ) * r₀ + 1) ≤
        (2 : ℝ) ^ ((L : ℝ) * r) / (M : ℝ) := by
      rw [← two_rpow_log2_eq hMpos, ← Real.rpow_sub (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hf : ((L : ℝ) + 1) / β = (L : ℝ) * (1 / β) + 1 / β := by ring
      rw [hf] at hfloor
      nlinarith
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at hpow
    have hfloorq := Nat.lt_floor_add_one ((2 : ℝ) ^ ((L : ℝ) * r) / (M : ℝ))
    change _ < (q : ℝ) + 1 at hfloorq
    have h1 : 1 ≤ (2 : ℝ) ^ ((L : ℝ) * r₀) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hr₀_pos.le)
    linarith
  have hq : 0 < q := by
    have hh : (0 : ℝ) < q := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hqR
    exact_mod_cast hh
  have hRq : ((M * q : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * r) := by
    have hfl := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ ((L : ℝ) * r) / M by positivity)
    have hh := (le_div_iff₀ hMpos).mp hfl
    simpa [q, mul_comm] using hh
  obtain ⟨enc, dec, hdec⟩ := hL₀ L hL₀' (M * q)
    (Nat.mul_pos (by omega) hq) hRq
  let e : Fin M × Fin q ≃ Fin (M * q) := finProdFinEquiv
  have ht : (t : ℝ) ≤ τ * M := Nat.floor_le (mul_nonneg hτ.le (Nat.cast_nonneg _))
  have ht' : 4 * t ≤ M := by
    have hh : (4 : ℝ) * t ≤ M := by
      nlinarith [mul_le_mul_of_nonneg_right hτ_lt.le (Nat.cast_nonneg M)]
    exact_mod_cast hh
  have hKU : (K : ℝ) ≤ (2 : ℝ) ^ (((M * L : ℕ) : ℝ) * R) := by
    have hpos : 1 ≤ (2 : ℝ) ^ (((M * L : ℕ) : ℝ) * R) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hR)
    change ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ (((M * L : ℕ) : ℝ) * R))) : ℕ) : ℝ) ≤ _
    push_cast
    exact max_le (by simpa only [Nat.cast_mul] using hpos) (Nat.floor_le (by positivity))
  have hcard : K * 2 ^ M ≤ q ^ (M - 4 * t) := by
    apply_mod_cast
    have hB'' := (div_le_iff₀ hcut).mp (hB.trans hB')
    have hgap' : ((M * L : ℕ) : ℝ) * R + M ≤ ((L : ℝ) * r₀) * ((M - 4 * t : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht']
      push_cast
      have h1 := mul_le_mul_of_nonneg_right ht
        (show 0 ≤ 4 * (L : ℝ) * r₀ by positivity)
      have h2 := mul_le_mul_of_nonneg_right hB'' (Nat.cast_nonneg M)
      linarith only [h1, h2]
    calc
      _ ≤ (2 : ℝ) ^ (((M * L : ℕ) : ℝ) * R) * (2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_right hKU (by positivity)
      _ = (2 : ℝ) ^ (((M * L : ℕ) : ℝ) * R + M) := by
        rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (((L : ℝ) * r₀) * ((M - 4 * t : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap'
      _ ≤ (q : ℝ) ^ (M - 4 * t) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hqR _
  have hsize : K * (∑ j ∈ Finset.range (4 * t + 1), M.choose j * (q - 1) ^ j) ≤ q ^ M := by
    calc
      _ ≤ K * (2 ^ M * q ^ (4 * t)) := Nat.mul_le_mul_left _ (outer_ball_volume_le M q _ hq)
      _ ≤ q ^ (M - 4 * t) * q ^ (4 * t) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hcard
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel ht']
  have hK : 0 < K := (Nat.zero_lt_one).trans_le (le_max_left _ _)
  obtain ⟨outerEnc, outerDec, hperm, herr⟩ := exists_indexedDeletionCode hd₀ hd₁ hK hq hsize
    (enc ∘ e) (e.symm ∘ dec) (ε := τ * ε) (fun i => by
      change (∑ y : Trace L, if e.symm (dec y) ≠ i then
        deletionProb d (List.ofFn (enc (e i))) (traceList y) else 0) ≤ _
      have htest (y : Trace L) : e.symm (dec y) ≠ i ↔ dec y ≠ e i :=
        not_congr ⟨fun h => by simpa using congrArg e h, fun h => by simpa using congrArg e.symm h⟩
      simp_rw [htest]
      exact hdec (e i))
  refine ⟨outerEnc, outerDec, fun σ hσ y => hperm (Equiv.ofBijective σ hσ) y, ?_⟩
  have htb : τ * (M : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : (M : ℝ) * (τ * ε) / ((t : ℝ) + 1) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right htb.le hε.le]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun i _ => (herr i).trans hb
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (K : ℝ))).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

run_cmd do
  for decl in [``outer_ball_volume_le, ``strandLength_eventually_ge, ``shuffled_achievable_of_ordered] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
