import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.CycleLower
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.CycleCover

/-! The exact scalar and tensor fitting ranks and the odd-cycle asymptotic rate. -/

namespace InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier

open WitsenhausenForestSubadditivity (haemersMinrank FractionalCover)
open InfoTheory Filter
open scoped BigOperators Topology

theorem minrank_strongPower_succ {V F : Type*} [Field F] [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    haemersMinrank F (strongPower G (k + 1)) =
      haemersMinrank F (strongProd G (strongPower G k)) := by
  let e : V × (Fin k → V) ≃ (Fin (k + 1) → V) := Fin.consEquiv (fun _ => V)
  symm
  apply minrank_reindex_eq e
  intro x y
  constructor
  · intro h
    refine ⟨fun he => h.1 (congrArg e he), h.2 0, ?_⟩
    by_cases he : x.2 = y.2
    · exact Or.inl he
    · exact Or.inr ⟨he, fun i => h.2 i.succ⟩
  · intro h
    refine ⟨fun he => h.1 (e.injective he), fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact h.2.1
    | succ i =>
      exact h.2.2.elim
        (fun he => Or.inl (congrFun he i)) (fun ha => ha.2 i)

theorem minrank_oddCycle_recurrence {F : Type*} [Field F] (m : ℕ) (hm : 2 ≤ m)
    [NeZero (2 * m + 1)] (k : ℕ) :
    (2 * m + 1) * haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) k) ≤
      2 * haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) (k + 1)) := by
  rw [minrank_strongPower_succ]
  have hf := (mul_le_mul_of_nonneg_right (fractionalMinrank_oddCycle_ge (F := F) m hm)
    (Nat.cast_nonneg (haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) k)))).trans
      (minrank_strongProd_ge_fractional (cycleGraph (2 * m + 1))
        (strongPower (cycleGraph (2 * m + 1)) k))
  have h : ((2 * m + 1 : ℕ) : ℝ) *
      (haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) k) : ℝ) ≤
      2 * (haemersMinrank F (strongProd (cycleGraph (2 * m + 1))
        (strongPower (cycleGraph (2 * m + 1)) k)) : ℝ) := by
    linarith [hf]
  exact_mod_cast h

theorem minrank_oddCyclePower_scaled_ge {F : Type*} [Field F] (m : ℕ) (hm : 2 ≤ m)
    [NeZero (2 * m + 1)] (k : ℕ) :
    (2 * m + 2) * (2 * m + 1) ^ k ≤
      2 ^ (k + 1) * haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) (k + 1)) := by
  induction k with
  | zero =>
    have hpos := minrank_pos (F := F) (strongPower (cycleGraph (2 * m + 1)) 0)
    have hl := minrank_oddCycle_recurrence (F := F) m hm 0
    have he := Nat.mul_le_mul_left (2 * m + 1) (show
      1 ≤ haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) 0) by omega)
    rw [mul_one] at he
    simp only [pow_zero, mul_one, zero_add, pow_one]
    omega
  | succ k IH =>
    have hl := minrank_oddCycle_recurrence (F := F) m hm (k + 1)
    calc
      _ = (2 * m + 1) * ((2 * m + 2) * (2 * m + 1) ^ k) := by rw [pow_succ]; ring
      _ ≤ (2 * m + 1) * (2 ^ (k + 1) *
          haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) (k + 1))) :=
        Nat.mul_le_mul_left _ IH
      _ = 2 ^ (k + 1) * ((2 * m + 1) *
          haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) (k + 1))) := by ring
      _ ≤ 2 ^ (k + 1) * (2 *
          haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) (k + 1 + 1))) :=
        Nat.mul_le_mul_left _ hl
      _ = _ := by rw [pow_succ]; ring

theorem minrank_oddCyclePower_eq_modular {F : Type*} [Field F] (m : ℕ) (hm : 2 ≤ m)
    [NeZero (2 * m + 1)] {k L : ℕ} (h : 2 * m + 1 + 1 = 2 ^ (k + 1) * L) :
    haemersMinrank F (strongPower (cycleGraph (2 * m + 1)) (k + 1)) = L * (2 * m + 1) ^ k := by
  refine le_antisymm (minrank_cyclePower_le_modular h) ?_
  have hb := minrank_oddCyclePower_scaled_ge (F := F) m hm k
  rw [show 2 * m + 2 = 2 ^ (k + 1) * L by omega, mul_assoc] at hb
  exact Nat.le_of_mul_le_mul_left hb (by positivity)

theorem fittingRanks_oddCyclePower_eq_modular {F : Type*} [Field F] (m : ℕ) (hm : 2 ≤ m)
    [NeZero (2 * m + 1)] {k L : ℕ} (h : 2 * m + 1 + 1 = 2 ^ (k + 1) * L) (d : ℕ) :
    let G := strongPower (cycleGraph (2 * m + 1)) (k + 1)
    minFittingRank G (partitionRank (d := d) (F := F)) = L * (2 * m + 1) ^ k ∧
    minFittingRank G (sliceRank (d := d) (F := F)) = L * (2 * m + 1) ^ k := by
  let G := strongPower (cycleGraph (2 * m + 1)) (k + 1)
  let V := Fin (k + 1) → ZMod (2 * m + 1)
  let z := L * (2 * m + 1) ^ k
  have hlow (T : Tensor (d + 2) V F) (hT : CliqueFits G T) : z ≤ partitionRank T := by
    dsimp only [z]
    cases finite_or_infinite F with
    | inr hinf =>
      let : Infinite F := hinf
      rw [← minrank_oddCyclePower_eq_modular (F := F) m hm h]
      exact minrank_le_partitionRank (enoughScalars_infinite F _) hT
    | inl hfinite =>
      let : Fintype F := Fintype.ofFinite F
      let b := Fintype.card V + 1
      obtain ⟨K, hField, hFinite, hAlg, _, hCard⟩ := exists_finiteFieldExtension F (b := b) (by
        unfold b; omega)
      let : Field K := hField
      let : Fintype K := hFinite
      let : Algebra F K := hAlg
      have hlarge : Fintype.card V < Fintype.card K := by
        rw [show Fintype.card K = Fintype.card F ^ b from hCard]
        have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
        exact (Fintype.card V).lt_two_pow_self.trans_le ((Nat.pow_le_pow_right
          (by decide : 0 < 2) (by unfold b; omega)).trans (Nat.pow_le_pow_left h2 b))
      rw [← minrank_oddCyclePower_eq_modular (F := K) m hm h]
      exact (minrank_le_partitionRank (enoughScalars_finite hlarge)
        (cliqueFits_map (algebraMap F K) hT)).trans (partitionRank_map_le (algebraMap F K) T)
  obtain ⟨A, hA, hr⟩ := matrixFits_minrank (F := F) G
  have hup : sliceRank (matrixLift d A) ≤ z :=
    (sliceRank_matrixLift_le A d).trans_eq (hr.trans (minrank_oddCyclePower_eq_modular m hm h))
  have hf := cliqueFits_matrixLift hA d
  change minFittingRank G _ = z ∧ minFittingRank G _ = z
  constructor
  · refine le_antisymm ?_ ?_
    · exact (Nat.sInf_le (s := {r | ∃ T, CliqueFits G T ∧ partitionRank (d := d) T = r})
        ⟨_, hf, rfl⟩).trans ((partitionRank_le_sliceRank _).trans hup)
    · apply le_csInf (s := {r | ∃ T, CliqueFits G T ∧ partitionRank (d := d) T = r})
        ⟨_, _, hf, rfl⟩
      rintro _ ⟨T, hT, rfl⟩
      exact hlow T hT
  · refine le_antisymm ?_ ?_
    · exact (Nat.sInf_le (s := {r | ∃ T, CliqueFits G T ∧ sliceRank (d := d) T = r})
        ⟨_, hf, rfl⟩).trans hup
    · apply le_csInf (s := {r | ∃ T, CliqueFits G T ∧ sliceRank (d := d) T = r})
        ⟨_, _, hf, rfl⟩
      rintro _ ⟨T, hT, rfl⟩
      exact (hlow T hT).trans (partitionRank_le_sliceRank T)

/-- Exact ranks in the original divisibility formulation, with the exponent
and the integer quotient expressed directly in terms of the blocklength. -/
theorem oddCycle_divisiblePower_ranks {F : Type*} [Field F] (m : ℕ) (hm : 2 ≤ m)
    [NeZero (2 * m + 1)] {k : ℕ} (hk : 0 < k) (h : 2 ^ k ∣ 2 * m + 1 + 1)
    (d : ℕ) :
    let G := strongPower (cycleGraph (2 * m + 1)) k
    let r := (2 * m + 2) * (2 * m + 1) ^ (k - 1) / 2 ^ k
    haemersMinrank F G = r ∧
      minFittingRank G (partitionRank (d := d) (F := F)) = r ∧
      minFittingRank G (sliceRank (d := d) (F := F)) = r := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨L, hL⟩ := h
  have hr : (2 * m + 2) * (2 * m + 1) ^ j / 2 ^ (j + 1) = L * (2 * m + 1) ^ j := by
    rw [show 2 * m + 2 = 2 ^ (j + 1) * L from hL, mul_assoc]
    exact Nat.mul_div_cancel_left _ (by positivity)
  dsimp only
  rw [Nat.succ_sub_one, hr]
  exact ⟨minrank_oddCyclePower_eq_modular m hm hL,
    fittingRanks_oddCyclePower_eq_modular m hm hL d⟩

theorem cycle7_square_ranks {F : Type*} [Field F] (d : ℕ) :
    let G := strongPower (cycleGraph 7) 2
    haemersMinrank F G = 14 ∧
      minFittingRank G (partitionRank (d := d) (F := F)) = 14 ∧
      minFittingRank G (sliceRank (d := d) (F := F)) = 14 := by
  exact ⟨minrank_oddCyclePower_eq_modular 3 (by decide) (k := 1) (L := 2) (by decide),
    fittingRanks_oddCyclePower_eq_modular 3 (by decide) (k := 1) (L := 2) (by decide) d⟩

theorem cycle7_cube_ranks {F : Type*} [Field F] (d : ℕ) :
    let G := strongPower (cycleGraph 7) 3
    haemersMinrank F G = 49 ∧
      minFittingRank G (partitionRank (d := d) (F := F)) = 49 ∧
      minFittingRank G (sliceRank (d := d) (F := F)) = 49 := by
  exact ⟨minrank_oddCyclePower_eq_modular 3 (by decide) (k := 2) (L := 1) (by decide),
    fittingRanks_oddCyclePower_eq_modular 3 (by decide) (k := 2) (L := 1) (by decide) d⟩

set_option maxHeartbeats 2000000 in
theorem cyclePower_has_cover_log {n k : ℕ} [NeZero n] (hn : 1 < n) :
    ∃ c : (Fin k → ZMod n) → Fin ⌈((n : ℝ) / 2) ^ k * (1 + k * Real.log n)⌉₊,
      ∀ x y, c x = c y → x ≠ y → (strongPower (cycleGraph n) k).Adj x y := by
  classical
  let V := Fin k → ZMod n
  let G : SimpleGraph V := strongPower (cycleGraph n) k
  let S (a : V) : Finset V := Finset.univ.filter (TwoCube a)
  let w (_ : V) : ℝ := (2 ^ k)⁻¹
  have hind (a : V) : IsIndepSet Gᶜ (S a) := by
    intro x hx y hy h
    exact h.2 (cubeAdj (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 h.1)
  have hw (x : V) : 1 ≤ ∑ a with x ∈ S a, w a := by
    let P (i : Fin k) : Finset (ZMod n) := {x i, x i - 1}
    have hset : (Finset.univ.filter fun a => x ∈ S a) = Fintype.piFinset P := by
      ext a
      change a ∈ (Finset.univ.filter (fun a : V => x ∈ S a)) ↔
        a ∈ Fintype.piFinset P
      rw [Fintype.mem_piFinset]
      simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, TwoCube]
      apply forall_congr'
      intro i
      constructor
      · rintro (hi | hi)
        · exact Or.inl hi.symm
        · exact Or.inr (by linear_combination -hi)
      · rintro (hi | hi)
        · exact Or.inl hi.symm
        · exact Or.inr (by linear_combination -hi)
    have hcard (i : Fin k) : (P i).card = 2 := by
      have h1 : (1 : ZMod n) ≠ 0 := by
        intro he
        have hv := congrArg ZMod.val he
        rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
        omega
      have hne : x i ≠ x i - 1 := fun he => h1 (by linear_combination he)
      simp [P, hne]
    rw [hset, Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    exact (mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0)).ge
  let C : FractionalCover Gᶜ (Fintype.card V) :=
    FractionalCover.ofIndexed (V := V) (J := V) S hind w (fun _ => by positivity) (fun x => by
      convert hw x using 1
      congr 1
      ext a
      simp)
  have hc : C.cost = ((n : ℝ) / 2) ^ k := by
    rw [FractionalCover.cost_ofIndexed]
    simp [w, V, ZMod.card, div_eq_mul_inv, mul_pow]
  have hex : ∃ c : V → Fin ⌈C.cost * (1 + Real.log (Fintype.card V : ℝ))⌉₊,
      ∀ x y, Gᶜ.Adj x y → c x ≠ c y := C.exists_coloring.2
  have hN : Real.log (Fintype.card V : ℝ) = (k : ℝ) * Real.log n := by
    rw [show (Fintype.card V : ℝ) = (n : ℝ) ^ k by simp [V, ZMod.card], Real.log_pow]
  rw [hc, hN] at hex
  obtain ⟨c, hcolor⟩ := hex
  exact ⟨c, fun x y he hne => by
    by_contra hbad
    exact hcolor x y ⟨hne, hbad⟩ he⟩

theorem minrankRate_oddCycle {F : Type*} [Field F] (m : ℕ) (hm : 2 ≤ m)
    [NeZero (2 * m + 1)] :
    minrankRate F (cycleGraph (2 * m + 1)) = ((2 * m + 1 : ℕ) : ℝ) / 2 := by
  let n := 2 * m + 1
  let G := cycleGraph n
  let a : ℝ := (n : ℝ) / 2
  have ha : 1 ≤ a := by
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [a, n]
    push_cast
    linarith
  have hlo (k : ℕ) : a ^ k ≤ (haemersMinrank F (strongPower G k) : ℝ) := by
    induction k with
    | zero =>
      simpa using (show (1 : ℝ) ≤ (haemersMinrank F (strongPower G 0) : ℝ) by
        exact_mod_cast minrank_pos (F := F) (strongPower G 0))
    | succ k IH =>
      have hrec : (n : ℝ) * (haemersMinrank F (strongPower G k) : ℝ) ≤
          2 * (haemersMinrank F (strongPower G (k + 1)) : ℝ) := by
        exact_mod_cast minrank_oddCycle_recurrence (F := F) m hm k
      rw [pow_succ]
      apply (mul_le_mul_of_nonneg_right IH (zero_le_one.trans ha)).trans
      change (haemersMinrank F (strongPower G k) : ℝ) * ((n : ℝ) / 2) ≤ _
      linarith
  have hhi (k : ℕ) : (haemersMinrank F (strongPower G k) : ℝ) ≤
      a ^ k * ((2 + Real.log n) * ((k : ℝ) + 1)) := by
    obtain ⟨c, hc⟩ := cyclePower_has_cover_log (n := n) (k := k) (by omega)
    have hb : (haemersMinrank F (strongPower G k) : ℝ) ≤
        (⌈a ^ k * (1 + k * Real.log n)⌉₊ : ℝ) := by
      exact_mod_cast (minrank_le_cliqueCover (F := F) c hc).trans_eq (Fintype.card_fin _)
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hc := Nat.ceil_lt_add_one (show 0 ≤ a ^ k * (1 + k * Real.log n) by positivity)
    refine (hb.trans hc.le).trans ?_
    have hpow : 1 ≤ a ^ k := one_le_pow₀ ha
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (show 0 ≤ (k : ℝ) by positivity),
      mul_nonneg (show 0 ≤ a ^ k by positivity) hlog]
  apply le_antisymm
  · have ht := (tendsto_affine_root (a := 2 + Real.log n) (by
        have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        positivity)).const_mul a
    rw [mul_one] at ht
    refine le_of_tendsto_of_tendsto (tendsto_minrankRate (F := F) G) ht ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hh := Real.rpow_le_rpow (by positivity) (hhi k) (by positivity : 0 ≤ (k : ℝ)⁻¹)
    change _ ≤ a * ((2 + Real.log n) * ((k : ℝ) + 1)) ^ (k : ℝ)⁻¹
    rw [Real.mul_rpow (pow_nonneg (zero_le_one.trans ha) k) (by
          have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          positivity),
      ← Real.rpow_natCast_mul (zero_le_one.trans ha), mul_inv_cancel₀ (by positivity),
      Real.rpow_one] at hh
    exact hh
  · refine ge_of_tendsto (tendsto_minrankRate (F := F) G) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hh := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans ha) k) (hlo k)
      (by positivity : 0 ≤ (k : ℝ)⁻¹)
    rwa [← Real.rpow_natCast_mul (zero_le_one.trans ha), mul_inv_cancel₀ (by positivity),
      Real.rpow_one] at hh

end InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrier
