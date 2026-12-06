import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PoissonBlock
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.IidMeasure
import Mathlib.Data.Nat.Log

/-! A normalized parameter-free mixture of horizon-specific renewal count models. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory
open scoped ENNReal BigOperators

private noncomputable def uniformLaw (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    have h : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel h (by simp)])

private noncomputable def geometricIndex : PMF ℕ :=
  ⟨fun j => (2⁻¹ : ℝ≥0∞) ^ (j + 1), CompleteLattice.summable.hasSum_iff.2 (by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp))⟩

/-- Bin (j) contains the gap lengths from (2^j) up to (2^{j+1}-1). -/
def dyadicGapBin {N : ℕ} (i : Fin (N + 1)) : Fin (N + 2) :=
  ⟨(i.val + 1).log2, (Nat.log2_le_self _).trans_lt (by omega)⟩

noncomputable def dyadicMean (N : ℕ) (β C : ℝ) (j : ℕ) : ℝ :=
  max 1 ((2 : ℝ) ^ β * C) * N * ((2 : ℝ) ^ j) ^ (-β)

noncomputable def dyadicTilt (N : ℕ) (β C : ℝ) (j : ℕ) : ℝ :=
  if (2 : ℝ) ^ j ≤ dyadicMean N β C j then
    1 + (2 : ℝ) ^ j / dyadicMean N β C j
  else 1 + Real.sqrt ((2 : ℝ) ^ j / dyadicMean N β C j)

theorem dyadicTilt_gt_one {N : ℕ} (hN : 0 < N) (β C : ℝ) (j : ℕ) :
    1 < dyadicTilt N β C j := by
  have hmax : 0 < max 1 ((2 : ℝ) ^ β * C) := zero_lt_one.trans_le (le_max_left _ _)
  have hmean : 0 < dyadicMean N β C j := by unfold dyadicMean; positivity
  unfold dyadicTilt
  split
  · have h : 0 < (2 : ℝ) ^ j / dyadicMean N β C j := by positivity
    linarith
  · have h : 0 < Real.sqrt ((2 : ℝ) ^ j / dyadicMean N β C j) := by positivity
    linarith

/-- Uniform clipped delay and a conditioned geometric count law for the gaps. -/
noncomputable def horizonRenewalCode (N : ℕ) (hN : 0 < N) (β C : ℝ) : PMF (Word N) :=
  (uniformLaw (Fin (N + 1))).bind fun d =>
    (orderedCountLaw N (fun i : Fin (N + 1) => dyadicTilt N β C (dyadicGapBin i))
      (fun i => dyadicTilt_gt_one hN β C (dyadicGapBin i))).map
        (fun z => emitGaps N d (fun i => z i))

/-- Draw the horizon block, and use independent fair bits for positions beyond it. -/
noncomputable def extendHorizon {N : ℕ} (P : PMF (Word N)) (n : ℕ) : PMF (Word n) :=
  P.bind fun w => (uniformLaw (Word n)).map
    (fun z i => if h : i.val < N then w ⟨i.val, h⟩ else z i)

private noncomputable def renewalMixture (n : ℕ) : PMF (Word n) :=
  geometricIndex.bind fun j =>
    (uniformLaw (Fin ((j + 1) ^ 2))).bind fun k =>
      geometricIndex.bind fun l =>
        extendHorizon (horizonRenewalCode (2 ^ (j + 1)) (by positivity)
          (1 + ((k.val + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) (2 ^ l)) n

private noncomputable def fairSwitch : PMF Bool :=
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)])

/-- A universal mixture over dyadic horizons, exponent grids and dyadic tail
budgets, with a fair-bit component to give full support at every length. -/
noncomputable def Q_mm (n : ℕ) : PMF (Word n) :=
  fairSwitch.bind fun b => if b then renewalMixture n else uniformLaw (Word n)

theorem Q_mm_normalized (n : ℕ) : ∑ w : Word n, Q_mm n w = 1 := by
  simpa only [tsum_fintype] using (Q_mm n).tsum_coe

private theorem bind_mass_ge {α γ : Type*} (P : PMF α) (q : α → PMF γ) (a : α) (y : γ) :
    P a * q a y ≤ P.bind q y := by
  rw [PMF.bind_apply]
  exact le_tsum (fun x => P x * q x y) a

theorem Q_mm_dominates_component (n j l : ℕ) (k : Fin ((j + 1) ^ 2)) (w : Word n) :
    (2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (j + 1) * (((j + 1) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ *
      (2⁻¹ : ℝ≥0∞) ^ (l + 1)) *
      extendHorizon (horizonRenewalCode (2 ^ (j + 1)) (by positivity)
        (1 + ((k.val + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) (2 ^ l)) n w ≤ Q_mm n w := by
  refine le_trans ?_ (bind_mass_ge fairSwitch (fun b => if b then renewalMixture n else uniformLaw (Word n)) true w)
  simp only [fairSwitch, PMF.ofFintype_apply, ite_eq_left rfl]
  unfold renewalMixture
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine le_trans ?_ (bind_mass_ge geometricIndex _ j w)
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine le_trans ?_ (bind_mass_ge (uniformLaw (Fin ((j + 1) ^ 2))) _ k w)
  have hc : uniformLaw (Fin ((j + 1) ^ 2)) k = (((j + 1) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp [uniformLaw]
  rw [hc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  change geometricIndex l * _ ≤ _
  exact bind_mass_ge geometricIndex (fun l =>
    extendHorizon (horizonRenewalCode (2 ^ (j + 1)) (by positivity)
      (1 + ((k.val + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) (2 ^ l)) n) l w

theorem Q_mm_fair_mass (n : ℕ) (w : Word n) :
    (2 : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ ≤ Q_mm n w := by
  have h := bind_mass_ge fairSwitch (fun b => if b then renewalMixture n else uniformLaw (Word n)) false w
  simpa [Q_mm, fairSwitch, uniformLaw, Fintype.card_fun] using h

def prefixWord {n N : ℕ} (h : n ≤ N) (w : Word N) : Word n :=
  w ∘ Fin.castLE h

theorem extendHorizon_prefix {n N : ℕ} (h : n ≤ N) (P : PMF (Word N)) :
    extendHorizon P n = P.map (prefixWord h) := by
  unfold extendHorizon
  have hf (w : Word N) :
      (fun (z : Word n) (i : Fin n) => if hi : i.val < N then w ⟨i.val, hi⟩ else z i) =
        Function.const _ (prefixWord h w) := by
    funext z i
    rw [dite_eq_left (i.isLt.trans_le h)]
    rfl
  simp_rw [hf, PMF.map_const]
  rfl

theorem renewalBlock_prefixWord (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤) {n N : ℕ} (h : n ≤ N) :
    (renewalBlock gap hμ N).map (prefixWord h) = renewalBlock gap hμ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  change (renewalBlock gap hμ (n + m)).map (prefixWord (Nat.le_add_right n m)) = _
  clear h
  induction m with
  | zero =>
    have he : prefixWord (Nat.le_add_right n 0) = id := by
      funext w i
      exact congrArg w (Fin.ext rfl)
    rw [he, PMF.map_id]
    rfl
  | succ m ih =>
    have he : prefixWord (Nat.le_add_right n (m + 1)) =
        prefixWord (Nat.le_add_right n m) ∘ Fin.init := by
      funext w i
      exact congrArg w (Fin.ext rfl)
    rw [he, ← PMF.map_comp]
    change ((renewalBlock gap hμ (n + m + 1)).map Fin.init).map (prefixWord (Nat.le_add_right n m)) = _
    rw [renewalBlock_init, ih]

private theorem uniformLaw_word (n : ℕ) (w : Word n) :
    uniformLaw (Word n) w = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [uniformLaw, Fintype.card_fun]

private theorem uniformLaw_word_init (n : ℕ) :
    (uniformLaw (Word (n + 1))).map Fin.init = uniformLaw (Word n) := by
  classical
  ext w
  rw [PMF.map_apply, tsum_fintype, uniformLaw_word]
  let e : Bool × Word n ≃ Word (n + 1) := Fin.snocEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, uniformLaw_word, Fintype.sum_bool]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← two_mul, pow_succ, Nat.cast_mul, Nat.cast_ofNat,
    ENNReal.mul_inv (by left; positivity) (by left; finiteness),
    mul_comm ((↑(2 ^ n : ℕ) : ℝ≥0∞)⁻¹) (2⁻¹ : ℝ≥0∞), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

theorem extendHorizon_init {N : ℕ} (P : PMF (Word N)) (n : ℕ) :
    (extendHorizon P (n + 1)).map Fin.init = extendHorizon P n := by
  unfold extendHorizon
  rw [PMF.map_bind]
  congr 1
  funext w
  rw [PMF.map_comp, ← uniformLaw_word_init n, PMF.map_comp]
  congr 1

/-- The coding assignment is prefix-consistent across horizons. -/
theorem Q_mm_init (n : ℕ) : (Q_mm (n + 1)).map Fin.init = Q_mm n := by
  unfold Q_mm
  rw [PMF.map_bind]
  congr 1
  funext b
  cases b
  · exact uniformLaw_word_init n
  · simp only [renewalMixture, ite_eq_left rfl, ite_true, PMF.map_bind, extendHorizon_init]

private def clipIndex (N : ℕ) (t : ℕ) : Fin (N + 1) :=
  ⟨min t N, Nat.lt_succ_of_le (min_le_right _ _)⟩

private noncomputable def clipGap (gap : PMF ℕ) (N : ℕ) : PMF (Fin (N + 1)) :=
  gap.map (clipIndex N)

private theorem clipIid_apply (gap : PMF ℕ) (N : ℕ) (z : Fin N → Fin (N + 1)) :
    ((iidGaps gap N).map (fun t i => clipIndex N (t i))) z =
      ∏ i, clipGap gap N (z i) := by
  let P := (iidGaps gap N).map (fun t i => clipIndex N (t i))
  have h : P.toMeasure = Measure.pi (fun _ : Fin N => (clipGap gap N).toMeasure) := by
    have he : gap.toMeasure.map (clipIndex N) = (clipGap gap N).toMeasure :=
      PMF.toMeasure_map (clipIndex N) gap (measurable_of_countable _)
    haveI (i : Fin N) : SigmaFinite (gap.toMeasure.map (clipIndex N)) := by
      rw [he]
      infer_instance
    change ((iidGaps gap N).map _).toMeasure = _
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), iidGaps_toMeasure,
      Measure.pi_map_pi (f := fun _ => clipIndex N) (fun _ => (measurable_of_countable _).aemeasurable)]
    simp only [he]
  rw [← PMF.toMeasure_apply_singleton P z (measurableSet_singleton _), h, Measure.pi_singleton]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem dyadicBin_bounds {N : ℕ} (i : Fin (N + 1)) :
    2 ^ (dyadicGapBin i : ℕ) ≤ i.val + 1 ∧ i.val + 1 < 2 ^ ((dyadicGapBin i : ℕ) + 1) :=
  ⟨Nat.log2_self_le (Nat.succ_ne_zero i.val), (Nat.log2_lt (Nat.succ_ne_zero i.val)).1 (Nat.lt_succ_self _)⟩

private theorem dyadicBin_card {N : ℕ} (j : Fin (N + 2)) :
    ((Finset.univ.filter fun a : Fin (N + 1) => dyadicGapBin a = j).card : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := by
  let S := Finset.univ.filter fun a : Fin (N + 1) => dyadicGapBin a = j
  let f (i : S) : Fin (2 ^ (j : ℕ)) := ⟨i.val.val + 1 - 2 ^ (j : ℕ), by
    have h := dyadicBin_bounds i.val
    have he : dyadicGapBin i.val = j := (Finset.mem_filter.mp i.property).2
    rw [he, pow_succ] at h
    omega⟩
  have hinj : Function.Injective f := by
    intro i l he
    apply Subtype.ext
    apply Fin.ext
    have h1 := (dyadicBin_bounds i.val).1
    have h2 := (dyadicBin_bounds l.val).1
    rw [(Finset.mem_filter.mp i.property).2] at h1
    rw [(Finset.mem_filter.mp l.property).2] at h2
    have h := congrArg Fin.val he
    change i.val.val + 1 - 2 ^ (j : ℕ) = l.val.val + 1 - 2 ^ (j : ℕ) at h
    omega
  have h := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe, Fintype.card_fin] at h
  exact_mod_cast h

private theorem dyadicBin_mass {N : ℕ} (gap : PMF ℕ) {β C : ℝ}
    (hβ : 1 < β) (hC : 0 < C) (hg : PowerTail β C gap) (j : Fin (N + 2)) :
    (∑ i : Fin (N + 1) with dyadicGapBin i = j, (N : ℝ) * (clipGap gap N i).toReal) ≤
      dyadicMean N β C j := by
  let S := Finset.univ.filter fun i : Fin (N + 1) => dyadicGapBin i = j
  rw [← Finset.mul_sum, ← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ i),
    ← PMF.toMeasure_apply_finset]
  change (N : ℝ) * ((clipGap gap N).toMeasure (S : Set (Fin (N + 1)))).toReal ≤ _
  by_cases hj : (j : ℕ) = 0
  · have h := measure_mono (μ := (clipGap gap N).toMeasure)
      (Set.subset_univ (S : Set (Fin (N + 1))))
    rw [measure_univ] at h
    have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
    rw [ENNReal.toReal_one] at h'
    rw [dyadicMean, hj, pow_zero, Real.one_rpow, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (h'.trans (le_max_left _ _)) (Nat.cast_nonneg _)
  · let k := j.val - 1
    have hpow : 2 ^ (j : ℕ) = 2 ^ k * 2 := by
      rw [← pow_succ]
      congr 1
      dsimp [k]
      omega
    have hsub : clipIndex N ⁻¹' (S : Set (Fin (N + 1))) ⊆ {t | 2 ^ k ≤ t} := by
      intro t ht
      have he := (Finset.mem_filter.mp (show clipIndex N t ∈ S from ht)).2
      have hh := (dyadicBin_bounds (clipIndex N t)).1
      rw [he, hpow] at hh
      change 2 ^ k * 2 ≤ min t N + 1 at hh
      have h₁ : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h₂ : min t N ≤ t := min_le_left _ _
      change 2 ^ k ≤ t
      omega
    have hm : (clipGap gap N).toMeasure (S : Set (Fin (N + 1))) ≤
        ENNReal.ofReal (C * ((2 ^ k : ℕ) : ℝ) ^ (-β)) := by
      rw [clipGap, PMF.toMeasure_map_apply (clipIndex N) gap _
        (measurable_of_countable _) (Set.to_countable _).measurableSet]
      exact (measure_mono hsub).trans ((gapTail_toMeasure gap _).le.trans (hg _ (Nat.one_le_pow _ _ (by decide))))
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by positivity)] at he
    have hreal : ((2 ^ k : ℕ) : ℝ) ^ (-β) = (2 : ℝ) ^ β * ((2 : ℝ) ^ (j : ℕ)) ^ (-β) := by
      have hpow' : (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ k * 2 := by exact_mod_cast hpow
      rw [Nat.cast_pow, Nat.cast_ofNat, hpow', Real.mul_rpow (by positivity) (by norm_num),
        Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      have hb : (2 : ℝ) ^ β ≠ 0 := by positivity
      field_simp
    rw [hreal] at he
    calc
      _ ≤ (N : ℝ) * (C * ((2 : ℝ) ^ β * ((2 : ℝ) ^ (j : ℕ)) ^ (-β))) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
      _ = (2 ^ β * C) * N * ((2 : ℝ) ^ (j : ℕ)) ^ (-β) := by ring
      _ ≤ _ := by unfold dyadicMean; gcongr; exact le_max_right _ _

/-- The tilt part of the finite pointwise cost at a single horizon. -/
noncomputable def horizonTiltCost (N : ℕ) (β C : ℝ) : ℝ :=
  ∑ j : Fin (N + 2), tiltCost (dyadicMean N β C j) ((2 : ℝ) ^ (j : ℕ)) (dyadicTilt N β C j)

private theorem pair_apply {α γ : Type*} (P : PMF α) (Q : PMF γ) (z : α × γ) :
    (P.bind fun d => Q.map (Prod.mk d)) z = P z.1 * Q z.2 := by
  classical
  rw [PMF.bind_apply]
  have he (d : α) : Q.map (Prod.mk d) z = if d = z.1 then Q z.2 else 0 := by
    rw [PMF.map_apply]
    by_cases hd : d = z.1
    · rw [ite_eq_left hd, tsum_eq_single z.2]
      · simp [hd]
      · intro y hy
        exact ite_eq_right (fun h => hy (congrArg Prod.snd h.symm))
    · simp [show ∀ y : γ, z ≠ (d, y) from fun y h => hd (congrArg Prod.fst h.symm), hd]
  simp_rw [he, mul_ite, mul_zero]
  rw [tsum_eq_single z.1, ite_eq_left rfl]
  exact fun _ hd => ite_eq_right hd

/-- Finite-horizon stationary block domination via the clipped independent gaps. -/
theorem horizonRenewalCode_domination {N : ℕ} (hN : 0 < N) (gap : PMF ℕ) (hμ : meanGap gap ≠ ⊤)
    {β C : ℝ} (hβ : 1 < β) (hC : 0 < C) (hg : PowerTail β C gap) (w : Word N) :
    renewalBlock gap hμ N w ≤ ((N + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (horizonTiltCost N β C + Real.log N + 1)) *
      horizonRenewalCode N hN β C w := by
  classical
  let p (i : Fin (N + 1)) := (clipGap gap N i).toReal
  have hp : ∑ i, p i = 1 := by
    have h : ∑ i : Fin (N + 1), clipGap gap N i = 1 := by
      simpa only [tsum_fintype] using (clipGap gap N).tsum_coe
    simp only [p, ← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ i), h, ENNReal.toReal_one]
  let G := (iidGaps gap N).map (fun t i => clipIndex N (t i))
  let U := uniformLaw (Fin (N + 1))
  let V := orderedCountLaw N (fun i : Fin (N + 1) => dyadicTilt N β C (dyadicGapBin i))
      (fun i => dyadicTilt_gt_one hN β C (dyadicGapBin i))
  let D := (forwardDelay gap hμ).map (clipIndex N)
  let emit : Fin (N + 1) × (Fin N → Fin (N + 1)) → Word N :=
    fun z => emitGaps N z.1 (fun i => z.2 i)
  let F := ENNReal.ofReal (Real.exp (horizonTiltCost N β C + Real.log N + 1))
  have hP : renewalBlock gap hμ N = (D.bind fun d => G.map (Prod.mk d)).map emit := by
    have he (z : ℕ × (Fin N → ℕ)) :
        emit (clipIndex N z.1, fun i => clipIndex N (z.2 i)) = emitGaps N z.1 z.2 :=
      emitGaps_clip N z.1 z.2 le_rfl
    rw [renewalBlock_eq_latentLaw, latentLaw, PMF.map_bind]
    simp only [D, G, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1
    funext d
    congr 1
    funext z
    exact (he (d, z)).symm
  have hQ : horizonRenewalCode N hN β C = (U.bind fun d => V.map (Prod.mk d)).map emit := by
    simp only [horizonRenewalCode, U, V, PMF.map_bind, PMF.map_comp, Function.comp_def, emit,
      Function.comp_apply]
  have hG (z : Fin N → Fin (N + 1)) : G z ≤ F * V z := by
    have he : G z = ENNReal.ofReal (∏ i, p (z i)) := by
      rw [clipIid_apply, ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
      simp only [p, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    rw [he]
    exact orderedCountLaw_domination hN dyadicGapBin (fun j => dyadicMean N β C j)
      (fun j => (2 : ℝ) ^ (j : ℕ)) (fun j => dyadicTilt N β C j)
      (fun j => dyadicTilt_gt_one hN β C j) p hp (fun _ => ENNReal.toReal_nonneg)
      (dyadicBin_mass gap hβ hC hg) dyadicBin_card z
  rw [hP, hQ]
  apply map_mass_le
  intro z
  rw [pair_apply, pair_apply]
  have hU : ((N + 1 : ℕ) : ℝ≥0∞) * U z.1 = 1 := by
    simp only [U, uniformLaw, PMF.ofFintype_apply, Fintype.card_fin]
    exact ENNReal.mul_inv_cancel (by positivity) (by simp)
  calc
    _ ≤ 1 * (F * V z.2) := mul_le_mul (PMF.coe_le_one _ _) (hG _) zero_le zero_le
    _ = _ := by change _ = ((N + 1 : ℕ) : ℝ≥0∞) * F * (U z.1 * V z.2); rw [← hU]; ac_rfl

end InfoTheory.PaperProofs.RenewalCtwRedundancy
