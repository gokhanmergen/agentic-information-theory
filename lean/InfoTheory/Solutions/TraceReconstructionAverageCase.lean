import InfoTheory.Problems.TraceReconstructionAverageCase
import InfoTheory.Solutions.TraceReconstructionWorstCaseSupport.CatalogBridge
import InfoTheory.Solutions.TraceReconstructionWorstCaseSupport.Upstream

/-!
# Average-case fair-deletion trace reconstruction

Marking the block boundaries in each trace gives a product experiment. Its optimal
success is bounded using a hard pair from the pinned one-trace indistinguishability
theorem. A full-length-trace decoder ensures that the frozen natural infimum is attained.
-/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.Solutions.TraceReconstructionAverageCase

open InfoTheory.Problems.TraceReconstructionAverageCase
open OAI.TraceReconstruction (FiniteLaw)
open TraceReconstructionLowerBound (Trace traceMass traceMass_total batchMass batch_l1_le)

noncomputable section

private abbrev Word (n : ℕ) := Fin n → Bool
private abbrev Batch (n T : ℕ) := Fin T → Trace n

private def law {n : ℕ} (x : Word n) : FiniteLaw (Trace n) where
  mass := traceMass x
  nonneg z := by unfold traceMass deletionProb; split_ifs <;> positivity
  total := traceMass_total x

private def decoderSuccess {n T : ℕ} (dec : Batch n T → Word n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Word n, ∑ z : Batch n T,
    if dec z = x then batchMass (traceMass x) z else 0

private def Feasible (n T : ℕ) : Prop :=
  0 < T ∧ ∃ dec : Batch n T → Word n, 2 / 3 ≤ decoderSuccess dec

private theorem sample_eq (n : ℕ) :
    traceReconAvgCaseSamples n (1 / 2) = sInf {T | Feasible n T} := by
  unfold traceReconAvgCaseSamples
  congr 1
  ext T
  simp only [Set.mem_ofPred_eq, Feasible, decoderSuccess, Nat.cast_pow, Nat.cast_ofNat,
    inv_pow, one_div, batchMass, traceMass]

private def fullTrace {n : ℕ} (x : Word n) : Trace n := ⟨Fin.last n, x⟩

private theorem fullTrace_mass {n : ℕ} (x y : Word n) :
    traceMass x (fullTrace y) = if x = y then (2 : ℝ)⁻¹ ^ n else 0 := by
  classical
  change deletionProb (1 / 2 : ℝ) (List.ofFn x) (List.ofFn y) = _
  have hList : List.ofFn x = List.ofFn y ↔ x = y := List.ofFn_inj
  by_cases hxy : x = y <;>
    norm_num [deletionProb, Known.subseqCount_of_length_eq, hList, hxy, one_div]

private theorem fullTrace_eq_of_length {n : ℕ} (z : Trace n) (hz : z.1.val = n) :
    z = fullTrace (fun i => z.2 (Fin.cast hz.symm i)) := by
  obtain ⟨k, x⟩ := z
  have hk : k = Fin.last n := Fin.ext hz
  subst k
  rfl

private theorem exists_feasible (n : ℕ) : ∃ T, Feasible n T := by
  classical
  let p : ℝ := (2 : ℝ)⁻¹ ^ n
  have hp : 0 < p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp₁)
    (sub_lt_self 1 hp)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  let T := K + 1
  have hT : (1 - p) ^ T < 1 / 3 := hK T (by omega)
  let dec : Batch n T → Word n := fun z =>
    if h : ∃ i, (z i).1.val = n then
      fun j => (z (Classical.choose h)).2 (Fin.cast (Classical.choose_spec h).symm j)
    else fun _ => false
  refine ⟨T, by omega, dec, ?_⟩
  have havoid (x : Word n) :
      (∑ z : Batch n T, if ∀ i, z i ≠ fullTrace x then batchMass (traceMass x) z else 0)
        = (1 - p) ^ T := by
    let f : Trace n → ℝ := fun z => if z = fullTrace x then 0 else traceMass x z
    have hsum : ∑ z, f z = 1 - p := by
      have hf (z : Trace n) : f z = traceMass x z -
          (if z = fullTrace x then traceMass x z else 0) := by
        by_cases hz : z = fullTrace x <;> simp [f, hz]
      simp only [hf, Finset.sum_sub_distrib, traceMass_total, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, fullTrace_mass, p]
    rw [← hsum, ← (show (∏ _ : Fin T, ∑ z, f z) = (∑ z, f z) ^ T by simp),
      Fintype.prod_sum (fun (_ : Fin T) z => f z)]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : ∀ i, z i ≠ fullTrace x
    · simp [hz, batchMass, f]
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      rw [ite_eq_right hz]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, not_ne_iff.mp hi])
  have hsuccess (x : Word n) :
      1 - (1 - p) ^ T ≤ ∑ z : Batch n T,
        if dec z = x then batchMass (traceMass x) z else 0 := by
    rw [← havoid x, ← ((law x).product T).total]
    change (∑ z : Batch n T, batchMass (traceMass x) z) - _ ≤ _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro z _
    change batchMass (traceMass x) z -
      (if ∀ i, z i ≠ fullTrace x then batchMass (traceMass x) z else 0) ≤
      if dec z = x then batchMass (traceMass x) z else 0
    by_cases hz : ∀ i, z i ≠ fullTrace x
    · rw [ite_eq_left hz, sub_self]
      split_ifs
      · exact ((law x).product T).nonneg z
      · exact le_rfl
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      have hlen : ∃ i, (z i).1.val = n :=
        ⟨i, by simp [not_ne_iff.mp hi, fullTrace]⟩
      have hfull : z (Classical.choose hlen) = fullTrace (dec z) := by
        simpa only [dec, dite_eq_left hlen] using
          fullTrace_eq_of_length _ (Classical.choose_spec hlen)
      rw [ite_eq_right hz, sub_zero]
      by_cases heq : dec z = x
      · simp [heq]
      · rw [ite_eq_right heq]
        have hzero : batchMass (traceMass x) z = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ (Classical.choose hlen))
          simp [hfull, fullTrace_mass, Ne.symm heq]
        rw [hzero]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hsuccess x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hscale : p * (2 : ℝ) ^ n = 1 := by dsimp [p]; rw [← mul_pow]; norm_num
  have h := mul_le_mul_of_nonneg_left hsum hp.le
  rw [← mul_assoc, hscale, one_mul] at h
  change (2 : ℝ) / 3 ≤ p * _
  linarith only [h, hT]

/-- Optimal uniform-prior guessing probability, obtained by maximizing separately at each batch. -/
private def optimal (n T : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ z : Batch n T,
    Finset.univ.sup' Finset.univ_nonempty (fun x : Word n => batchMass (traceMass x) z)

private theorem decoderSuccess_eq {n T : ℕ} (dec : Batch n T → Word n) :
    decoderSuccess dec = (2 : ℝ)⁻¹ ^ n * ∑ z, batchMass (traceMass (dec z)) z := by
  classical
  unfold decoderSuccess
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem decoderSuccess_le_optimal {n T : ℕ} (dec : Batch n T → Word n) :
    decoderSuccess dec ≤ optimal n T := by
  rw [decoderSuccess_eq, optimal]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun z _ => Finset.le_sup' (fun x => batchMass (traceMass x) z)
      (Finset.mem_univ (dec z))) (by positivity)

private theorem optimal_nonneg (n T : ℕ) : 0 ≤ optimal n T := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun z _ => (((law (fun _ => false : Word n)).product T).nonneg z).trans
    (Finset.le_sup' (fun x => batchMass (traceMass x) z) (Finset.mem_univ (fun _ => false)))

private theorem optimal_attained (n T : ℕ) :
    ∃ dec : Batch n T → Word n, decoderSuccess dec = optimal n T := by
  classical
  have h (z : Batch n T) := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun x : Word n => batchMass (traceMass x) z)
  choose dec _ hdec using h
  rw [show optimal n T = decoderSuccess dec by
    rw [decoderSuccess_eq, optimal]
    simp_rw [hdec]]
  exact ⟨dec, rfl⟩


open OAI.TraceReconstruction (Mask maskLaw maskWeight traceOfMask traceOfMask_length_le)

private theorem half_mem : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩

private def toTrace {n : ℕ} (w : List Bool) (hw : w.length ≤ n) : Trace n :=
  ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩

private theorem ofFn_toTrace {n : ℕ} (w : List Bool) (hw : w.length ≤ n) :
    List.ofFn (toTrace w hw).2 = w := List.ofFn_get w

private theorem trace_injective (n : ℕ) : Function.Injective (fun z : Trace n => List.ofFn z.2) := by
  rintro ⟨k, x⟩ ⟨l, y⟩ h
  have hk : k = l := Fin.ext (by simpa using congrArg List.length h)
  subst l
  cases List.ofFn_inj.mp h
  rfl

private def kept {n : ℕ} (x : Word n) (a : Mask n) : Trace n :=
  toTrace (traceOfMask x a) (traceOfMask_length_le x a)

private def joinTrace {n m : ℕ} (u : Trace n) (v : Trace m) : Trace (n + m) :=
  toTrace (List.ofFn u.2 ++ List.ofFn v.2) (by
    simp only [List.length_append, List.length_ofFn]
    exact Nat.add_le_add (Nat.le_of_lt_succ u.1.isLt) (Nat.le_of_lt_succ v.1.isLt))

private theorem law_eq_maskMap {n : ℕ} (x : Word n) :
    law x = (maskLaw (1 / 2) half_mem).map (kept x) := by
  classical
  apply FiniteLaw.ext
  funext z
  rw [FiniteLaw.map_mass]
  change deletionProb (1 / 2) (List.ofFn x) (List.ofFn z.2) = _
  rw [← TraceReconstructionWorstCaseBridge.fair_traceMass_eq]
  apply Finset.sum_congr rfl
  intro a _
  have h : kept x a = z ↔ traceOfMask x a = List.ofFn z.2 := by
    rw [← (trace_injective n).eq_iff]
    exact Iff.of_eq (congrArg (· = List.ofFn z.2) (ofFn_toTrace _ _))
  simp only [h]
  rfl

private theorem law_append {n m : ℕ} (x : Word n) (y : Word m) :
    law (Fin.append x y) = ((law x).prod (law y)).map (fun z => joinTrace z.1 z.2) := by
  classical
  have hkeep (a : Mask n) (b : Mask m) :
      kept (Fin.append x y) (Fin.append a b) = joinTrace (kept x a) (kept y b) := by
    apply trace_injective (n + m)
    change List.ofFn (toTrace (traceOfMask _ _) _).2 =
      List.ofFn (toTrace (List.ofFn (kept x a).2 ++ List.ofFn (kept y b).2) _).2
    rw [ofFn_toTrace, ofFn_toTrace]
    change traceOfMask (Fin.append x y) (Fin.append a b) =
      List.ofFn (toTrace (traceOfMask x a) _).2 ++ List.ofFn (toTrace (traceOfMask y b) _).2
    rw [ofFn_toTrace, ofFn_toTrace]
    exact OAI.TraceReconstruction.traceOfMask_append x y a b
  have hexpect (F : Trace (n + m) → ℝ) :
      (law (Fin.append x y)).expect F =
        (((law x).prod (law y)).map (fun z => joinTrace z.1 z.2)).expect F := by
    rw [FiniteLaw.expect_map, FiniteLaw.expect_prod, law_eq_maskMap x, law_eq_maskMap y,
      law_eq_maskMap (Fin.append x y), FiniteLaw.expect_map, FiniteLaw.expect_map]
    simp_rw [FiniteLaw.expect_map]
    unfold FiniteLaw.expect
    rw [← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ b : Mask m, maskWeight (1 / 2) (Fin.append a b) *
      F (kept (Fin.append x y) (Fin.append a b))) =
      maskWeight (1 / 2) a * ∑ b : Mask m, maskWeight (1 / 2) b *
        F (joinTrace (kept x a) (kept y b))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [OAI.TraceReconstruction.maskWeight_append, hkeep, mul_assoc]
  apply FiniteLaw.ext
  funext z
  simpa [FiniteLaw.expect, mul_ite] using hexpect (fun w => if w = z then 1 else 0)

private theorem batch_expect_append {n m T : ℕ} (x : Word n) (y : Word m)
    (F : Batch (n + m) T → ℝ) :
    ((law (Fin.append x y)).product T).expect F =
      (((law x).product T).prod ((law y).product T)).expect
        (fun z => F (fun i => joinTrace (z.1 i) (z.2 i))) := by
  rw [law_append, FiniteLaw.product_map_expect]
  unfold FiniteLaw.expect
  rw [← (Equiv.arrowProdEquivProdArrow (Fin T) (fun _ => Trace n) (fun _ => Trace m)).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  change (∏ i, traceMass x (z.1 i) * traceMass y (z.2 i)) * _ =
    ((∏ i, traceMass x (z.1 i)) * ∏ i, traceMass y (z.2 i)) * _
  rw [Finset.prod_mul_distrib]
  rfl

private theorem optimal_append_le (n m T : ℕ) :
    optimal (n + m) T ≤ optimal n T * optimal m T := by
  classical
  obtain ⟨dec, hdec⟩ := optimal_attained (n + m) T
  rw [← hdec, decoderSuccess, ← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]
  simp only [pow_add]
  let joined (s : Batch n T × Batch m T) := fun i => joinTrace (s.1 i) (s.2 i)
  have hsum (x : Word n) (y : Word m) :
      (∑ z : Batch (n + m) T,
        if dec z = Fin.append x y then batchMass (traceMass (Fin.append x y)) z else 0) =
      ∑ z : Batch n T × Batch m T, if dec (joined z) = Fin.append x y
        then batchMass (traceMass x) z.1 * batchMass (traceMass y) z.2 else 0 := by
    simpa only [FiniteLaw.expect, FiniteLaw.prod, FiniteLaw.product, law, batchMass,
      mul_ite, mul_one, mul_zero, joined] using
      batch_expect_append x y (fun z => if dec z = Fin.append x y then 1 else 0)
  change ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ m) * (∑ x : Word n, ∑ y : Word m,
    ∑ z : Batch (n + m) T, if dec z = Fin.append x y
      then batchMass (traceMass (Fin.append x y)) z else 0) ≤ _
  simp_rw [hsum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Word m)))
    (t := (Finset.univ : Finset (Batch n T × Batch m T)))]
  rw [Finset.sum_comm]
  let best (l : ℕ) (z : Batch l T) :=
    Finset.univ.sup' Finset.univ_nonempty (fun x : Word l => batchMass (traceMass x) z)
  have hp (z : Batch n T × Batch m T) :
      (∑ x : Word n, ∑ y : Word m, if dec (joined z) = Fin.append x y
        then batchMass (traceMass x) z.1 * batchMass (traceMass y) z.2 else 0) ≤
      best n z.1 * best m z.2 := by
    let xy := (Fin.appendEquiv n m).symm (dec (joined z))
    have he (x : Word n) (y : Word m) : dec (joined z) = Fin.append x y ↔ xy = (x, y) := by
      change dec (joined z) = (Fin.appendEquiv n m) (x, y) ↔
        (Fin.appendEquiv n m).symm (dec (joined z)) = (x, y)
      exact (Fin.appendEquiv n m).symm_apply_eq.symm
    rw [← Fintype.sum_prod_type' (fun (x : Word n) (y : Word m) =>
      if dec (joined z) = Fin.append x y then
        batchMass (traceMass x) z.1 * batchMass (traceMass y) z.2 else 0)]
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hx : batchMass (traceMass xy.1) z.1 ≤ best n z.1 :=
      Finset.le_sup' (fun x : Word n => batchMass (traceMass x) z.1) (Finset.mem_univ xy.1)
    have hy : batchMass (traceMass xy.2) z.2 ≤ best m z.2 :=
      Finset.le_sup' (fun y : Word m => batchMass (traceMass y) z.2) (Finset.mem_univ xy.2)
    exact mul_le_mul hx hy (((law xy.2).product T).nonneg z.2)
      (((law xy.1).product T).nonneg z.1 |>.trans hx)
  -- Both source words factor under the uniform prior, and the marked traces factor conditionally.
  have hprod :
      ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ m) *
        (∑ z : Batch n T × Batch m T, best n z.1 * best m z.2) =
      optimal n T * optimal m T := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    change _ = ((2 : ℝ)⁻¹ ^ n * ∑ z, best n z) * ((2 : ℝ)⁻¹ ^ m * ∑ z, best m z)
    ring
  rw [← hprod]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hp z) (by positivity)

private theorem optimal_zero (T : ℕ) : optimal 0 T = 1 := by
  obtain ⟨dec, hdec⟩ := optimal_attained 0 T
  rw [← hdec, decoderSuccess, pow_zero, one_mul]
  have h (y : Word 0) : (∑ z : Batch 0 T,
      if dec z = y then batchMass (traceMass y) z else 0) = 1 := by
    simp only [Subsingleton.elim (dec _) y, ite_true]
    exact ((law y).product T).total
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, pow_zero, one_nsmul]

private theorem optimal_blocks_le (n T k : ℕ) : optimal (n * k) T ≤ optimal n T ^ k := by
  induction k with
  | zero => simp [optimal_zero]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (optimal_append_le (n * k) n T).trans
      (mul_le_mul_of_nonneg_right ih (optimal_nonneg n T))


private theorem optimal_le_of_pair {n T : ℕ} {a b : Word n} (hab : a ≠ b)
    (hclose : (T : ℝ) * (∑ z, |traceMass a z - traceMass b z|) ≤ 1) :
    optimal n T ≤ 1 - (2 : ℝ)⁻¹ ^ n / 2 := by
  classical
  obtain ⟨dec, hdec⟩ := optimal_attained n T
  rw [← hdec, decoderSuccess_eq]
  let mass (x : Word n) (z : Batch n T) := batchMass (traceMass x) z
  have hpoint (z : Batch n T) :
      mass (dec z) z ≤ (∑ x, mass x z) - min (mass a z) (mass b z) := by
    let other := if dec z = a then b else a
    have hne : other ≠ dec z := by
      by_cases h : dec z = a
      · simp [other, h, Ne.symm hab]
      · simp [other, h, Ne.symm h]
    have hmin : min (mass a z) (mass b z) ≤ mass other z := by
      by_cases h : dec z = a <;> simp [other, h]
    have hle : mass other z ≤ ∑ x ∈ Finset.univ.erase (dec z), mass x z :=
      Finset.single_le_sum (fun x _ => ((law x).product T).nonneg z) (by simp [hne])
    rw [← Finset.sum_erase_add _ (fun x => mass x z) (Finset.mem_univ (dec z))]
    linarith only [hmin.trans hle]
  have htotal (x : Word n) : ∑ z, mass x z = 1 := ((law x).product T).total
  have hsum : (∑ z : Batch n T, ∑ x : Word n, mass x z) = (2 : ℝ) ^ n := by
    rw [Finset.sum_comm]
    simp [htotal]
  have hmin : (1 : ℝ) / 2 ≤ ∑ z, min (mass a z) (mass b z) := by
    have he (z : Batch n T) : min (mass a z) (mass b z) =
        (mass a z + mass b z - |mass a z - mass b z|) / 2 := by
      rcases le_total (mass a z) (mass b z) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp_rw [he, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, htotal]
    have hl1 : (∑ z, |mass a z - mass b z|) ≤ 1 :=
      (batch_l1_le (traceMass a) (traceMass b) (law a).nonneg (law b).nonneg
        (traceMass_total a) (traceMass_total b) T).trans hclose
    linarith only [hl1]
  have hle := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpoint z)
  rw [Finset.sum_sub_distrib, hsum] at hle
  have hscale : (2 : ℝ)⁻¹ ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  calc
    _ ≤ (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n - 1 / 2) :=
      mul_le_mul_of_nonneg_left (hle.trans (sub_le_sub_left hmin _)) (by positivity)
    _ = _ := by rw [mul_sub, hscale]; ring

private theorem small_pair (c : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n ≥ 2, ∃ a b : Word n, a ≠ b ∧
      (n : ℝ) ^ c * ∑ z, |traceMass a z - traceMass b z| < ε := by
  let w (n : ℕ) := OAI.TraceReconstruction.minTraceTV n (1 / 2)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((c : ℝ) + 1) * w n) atTop (𝓝 0) :=
    OAI.TraceReconstruction.superpolynomial_one_trace _ ⟨by norm_num, by norm_num⟩ _
      (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  let n := max K 2
  have hn : 2 ≤ n := le_max_right _ _
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n : ℝ) ^ c := by positivity
  have hbig : (n : ℝ) ^ ((c : ℝ) + 1) * w n < ε / 2 := hK n (le_max_left _ _)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast, pow_succ] at hbig
  let a₀ : Word n := fun _ => false
  let b₀ : Word n := fun _ => true
  have hdiff : a₀ ≠ b₀ := fun h => Bool.false_ne_true (congrFun h ⟨0, by omega⟩)
  have hnonneg : 0 ≤ w n :=
    OAI.TraceReconstruction.minTraceTV_nonneg_of_pair _ _ _ hdiff
  have hsmall : w n < ε / (2 * (n : ℝ) ^ c) := by
    apply (lt_div_iff₀ (by positivity)).2
    have hmul := mul_le_mul_of_nonneg_left hn₁ (mul_nonneg hp.le hnonneg)
    nlinarith only [hbig, hmul]
  have hnonempty : {t | ∃ a b : Word n, a ≠ b ∧
      t = OAI.TraceReconstruction.traceTV (1 / 2) a b}.Nonempty :=
    ⟨_, a₀, b₀, hdiff, rfl⟩
  obtain ⟨_, ⟨a, b, hab, rfl⟩, htv⟩ := exists_lt_of_csInf_lt hnonempty hsmall
  have hbridge : TraceReconstructionLowerBound.oneTraceTV a b =
      OAI.TraceReconstruction.traceTV (1 / 2) a b :=
    TraceReconstructionWorstCaseBridge.oneTraceTV_eq a b
  rw [← hbridge, TraceReconstructionLowerBound.oneTraceTV] at htv
  have h := (lt_div_iff₀ (show 0 < 2 * (n : ℝ) ^ c by positivity)).1 htv
  exact ⟨n, hn, a, b, hab, by linarith only [h]⟩

/-- Polynomially many traces in the logarithm of the input length cannot give
uniform-prior reconstruction success at least two thirds under fair deletion. -/
theorem disproof : ¬ Statement := by
  rintro ⟨C, c, hC, hbound⟩
  let D := C * (4 : ℝ) ^ c
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨n, hn, a, b, hab, hpair⟩ := small_pair c (1 / D) (by positivity)
  let k := 2 ^ (n + 2)
  let N := n * k
  have hk : 0 < k := by dsimp [k]; positivity
  have hN : 2 ≤ N := hn.trans (Nat.le_mul_of_pos_right _ hk)
  let T := traceReconAvgCaseSamples N (1 / 2)
  have hT : Feasible N T := by
    rw [show T = sInf {t | Feasible N t} from sample_eq N]
    obtain ⟨t, ht⟩ := exists_feasible N
    exact Nat.sInf_mem (show {t | Feasible N t}.Nonempty from ⟨t, ht⟩)
  obtain ⟨_, dec, hdec⟩ := hT
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnP : 0 < (n : ℝ) := by linarith
  have hlog : Real.log (N : ℝ) ≤ 4 * n := by
    have hl := Real.log_le_sub_one_of_pos hnP
    have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    change Real.log ((n * 2 ^ (n + 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
    have hmul := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [hl₂])
      (show 0 ≤ (n : ℝ) + 2 by positivity)
    linarith only [hl, hmul, hnR]
  have hlg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hTbound : (T : ℝ) ≤ D * (n : ℝ) ^ c := by
    apply (hbound N hN).trans
    simpa only [mul_pow, D, mul_assoc] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlg hlog c) hC.le
  have hclose : (T : ℝ) * (∑ z, |traceMass a z - traceMass b z|) ≤ 1 := by
    have hnonneg : 0 ≤ ∑ z, |traceMass a z - traceMass b z| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hTbound hnonneg
    have h2 := (lt_div_iff₀ hD).mp hpair
    nlinarith only [h1, h2]
  let u : ℝ := (2 : ℝ)⁻¹ ^ n / 2
  have hu₁ : 0 ≤ 1 - u := by
    have hp : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [u]
    linarith only [hp]
  have hku : (k : ℝ) * u = 2 := by
    dsimp [k, u]
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
    have hcancel : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) * 2 := by ring
      _ = 2 := by rw [hcancel, one_mul]
  have hsmall : optimal N T ≤ 1 / 3 := calc
    _ ≤ optimal n T ^ k := optimal_blocks_le n T k
    _ ≤ (1 - u) ^ k := pow_le_pow_left₀ (optimal_nonneg n T) (optimal_le_of_pair hab hclose) _
    _ ≤ Real.exp (-u) ^ k := pow_le_pow_left₀ hu₁ (by linarith [Real.add_one_le_exp (-u)]) _
    _ = Real.exp (-2) := by rw [← Real.exp_nat_mul, mul_neg, hku]
    _ ≤ 1 / 3 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
        (by linarith only [Real.add_one_le_exp 2])
  linarith only [hdec, decoderSuccess_le_optimal dec, hsmall]

end

end InfoTheory.Solutions.TraceReconstructionAverageCase
