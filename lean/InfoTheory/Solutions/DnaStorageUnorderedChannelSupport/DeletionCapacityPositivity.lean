import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.AlternatingRunProduct
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.AlternatingRunBounds
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.BlockCapacity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Strict positivity of ordered binary deletion capacity

For each deletion probability choose a sufficiently long alternating-run
symbol. Its two surviving lengths carry almost one bit, and the entropy
of the rare length tags tends to zero per symbol.
-/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge
open Known.Operational (probDist_eq_of_pmf)

/-- Fixed alphabet bounds needed in the alternating-run lower bound. -/
private theorem runParameters {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) :
    ∃ k : ℕ, 0 < k ∧ 3 * d ^ k ≤ 1 / 2 ∧
      binaryEntropy (3 * d ^ k) + 3 * d ^ k * log2 (4 * k + 1 : ℕ) ≤ 1 / 8 ∧
      5 / (9 * (k : ℝ) * (1 - d)) ≤ 1 / 2 ∧
      binaryEntropy (5 / (9 * (k : ℝ) * (1 - d))) ≤ 1 / 2 := by
  have hentropy {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
      (h₀ : ∀ᶠ k in atTop, 0 ≤ f k) :
      Tendsto (fun k => binaryEntropy (f k)) atTop (𝓝 0) := by
    have hc : Tendsto (fun k => Real.binEntropy (f k) / Real.log 2) atTop (𝓝 0) := by
      simpa using ((Real.binEntropy_continuous.continuousAt (x := 0)).tendsto.comp hf).div_const
        (Real.log 2)
    apply hc.congr'
    filter_upwards [h₀, (tendsto_order.1 hf).2 1 zero_lt_one] with k hk₀ hk₁
    exact (Known.binaryEntropy_eq_binEntropy hk₀ hk₁.le).symm
  have hp : 0 < 1 - d := sub_pos.mpr hd₁
  have ht : Tendsto (fun k : ℕ => 3 * d ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd₀.le hd₁).const_mul 3
  have hB := hentropy ht (Filter.Eventually.of_forall fun k => by positivity)
  have hscale : Tendsto (fun k : ℕ => (k : ℝ) * d ^ k) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hd₀.le hd₁
  have hdom : Tendsto (fun k : ℕ => (12 * ((k : ℝ) * d ^ k) + 3 * d ^ k) / Real.log 2)
      atTop (𝓝 0) := by
    simpa using ((hscale.const_mul 12).add ht).div_const (Real.log 2)
  have hlog (k : ℕ) : 3 * d ^ k * log2 (4 * k + 1 : ℕ) ≤
      (12 * ((k : ℝ) * d ^ k) + 3 * d ^ k) / Real.log 2 := by
    unfold log2
    push_cast
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (4 : ℝ) * k + 1)
    have ha : Real.log (4 * (k : ℝ) + 1) ≤ 4 * (k : ℝ) + 1 := by linarith
    convert mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3 * d ^ k) using 1 <;> ring
  have he : Tendsto (fun k : ℕ => 5 / (9 * (k : ℝ) * (1 - d))) atTop (𝓝 0) := by
    have hden := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 9)
    exact tendsto_const_nhds.div_atTop (hden.atTop_mul_const hp)
  have hE := hentropy he (Filter.Eventually.of_forall fun k => by positivity)
  obtain ⟨k, hk, htag₀, htagH, htaglog, herr, herrH⟩ :=
    (show ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 3 * d ^ k < 1 / 2 ∧
      binaryEntropy (3 * d ^ k) < 1 / 16 ∧
      (12 * ((k : ℝ) * d ^ k) + 3 * d ^ k) / Real.log 2 < 1 / 16 ∧
      5 / (9 * (k : ℝ) * (1 - d)) < 1 / 2 ∧
      binaryEntropy (5 / (9 * (k : ℝ) * (1 - d))) < 1 / 2 from by
      filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.1 ht).2 (1 / 2 : ℝ) (by norm_num),
        (tendsto_order.1 hB).2 (1 / 16 : ℝ) (by norm_num), (tendsto_order.1 hdom).2 (1 / 16 : ℝ) (by norm_num),
        (tendsto_order.1 he).2 (1 / 2 : ℝ) (by norm_num), (tendsto_order.1 hE).2 (1 / 2 : ℝ) (by norm_num)]
        with k hk a b c e f
      exact ⟨hk, a, b, c, e, f⟩).exists
  exact ⟨k, by omega, htag₀.le, by linarith [hlog k], herr.le, herrH.le⟩

private theorem runBlockMI_lower {k : ℕ} (hk : 0 < k) {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1)
    (htag : 3 * d ^ k ≤ 1 / 2)
    (htagH : binaryEntropy (3 * d ^ k) + 3 * d ^ k * log2 (4 * k + 1 : ℕ) ≤ 1 / 8)
    (herr : 5 / (9 * (k : ℝ) * (1 - d)) ≤ 1 / 2)
    (herrH : binaryEntropy (5 / (9 * (k : ℝ) * (1 - d))) ≤ 1 / 2)
    (m : ℕ) :
    (m : ℝ) / 4 ≤ binaryDeletionMaxMI d (m * (5 * k)) := by
  classical
  let hd : 1 - d ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  let W := runPairDMC k d hd
  let U : ProbDist Bool := ProbDist.uniform
  let P := W.joint U
  let J := jointIidDist P m
  let T : (Fin m → RunPair k) → (Fin (m * 2) → Option (RunLength k)) :=
    runTagVector ∘ flattenRunPairs
  have hbit :
      (1 / 2 : ℝ) ≤ mutualInfo P := by
    have hv := bit_mutualInfo_ge_one_sub_errorEntropy P decodeRunPair (dmc_joint_fst W U)
    let e := estErrorProb P decodeRunPair
    let a := 5 / (9 * (k : ℝ) * (1 - d))
    have he₀ : 0 ≤ e := estErrorProb_nonneg P _
    have hea : e ≤ a := runPair_error_le hk hd (by linarith)
    have ha_half : a ≤ (2 : ℝ)⁻¹ := by simpa only [one_div] using herr
    have hmono := Real.binEntropy_strictMonoOn.monotoneOn
      (show e ∈ Set.Icc 0 (2 : ℝ)⁻¹ from ⟨he₀, hea.trans ha_half⟩)
      (show a ∈ Set.Icc 0 (2 : ℝ)⁻¹ from ⟨he₀.trans hea, ha_half⟩) hea
    have hmono' : binaryEntropy e ≤ binaryEntropy a := by
      rw [Known.binaryEntropy_eq_binEntropy he₀ (by linarith [hea, herr]),
        Known.binaryEntropy_eq_binEntropy (he₀.trans hea) (by linarith [herr])]
      exact div_le_div_of_nonneg_right hmono (Real.log_pos (by norm_num)).le
    linarith
  have hvanish (f : RunPair k → ℝ)
      (hf : f = (fun z => if z.1.val = 0 then 1 else 0) ∨
        f = (fun z => if z.2.val = 0 then 1 else 0)) :
      (∑ z, P.snd.pmf z * f z) ≤ d ^ k := by
    simp only [ProbDist.snd, DMC.joint, P, W, runPairDMC, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun x => U.pmf x * d ^ k) fun x _ => ?_).trans_eq ?_
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (U.nonneg x)
      rcases hf with rfl | rfl
      · simp only [mul_ite, mul_one, mul_zero]
        rw [(runPair_vanishing x hd).1]
        exact pow_le_pow_of_le_one hd₀.le hd₁.le (le_firstRun k x)
      · simp only [mul_ite, mul_one, mul_zero]
        rw [(runPair_vanishing x hd).2]
        exact pow_le_pow_of_le_one hd₀.le hd₁.le (le_secondRun k x)
    · rw [← Finset.sum_mul, U.sum_one, one_mul]
  have htags : shannonEntropy (J.snd.map T) ≤ (m : ℝ) / 4 := by
    unfold T
    rw [← map_comp_eq]
    have hcoords (i : Fin (m * 2)) :
        (∑ z, if (z i).val = 0 then (J.snd.map flattenRunPairs).pmf z else 0) ≤ d ^ k := by
      let j : Fin m := ⟨i.val / 2, by have := i.isLt; omega⟩
      let f (z : RunPair k) : ℝ :=
        if (if i.val % 2 = 0 then z.1.val else z.2.val) = 0 then 1 else 0
      have hf := sum_pmf_mul_comp J.snd flattenRunPairs
        (fun z => if (z i).val = 0 then (1 : ℝ) else 0)
      simp only [mul_ite, mul_zero, mul_one] at hf
      rw [← hf, show J.snd = iidDist P.snd m from jointIidDist_snd P m]
      calc
        _ = ∑ z : Fin m → RunPair k, (iidDist P.snd m).pmf z * f (z j) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h : i.val % 2 = 0 <;> simp [flattenRunPairs, f, h, j]
        _ = ∑ z, P.snd.pmf z * f z := iidDist_sum_coord P.snd f j
        _ ≤ _ := by
          apply hvanish
          by_cases h : i.val % 2 = 0
          · exact Or.inl (by funext z; simp [f, h])
          · exact Or.inr (by funext z; simp [f, h])

    refine (runTagVector_vanishing_entropy_le (by omega) _ (by positivity) htag hcoords).trans ?_
    have hscaled := mul_le_mul_of_nonneg_left htagH (show 0 ≤ (m : ℝ) * 2 by positivity)
    push_cast at hscaled ⊢
    linarith only [hscaled]
  have hrecover (x : Fin m → Bool) (z : Fin m → RunPair k) (hz : J.pmf (x, z) ≠ 0) :
      recoverRunPairs (runBlocksTrace z, T z) = z := by
    apply recoverRunPairs_eq
    intro i
    apply runPairRow_support (x := x i) (d := d) (hd := hd)
    intro hi
    apply hz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [P, W, DMC.joint, runPairDMC, hi])
  have hobs := mutualInfo_le_observed_add_tag J runBlocksTrace T recoverRunPairs hrecover
  have hJ : (m : ℝ) / 2 ≤ mutualInfo J := by
    rw [mutualInfo_jointIidDist]
    nlinarith [mul_le_mul_of_nonneg_left hbit (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let V := deletionDMC d hd₀.le hd₁.le (m * (5 * k))
  let I := iidDist U m
  have hmap : J.map (fun z => (z.1, runBlocksTrace z.2)) =
      (dmcPrecomp V (@runBlocksInput k m)).joint I := by
    apply probDist_eq_of_pmf
    rintro ⟨x, y⟩
    simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.sum_eq_single x]
    · simp only [true_and]
      change (∑ z, if runBlocksTrace z = y then J.pmf (x, z) else 0) =
        I.pmf x * deletionProb d (List.ofFn (@runBlocksInput k m x)) (traceList y)
      rw [← runBlocksTrace_row d hd x y]
      simp only [ProbDist.map, piProdDist, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h : runBlocksTrace z = y
      · simp only [h, ite_true]
        change (∏ i, U.pmf (x i) * (runPairRow k (x i) d hd).pmf (z i)) =
          (∏ i, U.pmf (x i)) * ∏ i, (runPairRow k (x i) d hd).pmf (z i)
        exact Finset.prod_mul_distrib
      · simp [h]
    · intro x' hx' hne
      simp [hne]
    · simp
  rw [hmap, dmcPrecomp_mutualInfo_eq] at hobs
  have hc := Known.mutualInfo_le_capacity V (I.map (@runBlocksInput k m))
  change mutualInfo (V.joint (I.map (@runBlocksInput k m))) ≤ V.capacity at hc
  rw [deletionDMC_capacity] at hc
  linarith

/-- One quarter of a bit per alternating-run symbol at all multiples of a
sufficiently long symbol length. -/
theorem binaryDeletionMaxMI_alternatingRuns {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, (m : ℝ) / 4 ≤ binaryDeletionMaxMI d (m * (5 * k)) := by
  obtain ⟨k, hk, htag, htagH, herr, herrH⟩ := runParameters hd₀ hd₁
  exact ⟨k, hk, runBlockMI_lower hk hd₀ hd₁ htag htagH herr herrH⟩

/-- For each interior deletion probability there is a positive kernel-checked
lower bound on the capacity, obtained at multiples of the alternating-run
symbol length and transferred by subadditivity. -/
theorem binaryDeletionCapacity_pos {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) :
    0 < binaryDeletionCapacity d := by
  obtain ⟨k, hk, hblocks⟩ := binaryDeletionMaxMI_alternatingRuns hd₀ hd₁
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply (show 0 < 1 / (20 * (k : ℝ)) by positivity).trans_le
  apply le_deletionCapacity_of_multiple_bounds d hd₀.le hd₁.le (show 0 < 5 * k by omega)
  intro m hm
  rw [Nat.mul_comm (5 * k) m]
  refine le_trans (le_of_eq ?_) (hblocks m)
  push_cast
  field_simp <;> norm_num

run_cmd do
  for decl in [``binaryDeletionMaxMI_alternatingRuns, ``binaryDeletionCapacity_pos] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
