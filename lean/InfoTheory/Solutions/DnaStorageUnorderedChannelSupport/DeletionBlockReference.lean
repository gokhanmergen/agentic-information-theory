import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.FiniteInformationRadius
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.ConverseAssembly
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.ProductDomination

/-!
# A common reference law for fixed binary deletion blocks
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

private theorem subseqCount_leading_pos (l tail : List Bool) : 0 < subseqCount (l ++ tail) l := by
  induction l with
  | nil => cases tail <;> simp [subseqCount]
  | cons a l ih =>
    rw [List.cons_append, subseqCount]
    simp only [ite_eq_left]
    omega

/-- Every bounded binary trace is reachable at interior deletion rates. -/
theorem deletionDMC_reachable (d : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)
    (b : ℕ) (y : Trace b) :
    ∃ x : Fin b → Bool, 0 < (deletionDMC d hd₀.le hd₁.le b).trans x y := by
  let l := traceList y
  let tail := List.replicate (b - l.length) false
  have hlen : (l ++ tail).length = b := by
    simp only [List.length_append, tail, List.length_replicate]
    exact Nat.add_sub_of_le (show l.length ≤ b from traceList_length_le y)
  let x (i : Fin b) := (l ++ tail).get (Fin.cast hlen.symm i)
  refine ⟨x, ?_⟩
  have hx : List.ofFn x = l ++ tail := by
    rw [← List.ofFn_get (l ++ tail)]
    exact (List.ofFn_congr hlen (l ++ tail).get).symm
  change 0 < deletionProb d (List.ofFn x) l
  rw [hx, deletionProb, ite_eq_left (by simp)]
  have hc : (0 : ℝ) < subseqCount (l ++ tail) l := by
    exact_mod_cast subseqCount_leading_pos l tail
  positivity

/-- The infimum supplies a fixed block and a common full-support law with
per-input mean log likelihood within `η` (in bits) of deletion capacity. -/
theorem exists_deletionBlock_reference (d : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (b : ℕ) (Q : ProbDist (Trace b)), 0 < b ∧
      (∀ y, 0 < Q.pmf y) ∧
      ∀ x, (∑ y, (deletionDMC d hd₀.le hd₁.le b).trans x y *
        Real.log ((deletionDMC d hd₀.le hd₁.le b).trans x y / Q.pmf y)) ≤
        (b : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 := by
  obtain ⟨b, hb, hr⟩ := exists_deletionBlock_below d (binaryDeletionCapacity d + η) (by linarith)
  obtain ⟨Q, hQ, hmean⟩ := finite_information_radius (deletionDMC d hd₀.le hd₁.le b)
    (deletionDMC_reachable d hd₀ hd₁ b)
  refine ⟨b, Q, hb, hQ, fun x => (hmean x).trans ?_⟩
  rw [deletionDMC_capacity]
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  exact (div_lt_iff₀ hb').mp hr |>.le.trans_eq (mul_comm _ _)

/-- Uniform domination for tagged full blocks. The slack and the loss
exponent are measured per original bit and are independent of the input. -/
theorem exists_taggedBlock_restriction (d : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (b : ℕ) (Q : ProbDist (Trace b)) (c : ℝ), 0 < b ∧ 0 < c ∧
      ∀ (t : ℕ) (x : Fin t → Fin b → Bool), ∃ G : (Fin t → Trace b) → ℝ,
        (∀ y, 0 ≤ G y ∧ G y ≤ ∏ i, (deletionDMC d hd₀.le hd₁.le b).trans (x i) (y i)) ∧
        (∀ y, G y ≤ Real.exp (((t * b : ℕ) : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2) *
          ∏ i, Q.pmf (y i)) ∧
        (∑ y, ((∏ i, (deletionDMC d hd₀.le hd₁.le b).trans (x i) (y i)) - G y)) ≤
          Real.exp (-c * ((t * b : ℕ) : ℝ)) := by
  classical
  let ξ := (η / 2) * Real.log 2
  have hξ : 0 < ξ := mul_pos (by linarith) (Real.log_pos (by norm_num))
  obtain ⟨b, Q, hb, hQ, hmean⟩ := exists_deletionBlock_reference d hd₀ hd₁
    (show 0 < η / 2 by linarith)
  let W := deletionDMC d hd₀.le hd₁.le b
  let score (x : Fin b → Bool) (y : Trace b) :=
    Real.log (W.trans x y / Q.pmf y) - ∑ z, W.trans x z * Real.log (W.trans x z / Q.pmf z)
  obtain ⟨U, hU⟩ := (Set.finite_range (fun p : (Fin b → Bool) × Trace b => |score p.1 p.2|)).bddAbove
  let B := max 1 U
  have hB : 0 < B := (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)
  let c := min B⁻¹ (ξ / (2 * B ^ 2)) * ξ / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨b, Q, c, hb, hc, fun t x => ?_⟩
  let P (i : Fin t) : ProbDist (Trace b) := ⟨W.trans (x i), W.nonneg (x i), W.sum_one (x i)⟩
  have hn : (Fintype.card (Fin t) : ℝ) ≤ ((t * b : ℕ) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.le_mul_of_pos_right t hb
  have hscore (i : Fin t) (y : Trace b) : |score (x i) y| ≤ B :=
    (hU ⟨(x i, y), rfl⟩).trans (le_max_right _ _)
  have hs : (∑ i : Fin t, ∑ y, (P i).pmf y * Real.log ((P i).pmf y / Q.pmf y)) ≤
      ((t * b : ℕ) : ℝ) * (binaryDeletionCapacity d + η / 2) * Real.log 2 := by
    calc
      _ ≤ ∑ _i : Fin t, (b : ℝ) * (binaryDeletionCapacity d + η / 2) * Real.log 2 :=
        Finset.sum_le_sum fun i _ => hmean (x i)
      _ = _ := by
        simp [mul_assoc]
  obtain ⟨G, hG, hdom, hmass⟩ := product_restriction_exp_bound P (fun _ => Q) (fun _ => hQ)
    hB hn hξ hscore hs
  refine ⟨G, hG, fun y => ?_, hmass⟩
  have he : ((t * b : ℕ) : ℝ) * (binaryDeletionCapacity d + η / 2) * Real.log 2 +
      ξ * ((t * b : ℕ) : ℝ) = ((t * b : ℕ) : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 := by
    dsimp [ξ]
    ring
  simpa only [he] using hdom y

/-- Restrict independent full-block traces with slack proportional to an
external normalization. The discarded mass has that normalization even
when the block tuple is empty. -/
theorem exists_taggedBlock_restriction_with_slack (d : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)
    {η ξ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ (b : ℕ) (Q : ProbDist (Trace b)) (c : ℝ), 0 < b ∧ 0 < c ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (N : ℝ) (hN : (Fintype.card I : ℝ) ≤ N)
        (x : I → Fin b → Bool), ∃ G : (I → Trace b) → ℝ,
        (∀ y, 0 ≤ G y ∧ G y ≤ ∏ i, (deletionDMC d hd₀.le hd₁.le b).trans (x i) (y i)) ∧
        (∀ y, G y ≤
          Real.exp ((Fintype.card I : ℝ) * b * (binaryDeletionCapacity d + η) * Real.log 2 + ξ * N) *
            ∏ i, Q.pmf (y i)) ∧
        (∑ y, ((∏ i, (deletionDMC d hd₀.le hd₁.le b).trans (x i) (y i)) - G y)) ≤
          Real.exp (-c * N) := by
  obtain ⟨b, Q, hb, hQ, hmean⟩ := exists_deletionBlock_reference d hd₀ hd₁ hη
  let W := deletionDMC d hd₀.le hd₁.le b
  let score (x : Fin b → Bool) (y : Trace b) :=
    Real.log (W.trans x y / Q.pmf y) - ∑ z, W.trans x z * Real.log (W.trans x z / Q.pmf z)
  obtain ⟨U, hU⟩ := (Set.finite_range (fun p : (Fin b → Bool) × Trace b => |score p.1 p.2|)).bddAbove
  let B := max 1 U
  have hB : 0 < B := (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)
  let c := min B⁻¹ (ξ / (2 * B ^ 2)) * ξ / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨b, Q, c, hb, hc, fun {I} _ _ N hN x => ?_⟩
  let P (i : I) : ProbDist (Trace b) := ⟨W.trans (x i), W.nonneg (x i), W.sum_one (x i)⟩
  have hscore (i : I) (y : Trace b) : |score (x i) y| ≤ B :=
    (hU ⟨(x i, y), rfl⟩).trans (le_max_right _ _)
  have hs : (∑ i : I, ∑ y, (P i).pmf y * Real.log ((P i).pmf y / Q.pmf y)) ≤
      (Fintype.card I : ℝ) * b * (binaryDeletionCapacity d + η) * Real.log 2 := by
    calc
      _ ≤ ∑ _i : I, (b : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 :=
        Finset.sum_le_sum fun i _ => hmean (x i)
      _ = _ := by simp [mul_assoc]
  exact product_restriction_exp_bound P (fun _ => Q) (fun _ => hQ) hB hN hξ hscore hs

run_cmd do
  for decl in [``deletionDMC_reachable, ``exists_deletionBlock_reference, ``exists_taggedBlock_restriction,
      ``exists_taggedBlock_restriction_with_slack] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
