import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.BlockConcatenation
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.PartitionPacking
import InfoTheory.Bridge.ChannelCoding

/-!
# Likelihood packing over all partitions of a received deletion trace
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge

private def likelihoodPass {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist X) (T : ℝ) (x : X) (y : Y) : Prop :=
  let q := (W.joint p).snd.pmf y
  0 < q ∧ T * q ≤ W.trans x y

open Classical in
private theorem likelihood_false_le {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist X) {T : ℝ} (hT : 0 < T) (y : Y) :
    (∑ x, if likelihoodPass W p T x y then p.pmf x else 0) ≤ T⁻¹ := by
  let q := (W.joint p).snd.pmf y
  by_cases hq : 0 < q
  · have hTq : 0 < T * q := mul_pos hT hq
    calc
      _ ≤ ∑ x, (p.pmf x * W.trans x y) / (T * q) := by
        apply Finset.sum_le_sum fun x _ => ?_
        by_cases hx : likelihoodPass W p T x y
        · rw [ite_eq_left hx]
          exact (le_div_iff₀ hTq).2 (mul_le_mul_of_nonneg_left hx.2 (p.nonneg _))
        · rw [ite_eq_right hx]
          exact div_nonneg (mul_nonneg (p.nonneg _) (W.nonneg _ _)) hTq.le
      _ = _ := by
        rw [← Finset.sum_div]
        change q / (T * q) = T⁻¹
        field_simp
  · have hno (x : X) : ¬likelihoodPass W p T x y := fun hx => hq hx.1
    simp [hno, inv_nonneg.mpr hT.le]

private theorem product_joint_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist X) (t : ℕ) :
    (W.power t).joint (iidDist p t) = jointIidDist (W.joint p) t := by
  cases h : (W.power t).joint (iidDist p t) with
  | mk w hw hs =>
    have he (xy : (Fin t → X) × (Fin t → Y)) : w xy = (jointIidDist (W.joint p) t).pmf xy := by
      have hk : w xy = ((W.power t).joint (iidDist p t)).pmf xy := by rw [h]
      rw [hk]
      change (∏ i, p.pmf (xy.1 i)) * (∏ i, W.trans (xy.1 i) (xy.2 i)) =
        ∏ i, p.pmf (xy.1 i) * W.trans (xy.1 i) (xy.2 i)
      exact (Finset.prod_mul_distrib).symm
    cases hj : jointIidDist (W.joint p) t with
    | mk q hq ht =>
      simp only [hj] at he
      congr
      exact funext he

private theorem true_partition_passes {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DMC X Y) (p : ProbDist X) (t : ℕ) (δ : ℝ)
    {x : Fin t → X} {y : Fin t → Y} (hxy : (x, y) ∈ jointTypicalSet (W.joint p) t δ) :
    likelihoodPass (W.power t) (iidDist p t)
      ((2 : ℝ) ^ ((t : ℝ) * (W.mutualInfo p - 3 * δ))) x y := by
  obtain ⟨hx, hy, hxy⟩ := mem_jointTypicalSet.mp hxy
  simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hxy
  rw [dmc_joint_fst] at hx
  let Q := (W.joint p).snd
  let H := (W.joint p)
  let A := (2 : ℝ) ^ ((t : ℝ) * (W.mutualInfo p - 3 * δ))
  have hpx : 0 < (iidDist p t).pmf x := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hx.1
  have hpy : 0 < (iidDist Q t).pmf y := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hy.1
  unfold likelihoodPass
  rw [product_joint_eq, jointIidDist_snd]
  refine ⟨hpy, ?_⟩
  apply (mul_le_mul_iff_right₀ hpx).mp
  calc
    _ = A * ((iidDist p t).pmf x * (iidDist Q t).pmf y) := by ring
    _ ≤ A * ((2 : ℝ) ^ (-((t : ℝ) * (shannonEntropy p - δ))) *
        (2 : ℝ) ^ (-((t : ℝ) * (shannonEntropy Q - δ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hx.2 hy.2 (iidDist Q t |>.nonneg y) (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-((t : ℝ) * (shannonEntropy H + δ))) := by
      dsimp [A]
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      change (2 : ℝ) ^ _ = _
      unfold DMC.mutualInfo mutualInfo
      rw [dmc_joint_fst]
      change (2 : ℝ) ^ ((t : ℝ) * (shannonEntropy p + shannonEntropy Q - shannonEntropy H - 3 * δ) +
        (-((t : ℝ) * (shannonEntropy p - δ)) + -((t : ℝ) * (shannonEntropy Q - δ)))) = _
      congr 1
      ring
    _ ≤ (jointIidDist H t).pmf (x, y) := hxy.1
    _ = _ := by
      rw [← product_joint_eq]
      change (iidDist p t).pmf x * (W.power t).trans x y = _
      ring

open Classical in
private theorem partition_false_le {X Y Z : Type*} [Fintype X] [Fintype Z] [DecidableEq Y]
    (P : ProbDist X) (test : X → Z → Prop) (f : Z → Y)
    (y : Y) {B : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (hcard : (Finset.univ.filter (fun z => f z = y)).card ≤ B)
    (hfalse : ∀ z, (∑ x, if test x z then P.pmf x else 0) ≤ v) :
    (∑ x, if ∃ z, f z = y ∧ test x z then P.pmf x else 0) ≤ (B : ℝ) * v := by
  classical
  let S := Finset.univ.filter (fun z => f z = y)
  have hpoint (x : X) : (if ∃ z, f z = y ∧ test x z then P.pmf x else 0) ≤
      ∑ z ∈ S, if test x z then P.pmf x else 0 := by
    split_ifs with h
    · obtain ⟨z, hz, ht⟩ := h
      have hmem : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      have hsum := Finset.single_le_sum (f := fun z => if test x z then P.pmf x else 0)
        (fun z _ => by split_ifs <;> simp [P.nonneg]) hmem
      simpa only [ht, ite_true] using hsum
    · exact Finset.sum_nonneg fun z _ => by split_ifs <;> simp [P.nonneg]
  calc
    _ ≤ ∑ x, ∑ z ∈ S, if test x z then P.pmf x else 0 := Finset.sum_le_sum fun x _ => hpoint x
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum (fun z _ => hfalse z)).trans
        (by simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hv)

set_option maxHeartbeats 2000000 in
/-- Finite ordered deletion codes from threshold decoding of every bounded
partition. The true-partition term may be supplied by the joint AEP. -/
theorem exists_ordered_partition_code {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {b r t n K : ℕ} (hlen : blockLength b r t = n) (hr : r ≤ b) (hK : 0 < K)
    (P : ProbDist (Fin b → Bool)) {δ α ε : ℝ} (hε : 0 < ε)
    (htrue : 1 - ∑ xy ∈ jointTypicalSet ((deletionDMC d hd₀ hd₁ b).joint P) t δ,
      (jointIidDist ((deletionDMC d hd₀ hd₁ b).joint P) t).pmf xy ≤ α)
    (hsmall : 2 * (α + (2 * K : ℝ) * ((b + 1 : ℕ) : ℝ) ^ (t + 1) *
      ((2 : ℝ) ^ ((t : ℝ) * ((deletionDMC d hd₀ hd₁ b).mutualInfo P - 3 * δ)))⁻¹) ≤ ε) :
    ∃ (enc : Fin K → Fin n → Bool) (dec : Trace n → Fin K), ∀ i,
      (∑ y, if dec y ≠ i then deletionProb d (List.ofFn (enc i)) (traceList y) else 0) ≤ ε := by
  classical
  let W := deletionDMC d hd₀ hd₁ b
  let U := iidDist P t
  let T := (2 : ℝ) ^ ((t : ℝ) * (W.mutualInfo P - 3 * δ))
  let tag (x : Fin t → Fin b → Bool) :=
    (dmcRow (W.power t) x).prod (dmcRow (deletionDMC d hd₀ hd₁ r) (fun _ => false))
  let f : (Fin t → Trace b) × Trace r → Trace n := blockTraceAtLength hlen
  let test (x : Fin t → Fin b → Bool) (z : (Fin t → Trace b) × Trace r) :=
    likelihoodPass (W.power t) U T x z.1
  have hTf : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  have hmiss :
      (∑ x, U.pmf x * ∑ z, if ¬test x z then (tag x).pmf z else 0) ≤ α := by
    have horig (x : Fin t → Fin b → Bool) :
        (∑ z, if ¬test x z then (tag x).pmf z else 0) =
          ∑ y, if ¬likelihoodPass (W.power t) U T x y then (W.power t).trans x y else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : likelihoodPass (W.power t) U T x y
      · simp [test, hy]
      · simp only [test, hy, not_false_eq_true, ite_true, tag]
        change (∑ z, (W.power t).trans x y * (dmcRow (deletionDMC d hd₀ hd₁ r) (fun _ => false)).pmf z) = _
        rw [← Finset.mul_sum, ProbDist.sum_one, mul_one]
    simp_rw [horig, Finset.mul_sum, mul_ite, mul_zero]
    rw [← Fintype.sum_prod_type']
    have hbound (xy : (Fin t → Fin b → Bool) × (Fin t → Trace b)) :
        (if ¬likelihoodPass (W.power t) U T xy.1 xy.2 then U.pmf xy.1 * (W.power t).trans xy.1 xy.2 else 0) ≤
        (if xy ∉ jointTypicalSet (W.joint P) t δ then (jointIidDist (W.joint P) t).pmf xy else 0) := by
      have he : U.pmf xy.1 * (W.power t).trans xy.1 xy.2 = (jointIidDist (W.joint P) t).pmf xy := by
        rw [← product_joint_eq]
        rfl
      by_cases hxy : xy ∈ jointTypicalSet (W.joint P) t δ
      · have hp := true_partition_passes W P t δ hxy
        simp [U, T, hxy, hp]
      · simp only [hxy, not_false_eq_true, ite_true, he]
        split_ifs
        · exact (jointIidDist (W.joint P) t).nonneg xy
        · exact le_rfl
    apply (Finset.sum_le_sum fun xy _ => hbound xy).trans
    let S := jointTypicalSet (W.joint P) t δ
    let J := jointIidDist (W.joint P) t
    have hsplit := Finset.sum_add_sum_compl S J.pmf
    rw [J.sum_one] at hsplit
    have hcomp : (∑ xy : (Fin t → Fin b → Bool) × (Fin t → Trace b),
        if xy ∉ S then J.pmf xy else 0) = ∑ xy ∈ Sᶜ, J.pmf xy := by
      symm
      have hf : Sᶜ = Finset.univ.filter (fun z => z ∉ S) := by ext z; simp
      rw [hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ S <;> simp [hz]
    change (∑ xy, if xy ∉ S then J.pmf xy else 0) ≤ α
    rw [hcomp]
    linarith only [hsplit, htrue]
  have hfalse (y : Trace n) : (∑ x, if ∃ z, f z = y ∧ test x z then U.pmf x else 0) ≤
      ((b + 1 : ℕ) : ℝ) ^ (t + 1) * T⁻¹ := by
    have hcard : (Finset.univ.filter (fun z => f z = y)).card ≤ (b + 1) ^ (t + 1) := by
      simpa only [f] using card_blockTrace_partitions_le hlen hr y
    have hh := partition_false_le (B := (b + 1) ^ (t + 1)) U test f y (inv_nonneg.mpr hTf.le) hcard
      (fun z => likelihood_false_le (W.power t) U hTf z.1)
    simpa only [Nat.cast_pow] using hh
  obtain ⟨book, decoder, hbook⟩ := exists_partition_codebook (K := 2 * K)
    (by omega) U tag test f hmiss (by
      intro y
      refine le_trans (le_of_eq ?_) (hfalse y)
      exact Finset.sum_congr rfl fun x _ => by
        by_cases h : ∃ z, f z = y ∧ test x z <;> simp [h])
  have hbook' : (∑ i, ∑ z, if decoder (f z) ≠ i then (tag (book i)).pmf z else 0) ≤ (K : ℝ) * ε := by
    refine hbook.trans ?_
    have hnon : 0 ≤ ((b + 1 : ℕ) : ℝ) ^ (t + 1) * T⁻¹ := by positivity
    have hmono := mul_le_mul_of_nonneg_right
      (show (((2 * K : ℕ) - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) by exact_mod_cast Nat.sub_le _ _) hnon
    have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl α) hmono)
      (show 0 ≤ (2 : ℝ) * K by positivity)
    have hh := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    dsimp [W, T] at h hh ⊢
    push_cast at h hh ⊢
    exact h.trans (by convert hh using 1 <;> ring)
  obtain ⟨book', dec, hdec⟩ := exists_partition_subcode hK tag f book decoder hε hbook'
  let w (i : Fin K) := concatBlockInputs t (book' i) (List.replicate r false)
  have hw (i : Fin K) : (w i).length = n := (concatBlockInputs_length _ _ (by simp)).trans hlen
  let enc (i : Fin K) (j : Fin n) := (w i).get (Fin.cast (hw i).symm j)
  have henc (i : Fin K) : List.ofFn (enc i) = w i := by
    rw [← List.ofFn_get (w i)]
    exact (List.ofFn_congr (hw i) (w i).get).symm
  refine ⟨enc, dec, fun i => ?_⟩
  have hpush (y : Trace n) : (∑ z, if f z = y then (tag (book' i)).pmf z else 0) =
      deletionProb d (List.ofFn (enc i)) (traceList y) := by
    rw [henc]
    have h := deletionProb_blockTraceAtLength d hlen (book' i) (List.replicate r false) (by simp) y
    simpa only [f, tag, dmcRow, ProbDist.prod, DMC.power, W, deletionDMC, traceList, List.ofFn_const] using h
  simp_rw [← hpush, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  have hsingle (z) : (∑ y : Trace n, if dec y ≠ i then
      if f z = y then (tag (book' i)).pmf z else 0 else 0) =
        if dec (f z) ≠ i then (tag (book' i)).pmf z else 0 := by
    rw [Finset.sum_eq_single (f z)]
    · simp
    · intro y _ hy
      by_cases hy' : dec y ≠ i <;> simp [hy', Ne.symm hy]
    · simp
  simpa only [hsingle] using hdec i

run_cmd do
  let decl := ``exists_ordered_partition_code
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
