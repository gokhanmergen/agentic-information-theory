import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit
import InfoTheory.Bridge.ChannelCoding

/-!
# Subadditivity of finite deletion mutual information

Splitting the input reveals two independent conditional traces. Removing their
boundary by concatenation can only reduce mutual information.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open InfoTheory.Bridge

private theorem pmf_ext {Y : Type*} [Fintype Y] {P Q : ProbDist Y}
    (h : ∀ y, P.pmf y = Q.pmf y) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

private def taggedProduct {X A B Y Z : Type*}
    [Fintype X] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z]
    (U : DMC A Y) (V : DMC B Z) (a : X → A) (b : X → B) : DMC X (Y × Z) where
  trans x yz := U.trans (a x) yz.1 * V.trans (b x) yz.2
  nonneg x yz := mul_nonneg (U.nonneg _ _) (V.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, V.sum_one, mul_one, U.sum_one]

private lemma taggedProduct_mi_le {X A B Y Z : Type*}
    [Fintype X] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z]
    (U : DMC A Y) (V : DMC B Z) (a : X → A) (b : X → B) (P : ProbDist X) :
    (taggedProduct U V a b).mutualInfo P ≤ U.mutualInfo (P.map a) + V.mutualInfo (P.map b) := by
  classical
  let J := ((taggedProduct U V a b).joint P).snd
  have hfst : J.fst = (U.joint (P.map a)).snd := by
    apply pmf_ext
    intro y
    change (∑ z : Z, ∑ x : X, P.pmf x * (U.trans (a x) y * V.trans (b x) z)) =
      ∑ u : A, (P.map a).pmf u * U.trans u y
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.mul_sum, V.sum_one, mul_one]
    exact sum_pmf_mul_comp P a (fun u => U.trans u y)
  have hsnd : J.snd = (V.joint (P.map b)).snd := by
    apply pmf_ext
    intro z
    change (∑ y : Y, ∑ x : X, P.pmf x * (U.trans (a x) y * V.trans (b x) z)) =
      ∑ v : B, (P.map b).pmf v * V.trans v z
    rw [Finset.sum_comm]
    simp_rw [mul_comm (U.trans _ _), ← mul_assoc, ← Finset.mul_sum, U.sum_one, mul_one]
    exact sum_pmf_mul_comp P b (fun v => V.trans v z)
  have hrow (x : X) :
      dmcRow (taggedProduct U V a b) x = (dmcRow U (a x)).prod (dmcRow V (b x)) := rfl
  have hcond :
      (∑ x : X, P.pmf x * shannonEntropy (dmcRow (taggedProduct U V a b) x)) =
      (∑ u : A, (P.map a).pmf u * shannonEntropy (dmcRow U u)) +
      (∑ v : B, (P.map b).pmf v * shannonEntropy (dmcRow V v)) := by
    simp_rw [hrow, shannonEntropy_prod, mul_add, Finset.sum_add_distrib]
    rw [sum_pmf_mul_comp P a (fun u => shannonEntropy (dmcRow U u)),
      sum_pmf_mul_comp P b (fun v => shannonEntropy (dmcRow V v))]
  have hout := shannonEntropy_subadd J
  rw [hfst, hsnd] at hout
  simp only [Known.mutualInfo_eq_entropy_output_sub]
  change shannonEntropy J - _ ≤ _
  unfold shannonEntropy dmcRow at hcond
  linarith

private noncomputable def taggedDeletion (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (n m : ℕ) :
    DMC (Fin (n + m) → Bool) (Trace n × Trace m) :=
  taggedProduct (deletionDMC d hd₀ hd₁ n) (deletionDMC d hd₀ hd₁ m)
    (fun x i => x (Fin.castAdd m i)) (fun x i => x (Fin.natAdd n i))

private theorem taggedDeletion_joint_map (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (n m : ℕ) (P : ProbDist (Fin (n + m) → Bool)) :
    ((taggedDeletion d hd₀ hd₁ n m).joint P).map (Prod.map id appendTrace) =
      (deletionDMC d hd₀ hd₁ (n + m)).joint P := by
  classical
  apply pmf_ext
  intro s
  obtain ⟨x,y⟩ := s
  simp only [ProbDist.map, DMC.joint, Prod.map, id_eq, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  have h (x' : Fin (n + m) → Bool) :
      (∑ yz : Trace n × Trace m, if x' = x ∧ appendTrace yz = y then
          P.pmf x' * (taggedDeletion d hd₀ hd₁ n m).trans x' yz else 0) =
        if x' = x then P.pmf x * (deletionDMC d hd₀ hd₁ (n + m)).trans x y else 0 := by
    by_cases hx : x' = x
    · subst x'
      simp only [true_and, ite_true]
      have term (yz : Trace n × Trace m) :
          (if appendTrace yz = y then P.pmf x * (taggedDeletion d hd₀ hd₁ n m).trans x yz else 0) =
          P.pmf x * (if appendTrace yz = y then (taggedDeletion d hd₀ hd₁ n m).trans x yz else 0) := by
        by_cases h : appendTrace yz = y <;> simp [h]
      simp_rw [term]
      rw [← Finset.mul_sum]
      congr 1
      change (∑ yz : Trace n × Trace m, if appendTrace yz = y then
          deletionProb d (List.ofFn (fun i => x (Fin.castAdd m i))) (traceList yz.1) *
            deletionProb d (List.ofFn (fun i => x (Fin.natAdd n i))) (traceList yz.2)
          else 0) = deletionProb d (List.ofFn x) (traceList y)
      rw [deletionProb_taggedSplit d _ _ (by simp) (by simp)]
      congr 1
      exact (List.ofFn_add (f := x)).symm
    · simp [hx]
  change (∑ x' : Fin (n + m) → Bool, ∑ yz : Trace n × Trace m,
    if x' = x ∧ appendTrace yz = y then
      P.pmf x' * (taggedDeletion d hd₀ hd₁ n m).trans x' yz else 0) = _
  simp_rw [h]
  simp

/-- Finite-block mutual information is subadditive in the ordered deletion channel. -/
theorem deletionBlock_subadditive (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (n m : ℕ) :
    binaryDeletionMaxMI d (n + m) ≤ binaryDeletionMaxMI d n + binaryDeletionMaxMI d m := by
  simp_rw [← deletionDMC_capacity d hd₀ hd₁]
  apply csSup_le (Known.capacity_set_nonempty _)
  rintro _ ⟨P, rfl⟩
  calc
    _ ≤ (taggedDeletion d hd₀ hd₁ n m).mutualInfo P := by
      unfold DMC.mutualInfo
      rw [← taggedDeletion_joint_map d hd₀ hd₁ n m P]
      exact mutualInfo_map_right_le _ _
    _ ≤
        (deletionDMC d hd₀ hd₁ n).mutualInfo (P.map (fun x i => x (Fin.castAdd m i))) +
        (deletionDMC d hd₀ hd₁ m).mutualInfo (P.map (fun x i => x (Fin.natAdd n i))) :=
      taggedProduct_mi_le _ _ _ _ P
    _ ≤ _ := add_le_add (Known.mutualInfo_le_capacity _ _) (Known.mutualInfo_le_capacity _ _)

/-- Repeating a block cannot increase the mutual information per input symbol. -/
theorem deletionBlock_mul_le (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (n k : ℕ) :
    binaryDeletionMaxMI d (k * n) ≤ (k : ℝ) * binaryDeletionMaxMI d n := by
  induction k with
  | zero =>
      have hzero : binaryDeletionMaxMI d 0 = 0 := by
        rw [← deletionDMC_capacity d hd₀ hd₁]
        apply le_antisymm _ (Known.capacity_nonneg _)
        apply csSup_le (Known.capacity_set_nonempty _)
        rintro _ ⟨P, rfl⟩
        simpa [log2] using Known.dmc_mutualInfo_le_log_card_input (deletionDMC d hd₀ hd₁ 0) P
      simp [hzero]
  | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact (deletionBlock_subadditive d hd₀ hd₁ _ _).trans (add_le_add ih le_rfl)

/-- A lower bound at every positive multiple of one length gives a lower bound on capacity. -/
theorem le_deletionCapacity_of_multiple_bounds (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {k : ℕ} (hk : 0 < k) (r : ℝ)
    (h : ∀ n : ℕ, 0 < n → r * (k * n : ℕ) ≤ binaryDeletionMaxMI d (k * n)) :
    r ≤ binaryDeletionCapacity d := by
  unfold binaryDeletionCapacity
  have hne : {q : ℝ | ∃ n : ℕ, 0 < n ∧ q = binaryDeletionMaxMI d n / (n : ℝ)}.Nonempty :=
    ⟨_, 1, Nat.one_pos, rfl⟩
  apply le_csInf hne
  rintro _ ⟨n, hn, rfl⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (le_div_iff₀ hn').2
  apply (mul_le_mul_iff_right₀ hk').1
  have ht := (h n hn).trans (deletionBlock_mul_le d hd₀ hd₁ n k)
  push_cast at ht
  convert ht using 1
  ring

run_cmd do
  for decl in [``deletionBlock_subadditive, ``deletionBlock_mul_le,
      ``le_deletionCapacity_of_multiple_bounds] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
