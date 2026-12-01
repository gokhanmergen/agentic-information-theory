import InfoTheory.Problems.BernoulliCapacityPriorAtoms
import InfoTheory.Bridge.CoverThomas
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Certificate for `InfoTheory.Problems.BernoulliCapacityPriorAtoms`

The frozen statement asks whether the minimum support size `k_n = binomCapacityMinAtoms n`
of a capacity-achieving prior for the `n`-sample i.i.d. Bernoulli channel `Θ ∈ [0, 1] ↦ Bin(n, Θ)`
scales as `Θ(n^{2/3})` (Mattingly et al. 2018; Abbott–Machta 2019; Polyanskiy–Wu 2024, §13.3).

Certified here, about the exact objects of `Statement`:
* `binomProb_nonneg`, `binomProb_sum_one` — `binomProb n θ` is a valid probability distribution on
  `Fin (n + 1)` for every `θ ∈ [0, 1]`;
* `binomMI_nonneg`, `binomMI_le_log2`, `binomMI_le_logb` — every discrete prior satisfies
  `0 ≤ binomMI ≤ log₂(n + 1)`;
* `binomChannelCapacity_nonneg`, `binomChannelCapacity_le_log2`, `binomChannelCapacity_le_logb` —
  `0 ≤ binomChannelCapacity n ≤ log₂(n + 1)` (the capacity supremum is nonempty and bounded above);
* `one_le_binomChannelCapacity` — for every `n ≥ 1`, `1 ≤ binomChannelCapacity n` (attained by
  placing equal weights `1/2` at the endpoints `θ = 0` and `θ = 1`);
* `two_le_of_achieves_binomChannelCapacity` — for every `n ≥ 1`, no `0`-atom or `1`-atom prior
  achieves `binomChannelCapacity n`, so every achieving prior has `k ≥ 2`;
* **exact small-`n` regressions**:
  - `binomChannelCapacity_zero : binomChannelCapacity 0 = 0`,
  - `binomCapacityMinAtoms_zero : binomCapacityMinAtoms 0 = 1`,
  - `binomChannelCapacity_one : binomChannelCapacity 1 = 1`,
  - `binomCapacityMinAtoms_one : binomCapacityMinAtoms 1 = 2`.

Not certified: the asymptotic expansion `C_n = ½ log₂(n / (2πe)) + log₂ π + o(1)`, compactness
existence `k_n ≤ n + 1` for general `n`, or the conjectured `n^{2/3}` scaling (the open problem).
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.BernoulliCapacityPriorAtoms

open InfoTheory InfoTheory.Problems.BernoulliCapacityPriorAtoms

/-! ### 1. Binomial kernel validity -/

theorem binomProb_nonneg (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (s : Fin (n + 1)) :
    0 ≤ binomProb n θ s := by
  unfold binomProb
  have h1' : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  positivity

theorem binomProb_sum_one (n : ℕ) (θ : ℝ) :
    ∑ s : Fin (n + 1), binomProb n θ s = 1 := by
  unfold binomProb
  rw [Fin.sum_univ_eq_sum_range (fun m => (Nat.choose n m : ℝ) * θ ^ m * (1 - θ) ^ (n - m))]
  have h := add_pow θ (1 - θ) n
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun m _ => by ring).trans h.symm

theorem binomProb_zero (n : ℕ) (s : Fin (n + 1)) :
    binomProb n 0 s = if s.1 = 0 then 1 else 0 := by
  unfold binomProb
  split_ifs with hs
  · rw [hs]; simp
  · rw [zero_pow hs]; simp

theorem binomProb_one (n : ℕ) (s : Fin (n + 1)) :
    binomProb n 1 s = if s.1 = n then 1 else 0 := by
  unfold binomProb
  split_ifs with hs
  · rw [hs]; simp
  · have hlt : s.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) hs
    have hne : n - s.1 ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    rw [sub_self, zero_pow hne]; simp

/-! ### 2. Mutual information and channel capacity bounds -/

theorem mutualInfo_le_shannonEntropy_snd {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) : mutualInfo P ≤ shannonEntropy P.snd := by
  have h := InfoTheory.Bridge.condEntropy_nonneg (P.map Prod.swap)
  unfold condEntropy at h
  rw [InfoTheory.Bridge.shannonEntropy_swap, InfoTheory.Bridge.snd_map_swap] at h
  unfold mutualInfo
  linarith

theorem mutualInfo_le_shannonEntropy_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) : mutualInfo P ≤ shannonEntropy P.fst := by
  have h := InfoTheory.Bridge.condEntropy_nonneg P
  unfold condEntropy at h
  unfold mutualInfo
  linarith

theorem binomMI_nonneg (n : ℕ) {k : ℕ} (atoms : Fin k → ℝ)
    (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k)) :
    0 ≤ binomMI n atoms hatoms w :=
  InfoTheory.Bridge.mutualInfo_nonneg (binomJoint n atoms hatoms w)

theorem binomMI_le_log2 (n : ℕ) {k : ℕ} (atoms : Fin k → ℝ)
    (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k)) :
    binomMI n atoms hatoms w ≤ log2 ((n : ℝ) + 1) := by
  have h1 := mutualInfo_le_shannonEntropy_snd (binomJoint n atoms hatoms w)
  have h2 := InfoTheory.Bridge.shannonEntropy_le_log2_card (binomJoint n atoms hatoms w).snd
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  exact le_trans h1 h2

theorem binomMI_le_logb (n : ℕ) {k : ℕ} (atoms : Fin k → ℝ)
    (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k)) :
    binomMI n atoms hatoms w ≤ Real.logb 2 ((n : ℝ) + 1) := by
  simpa [Real.logb, log2] using binomMI_le_log2 n atoms hatoms w

private lemma binomCapacitySet_nonempty (n : ℕ) :
    ({ v : ℝ | ∃ (k : ℕ) (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
      (w : ProbDist (Fin k)), v = binomMI n atoms hatoms w }).Nonempty :=
  ⟨binomMI n (fun _ : Fin 1 => (0 : ℝ)) (fun _ => ⟨le_rfl, zero_le_one⟩) ProbDist.uniform,
    1, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ProbDist.uniform, rfl⟩

private lemma binomCapacitySet_bddAbove (n : ℕ) :
    BddAbove { v : ℝ | ∃ (k : ℕ) (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
      (w : ProbDist (Fin k)), v = binomMI n atoms hatoms w } := by
  refine ⟨log2 ((n : ℝ) + 1), ?_⟩
  rintro v ⟨k, atoms, hatoms, w, rfl⟩
  exact binomMI_le_log2 n atoms hatoms w

theorem binomChannelCapacity_nonneg (n : ℕ) : 0 ≤ binomChannelCapacity n := by
  apply Real.sSup_nonneg
  rintro v ⟨k, atoms, hatoms, w, rfl⟩
  exact binomMI_nonneg n atoms hatoms w

theorem binomChannelCapacity_le_log2 (n : ℕ) :
    binomChannelCapacity n ≤ log2 ((n : ℝ) + 1) := by
  apply csSup_le (binomCapacitySet_nonempty n)
  rintro v ⟨k, atoms, hatoms, w, rfl⟩
  exact binomMI_le_log2 n atoms hatoms w

theorem binomChannelCapacity_le_logb (n : ℕ) :
    binomChannelCapacity n ≤ Real.logb 2 ((n : ℝ) + 1) := by
  simpa [Real.logb, log2] using binomChannelCapacity_le_log2 n

/-! ### 3. Two-endpoint prior `{0, 1}` achieves `1` bit for all `n ≥ 1` -/

private def endpointAtoms : Fin 2 → ℝ := fun j => if j.1 = 0 then 0 else 1

private lemma endpointAtoms_mem : ∀ j : Fin 2, 0 ≤ endpointAtoms j ∧ endpointAtoms j ≤ 1 := by
  intro j
  fin_cases j <;> simp [endpointAtoms]

private lemma negPLogP_half : negPLogP (1 / 2 : ℝ) = 1 / 2 := by
  unfold negPLogP log2
  have hnot : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  rw [one_div, Real.log_inv]
  field_simp [hlog2]

theorem binomMI_two_endpoints (n : ℕ) (hn : 1 ≤ n) :
    binomMI n endpointAtoms endpointAtoms_mem ProbDist.uniform = 1 := by
  set P := binomJoint n endpointAtoms endpointAtoms_mem ProbDist.uniform
  have hfst_pmf : ∀ j : Fin 2, P.fst.pmf j = 1 / 2 := fun j => by
    change ∑ s : Fin (n + 1), (ProbDist.uniform : ProbDist (Fin 2)).pmf j *
        binomProb n (endpointAtoms j) s = 1 / 2
    rw [← Finset.mul_sum, binomProb_sum_one, mul_one]
    simp [ProbDist.uniform]
  have hH_fst : shannonEntropy P.fst = 1 := by
    unfold shannonEntropy
    rw [Fin.sum_univ_two, hfst_pmf 0, hfst_pmf 1, negPLogP_half]
    norm_num
  let s0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let sn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hs0_ne_sn : s0 ≠ sn := by
    intro h
    have := congrArg Fin.val h
    simp only [s0, sn] at this
    omega
  have hsnd_pmf : ∀ s : Fin (n + 1), P.snd.pmf s =
      (if s = s0 then (1 / 2 : ℝ) else 0) + (if s = sn then (1 / 2 : ℝ) else 0) := by
    intro s
    change ∑ j : Fin 2, (ProbDist.uniform : ProbDist (Fin 2)).pmf j *
      binomProb n (endpointAtoms j) s = _
    rw [Fin.sum_univ_two]
    have h0 : endpointAtoms 0 = 0 := by simp [endpointAtoms]
    have h1 : endpointAtoms 1 = 1 := by simp [endpointAtoms]
    rw [h0, h1, binomProb_zero, binomProb_one]
    have hs0 : (s.1 = 0) ↔ (s = s0) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    have hsn : (s.1 = n) ↔ (s = sn) := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [hs0, hsn, ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat]
    split_ifs <;> ring
  have hH_snd : shannonEntropy P.snd = 1 := by
    unfold shannonEntropy
    rw [Finset.sum_eq_add s0 sn hs0_ne_sn (fun s _ ⟨hs0, hsn⟩ => by
      rw [hsnd_pmf s]
      simp [hs0, hsn, negPLogP])]
    · rw [hsnd_pmf s0, hsnd_pmf sn]
      simp only [ite_true, hs0_ne_sn, hs0_ne_sn.symm, ite_false, add_zero, zero_add, negPLogP_half]
      norm_num
    · exact fun h => absurd (Finset.mem_univ s0) h
    · exact fun h => absurd (Finset.mem_univ sn) h
  have hH_joint : shannonEntropy P = 1 := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hrow0 : ∑ s : Fin (n + 1), negPLogP (P.pmf (0, s)) = 1 / 2 := by
      rw [Finset.sum_eq_single s0]
      · have : P.pmf (0, s0) = 1 / 2 := by
          change (ProbDist.uniform : ProbDist (Fin 2)).pmf 0 * binomProb n (endpointAtoms 0) s0 = 1 / 2
          have h0 : endpointAtoms 0 = 0 := by simp [endpointAtoms]
          rw [h0, binomProb_zero]
          simp [s0, ProbDist.uniform]
        rw [this, negPLogP_half]
      · intro s _ hs
        have : P.pmf (0, s) = 0 := by
          change (ProbDist.uniform : ProbDist (Fin 2)).pmf 0 * binomProb n (endpointAtoms 0) s = 0
          have h0 : endpointAtoms 0 = 0 := by simp [endpointAtoms]
          have hne : s.1 ≠ 0 := fun h => hs (Fin.ext h)
          rw [h0, binomProb_zero]
          simp [hne]
        rw [this]; simp [negPLogP]
      · intro h; exact absurd (Finset.mem_univ s0) h
    have hrow1 : ∑ s : Fin (n + 1), negPLogP (P.pmf (1, s)) = 1 / 2 := by
      rw [Finset.sum_eq_single sn]
      · have : P.pmf (1, sn) = 1 / 2 := by
          change (ProbDist.uniform : ProbDist (Fin 2)).pmf 1 * binomProb n (endpointAtoms 1) sn = 1 / 2
          have h1 : endpointAtoms 1 = 1 := by simp [endpointAtoms]
          rw [h1, binomProb_one]
          simp [sn, ProbDist.uniform]
        rw [this, negPLogP_half]
      · intro s _ hs
        have : P.pmf (1, s) = 0 := by
          change (ProbDist.uniform : ProbDist (Fin 2)).pmf 1 * binomProb n (endpointAtoms 1) s = 0
          have h1 : endpointAtoms 1 = 1 := by simp [endpointAtoms]
          have hne : s.1 ≠ n := fun h => hs (Fin.ext h)
          rw [h1, binomProb_one]
          simp [hne]
        rw [this]; simp [negPLogP]
      · intro h; exact absurd (Finset.mem_univ sn) h
    rw [hrow0, hrow1]
    norm_num
  show mutualInfo P = 1
  unfold mutualInfo
  rw [hH_fst, hH_snd, hH_joint]
  norm_num

theorem one_le_binomChannelCapacity (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ binomChannelCapacity n := by
  rw [← binomMI_two_endpoints n hn]
  exact le_csSup (binomCapacitySet_bddAbove n)
    ⟨2, endpointAtoms, endpointAtoms_mem, ProbDist.uniform, rfl⟩

/-! ### 4. At least 2 atoms are needed for `n ≥ 1`, and exact regressions `n = 0, 1` -/

theorem binomMI_one_atom (n : ℕ) (atoms : Fin 1 → ℝ)
    (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin 1)) :
    binomMI n atoms hatoms w = 0 := by
  apply le_antisymm _ (binomMI_nonneg n atoms hatoms w)
  have h1 := mutualInfo_le_shannonEntropy_fst (binomJoint n atoms hatoms w)
  have h2 := InfoTheory.Bridge.shannonEntropy_le_log2_card (binomJoint n atoms hatoms w).fst
  simp only [Fintype.card_fin, Nat.cast_one, log2, Real.log_one, zero_div] at h2
  exact le_trans h1 h2

theorem two_le_of_achieves_binomChannelCapacity (n : ℕ) (hn : 1 ≤ n) {k : ℕ}
    (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1) (w : ProbDist (Fin k))
    (hach : binomMI n atoms hatoms w = binomChannelCapacity n) :
    2 ≤ k := by
  by_contra hlt
  have hle1 : k = 0 ∨ k = 1 := by omega
  rcases hle1 with rfl | rfl
  · have hsum := w.sum_one
    simp at hsum
  · have hzero := binomMI_one_atom n atoms hatoms w
    have hone := one_le_binomChannelCapacity n hn
    linarith

theorem binomChannelCapacity_one : binomChannelCapacity 1 = 1 := by
  apply le_antisymm _ (one_le_binomChannelCapacity 1 le_rfl)
  have h := binomChannelCapacity_le_log2 1
  simp only [Nat.cast_one] at h
  have hlog2 : log2 ((1 : ℝ) + 1) = 1 := by
    unfold log2
    have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
    norm_num [div_self hne]
  linarith

theorem binomCapacityMinAtoms_one : binomCapacityMinAtoms 1 = 2 := by
  set S : Set ℕ := { k : ℕ | ∃ (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
    (w : ProbDist (Fin k)), binomMI 1 atoms hatoms w = binomChannelCapacity 1 }
  have h2mem : 2 ∈ S := by
    refine ⟨endpointAtoms, endpointAtoms_mem, ProbDist.uniform, ?_⟩
    rw [binomMI_two_endpoints 1 le_rfl, binomChannelCapacity_one]
  apply le_antisymm
  · exact Nat.sInf_le h2mem
  · exact le_csInf ⟨2, h2mem⟩ (fun k hk => by
      rcases hk with ⟨atoms, hatoms, w, hach⟩
      exact two_le_of_achieves_binomChannelCapacity 1 le_rfl atoms hatoms w hach)

theorem binomChannelCapacity_zero : binomChannelCapacity 0 = 0 := by
  apply le_antisymm _ (binomChannelCapacity_nonneg 0)
  have h := binomChannelCapacity_le_log2 0
  simp only [Nat.cast_zero, zero_add, log2, Real.log_one, zero_div] at h
  exact h

theorem binomCapacityMinAtoms_zero : binomCapacityMinAtoms 0 = 1 := by
  set S : Set ℕ := { k : ℕ | ∃ (atoms : Fin k → ℝ) (hatoms : ∀ j, 0 ≤ atoms j ∧ atoms j ≤ 1)
    (w : ProbDist (Fin k)), binomMI 0 atoms hatoms w = binomChannelCapacity 0 }
  have h1mem : 1 ∈ S := by
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ProbDist.uniform, ?_⟩
    rw [binomMI_one_atom, binomChannelCapacity_zero]
  apply le_antisymm
  · exact Nat.sInf_le h1mem
  · exact le_csInf ⟨1, h1mem⟩ (fun k hk => by
      rcases hk with ⟨atoms, hatoms, w, _⟩
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      have hsum := w.sum_one
      simp at hsum)

end InfoTheory.Known.Certificates.BernoulliCapacityPriorAtoms
