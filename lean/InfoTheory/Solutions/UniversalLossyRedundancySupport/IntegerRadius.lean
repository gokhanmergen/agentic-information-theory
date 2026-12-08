import InfoTheory.Known.Certificates.UniversalLossyRedundancy
import InfoTheory.Solutions.UniversalLossyRedundancySupport.BackwardChannel
import Lean.Util.CollectAxioms

/-!
# Integer Hamming radii in the semifaithful model

Rounding the distortion threshold down to the nearest attainable Hamming
distortion preserves the admissible codes. Over a regular interior class, the
change in the minimax redundancy is therefore exactly the change in the
single-letter entropy term.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.UniversalLossyRedundancySupport

open Problems.UniversalLossyRedundancy
open Known.Certificates.UniversalLossyRedundancy
open Bridge (expectedDist rateDistortion_zero_le_shannonEntropy)

private def hammingCount {m n : ℕ} (x y : Fin n → Fin m) : ℕ :=
  ∑ i, if x i = y i then 0 else 1

private theorem hammingDist_sum {m n : ℕ} (x y : Fin n → Fin m) :
    ∑ i, (hammingDist m).dist (x i) (y i) = (hammingCount x y : ℝ) := by
  unfold hammingCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = y i <;> simp [Problems.UniversalLossyRedundancy.hammingDist, h]

/-- A code meets a real Hamming threshold exactly when it meets its integer radius. -/
theorem isDSemifaithfulCode_floor {m n M : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (enc : (Fin n → Fin m) → Fin M) (dec : Fin M → (Fin n → Fin m)) (len : Fin M → ℕ) :
    IsDSemifaithfulCode m (hammingDist m) D n M enc dec len ↔
    IsDSemifaithfulCode m (hammingDist m) ((⌊(n : ℝ) * D⌋₊ : ℝ) / n) n M enc dec len := by
  unfold IsDSemifaithfulCode
  refine and_congr_right fun hn => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply forall_congr'
  intro x
  rw [hammingDist_sum, one_div_mul_eq_div, div_le_iff₀ hn', mul_comm D (n : ℝ),
    div_le_div_iff_of_pos_right hn']
  exact (Nat.le_floor_iff (mul_nonneg hn'.le hD)).symm.trans
    (Nat.cast_le (α := ℝ)).symm

private theorem probDist_eq_pmf_local {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : P.pmf = Q.pmf) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

private theorem rateDistortion_hamming_at_zero {m : ℕ} (P : ProbDist (Fin m)) :
    rateDistortion P (hammingDist m) 0 = shannonEntropy P := by
  refine le_antisymm (rateDistortion_zero_le_shannonEntropy P _ (by simp [Problems.UniversalLossyRedundancy.hammingDist])) ?_
  let Q := P.map fun x => (x, x)
  have hQfst : Q.fst = P := by
    apply probDist_eq_pmf_local
    funext x
    simp only [Q, ProbDist.fst, ProbDist.map]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro z _
      have hz : (z, z) ≠ (x, y) := by
        simpa using fun (hx : z = x) (hzy : z = y) => hy (hzy.symm.trans hx)
      simp [hz]
    · simp
  have hQdist : expectedDist Q (hammingDist m) ≤ 0 := by
    unfold expectedDist Q
    rw [← Bridge.sum_pmf_mul_comp P (fun x => (x, x)) (fun xy => (hammingDist m).dist xy.1 xy.2)]
    simp [Problems.UniversalLossyRedundancy.hammingDist]
  unfold rateDistortion
  refine le_csInf ⟨mutualInfo Q, Q, hQfst, hQdist, rfl⟩ ?_
  rintro _ ⟨J, hfst, hdist, rfl⟩
  change expectedDist J (hammingDist m) ≤ 0 at hdist
  have hoff (x y : Fin m) (hxy : x ≠ y) : J.pmf (x, y) = 0 := by
    have hterm := Finset.single_le_sum (f := fun xy => J.pmf xy *
      (hammingDist m).dist xy.1 xy.2)
      (fun xy _ => mul_nonneg (J.nonneg xy) ((hammingDist m).nonneg _ _))
      (Finset.mem_univ (x, y))
    have hle := hterm.trans hdist
    exact le_antisymm (by simpa [Problems.UniversalLossyRedundancy.hammingDist, hxy] using hle) (J.nonneg _)
  have hsnd (y : Fin m) : J.snd.pmf y = J.pmf (y,y) := by
    change ∑ x, J.pmf (x,y) = _
    exact Finset.sum_eq_single y (fun x _ hxy => hoff x y hxy) (by simp)
  have hent : shannonEntropy J = shannonEntropy J.snd := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro y _
    rw [hsnd, Finset.sum_eq_single y]
    · intro x _ hxy
      rw [hoff x y hxy]
      simp [negPLogP]
    · simp
  unfold mutualInfo
  rw [hfst, hent]
  linarith

/-- The exact correction to the minimax rate from rounding the allowed number of errors. -/
theorem minimaxLossyRedundancyOn_floor_add {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {D : ℝ}
    (hD₀ : 0 ≤ D) (hD₁ : D < 1 - 1 / (m : ℝ))
    {S : Set (ProbDist (Fin m))} (hS : S.Nonempty)
    (hreg : ∀ P ∈ S, ∀ x, D / ((m : ℝ) - 1) ≤ P.pmf x) :
    let D' : ℝ := (⌊(n : ℝ) * D⌋₊ : ℝ) / n
    minimaxLossyRedundancyOn m (hammingDist m) D S n =
      minimaxLossyRedundancyOn m (hammingDist m) D' S n +
        (binaryEntropy D + D * log2 ((m : ℝ) - 1) -
          (binaryEntropy D' + D' * log2 ((m : ℝ) - 1))) := by
  dsimp only
  set D' : ℝ := (⌊(n : ℝ) * D⌋₊ : ℝ) / n with hD'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD'₀ : 0 ≤ D' := by positivity
  have hD'D : D' ≤ D := by
    rw [hD', div_le_iff₀ hn', mul_comm D (n : ℝ)]
    exact Nat.floor_le (mul_nonneg hn'.le hD₀)
  have hm' : (0 : ℝ) < (m : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let B (z : ℝ) := binaryEntropy z + z * log2 ((m : ℝ) - 1)
  have hB0 : B 0 = 0 := by simp [B, binaryEntropy, negPLogP, log2]
  have hrate (z : ℝ) (hz₀ : 0 ≤ z) (hzD : z ≤ D) (P : ProbDist (Fin m)) (hP : P ∈ S) :
      rateDistortion P (hammingDist m) z = shannonEntropy P - B z := by
    rcases hz₀.eq_or_lt with rfl | hz
    · rw [hB0, sub_zero, rateDistortion_hamming_at_zero]
    · exact rateDistortion_hamming_regular hm hz (hzD.trans_lt hD₁) P
        (fun x => (div_le_div_of_nonneg_right hzD hm'.le).trans (hreg P hP x))
  let T := minimaxSet m (hammingDist m) D S n
  let T' := minimaxSet m (hammingDist m) D' S n
  have hT : T.Nonempty := ⟨_, losslessCode_mem (by omega) hD₀ hn S⟩
  have hT' : T'.Nonempty := ⟨_, losslessCode_mem (by omega) hD'₀ hn S⟩
  obtain ⟨P, hP⟩ := hS
  have hbT : BddBelow T := ⟨_, minimaxSet_lower hP⟩
  have hbT' : BddBelow T' := ⟨_, minimaxSet_lower hP⟩
  let c := B D - B D'
  change sInf T = sInf T' + c
  have hf {v : ℝ} (hv : v ∈ T') : v + c ∈ T := by
    rcases hv with ⟨M, enc, dec, len, hc, hv⟩
    refine ⟨M, enc, dec, len, (isDSemifaithfulCode_floor hD₀ enc dec len).mpr hc, ?_⟩
    intro p hp
    linarith [hv p hp, hrate D hD₀ le_rfl p hp, hrate D' hD'₀ hD'D p hp]
  have hg {v : ℝ} (hv : v ∈ T) : v - c ∈ T' := by
    rcases hv with ⟨M, enc, dec, len, hc, hv⟩
    refine ⟨M, enc, dec, len, (isDSemifaithfulCode_floor hD₀ enc dec len).mp hc, ?_⟩
    intro p hp
    linarith [hv p hp, hrate D hD₀ le_rfl p hp, hrate D' hD'₀ hD'D p hp]
  refine le_antisymm ?_ ?_
  · have h : sInf T - c ≤ sInf T' := le_csInf hT' fun v hv => by
      linarith [csInf_le hbT (hf hv)]
    linarith
  · exact le_csInf hT fun v hv => by linarith [csInf_le hbT' (hg hv)]

run_cmd do
  for decl in [`isDSemifaithfulCode_floor, `minimaxLossyRedundancyOn_floor_add] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "Nonstandard axioms in {decl}: {axioms}"

end InfoTheory.Solutions.UniversalLossyRedundancySupport
