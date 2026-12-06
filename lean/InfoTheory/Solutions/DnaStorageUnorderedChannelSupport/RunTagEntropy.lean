import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.AlternatingRuns
import InfoTheory.Bridge.ChannelCoding

/-!
# Entropy cost of rare revealed run lengths
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge

/-- An optional payload costs the entropy of its presence bit plus the
presence probability times the payload log-cardinality. -/
theorem optional_entropy_le {A : Type*} [Fintype A] (P : ProbDist (Option A)) :
    let e := ∑ a, P.pmf (some a)
    shannonEntropy P ≤ binaryEntropy e + e * log2 (Fintype.card A : ℝ) := by
  dsimp only
  let e := ∑ a, P.pmf (some a)
  have he : 0 ≤ e := Finset.sum_nonneg fun a _ => P.nonneg _
  have htotal : P.pmf none + e = 1 := by
    have hp := P.sum_one
    rw [Fintype.sum_option] at hp
    linarith
  have hnone : P.pmf none = 1 - e := by linarith
  by_cases hzero : e = 0
  · have hsome (a : A) : P.pmf (some a) = 0 := by
      have h := Finset.single_le_sum (f := fun a => P.pmf (some a))
        (fun a _ => P.nonneg _) (Finset.mem_univ a)
      apply le_antisymm _ (P.nonneg _)
      exact h.trans_eq hzero
    change _ ≤ binaryEntropy e + e * _
    rw [hzero, zero_mul, add_zero, binaryEntropy]
    have h1 : P.pmf none = 1 := by linarith
    simp [shannonEntropy, Fintype.sum_option, hsome, h1, negPLogP, log2]
  have hep : 0 < e := lt_of_le_of_ne he (Ne.symm hzero)
  let Q : ProbDist A := {
    pmf a := P.pmf (some a) / e
    nonneg := fun a => div_nonneg (P.nonneg _) he
    sum_one := by rw [← Finset.sum_div]; exact div_self hzero
  }
  have hmass (a : A) : P.pmf (some a) = e * Q.pmf a := by
    change _ = e * (P.pmf (some a) / e)
    field_simp
  have hentropy : shannonEntropy P = binaryEntropy e + e * shannonEntropy Q := by
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_option, hnone, add_comm (negPLogP e)]
    simp_rw [hmass, negPLogP_mul he (Q.nonneg _), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Q.sum_one, one_mul]
    ring
  change _ ≤ binaryEntropy e + e * _
  rw [hentropy]
  haveI : Nonempty A := by
    by_contra! h
    letI := h
    simpa using Q.sum_one
  exact add_le_add_right (mul_le_mul_of_nonneg_left (shannonEntropy_le_log2_card Q) hep.le) _

/-- The total revelation cost for a vector when each run's tag probability
is at most `e`. No independence of the tags is needed. -/
theorem runTagVector_entropy_le {q n : ℕ} (hq : 0 < q)
    (P : ProbDist (Fin n → Option (Fin q))) {e : ℝ} (he : 0 ≤ e) (he₂ : e ≤ 1 / 2)
    (hreveal : ∀ i, (∑ a : Fin q, (P.map (fun z => z i)).pmf (some a)) ≤ e) :
    shannonEntropy P ≤ (n : ℝ) * (binaryEntropy e + e * log2 q) := by
  apply (shannonEntropy_pi_le_sum n P).trans
  have hcoord (i : Fin n) : shannonEntropy (P.map (fun z => z i)) ≤ binaryEntropy e + e * log2 q := by
    apply (optional_entropy_le (P.map (fun z => z i))).trans
    let v := ∑ a : Fin q, (P.map (fun z => z i)).pmf (some a)
    change binaryEntropy v + v * log2 (Fintype.card (Fin q) : ℝ) ≤ _
    have hv₀ : 0 ≤ v := Finset.sum_nonneg fun a _ => (P.map (fun z => z i)).nonneg _
    have hv : v ≤ e := hreveal i
    have hlog : 0 ≤ log2 (q : ℝ) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
        (Real.log_pos (by norm_num)).le
    rw [Known.binaryEntropy_eq_binEntropy hv₀ (by linarith [hv, he₂]),
      Known.binaryEntropy_eq_binEntropy he (by linarith), Fintype.card_fin]
    have hmono : Real.binEntropy v ≤ Real.binEntropy e :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hv₀, by linarith [he₂, hv]⟩
        ⟨he, by norm_num at he₂ ⊢; exact he₂⟩ hv
    exact add_le_add (div_le_div_of_nonneg_right hmono (Real.log_pos (by norm_num)).le)
      (mul_le_mul_of_nonneg_right hv hlog)
  exact (Finset.sum_le_sum fun i _ => hcoord i).trans_eq (by simp [mul_add])

run_cmd do
  for decl in [``optional_entropy_le, ``runTagVector_entropy_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
