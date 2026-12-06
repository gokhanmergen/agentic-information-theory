import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.EmpiricalCover
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.PrefixCoverConverse
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedSplit

/-!
# Covers of finite deletion output mixtures

A fixed empirical family covers every input mixture. Its index type retains
the order of the sampled input words, so its cardinality is explicit.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- The frozen trace alphabet has (2^{n+1}-1) elements. -/
theorem card_trace_add_one (n : ℕ) : Fintype.card (Trace n) + 1 = 2 ^ (n + 1) := by
  classical
  have hcard (k : ℕ) : Fintype.card (Trace k) = ∑ j : Fin (k + 1), 2 ^ j.val := by
    simp [Trace, Fintype.card_sigma]
  induction n with
  | zero => simp [hcard]
  | succ n ih =>
    rw [hcard] at ih ⊢
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- One empirical cover index is a list of (J) binary input words. -/
theorem card_prefixCover_indices (k J : ℕ) :
    Fintype.card (Fin J → Fin k → Bool) = 2 ^ (k * J) := by
  simp [pow_mul]

/-- Build a fixed empirical cover from a common small-loss row restriction.
The lower bound on its mass floor comes from the uniform trace law. -/
theorem deletion_empirical_cover (d : ℝ) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (n : ℕ) (Q : ProbDist (Trace n)) (G : (Fin n → Bool) → Trace n → ℝ)
    {T δ u : ℝ} (hT : 0 ≤ T) (hu₀ : 0 < u) (hu₁ : u ≤ 1)
    (hG : ∀ x y, 0 ≤ G x y ∧ G x y ≤ (deletionDMC d hd₀ hd₁ n).trans x y ∧
      G x y ≤ T * Q.pmf y)
    (hδ : ∀ x, (∑ y, ((deletionDMC d hd₀ hd₁ n).trans x y - G x y)) ≤ δ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ V : (Fin J → Fin n → Bool) → ProbDist (Trace n),
      (∀ s y, u / ((2 : ℝ) ^ (n + 1)) ≤ (V s).pmf y) ∧
      ∀ P : ProbDist (Fin n → Bool), ∃ s,
        (∑ y, |((deletionDMC d hd₀ hd₁ n).joint P).snd.pmf y - (V s).pmf y|) ≤
          Real.sqrt (T / J) + 2 * δ + 2 * u := by
  let W := deletionDMC d hd₀ hd₁ n
  let U : ProbDist (Trace n) := ProbDist.uniform
  let V (s : Fin J → Fin n → Bool) := thickenedOutput (empiricalOutput W hJ s) U hu₀.le hu₁
  refine ⟨V, ?_, fun P => ?_⟩
  · intro s y
    have hcard : (Fintype.card (Trace n) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.le.intro (card_trace_add_one n)
    have hpos : 0 < (Fintype.card (Trace n) : ℝ) := by exact_mod_cast Fintype.card_pos
    calc
      _ ≤ u / (Fintype.card (Trace n) : ℝ) :=
        div_le_div_of_nonneg_left hu₀.le hpos hcard
      _ = u * U.pmf y := by simp [U, ProbDist.uniform, div_eq_mul_inv]
      _ ≤ _ := le_add_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr hu₁) ((empiricalOutput W hJ s).nonneg y))
  · obtain ⟨s, _, hs⟩ := exists_thickened_empirical_cover W P Q U G hT hu₀.le hu₁ hG hδ hJ
    exact ⟨s, hs⟩

/-- A positive floor on a component controls the ratio of any probability
law to that component. -/
theorem prefixCover_likelihood_le {Y : Type*} [Fintype Y]
    (P V : ProbDist Y) {v : ℝ} (hv : 0 < v) (hV : ∀ y, v ≤ V.pmf y) (y : Y) :
    P.pmf y / V.pmf y ≤ v⁻¹ := by
  have hVy : 0 < V.pmf y := hv.trans_le (hV y)
  have hP : P.pmf y ≤ 1 :=
    (Finset.single_le_sum (fun z _ => P.nonneg z) (Finset.mem_univ y)).trans_eq P.sum_one
  calc
    _ ≤ 1 / V.pmf y := div_le_div_of_nonneg_right hP hVy.le
    _ ≤ _ := by simpa only [one_div] using (inv_le_inv₀ hVy hv).mpr (hV y)

run_cmd do
  for decl in [``card_trace_add_one, ``card_prefixCover_indices, ``deletion_empirical_cover,
      ``prefixCover_likelihood_le] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
