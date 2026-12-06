import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.TaggedConverse

/-!
# Restrictions for a prefix and suffix sharing a hidden permutation

The prefix is averaged over one hidden choice. Conditional suffix rows
are averaged with the same posterior weights, so the suffix domination
bound is inherited uniformly.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- A convex mixture of finite probability rows. -/
def mixRows {I X : Type*} [Fintype I] [Fintype X] (P : ProbDist I)
    (W : I → ProbDist X) : ProbDist X where
  pmf x := ∑ i, P.pmf i * (W i).pmf x
  nonneg x := Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg _) ((W i).nonneg _)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ProbDist.sum_one, mul_one]
    exact P.sum_one

private noncomputable def posteriorWeights {I Y : Type*} [Fintype I] [Fintype Y]
    (P : ProbDist I) (W : I → ProbDist Y) (y : Y) : ProbDist I := by
  let m := (mixRows P W).pmf y
  by_cases h : 0 < m
  · exact {
      pmf i := P.pmf i * (W i).pmf y / m
      nonneg i := div_nonneg (mul_nonneg (P.nonneg _) ((W i).nonneg _)) h.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  · exact P

private theorem mixture_mul_posteriorWeights {I Y : Type*} [Fintype I] [Fintype Y]
    (P : ProbDist I) (W : I → ProbDist Y) (y : Y) (i : I) :
    (mixRows P W).pmf y * (posteriorWeights P W y).pmf i = P.pmf i * (W i).pmf y := by
  unfold posteriorWeights
  dsimp only
  split_ifs with h
  · dsimp only
    field_simp [h.ne']
  · have hm : (mixRows P W).pmf y = 0 := le_antisymm (not_lt.mp h) ((mixRows P W).nonneg _)
    rw [hm, zero_mul]
    apply le_antisymm (mul_nonneg (P.nonneg _) ((W i).nonneg _))
    calc
      _ ≤ (mixRows P W).pmf y := Finset.single_le_sum
        (fun j _ => mul_nonneg (P.nonneg _) ((W j).nonneg _)) (Finset.mem_univ i)
      _ = 0 := hm

/-- Combine a prefix restriction with suffix restrictions that are
uniform over the hidden choice. -/
theorem shared_mixture_restriction {I Y Z : Type*} [Fintype I] [Fintype Y] [Fintype Z]
    (P : ProbDist I) (U : I → ProbDist Y) (W : I → ProbDist Z) (Q : ProbDist Y)
    (V : ProbDist Z) (G : Y → ℝ) (H : I → Z → ℝ) {A B δ ε : ℝ}
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ (mixRows P U).pmf y ∧ G y ≤ A * Q.pmf y)
    (hH : ∀ i z, 0 ≤ H i z ∧ H i z ≤ (W i).pmf z ∧ H i z ≤ B * V.pmf z)
    (hδ : ∑ y, ((mixRows P U).pmf y - G y) ≤ δ)
    (hε : ∀ i, (∑ z, ((W i).pmf z - H i z)) ≤ ε) :
    let row (yz : Y × Z) := ∑ i, P.pmf i * (U i).pmf yz.1 * (W i).pmf yz.2
    ∃ R : Y × Z → ℝ, (∀ yz, R yz ≤ row yz) ∧
      (∀ yz, R yz ≤ (A * B) * (Q.prod V).pmf yz) ∧
      (∑ yz, (row yz - R yz)) ≤ δ + ε := by
  let post := posteriorWeights P U
  let S (y : Y) := mixRows (post y) W
  let T (y : Y) (z : Z) := ∑ i, (post y).pmf i * H i z
  have hT (y : Y) (z : Z) : 0 ≤ T y z ∧ T y z ≤ (S y).pmf z ∧ T y z ≤ B * V.pmf z := by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg ((post y).nonneg _) (hH i z).1,
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hH i z).2.1 ((post y).nonneg _),
      ?_⟩
    exact (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hH i z).2.2 ((post y).nonneg _)).trans_eq
        (by rw [← Finset.sum_mul, (post y).sum_one, one_mul])
  have hmass (y : Y) : (∑ z, ((S y).pmf z - T y z)) ≤ ε := by
    change (∑ z, ((∑ i, (post y).pmf i * (W i).pmf z) - ∑ i, (post y).pmf i * H i z)) ≤ _
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hε i) ((post y).nonneg _)).trans_eq
      (by rw [← Finset.sum_mul, (post y).sum_one, one_mul])
  have hrow (yz : Y × Z) : (mixRows P U).pmf yz.1 * (S yz.1).pmf yz.2 =
      ∑ i, P.pmf i * (U i).pmf yz.1 * (W i).pmf yz.2 := by
    change (mixRows P U).pmf yz.1 * (∑ i, (post yz.1).pmf i * (W i).pmf yz.2) = _
    dsimp only [post]
    simp_rw [Finset.mul_sum, ← mul_assoc, mixture_mul_posteriorWeights]
  obtain ⟨h1, h2, h3⟩ := prefix_suffix_restriction (mixRows P U) Q V S G T hG hT hδ hmass
  refine ⟨fun yz => G yz.1 * T yz.1 yz.2, fun yz => (h1 yz).trans_eq (hrow yz), h2, ?_⟩
  simpa only [hrow] using h3

run_cmd do
  for decl in [``mixRows, ``shared_mixture_restriction] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
