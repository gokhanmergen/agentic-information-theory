import InfoTheory.Solutions.BayesPredictiveKlConsistencySupport.SpikeCriterion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency

/-- The product law on the frozen, ordered histories. -/
noncomputable def historyMeasure (P : PMF ℕ) (n : ℕ) :
    Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n => P.toMeasure

instance (P : PMF ℕ) (n : ℕ) : IsProbabilityMeasure (historyMeasure P n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => P.toMeasure))

theorem historyMeasure_singleton (P : PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) :
    historyMeasure P n {xs} = ∏ i, P (xs i) := by
  rw [historyMeasure, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ =>
    P.toMeasure_apply_singleton _ (measurableSet_singleton _)

/-- A history belongs to this event if all its letters lie in the given set. -/
def historyIn (n : ℕ) (D : Set ℕ) : Set (Fin n → ℕ) :=
  Set.univ.pi fun _ => D

theorem historyMeasure_historyIn (P : PMF ℕ) (n : ℕ) (D : Set ℕ) :
    historyMeasure P n (historyIn n D) = P.toMeasure D ^ n := by
  simp [historyMeasure, historyIn, Measure.pi_pi]

/-- The probability of any event in the frozen model can be used as a
multiplier in an expected-risk bound. -/
theorem eventMeasure_mul_le_bayesRisk (P w : PMF ℕ) (Q : ℕ → PMF ℕ)
    {n : ℕ} (E : Set (Fin n → ℕ)) (c : ℝ≥0∞)
    (hE : ∀ xs ∈ E, c ≤ klNat P (predictive w Q xs)) :
    historyMeasure P n E * c ≤ bayesRisk P w Q n := by
  classical
  rw [← Measure.tsum_indicator_apply_singleton _ E (E.to_countable.measurableSet)]
  rw [← ENNReal.tsum_mul_right]
  simp_rw [historyMeasure_singleton]
  unfold bayesRisk
  refine tsum_le_tsum fun xs => ?_
  by_cases hxs : xs ∈ E
  · rw [Set.indicator_of_mem hxs]
    exact mul_le_mul' le_rfl (hE xs hxs)
  · simp [hxs]

/-- Histories that miss a specified atom of a finite block but see every
other atom of that block. -/
def uniqueMissing (n : ℕ) (B : Finset ℕ) (a : ℕ) : Set (Fin n → ℕ) :=
  historyIn n ({a}ᶜ) \ ⋃ b ∈ B.erase a, historyIn n ({b}ᶜ)

theorem mem_uniqueMissing_iff {n : ℕ} {B : Finset ℕ} {a : ℕ} {xs : Fin n → ℕ} :
    xs ∈ uniqueMissing n B a ↔
      (∀ i, xs i ≠ a) ∧ ∀ b ∈ B, b ≠ a → ∃ i, xs i = b := by
  classical
  simp only [uniqueMissing, mem_sdiff, historyIn, mem_pi, mem_univ, true_implies,
    mem_compl_iff, mem_singleton_iff, mem_iUnion, Finset.mem_erase]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb hba => ?_⟩
    by_contra! hmiss
    exact h ⟨b, ⟨hba, hb⟩, hmiss⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rintro ⟨b, ⟨hba, hb⟩, hmiss⟩
    obtain ⟨i, hi⟩ := h b hb hba
    exact hmiss i hi

private theorem pairwiseDisjoint_uniqueMissing (n : ℕ) (B : Finset ℕ) :
    (↑B : Set ℕ).PairwiseDisjoint (uniqueMissing n B) := by
  intro a ha b hb hab
  refine Set.disjoint_left.2 fun xs hxa hxb => ?_
  obtain ⟨i, hi⟩ := (mem_uniqueMissing_iff.mp hxa).2 b hb hab.symm
  exact (mem_uniqueMissing_iff.mp hxb).1 i hi


private theorem historyMeasureReal_avoid (P : PMF ℕ) (n : ℕ) (A : Set ℕ) :
    (historyMeasure P n).real (historyIn n Aᶜ) = (1 - P.toMeasure.real A) ^ n := by
  rw [Measure.real, historyMeasure_historyIn, ENNReal.toReal_pow]
  rw [← Measure.real, probReal_compl_eq_one_sub A.to_countable.measurableSet]

private theorem toMeasureReal_singleton (P : PMF ℕ) (a : ℕ) :
    P.toMeasure.real {a} = (P a).toReal := by
  rw [Measure.real, P.toMeasure_apply_singleton _ (measurableSet_singleton a)]

private theorem historyIn_compl_inter (n : ℕ) (a b : ℕ) :
    historyIn n ({a}ᶜ) ∩ historyIn n ({b}ᶜ) =
      historyIn n (({a, b} : Set ℕ)ᶜ) := by
  ext xs
  simp only [historyIn, mem_inter_iff, mem_pi, mem_univ, true_implies, mem_compl_iff,
    mem_singleton_iff, mem_insert_iff, not_or]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private theorem historyMeasureReal_avoid_pair_le (P : PMF ℕ) (n : ℕ) {a b : ℕ}
    (hab : a ≠ b) {p : ℝ} (hpa : (P a).toReal = p) (hpb : (P b).toReal = p) :
    (historyMeasure P n).real (historyIn n ({a}ᶜ) ∩ historyIn n ({b}ᶜ)) ≤
      ((1 - p) ^ n)^2 := by
  have hmass : P.toMeasure.real ({a, b} : Set ℕ) = p + p := by
    rw [← Finset.coe_pair, ← sum_measureReal_singleton, Finset.sum_pair hab,
      toMeasureReal_singleton, toMeasureReal_singleton, hpa, hpb]
  have hpair : 0 ≤ 1 - (p + p) := by
    rw [← hmass, ← probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
    exact ENNReal.toReal_nonneg
  rw [historyIn_compl_inter, historyMeasureReal_avoid, hmass, ← pow_mul, mul_comm n, pow_mul]
  exact pow_le_pow_left₀ hpair (by nlinarith [sq_nonneg p]) n

/-- At the coupon-collector threshold, the event of exactly one absent
block atom retains probability at least one eighth. -/
theorem uniqueMissing_probability (P : PMF ℕ) (n : ℕ) (B : Finset ℕ)
    (p : ℝ) (hp : ∀ a ∈ B, (P a).toReal = p)
    (hlow : 1/4 ≤ B.card * (1 - p)^n) (hhigh : B.card * (1 - p)^n ≤ 1/2) :
    1/8 ≤ (historyMeasure P n).real (⋃ a ∈ B, uniqueMissing n B a) := by
  classical
  let μ := historyMeasure P n
  let q : ℝ := (1 - p)^n
  have hbnd : ∀ a ∈ B, q - B.card * q^2 ≤ μ.real (uniqueMissing n B a) := by
    intro a ha
    let A := historyIn n ({a}ᶜ)
    let others := ⋃ b ∈ B.erase a, A ∩ historyIn n ({b}ᶜ)
    have hdiff : A \ others = uniqueMissing n B a := by
      ext xs
      simp only [others, uniqueMissing, A, mem_sdiff, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨hA, h⟩
        exact ⟨hA, fun ⟨b, hb, hab⟩ => h ⟨b, hb, hA, hab⟩⟩
      · rintro ⟨hA, h⟩
        exact ⟨hA, fun ⟨b, hb, _, hab⟩ => h ⟨b, hb, hab⟩⟩
    have hA : μ.real A = q := by
      rw [show μ.real A = (historyMeasure P n).real (historyIn n ({a}ᶜ)) from rfl,
          historyMeasureReal_avoid, toMeasureReal_singleton, hp a ha]
    have hothers : μ.real others ≤ B.card * q^2 := calc
      _ ≤ ∑ b ∈ B.erase a, μ.real (A ∩ historyIn n ({b}ᶜ)) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ B.erase a, q^2 := by
        exact Finset.sum_le_sum fun b hb =>
          historyMeasureReal_avoid_pair_le P n (Finset.mem_erase.mp hb).1.symm
            (hp a ha) (hp b (Finset.mem_erase.mp hb).2)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact Finset.erase_subset _ _
    calc
      q - B.card * q^2 ≤ μ.real A - μ.real others := by rw [hA]; linarith
      _ ≤ _ := hdiff ▸ le_measureReal_sdiff (measure_ne_top μ others)
  have hlower : (B.card * q) * (1 - B.card * q) ≤
      μ.real (⋃ a ∈ B, uniqueMissing n B a) := by
    rw [measureReal_biUnion_finset (pairwiseDisjoint_uniqueMissing n B)
      (fun a _ => (uniqueMissing n B a).to_countable.measurableSet)]
    calc
      _ = ∑ _ ∈ B, (q - B.card * q^2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum hbnd
  refine le_trans ?_ hlower
  have h1 : (1 / 4 : ℝ) ≤ B.card * q := hlow
  have h2 : B.card * q ≤ (1 / 2 : ℝ) := hhigh
  have h3 : (1 / 2 : ℝ) ≤ 1 - B.card * q := by linarith
  calc
    (1 / 8 : ℝ) = (1 / 4) * (1 / 2) := by norm_num
    _ ≤ (B.card * q) * (1 - B.card * q) :=
      mul_le_mul h1 h3 (by norm_num) (by linarith)


/-- Some deterministic time lies in the coupon-collector window. The logarithmic
bound expresses how long the earlier contaminations have been penalized. -/
theorem exists_coupon_time (K : ℕ) (hK : 2 ≤ K) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) :
    ∃ n : ℕ, 1/4 ≤ K * (1-b)^n ∧ K * (1-b)^n ≤ 1/2 ∧
      Real.log (2 * K) ≤ 2 * n * b := by
  have hc : (0 : ℝ) < 2 * K := by positivity
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near_of_lt_one
    (x := (2 * K : ℝ)⁻¹) (y := 1-b) (by positivity)
    ((inv_le_one₀ hc).2 (by linarith)) (by linarith) (by linarith)
  have hup : (K : ℝ) * (1-b)^(m+1) ≤ 1/2 := by
    have HH : (1-b)^(m+1) ≤ 1 / (2 * K) := by simpa only [one_div] using hm.le
    have := (le_div_iff₀ hc).mp HH
    nlinarith only [this]
  have hdown : (1 / 4 : ℝ) ≤ K * (1-b)^(m+1) := by
    have HH : 1 / (2 * K) ≤ (1-b)^m := by simpa only [one_div] using hm'
    have hmul := (div_le_iff₀ hc).mp HH
    have hh : (1 / 2 : ℝ) ≤ K * (1-b)^m := by nlinarith only [hmul]
    rw [pow_succ, ← mul_assoc]
    calc
      (1 / 4 : ℝ) = 1/2 * (1/2) := by norm_num
      _ ≤ (K * (1-b)^m) * (1-b) :=
        mul_le_mul hh (by linarith) (by norm_num) (by linarith)
  have hlog := Real.log_le_log (pow_pos (by linarith : 0 < 1-b) _)
    (show (1-b)^(m+1) ≤ (2 * K : ℝ)⁻¹ from hm.le)
  rw [Real.log_pow, Real.log_inv] at hlog
  have hrecip := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1-b))
  rw [Real.log_inv] at hrecip
  have hlog_b : -Real.log (1-b) ≤ 2*b := by
    have hinv : (1-b)⁻¹ ≤ 2 * b + 1 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1-b)]
      nlinarith only [mul_nonneg hb.le (show 0 ≤ 1-2*b by linarith)]
    linarith
  refine ⟨m+1, hdown, hup, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hlog_b (Nat.cast_nonneg (m+1))
  linarith

/-- Requiring the history to stay in a prefix only costs its union-bound probability. -/
theorem uniqueMissing_prefix_probability (P : PMF ℕ) (n : ℕ) (B : Finset ℕ)
    (D : Set ℕ) (p : ℝ) (hp : ∀ a ∈ B, (P a).toReal = p)
    (hlow : 1/4 ≤ B.card * (1 - p)^n) (hhigh : B.card * (1 - p)^n ≤ 1/2)
    (htail : (n : ℝ) * P.toMeasure.real Dᶜ ≤ 1/32) :
    3/32 ≤ (historyMeasure P n).real
      ((⋃ a ∈ B, uniqueMissing n B a) ∩ historyIn n D) := by
  let μ := historyMeasure P n
  have hprefix : μ.real (historyIn n D) = (1 - P.toMeasure.real Dᶜ)^n := by
    simpa only [compl_compl] using historyMeasureReal_avoid P n Dᶜ
  have hbound : μ.real (historyIn n D)ᶜ ≤ 1/32 := by
    rw [probReal_compl_eq_one_sub (historyIn n D).to_countable.measurableSet, hprefix]
    have hprob : 0 ≤ 1 - P.toMeasure.real Dᶜ := by
      rw [← probReal_compl_eq_one_sub (Dᶜ).to_countable.measurableSet]
      exact ENNReal.toReal_nonneg
    have h := one_add_mul_sub_le_pow (show -1 ≤ 1 - P.toMeasure.real Dᶜ by linarith) n
    linarith
  have hdiff := le_measureReal_sdiff (s₁ := (⋃ a ∈ B, uniqueMissing n B a))
    (s₂ := (historyIn n D)ᶜ) (measure_ne_top μ _)
  rw [sdiff_compl] at hdiff
  linarith [uniqueMissing_probability P n B p hp hlow hhigh]


/-- A uniform suppression bound on the missing atom in the coupon window
forces a quantitative lower bound for the exact frozen expected KL risk. -/
theorem bayesRisk_ge_of_coupon_suppression (P w : PMF ℕ) (Q : ℕ → PMF ℕ)
    (n : ℕ) (B : Finset ℕ) (D : Set ℕ) (p t : ℝ)
    (hp : ∀ a ∈ B, (P a).toReal = p) (ht : 1 ≤ t)
    (hlow : 1/4 ≤ B.card * (1 - p)^n) (hhigh : B.card * (1 - p)^n ≤ 1/2)
    (htail : (n : ℝ) * P.toMeasure.real Dᶜ ≤ 1/32)
    (hsupp : ∀ a ∈ B, ∀ xs ∈ uniqueMissing n B a ∩ historyIn n D,
      predictive w Q xs a ≤ ENNReal.ofReal (Real.exp (-t)) * P a) :
    ENNReal.ofReal ((3/32) * ((t-1)*p)) ≤ bayesRisk P w Q n := by
  let E := (⋃ a ∈ B, uniqueMissing n B a) ∩ historyIn n D
  have hmass : ENNReal.ofReal (3/32) ≤ historyMeasure P n E := by
    have h := uniqueMissing_prefix_probability P n B D p hp hlow hhigh htail
    exact (ENNReal.ofReal_le_ofReal h).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top (historyMeasure P n) E))
  have hterm (xs : Fin n → ℕ) (hxs : xs ∈ E) :
      ENNReal.ofReal ((t-1)*p) ≤ klNat P (predictive w Q xs) := by
    have hx := hxs.1
    simp only [mem_iUnion] at hx
    obtain ⟨a, ha, hx⟩ := hx
    have h := klNat_ge_finset_of_suppression P (predictive w Q xs) {a} t ht (by
      intro x hx'
      have : x = a := Finset.mem_singleton.mp hx'
      subst x
      exact hsupp a ha xs ⟨hx, hxs.2⟩)
    have hP : P a = ENNReal.ofReal p := by
      rw [← hp a ha, ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (P.coe_le_one a))]
    simpa only [Finset.sum_singleton, hP, ← ENNReal.ofReal_mul (sub_nonneg.mpr ht)] using h
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3/32)]
  exact (mul_le_mul' hmass le_rfl).trans (eventMeasure_mul_le_bayesRisk P w Q E _ hterm)

end InfoTheory.Solutions.BayesPredictiveKlConsistency
