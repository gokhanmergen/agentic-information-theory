import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

/-!
# A single-set reduction for the q-ary Courtade–Kumar problem

For an indicator `F` of a set of mass `p`, the single-set comparator inequality at
retention `r` states that the noisy relative entropy of `F` is at most the value `G r p`
of the two-valued comparator `p + r (F - p)`. This file proves that the inequality for
every positive-mass fiber of a quantizer `f : [q]^n → [q]` implies the q-ary
Courtade–Kumar bound for `f`, in the frozen bit units, at every interior noise level.
It also proves that equality then forces every label to have mass exactly `1/q`.

The single-set inequality itself is not proved here; it is a conjecture supported by
exhaustive computation over down-sets (see the accompanying attempt file).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CourtadeKumarQarySingleSet

open InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

/-- The single-set comparator inequality on `[q]^n` at retention `r`. -/
def SingleSet (q n : ℕ) (r : ℝ) : Prop :=
  ∀ F : (Fin n → Fin q) → ℝ, (∀ x, F x = 0 ∨ F x = 1) → 0 < avg F →
    avg (fun y => phi (avg F) (noise r F y)) ≤ G r (avg F)

private theorem fiber_indicator {q n : ℕ} (f : (Fin n → Fin q) → Fin q) (z : Fin q) :
    ∀ x, fiber f z x = 0 ∨ fiber f z x = 1 := by
  intro x
  unfold fiber
  split_ifs <;> simp

private theorem fiber_nonneg {q n : ℕ} (f : (Fin n → Fin q) → Fin q) (z : Fin q) :
    ∀ x, 0 ≤ fiber f z x := fun x =>
  (fiber_indicator f z x).elim (fun h => h ▸ le_rfl) (fun h => h ▸ zero_le_one)

/-- Fiber score is at most the tangent at `1/q`, given the single-set inequality. -/
private theorem score_le_tangent {q n : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hS : SingleSet q n r) (f : (Fin n → Fin q) → Fin q) (z : Fin q) :
    avg (fun y => phi (avg (fiber f z)) (noise r (fiber f z) y)) ≤
      tangent r (1 / q) (avg (fiber f z)) := by
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : (0 : ℝ) < 1 / q := by positivity
  have hp0 : 0 ≤ avg (fiber f z) := by
    unfold avg
    exact div_nonneg (Finset.sum_nonneg fun x _ => fiber_nonneg f z x) (by positivity)
  rcases hp0.eq_or_lt with h | h
  · -- empty fiber
    have hzero : ∀ x, fiber f z x = 0 :=
      eq_zero_of_avg_eq_zero (fiber_nonneg f z) h.symm
    have hnoise : ∀ y, noise r (fiber f z) y = 0 := by
      intro y
      simp [noise, hzero]
    have hfun : (fun y => phi (avg (fiber f z)) (noise r (fiber f z) y)) = fun _ => 0 := by
      funext y
      rw [hnoise y, ← h]
      simp [phi]
    have hl : avg (fun y => phi (avg (fiber f z)) (noise r (fiber f z) y)) = 0 := by
      rw [hfun]
      simp [avg]
    rw [hl, ← h]
    exact le_trans (by positivity) (tangent_zero_ge hr.le hr1 hs)
  · have hG := hS (fiber f z) (fiber_indicator f z) h
    refine hG.trans ?_
    by_cases he : avg (fiber f z) = 1 / q
    · simp [he, tangent]
    · exact (G_lt_tangent hr hr1 hs h he).le

/-- Main reduction, in nats: the single-set inequality on `[q]^n` implies that every
quantizer is at most the coordinate-projection benchmark `q G(r, 1/q)`. -/
theorem fiber_scores_le_of_singleSet {q n : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hS : SingleSet q n r) (f : (Fin n → Fin q) → Fin q) :
    ∑ z, avg (fun y => phi (avg (fiber f z)) (noise r (fiber f z) y)) ≤ q * G r (1 / q) := by
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsum : ∑ z, avg (fiber f z) = 1 := by
    rw [← avg_sum]
    simp [fiber, avg_const]
  have hline : ∑ z, tangent r (1 / q) (avg (fiber f z)) = q * G r (1 / q) := by
    simp only [tangent, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum]
    rw [show (q : ℝ) * (1 / q) = 1 from mul_one_div_cancel hq0.ne', sub_self, zero_mul,
      add_zero]
  rw [← hline]
  exact Finset.sum_le_sum fun z _ => score_le_tangent hq hr hr1 hS f z

/-- The frozen q-ary Courtade–Kumar inequality for `f`, conditional on the single-set
inequality at the corresponding retention parameter. -/
theorem frozen_inequality_of_singleSet (q n : ℕ) (hq : 2 ≤ q)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (f : (Fin n → Fin q) → Fin q)
    (hα0 : 0 < α) (hr : 0 < 1 - (q : ℝ) / (q - 1) * α)
    (hS : SingleSet q n (1 - (q : ℝ) / (q - 1) * α)) :
    mutualInfoQSC q n hq α h0 h1 f ≤
      log2 (q : ℝ) - binaryEntropy α - α * log2 ((q : ℝ) - 1) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hc : 1 ≤ (q : ℝ) / (q - 1) := (le_div_iff₀ hqm).mpr (by linarith)
  have hr1 : 1 - (q : ℝ) / (q - 1) * α < 1 := by
    have : 0 < (q : ℝ) / (q - 1) * α := mul_pos (by linarith) hα0
    linarith
  have hα1 : α < 1 := by
    refine lt_of_le_of_lt (le_mul_of_one_le_left h0 hc) ?_
    linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmain := fiber_scores_le_of_singleSet hq hr hr1 hS f
  rw [← mutualInfoQSC_eq_fiber_scores q n hq α h0 h1 f, q_mul_G_eq_frozen_rhs hq hα0 hα1]
    at hmain
  exact le_of_mul_le_mul_left hmain hl

/-- Under the single-set inequality, attaining the benchmark forces every label to have
mass exactly `1/q`. -/
theorem balanced_of_eq_of_singleSet {q n : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hS : SingleSet q n r) (f : (Fin n → Fin q) → Fin q)
    (heq : ∑ z, avg (fun y => phi (avg (fiber f z)) (noise r (fiber f z) y)) =
      q * G r (1 / q)) :
    ∀ z, avg (fiber f z) = 1 / q := by
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : (0 : ℝ) < 1 / q := by positivity
  have hsum : ∑ z, avg (fiber f z) = 1 := by
    rw [← avg_sum]
    simp [fiber, avg_const]
  have hline : ∑ z, tangent r (1 / q) (avg (fiber f z)) = q * G r (1 / q) := by
    simp only [tangent, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum]
    rw [show (q : ℝ) * (1 / q) = 1 from mul_one_div_cancel hq0.ne', sub_self, zero_mul,
      add_zero]
  intro z
  by_contra hne
  have hle := fun w (_ : w ∈ Finset.univ) => score_le_tangent hq hr hr1 hS f w
  have hlt : avg (fun y => phi (avg (fiber f z)) (noise r (fiber f z) y)) <
      tangent r (1 / q) (avg (fiber f z)) := by
    have hp0 : 0 ≤ avg (fiber f z) := by
      unfold avg
      exact div_nonneg (Finset.sum_nonneg fun x _ => fiber_nonneg f z x) (by positivity)
    rcases hp0.eq_or_lt with h | h
    · have hzero : ∀ x, fiber f z x = 0 :=
        eq_zero_of_avg_eq_zero (fiber_nonneg f z) h.symm
      have hl : avg (fun y => phi (avg (fiber f z)) (noise r (fiber f z) y)) = 0 := by
        simp [noise, hzero, phi, avg]
      rw [hl, ← h]
      exact lt_of_lt_of_le (by positivity) (tangent_zero_ge hr.le hr1 hs)
    · exact (hS (fiber f z) (fiber_indicator f z) h).trans_lt (G_lt_tangent hr hr1 hs h hne)
  have hstrict := Finset.sum_lt_sum hle ⟨z, Finset.mem_univ z, hlt⟩
  rw [hline, heq] at hstrict
  exact lt_irrefl _ hstrict

end InfoTheory.PaperProofs.CourtadeKumarQarySingleSet

run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.CourtadeKumarQarySingleSet.fiber_scores_le_of_singleSet,
      ``InfoTheory.PaperProofs.CourtadeKumarQarySingleSet.frozen_inequality_of_singleSet,
      ``InfoTheory.PaperProofs.CourtadeKumarQarySingleSet.balanced_of_eq_of_singleSet] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
