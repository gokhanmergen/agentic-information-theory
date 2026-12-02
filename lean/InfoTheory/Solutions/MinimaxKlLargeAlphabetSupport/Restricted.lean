import InfoTheory.Known.Certificates.MinimaxKlLargeAlphabet
import Lean.Util.CollectAxioms

/-!
# Point-mass tests for the frozen two-offset KL risk

The point-mass calculation controls the unseen-symbol weight, including when the
positive-count offset varies with sample size.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

open InfoTheory.Problems.MinimaxKlLargeAlphabet
open InfoTheory.Known.Certificates.MinimaxKlLargeAlphabet
  (pointMass kl_of_indicator braessSauerSet_nonempty sum_countOcc)

private theorem sampleWeight_pointMass {k n : ℕ} (a : Fin k) (x : Fin n → Fin k) :
    (∏ i : Fin n, (pointMass a).pmf (x i)) =
      if x = (fun _ : Fin n => a) then 1 else 0 := by
  classical
  by_cases hx : x = (fun _ : Fin n => a)
  · simp [hx, pointMass]
  · rw [ite_eq_right hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ a := by
      by_contra! h
      exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pointMass, hi])

/-- The frozen two-offset normalizer expressed by the number of unseen symbols. -/
theorem twoOffset_normalizer {k n : ℕ} (x : Fin n → Fin k) (u v : ℝ) :
    (∑ a, if countOcc x a = 0 then u else (countOcc x a : ℝ) + v) =
      (n : ℝ) + ((Finset.univ.filter fun a => countOcc x a = 0).card : ℝ) * (u - v) +
        (k : ℝ) * v := by
  have hw (a : Fin k) :
      (if countOcc x a = 0 then u else (countOcc x a : ℝ) + v) =
        (countOcc x a : ℝ) + (if countOcc x a = 0 then u - v else 0) + v := by
    split_ifs with h
    · simp [h]
    · linarith
  simp only [hw, Finset.sum_add_distrib, sum_countOcc, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- Exact risk on a point mass for any estimator in the frozen restricted family. -/
theorem twoOffset_risk_pointMass {k n : ℕ} (hn : 0 < n) (a : Fin k) {u v : ℝ}
    {est : (Fin n → Fin k) → ProbDist (Fin k)} (hest : IsBraessSauerEst u v est) :
    (∑ x : Fin n → Fin k, (∏ i : Fin n, (pointMass a).pmf (x i)) *
      klDivergence (pointMass a) (est x)) =
        log2 (1 + ((k : ℝ) - 1) * u / ((n : ℝ) + v)) := by
  classical
  simp_rw [sampleWeight_pointMass, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [kl_of_indicator (pointMass a) _ a (fun b => rfl)]
  obtain ⟨hu, hv, hest⟩ := hest
  change log2 (1 / ((est (fun _ => a)).pmf a)) = _
  rw [hest]
  have hcount (b : Fin k) : countOcc (fun _ : Fin n => a) b = if b = a then n else 0 := by
    by_cases hb : b = a
    · simp [hb, countOcc]
    · simp [hb, Ne.symm hb, countOcc]
  have hfilter : (Finset.univ.filter fun b => countOcc (fun _ : Fin n => a) b = 0) =
      (Finset.univ.erase a) := by
    ext b
    simp [hcount, hn.ne']
  rw [twoOffset_normalizer, hfilter]
  change log2 (1 / ((if countOcc (fun _ : Fin n => a) a = 0 then u
    else (countOcc (fun _ : Fin n => a) a : ℝ) + v) /
    ((n : ℝ) + ((Finset.univ.erase a).card : ℝ) * (u - v) + (k : ℝ) * v))) = _
  rw [hcount, ite_eq_left rfl, ite_eq_right hn.ne']
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.isLt)
  rw [Nat.cast_sub hk, Nat.cast_one]
  congr 1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hz : 0 < (n : ℝ) + ((k : ℝ) - 1) * (u - v) + (k : ℝ) * v := by
    have heq : (n : ℝ) + ((k : ℝ) - 1) * (u - v) + (k : ℝ) * v =
        (n : ℝ) + v + ((k : ℝ) - 1) * u := by ring
    rw [heq]
    positivity
  field_simp [ne_of_gt (add_pos hnpos hv), hz.ne']
  ring

/-- A uniform risk bound forces an upper bound on the zero-count offset. -/
theorem twoOffset_zeroOffset_le {k n : ℕ} (hn : 0 < n) (a : Fin k) {u v R : ℝ}
    {est : (Fin n → Fin k) → ProbDist (Fin k)} (hest : IsBraessSauerEst u v est)
    (hrisk : ∀ P : ProbDist (Fin k),
      (∑ x : Fin n → Fin k, (∏ i : Fin n, P.pmf (x i)) * klDivergence P (est x)) ≤ R) :
    ((k : ℝ) - 1) * u ≤ (Real.exp (R * Real.log 2) - 1) * ((n : ℝ) + v) := by
  have hr := hrisk (pointMass a)
  rw [twoOffset_risk_pointMass hn a hest, log2] at hr
  have hlog := (div_le_iff₀ (Real.log_pos one_lt_two)).mp hr
  have hden : 0 < (n : ℝ) + v := add_pos (by exact_mod_cast hn) hest.2.1
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.isLt))
  have harg : 0 < 1 + ((k : ℝ) - 1) * u / ((n : ℝ) + v) :=
    add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hk) hest.1.le) hden.le)
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log harg] at hexp
  apply (div_le_iff₀ hden).mp
  linarith

/-- To lower-bound the frozen restricted infimum it is enough to supply a test law for
each choice of offsets and estimator. -/
theorem le_braessSauerKLRisk_of_tests {k n : ℕ} (hk : 0 < k) {r : ℝ}
    (htest : ∀ (u v : ℝ) (est : (Fin n → Fin k) → ProbDist (Fin k)),
      IsBraessSauerEst u v est → ∃ P : ProbDist (Fin k),
        r ≤ ∑ x : Fin n → Fin k, (∏ i : Fin n, P.pmf (x i)) *
          klDivergence P (est x)) :
    r ≤ braessSauerKLRisk k n := by
  apply le_csInf ⟨_, braessSauerSet_nonempty k n hk⟩
  rintro R ⟨u, v, est, hest, hr⟩
  obtain ⟨P, hP⟩ := htest u v est hest
  exact hP.trans (hr P)

/-- An eventual positive gap at alphabet size twice the sample size refutes the frozen
statement. This uses its exact floor and lower cutoff convention. -/
theorem not_statement_of_twoOffset_gap_at_two {ε : ℝ} (hε : 0 < ε)
    (hgap : ∃ M : ℕ, ∀ n ≥ M,
      minimaxKLRisk (2 * n) n + ε < braessSauerKLRisk (2 * n) n) :
    ¬ Statement := by
  intro hstatement
  obtain ⟨N, hN⟩ := hstatement 2 ε (by norm_num) hε
  obtain ⟨M, hM⟩ := hgap
  let n := max N M + 1
  have hnn : N ≤ n := by dsimp [n]; omega
  have hnm : M ≤ n := by dsimp [n]; omega
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hfloor : Nat.floor (2 * (n : ℝ)) = 2 * n := by
    rw [show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
  have hk : Nat.max 2 (Nat.floor (2 * (n : ℝ))) = 2 * n := by
    rw [hfloor]
    change max 2 (2 * n) = 2 * n
    exact max_eq_right (by omega)
  have hupper := hN n hnn
  dsimp only at hupper
  rw [hk] at hupper
  exact (not_lt_of_ge hupper) (hM n hnm)

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

run_cmd do
  for result in [
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.twoOffset_normalizer,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.twoOffset_risk_pointMass,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.twoOffset_zeroOffset_le,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.le_braessSauerKLRisk_of_tests,
      ``InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.not_statement_of_twoOffset_gap_at_two] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
