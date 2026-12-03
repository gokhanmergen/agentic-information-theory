import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.RestrictedGap
import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.OccupancyLimit

open scoped BigOperators Topology
open Filter InfoTheory
open InfoTheory.Problems.MinimaxKlLargeAlphabet
open InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabet

private theorem six_times_tendsto : Tendsto (fun m : ℕ => 6*m) atTop atTop := by
  refine tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun m hm => ?_⟩
  omega

/-- The exact two-offset family has an asymptotic lower bound of 0.556
nats on the subsequence of sample sizes that are multiples of six. -/
theorem eventually_braessSauerKLRisk_ge_556 :
    ∀ᶠ m : ℕ in atTop, 0.556 / Real.log 2 ≤ braessSauerKLRisk (2*(6*m)) (6*m) := by
  filter_upwards [eventually_ge_atTop (334 : ℕ),
    six_times_tendsto.eventually eventually_pointMass_constraint,
    eventually_meanOccupiedFraction_bounds,
    eventually_uniform_log_normalizer_lower (by norm_num : (0 : ℝ) < 0.001),
    uniformTest_binomial_logRisk_lower] with m hm hPoint hW hNorm hCount
  have hm₀ : 0 < m := by omega
  have hk₀ : 0 < 2*(6*m) := by omega
  have hn : (2000 : ℝ) ≤ ((6*m : ℕ) : ℝ) := by
    exact_mod_cast (show 2000 ≤ 6*m from by omega)
  let S := proportionalSupport m
  have hS : S.Nonempty := proportionalSupport_nonempty hm₀
  let a := hS.choose
  have ha : a ∈ S := hS.choose_spec
  apply le_braessSauerKLRisk_of_tests hk₀
  intro u v est hest
  by_cases hAll : ∀ P : ProbDist (Fin (2*(6*m))),
    sampleExpectation P (fun x => klDivergence P (est x)) ≤ 0.556 / Real.log 2
  · refine ⟨uniformOnSupport S hS, ?_⟩
    change 0.556 / Real.log 2 ≤
      sampleExpectation (uniformOnSupport S hS) (fun x => klDivergence (uniformOnSupport S hS) (est x))
    have hb := uniform_risk_ge_of_normalizer_and_tangent hm₀ S hS
      (proportionalSupport_card m) ha hest hW.1 hW.2 (hPoint u v est hest hAll)
      (hNorm hm₀ u v hest.1.le hest.2.1.le) hCount
    have hlog : Real.log (1+2 / ((6*m : ℕ) : ℝ)) ≤ 0.001 := by
      have hdiv : 2 / ((6*m : ℕ) : ℝ) ≤ 0.001 :=
        (div_le_iff₀ (by linarith)).2 (by linarith)
      have hh := Real.log_le_sub_one_of_pos
        (show 0 < 1+2 / ((6*m : ℕ) : ℝ) by positivity [show (0:ℝ) < ((6*m : ℕ) : ℝ) by linarith])
      linarith
    apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
    linarith only [hb, hlog]
  · obtain ⟨P, hP⟩ := not_forall.mp hAll
    exact ⟨P, (lt_of_not_ge hP).le⟩

/-- The unrestricted and two-offset asymptotic minimax risks separate at
alphabet-to-sample ratio two. -/
theorem disproof : ¬ Statement := by
  intro hs
  obtain ⟨N, hN⟩ := hs 2 0.001 (by norm_num) (by norm_num)
  have hU := six_times_tendsto.eventually
    (eventually_minimaxKLRisk_two_le_551 (by norm_num : (0 : ℝ) < 0.001))
  have hAfter := six_times_tendsto.eventually (eventually_ge_atTop N)
  have hEv : ∀ᶠ m : ℕ in atTop,
      N ≤ 6*m ∧ 0 < m ∧
        minimaxKLRisk (2*(6*m)) (6*m) ≤ (551/1000+0.001)/Real.log 2 ∧
        0.556/Real.log 2 ≤ braessSauerKLRisk (2*(6*m)) (6*m) := by
    filter_upwards [hAfter, eventually_gt_atTop (0:ℕ), hU,
      eventually_braessSauerKLRisk_ge_556] with m h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨m, hNM, hm, hUpper, hLower⟩ := hEv.exists
  let n := 6*m
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hfloor : Nat.floor (2 * (n : ℝ)) = 2 * n := by
    rw [show (2 : ℝ) * (n : ℝ) = ((2*n : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
  have hk : Nat.max 2 (Nat.floor (2 * (n : ℝ))) = 2*n := by
    rw [hfloor]
    change max 2 (2*n) = 2*n
    exact max_eq_right (by omega)
  have hNoGap := hN n hNM
  dsimp only at hNoGap
  rw [hk] at hNoGap
  have hlogpos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hlog : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hbound : (0.556 : ℝ)/Real.log 2 ≤ (551/1000+0.001)/Real.log 2+0.001 := by
    exact hLower.trans (hNoGap.trans (add_le_add hUpper le_rfl))
  have hh := (div_le_iff₀ hlogpos).mp hbound
  rw [add_mul, div_mul_cancel₀ _ hlogpos.ne'] at hh
  linarith

end InfoTheory.Solutions.MinimaxKlLargeAlphabet
