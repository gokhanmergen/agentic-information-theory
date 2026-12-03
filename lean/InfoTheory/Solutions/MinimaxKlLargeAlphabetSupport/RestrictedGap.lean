import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.ProportionalUpper
import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.UniformNormalizer
import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.UniformLimit
import InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport.Restricted

open scoped BigOperators Topology
open Filter

namespace InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport

open InfoTheory InfoTheory.Problems.MinimaxKlLargeAlphabet

/-- The numerical point-mass margin makes the slack constraint uniform in
the offsets and valid for all sufficiently large sample sizes. -/
theorem eventually_pointMass_constraint :
    ∀ᶠ n : ℕ in atTop, ∀ (u v : ℝ) (est : (Fin n → Fin (2*n)) → ProbDist (Fin (2*n))),
      IsBraessSauerEst u v est →
      (∀ P : ProbDist (Fin (2*n)),
        sampleExpectation P (fun x => klDivergence P (est x)) ≤ 0.556 / Real.log 2) →
      u ≤ 0.372 * (1 + v/n) := by
  let τ := 2 * (0.372 : ℝ) - (Real.exp 0.556 - 1)
  have hτ : 0 < τ := by
    have hexp := Real.exp_lt_exp.mpr uniformTest_pointMass_cutoff
    rw [Real.exp_log (by norm_num : 0 < (1:ℝ) + 2*0.372)] at hexp
    dsimp [τ]
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((0.372 : ℝ)/τ)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn u v est hest hsmall
  have hn₀ : 0 < n := by omega
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from by omega)
  have hn' : (0 : ℝ) < n := by linarith
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n from by omega)
  have hτn : (0.372 : ℝ) ≤ τ*n :=
    (div_le_iff₀ hτ).mp (hN.le.trans hnN) |>.trans_eq (mul_comm _ _)
  let a : Fin (2*n) := ⟨0, Nat.mul_pos (by decide) hn₀⟩
  have hpoint := twoOffset_zeroOffset_le hn₀ a hest (R := 0.556/Real.log 2) hsmall
  rw [div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'] at hpoint
  push_cast at hpoint
  have hv : 0 < v := hest.2.1
  have hfactor : (Real.exp 0.556 - 1) ≤ 0.372 * (2*(n : ℝ)-1)/n := by
    apply (le_div_iff₀ hn').2
    dsimp [τ] at hτn
    nlinarith only [hτn]
  have hh := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ (n : ℝ)+v by positivity)
  apply le_of_mul_le_mul_left ?_ (show 0 < 2*(n : ℝ)-1 by linarith)
  have hrhs : 0.372 * (2*(n : ℝ)-1)/n * ((n : ℝ)+v) =
      (2*(n : ℝ)-1) * (0.372 * (1+v/n)) := by
    field_simp
  exact (hpoint.trans hh).trans_eq hrhs

/-- A deterministic lower bound on the expected log normalizer and a
uniform binomial tangent bound together lower-bound the frozen second test. -/
theorem uniform_risk_ge_of_normalizer_and_tangent {m : ℕ} (hm : 0 < m)
    (S : Finset (Fin (2*(6*m)))) (hS : S.Nonempty) (hcard : S.card = 5*m)
    {a : Fin (2*(6*m))} (ha : a ∈ S)
    {u v w error : ℝ} {est : (Fin (6*m) → Fin (2*(6*m))) → ProbDist (Fin (2*(6*m)))}
    (hest : IsBraessSauerEst u v est)
    (hw₀ : 0.29116 ≤ w) (hw₁ : w ≤ 0.29118)
    (hpoint : u ≤ 0.372 * (1 + v / ((6*m : ℕ) : ℝ)))
    (hNorm : Real.log (offsetNormalizer u v w) - error ≤
      sampleExpectation (uniformOnSupport S hS)
        (fun x : Fin (6*m) → Fin (2*(6*m)) =>
          Real.log (twoOffsetMass u v x / ((6*m : ℕ) : ℝ))))
    (hTangent : ∀ U D V : ℝ, UniformTestSimplex U D V →
      (∀ j, 0 < normalizedOffsetAction U D V j) →
      0.558 ≤ Real.log (6/5) - binomialCountAverage (6*m) (1/(5*(m : ℝ)))
        (fun j => Real.log (normalizedOffsetAction U D V j))) :
    0.558 - error - Real.log (1 + 2 / ((6*m : ℕ) : ℝ)) ≤
      Real.log 2 * sampleExpectation (uniformOnSupport S hS)
        (fun x : Fin (6*m) → Fin (2*(6*m)) => klDivergence (uniformOnSupport S hS) (est x)) := by
  let n : ℝ := ((6*m : ℕ) : ℝ)
  let P := uniformOnSupport S hS
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : 0 < n := by dsimp [n]; push_cast; positivity
  have hu : 0 < u := hest.1
  have hv : 0 < v := hest.2.1
  let z := offsetNormalizer u v w
  have hz : 0 < z := by
    dsimp [z, offsetNormalizer]
    have h₁ := mul_nonneg (show 0 ≤ 1-w by linarith) hu.le
    have h₂ := mul_nonneg (show 0 ≤ w by linarith) hv.le
    linarith
  let U := u/z
  let D := 1/z
  let V := v/z
  have hU : 0 < U := div_pos hu hz
  have hD : 0 < D := div_pos one_pos hz
  have hV : 0 < V := div_pos hv hz
  have hnormal : D + 2*((1-w)*U+w*V) = 1 := by
    dsimp [U,D,V]
    field_simp [hz.ne']
    unfold z offsetNormalizer
    ring
  have hV₂ : V ≤ 2 := by
    have hp₁ := mul_nonneg (show 0 ≤ 1-w by linarith) hU.le
    have hp₂ := mul_nonneg (show 0 ≤ w-1/4 by linarith) hV.le
    nlinarith only [hnormal, hD.le, hp₁, hp₂]
  have hpoint' : U ≤ 0.372*(D+(1/n)*V) := by
    have h := div_le_div_of_nonneg_right hpoint hz.le
    convert h using 1
    dsimp only [D,V]
    field_simp [hz.ne', hn.ne']
    dsimp [n]
    ring
  let Z := 1+(1/n)*V
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hZ₂ : Z ≤ 1+2/n := by
    dsimp [Z]
    simpa only [one_div_mul_eq_div] using add_le_add_right
      (div_le_div_of_nonneg_right hV₂ hn.le) 1
  let U' := U/Z
  let D' := (D+(1/n)*V)/Z
  let V' := V/Z
  obtain ⟨hEq, hUnder, hCounts, hU'₀, hD'₀, hV'₀⟩ :=
    normalize_with_pointMass_slack hU.le hD.le hV.le (by positivity : 0 ≤ 1/n) hnormal hpoint'
  have hU' : 0 < U' := div_pos hU hZ
  have hD' : 0 < D' := div_pos (by positivity) hZ
  have hV' : 0 < V' := div_pos hV hZ
  have hsimplex : UniformTestSimplex U' D' V' := by
    refine ⟨hU'.le, hD'.le, hV'.le, hUnder, ?_⟩
    have h₁ := mul_nonneg (sub_nonneg.mpr hw₁) hU'.le
    have h₂ := mul_nonneg (sub_nonneg.mpr hw₀) hV'.le
    change D'+2*((1-w)*U'+w*V') = 1 at hEq
    nlinarith only [hEq,h₁,h₂]
  let action := normalizedOffsetAction U' D' V'
  have hact (j : ℕ) : 0 < action j := by
    cases j <;> simp only [action, normalizedOffsetAction] <;> positivity
  have hraw (j : ℕ) : Real.log (twoOffsetWeight u v j) ≤ Real.log z + Real.log Z + Real.log (action j) := by
    have hact' : twoOffsetWeight u v j ≤ z * Z * action j := by
      cases j with
      | zero =>
        rw [twoOffsetWeight, ite_eq_left rfl]
        change u ≤ z*Z*(u/z/Z)
        field_simp
        exact le_rfl
      | succ j =>
        have h := mul_le_mul_of_nonneg_left (hCounts (j+1)) hz.le
        have he : z * ((j+1 : ℕ) * D + V) = ((j+1 : ℕ) : ℝ) + v := by
          dsimp [D,V]
          field_simp
        rw [he, ← mul_assoc] at h
        simpa only [twoOffsetWeight, Nat.succ_ne_zero, ite_false, action, normalizedOffsetAction] using h
    have h := Real.log_le_log (twoOffsetWeight_pos hu hv j) hact'
    rwa [Real.log_mul (mul_ne_zero hz.ne' hZ.ne') (hact j).ne', Real.log_mul hz.ne' hZ.ne'] at h
  have hmass : (∑ x : Fin (6*m) → Fin (2*(6*m)), ∏ i, P.pmf (x i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [P.sum_one]
  have hLogRaw : sampleExpectation (n := 6*m) P (fun x => Real.log (twoOffsetWeight u v (countOcc x a))) ≤
      Real.log z + Real.log Z +
        binomialCountAverage (6*m) (1/(5*(m : ℝ))) (fun j => Real.log (action j)) := by
    have hp : P.pmf a = 1/(5*(m : ℝ)) := by
      simp [P, uniformOnSupport, ha, hcard, one_div]
    have hs := countOcc_average_eq_binomial (n := 6*m) P a (fun j => Real.log (action j))
    rw [hp] at hs
    rw [← hs]
    change (∑ x, (∏ i, P.pmf (x i)) * Real.log (twoOffsetWeight u v (countOcc x a))) ≤ _
    calc
      _ ≤ ∑ x, (∏ i, P.pmf (x i)) * (Real.log z + Real.log Z + Real.log (action (countOcc x a))) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hraw _) (Finset.prod_nonneg fun i _ => P.nonneg (x i))
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]
  have hlogMass (x : Fin (6*m) → Fin (2*(6*m))) :
      Real.log (twoOffsetMass u v x / (S.card : ℝ)) =
        Real.log (6/5) + Real.log (twoOffsetMass u v x / n) := by
    have hSum : 0 < twoOffsetMass u v x :=
      Finset.sum_pos (fun a _ => twoOffsetWeight_pos hu hv _) ⟨a, Finset.mem_univ _⟩
    have hEq : twoOffsetMass u v x / (S.card : ℝ) =
        (6/5) * (twoOffsetMass u v x / n) := by
      rw [hcard]
      dsimp [n]
      push_cast
      field_simp
    rw [hEq, Real.log_mul (by norm_num) (div_ne_zero hSum.ne' hn.ne')]
  have hE : sampleExpectation (n := 6*m) P (fun x => Real.log (twoOffsetMass u v x / (S.card : ℝ))) =
      Real.log (6/5) + sampleExpectation (n := 6*m) P (fun x => Real.log (twoOffsetMass u v x / n)) := by
    simp_rw [sampleExpectation, hlogMass, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hmass, one_mul]
  rw [twoOffset_uniformOnSupport_risk S hS ha hest, hE]
  have hnumer := hTangent U' D' V' hsimplex hact
  have hZlog := Real.log_le_log hZ hZ₂
  change Real.log z - error ≤ sampleExpectation P _ at hNorm
  linarith only [hNorm, hLogRaw, hnumer, hZlog]

end InfoTheory.Solutions.MinimaxKlLargeAlphabetSupport
