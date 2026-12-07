import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Asymptotics

open scoped Topology
open InfoTheory Filter Asymptotics
open InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

private noncomputable def weightedLog (u : ℝ) : ℝ :=
  (1 - u) * Real.log (1 - u)

private lemma weightedLog_first {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |weightedLog u + u| ≤ 4 * u ^ 2 := by
  have hu' := abs_le.mp hu
  have h := log_rem1 hu
  have hpart : |(1 - u) * (u + Real.log (1 - u))| ≤ 3 * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
    calc
      (1 - u) * |u + Real.log (1 - u)| ≤ (3 / 2) * (2 * u ^ 2) := by
        gcongr
        linarith
      _ = _ := by ring
  rw [show weightedLog u + u = (1 - u) * (u + Real.log (1 - u)) + u ^ 2 by
    unfold weightedLog
    ring]
  linarith [abs_add_le ((1 - u) * (u + Real.log (1 - u))) (u ^ 2),
    abs_of_nonneg (sq_nonneg u)]

private lemma weightedLog_second {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    |weightedLog u + u - u ^ 2 / 2| ≤ 2 * u ^ 3 := by
  have h := log_rem3 h0 h1
  have hpart :
      |(1 - u) * (Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3)| ≤ u ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u)]
    calc
      (1 - u) * |Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3|
          ≤ 1 * (2 * u ^ 4) := by
            gcongr
            linarith
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg h0 3) (by linarith : 0 ≤ 1 - 2 * u)]
  have hp : 0 ≤ u ^ 3 / 6 + u ^ 4 / 3 := by positivity
  have heq : weightedLog u + u - u ^ 2 / 2 =
      (1 - u) * (Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3) +
      (u ^ 3 / 6 + u ^ 4 / 3) := by
    unfold weightedLog
    ring
  rw [heq]
  have htriangle := abs_add_le
    ((1 - u) * (Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3))
    (u ^ 3 / 6 + u ^ 4 / 3)
  rw [abs_of_nonneg hp] at htriangle
  linarith [mul_nonneg (pow_nonneg h0 3) (show 0 ≤ 1 - u by linarith)]

private lemma cubic_root_estimate {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 8)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hroot : b ^ 3 + (s ^ 2 / 2 - 1) * b ^ 2 - s ^ 2 / 2 * b + s ^ 2 / 4 = 0) :
    s / 4 ≤ b + s ^ 2 / 2 ∧ b + s ^ 2 / 2 ≤ 2 * s ∧
      |b + s ^ 2 / 2 - s / 2| ≤ 5 * s ^ 2 := by
  have hs2 : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs.le (by linarith : 0 ≤ 1 - s)]
  have hident : b ^ 2 * (1 - b - s ^ 2 / 2) = (s ^ 2 / 2) * (1 / 2 - b) := by
    linarith only [hroot]
  have hb_sq_le : b ^ 2 ≤ s ^ 2 := by
    have hl := mul_le_mul_of_nonneg_left
      (show 1 / 4 ≤ 1 - b - s ^ 2 / 2 by linarith) (sq_nonneg b)
    have hr := mul_le_mul_of_nonneg_left
      (show 1 / 2 - b ≤ 1 / 2 by linarith) (show 0 ≤ s ^ 2 / 2 by positivity)
    linarith
  have hbs : b ≤ s := by nlinarith
  have hb_sq_ge : s ^ 2 / 8 ≤ b ^ 2 := by
    have hl := mul_le_mul_of_nonneg_left
      (show 1 / 4 ≤ 1 / 2 - b by linarith) (show 0 ≤ s ^ 2 / 2 by positivity)
    have hr := mul_le_mul_of_nonneg_left
      (show 1 - b - s ^ 2 / 2 ≤ 1 by nlinarith) (sq_nonneg b)
    linarith
  have hb_lo : s / 4 ≤ b := by nlinarith
  have hA : b ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hb0 hbs 3
  have hB : s ^ 2 / 2 * b ^ 2 ≤ s ^ 3 / 2 := by
    have h := mul_le_mul_of_nonneg_left (hb_sq_le.trans hs2) (show 0 ≤ s ^ 2 / 2 by positivity)
    convert h using 1; ring
  have hC : s ^ 2 / 2 * b ≤ s ^ 3 / 2 := by
    have h := mul_le_mul_of_nonneg_left hbs (show 0 ≤ s ^ 2 / 2 by positivity)
    convert h using 1; ring
  have hdiff : |b ^ 2 - s ^ 2 / 4| ≤ 2 * s ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [pow_nonneg hb0 3, mul_nonneg (show 0 ≤ s ^ 2 / 2 by positivity) hb0]
  have hdiff' : |b - s / 2| ≤ 4 * s ^ 2 := by
    have heq : b ^ 2 - s ^ 2 / 4 = (b - s / 2) * (b + s / 2) := by ring
    rw [heq, abs_mul, abs_of_pos (by linarith : 0 < b + s / 2)] at hdiff
    have h := mul_le_mul_of_nonneg_left (show s / 2 ≤ b + s / 2 by linarith) (abs_nonneg (b - s / 2))
    exact le_of_mul_le_mul_right (by linarith only [h, hdiff]) (show 0 < s / 2 by positivity)
  refine ⟨by nlinarith, by linarith, ?_⟩
  rw [show b + s ^ 2 / 2 - s / 2 = (b - s / 2) + s ^ 2 / 2 by ring]
  have h := abs_add_le (b - s / 2) (s ^ 2 / 2)
  rw [abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2)] at h
  linarith [sq_nonneg s]

private lemma entropy_gap_identity {e p : ℝ} (he : 0 < e) (hep : e < p) (hp : p < 1) :
    Real.log 2 * (2 * (binaryEntropy p - binaryEntropy (p - e / 2)) +
      p * binaryEntropy (e / p) - binaryEntropy e) =
    p * (2 * weightedLog (e / (2 * p)) - weightedLog (e / p)) +
    e * Real.log (1 - p) + 2 * (1 - p) * weightedLog (-e / (2 * (1 - p))) + weightedLog e := by
  have hp0 : 0 < p := he.trans hep
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hp' : 0 < 1 - p := by linarith
  have h1 : 1 - e / p = (p - e) / p := by field_simp
  have h2 : 1 - e / (2 * p) = (p - e / 2) / p := by field_simp
  have h3 : 1 - -e / (2 * (1 - p)) = (1 - (p - e / 2)) / (1 - p) := by
    field_simp
    ring
  unfold binaryEntropy weightedLog
  rw [nplp_eq_log hp0.le, nplp_eq_log hp'.le,
    nplp_eq_log (by linarith : 0 ≤ p - e / 2),
    nplp_eq_log (by linarith : 0 ≤ 1 - (p - e / 2)),
    nplp_eq_log (div_nonneg he.le hp0.le),
    nplp_eq_log (by rw [h1]; positivity), nplp_eq_log he.le,
    nplp_eq_log (by linarith : 0 ≤ 1 - e)]
  rw [h1, h2, h3, Real.log_div he.ne' hp0.ne',
    Real.log_div (by linarith : p - e ≠ 0) hp0.ne',
    Real.log_div (by linarith : p - e / 2 ≠ 0) hp0.ne',
    Real.log_div (by linarith : 1 - (p - e / 2) ≠ 0) hp'.ne']
  field_simp
  ring

private lemma entropy_gap_bound {s p : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 8)
    (hp0 : s / 4 ≤ p) (hp1 : p ≤ 2 * s) (hnear : |p - s / 2| ≤ 5 * s ^ 2) :
    |Real.log 2 * (2 * (binaryEntropy p - binaryEntropy (p - s ^ 2 / 2)) +
      p * binaryEntropy (s ^ 2 / p) - binaryEntropy (s ^ 2)) + s ^ 2 * s| ≤ 200 * s ^ 4 := by
  set e := s ^ 2 with heq
  have he0 : 0 < e := by positivity
  have he : e ≤ s / 8 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs')]
  have hp : 0 < p := by linarith
  have hp' : 0 < 1 - p := by linarith
  have hE : e ^ 2 = s ^ 4 := by rw [heq]; ring
  rw [entropy_gap_identity he0 (by linarith) (by linarith)]
  set u := e / p with hu
  set v := -e / (2 * (1 - p)) with hv
  have hpu : p * u = e := by rw [hu]; field_simp
  have h2 : e / (2 * p) = u / 2 := by rw [hu]; ring
  rw [h2]
  have hu0 : 0 ≤ u := by positivity
  have hu4 : u ≤ 4 * s := by
    rw [hu, div_le_iff₀ hp]
    nlinarith [mul_nonneg hs.le (show 0 ≤ p - s / 4 by linarith)]
  have hu2 : u ≤ 1 / 2 := by linarith
  have hv0 : v ≤ 0 := by
    rw [hv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he0.le) (by positivity)
  have hve : |v| ≤ e := by
    rw [abs_of_nonpos hv0, hv, neg_div, neg_neg, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg he0.le (show 0 ≤ 1 - 2 * p by linarith)]
  have huquad := weightedLog_second hu0 hu2
  have huquad' := weightedLog_second (u := u / 2) (by positivity) (by linarith)
  have hpoly : e ^ 2 / (4 * p) = p * (u ^ 2 / 4) := by
    rw [hu]
    field_simp
  have hf :
      p * (2 * weightedLog (u / 2) - weightedLog u) + e ^ 2 / (4 * p) =
      p * (2 * (weightedLog (u / 2) + u / 2 - (u / 2) ^ 2 / 2) -
        (weightedLog u + u - u ^ 2 / 2)) := by rw [hpoly]; ring
  have hA : |p * (2 * weightedLog (u / 2) - weightedLog u) + e ^ 2 / (4 * p)| ≤
      48 * e ^ 2 := by
    rw [hf, abs_mul, abs_of_pos hp]
    calc
      _ ≤ p * (|2 * (weightedLog (u / 2) + u / 2 - (u / 2) ^ 2 / 2)| +
          |weightedLog u + u - u ^ 2 / 2|) := by
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) hp.le
      _ ≤ p * (2 * (2 * (u / 2) ^ 3) + 2 * u ^ 3) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
      _ ≤ p * (3 * u ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        nlinarith [pow_nonneg hu0 3]
      _ = 3 * e * u ^ 2 := by linear_combination 3 * u ^ 2 * hpu
      _ ≤ 48 * e ^ 2 := by
        have hsq := pow_le_pow_left₀ hu0 hu4 2
        have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 3 * e by positivity)
        nlinarith only [h, heq, congrArg (3 * e * ·) heq]
  have hB : |e * Real.log (1 - p) + e * p| ≤ 8 * e ^ 2 := by
    rw [← mul_add, abs_mul, abs_of_pos he0, add_comm (Real.log (1 - p))]
    have hp2 := pow_le_pow_left₀ hp.le hp1 2
    have hl := log_rem1 (u := p) (by rw [abs_of_pos hp]; linarith)
    calc
      _ ≤ e * (2 * p ^ 2) := mul_le_mul_of_nonneg_left hl he0.le
      _ ≤ e * (2 * (2 * s) ^ 2) := by gcongr
      _ = _ := by rw [heq]; ring
  have hC : |2 * (1 - p) * weightedLog v + weightedLog e| ≤ 12 * e ^ 2 := by
    have hvlin := weightedLog_first (u := v) (hve.trans (by linarith))
    have helin := weightedLog_first (u := e) (by rw [abs_of_pos he0]; linarith)
    have hcanc : 2 * (1 - p) * v = -e := by rw [hv]; field_simp
    have hv2 : v ^ 2 ≤ e ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hve 2
    rw [show 2 * (1 - p) * weightedLog v + weightedLog e =
      2 * (1 - p) * (weightedLog v + v) + (weightedLog e + e) by linarith only [hcanc]]
    calc
      _ ≤ |2 * (1 - p) * (weightedLog v + v)| + |weightedLog e + e| := abs_add_le _ _
      _ ≤ 2 * (1 - p) * (4 * v ^ 2) + 4 * e ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 - p))]
        gcongr
      _ ≤ 2 * (4 * e ^ 2) + 4 * e ^ 2 := by
        gcongr
        linarith
      _ = _ := by ring
  have hD : |e * p + e ^ 2 / (4 * p) - e * s| ≤ 100 * e ^ 2 := by
    rw [show e * p + e ^ 2 / (4 * p) - e * s = e * (p - s / 2)^2 / p by
      rw [heq]
      field_simp
      ring]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hp]
    have hq : (p - s / 2)^2 ≤ (5 * e)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (p - s / 2)) hnear 2
    have hq' := mul_le_mul_of_nonneg_left hq he0.le
    have hep : e ≤ 4 * p := by linarith
    have ht := mul_le_mul_of_nonneg_left hep (show 0 ≤ 25 * e ^ 2 by positivity)
    nlinarith only [hq', ht]
  rw [show p * (2 * weightedLog (u / 2) - weightedLog u) + e * Real.log (1 - p) +
      2 * (1 - p) * weightedLog v + weightedLog e + e * s =
      (p * (2 * weightedLog (u / 2) - weightedLog u) + e ^ 2 / (4 * p)) +
        (e * Real.log (1 - p) + e * p) +
        (2 * (1 - p) * weightedLog v + weightedLog e) -
        (e * p + e ^ 2 / (4 * p) - e * s) by ring]
  have hAB := abs_add_le (p * (2 * weightedLog (u / 2) - weightedLog u) + e ^ 2 / (4 * p))
    (e * Real.log (1 - p) + e * p)
  have hABC := abs_add_le
    ((p * (2 * weightedLog (u / 2) - weightedLog u) + e ^ 2 / (4 * p)) +
      (e * Real.log (1 - p) + e * p))
    (2 * (1 - p) * weightedLog v + weightedLog e)
  have hABCD := abs_sub
    ((p * (2 * weightedLog (u / 2) - weightedLog u) + e ^ 2 / (4 * p)) +
      (e * Real.log (1 - p) + e * p) + (2 * (1 - p) * weightedLog v + weightedLog e))
    (e * p + e ^ 2 / (4 * p) - e * s)
  linarith [pow_nonneg hs.le 4]

/-- The binary mutual-information formula at any feasible cubic root has an error of
order `ε²` after the correction `-ε√ε / ln 2` in bits. -/
theorem binary_mi_cubic_expansion (b : ℝ → ℝ)
    (hroot : ∀ᶠ ε in 𝓝[>] 0, b ε ∈ Set.Icc 0 (1 / 2) ∧
      b ε ^ 3 + (ε / 2 - 1) * b ε ^ 2 - ε / 2 * b ε + ε / 4 = 0) :
    (fun ε =>
      let p := b ε + ε / 2
      (2 * (binaryEntropy p - binaryEntropy (p - ε / 2)) + p * binaryEntropy (ε / p) + ε) -
        (binaryEntropy ε + ε - ε * Real.sqrt ε / Real.log 2)) =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
  refine IsBigO.of_bound (200 / Real.log 2) ?_
  filter_upwards [hroot, Ioo_mem_nhdsGT (show (0 : ℝ) < (1 / 8)^2 by norm_num)]
    with ε ⟨hb, hpoly⟩ ⟨he0, he1⟩
  dsimp
  set s := Real.sqrt ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr he0
  have hs2 : s ^ 2 = ε := Real.sq_sqrt he0.le
  have hs1 : s ≤ 1 / 8 := by nlinarith
  have hpoly' : b ε ^ 3 + (s ^ 2 / 2 - 1) * b ε ^ 2 - s ^ 2 / 2 * b ε + s ^ 2 / 4 = 0 := by
    simpa only [hs2] using hpoly
  obtain ⟨hp0, hp1, hnear⟩ := cubic_root_estimate hs0 hs1 hb.1 hb.2 hpoly'
  have h := entropy_gap_bound hs0 hs1 hp0 hp1 hnear
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [abs_of_nonneg (sq_nonneg ε)]
  have hfactor : (200 / Real.log 2) * ε^2 * Real.log 2 = 200 * s^4 := by
    rw [← hs2]
    field_simp
  apply le_of_mul_le_mul_right _ hl
  have hmul (x : ℝ) : |x| * Real.log 2 = |Real.log 2 * x| := by
    rw [abs_mul, abs_of_pos hl, mul_comm (Real.log 2)]
  rw [hfactor, hmul]
  rw [hs2] at h
  refine Eq.trans_le ?_ h
  congr 1
  field_simp
  ring

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms ``binary_mi_cubic_expansion
  for ax in axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax} in binary_mi_cubic_expansion"

end InfoTheory.PaperProofs.BinaryMiExactModuli
