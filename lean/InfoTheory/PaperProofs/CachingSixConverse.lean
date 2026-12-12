import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.CodeRank
import InfoTheory.PaperProofs.CachingSixConverseSupport.Files6
import InfoTheory.PaperProofs.CachingSixConverseSupport.Files8
import InfoTheory.PaperProofs.CachingSixConverseSupport.Files9

/-! Supporting lines for the six-user, six-, eight-, and nine-file coded caching corners.

The finite certificates combine Shannon submodularity after file and user
symmetrization. The code-to-rank map applies to arbitrary zero-error placement
and delivery, and the converse passes to the infimum of achievable rates. -/

namespace InfoTheory.PaperProofs.CachingSixConverse

open InfoTheory.PaperProofs.CodedCachingAnalyticT1
open InfoTheory.Problems.CodedCachingExactTradeoff
open InfoTheory.Known.Certificates.CodedCachingExactTradeoff

private theorem achievable_converse {N : ℕ} {slope intercept : ℝ} (hslope : 0 ≤ slope)
    (rank_converse : ∀ {M R}, CachingRank N 6 M R → intercept ≤ R + slope * M)
    {M R : ℝ} (h : IsCodedCachingAchievable N 6 M R) : intercept ≤ R + slope * M := by
  by_contra! hh
  let ε := (intercept - (R + slope * M)) / (2 * (1 + slope))
  have hden : 0 < 1 + slope := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr hh) (mul_pos (by norm_num) hden)
  obtain ⟨F, C, B, hF, hC, hB, hM, hR, place, deliver, dec, hdec⟩ := h.2.2 ε hε
  have hc := rank_converse (code_to_rank hF hC hB place deliver dec hdec hM hR)
  have he : 2 * (1 + slope) * ε = intercept - (R + slope * M) :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hden.ne')
  nlinarith only [hh, hc, he]

/-- Six-file supporting line for arbitrary coded placement and delivery. -/
theorem converse_six {M R : ℝ} (h : IsCodedCachingAchievable 6 6 M R) :
    17 / 6 ≤ R + (3 / 4) * M :=
  achievable_converse (by norm_num) (fun H => Files6.rank_converse H.average H.average_symmetric) h

/-- Eight-file supporting line for arbitrary coded placement and delivery. -/
theorem converse_eight {M R : ℝ} (h : IsCodedCachingAchievable 8 6 M R) :
    29348 / 9045 ≤ R + (2161 / 3015) * M :=
  achievable_converse (by norm_num) (fun H => Files8.rank_converse H.average H.average_symmetric) h

/-- Nine-file supporting line for arbitrary coded placement and delivery. -/
theorem converse_nine {M R : ℝ} (h : IsCodedCachingAchievable 9 6 M R) :
    73267 / 24906 ≤ R + (4451 / 8302) * M :=
  achievable_converse (by norm_num) (fun H => Files9.rank_converse H.average H.average_symmetric) h

theorem optimal_rate_six_ge : 4 / 3 ≤ codedCachingOptimalRate 6 6 2 := by
  apply le_csInf (rateSet_nonempty 6 6 (by norm_num))
  intro R hr
  linarith only [converse_six hr]

theorem optimal_rate_eight_ge : 4 / 3 ≤ codedCachingOptimalRate 8 6 (8 / 3) := by
  apply le_csInf (rateSet_nonempty 8 6 (by norm_num))
  intro R hr
  linarith only [converse_eight hr]

theorem optimal_rate_nine_ge : 4 / 3 ≤ codedCachingOptimalRate 9 6 3 := by
  apply le_csInf (rateSet_nonempty 9 6 (by norm_num))
  intro R hr
  linarith only [converse_nine hr]

run_cmd do
  for result in #[``converse_six, ``converse_eight, ``converse_nine, ``optimal_rate_six_ge,
      ``optimal_rate_eight_ge, ``optimal_rate_nine_ge] do
    let extra := (← Lean.collectAxioms result).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CachingSixConverse
