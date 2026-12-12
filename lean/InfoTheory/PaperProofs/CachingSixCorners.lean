import InfoTheory.PaperProofs.CachingSixAchievable
import InfoTheory.PaperProofs.CachingSixConverse

/-! Three t=2 instances of the exact coded-placement tradeoff for six users. -/

namespace InfoTheory.PaperProofs.CachingSixCorners

open InfoTheory.Problems.CodedCachingExactTradeoff
open InfoTheory.PaperProofs.CachingSixConverse

theorem six_files : codedCachingOptimalRate 6 6 2 = 4 / 3 := by
  have h := CachingSixAchievable.optimalRate_le 6
  norm_num at h
  exact le_antisymm h optimal_rate_six_ge

theorem eight_files : codedCachingOptimalRate 8 6 (8 / 3) = 4 / 3 := by
  have h := CachingSixAchievable.optimalRate_le 8
  norm_num at h
  exact le_antisymm h optimal_rate_eight_ge

theorem nine_files : codedCachingOptimalRate 9 6 3 = 4 / 3 := by
  have h := CachingSixAchievable.optimalRate_le 9
  norm_num at h
  exact le_antisymm h optimal_rate_nine_ge

run_cmd do
  for result in #[``six_files, ``eight_files, ``nine_files] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CachingSixCorners
