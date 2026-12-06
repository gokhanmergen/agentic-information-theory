import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.OrderedDeletionRate
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.StrongConverse

/-!
# Capacity of shuffled binary deletion strands
-/

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Problems.DnaStorageUnorderedChannel

/-- For every strand scale strictly greater than one, the indexing cost
subtracts from ordered deletion capacity down to rate zero. -/
theorem shuffledDeletionCapacity_eq (d β : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1) (hβ : 1 < β) :
    shuffledDeletionCapacity d β = max 0 (binaryDeletionCapacity d - 1 / β) := by
  apply shuffledCapacity_eq_of_rateBounds
  · intro r hr
    exact shuffledAchievable_le_of_strongConverse d β _ hβ (le_max_left _ _)
      (fun R hR => shuffledDeletion_strongConverse d β R hd₀ hd₁ hβ hR) hr
  · intro R hR hlt
    have hgap : R < binaryDeletionCapacity d - 1 / β :=
      (lt_max_iff.mp hlt).resolve_left (not_lt.mpr hR)
    let r := (binaryDeletionCapacity d + R + 1 / β) / 2
    have hβ₀ : 0 < β := lt_trans zero_lt_one hβ
    have hr₀ : 0 ≤ r := by dsimp [r]; linarith [one_div_pos.mpr hβ₀]
    have hr : r < binaryDeletionCapacity d := by dsimp [r]; linarith
    have hRr : R < r - 1 / β := by dsimp [r]; linarith
    exact shuffled_achievable_of_ordered hd₀.le hd₁.le hβ hR hRr
      (orderedDeletionRate_lt_capacity hd₀.le hd₁.le hr₀ hr)

run_cmd do
  let decl := ``shuffledDeletionCapacity_eq
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
