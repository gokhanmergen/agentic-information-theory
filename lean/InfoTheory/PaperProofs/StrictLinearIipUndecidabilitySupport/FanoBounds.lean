import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Fano
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Matroid

/-! Boundary certificates for the Fano and non-Fano face functionals. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Finset

/-- The rank-three bases of the Fano or non-Fano matroid. -/
def fanoBases (relaxed : Bool) : Finset (Finset (Fin 7)) :=
  univ.filter fun B => B.card = 3 ∧ fanoRankNat relaxed B = 3

/-- The dependent proper flats are the nonrelaxed lines. -/
def fanoFlats (relaxed : Bool) : Finset (Finset (Fin 7)) :=
  univ.filter fun F => F.card = 3 ∧ fanoRankNat relaxed F = 2

/-- The first two elements of a line give its lexicographically first basis. -/
def fanoLineBasis (F : Finset (Fin 7)) : Finset (Fin 7) :=
  F.filter fun i => (F.filter (· < i)).card < 2

private theorem fanoLineBasis_subset (F : Finset (Fin 7)) : fanoLineBasis F ⊆ F := by
  exact filter_subset _ _

set_option maxRecDepth 8000 in
private theorem fano_line_values (relaxed : Bool) (F : Finset (Fin 7))
    (hF : F ∈ fanoFlats relaxed) :
    fanoRankNat relaxed (fanoLineBasis F) = 2 := by
  revert relaxed F
  decide

private theorem fano_singleton_rank (relaxed : Bool) (i : Fin 7) :
    fanoRankNat relaxed {i} = 1 := by
  revert relaxed i
  decide

private theorem fano_top_rank (relaxed : Bool) : fanoRankNat relaxed univ = 3 := by
  cases relaxed <;> decide

/-- The integer face coefficients from the explicit rank and flat tables. -/
noncomputable def fanoCoefficients (relaxed : Bool) : Vector 7 :=
  fun S => (integerMatroidPenalty (fanoBases relaxed) (fanoFlats relaxed) fanoLineBasis S : ℝ)

private theorem pairing_fanoCoefficients (relaxed : Bool) (h : Vector 7) :
    pairing (fanoCoefficients relaxed) h =
      (∑ B ∈ fanoBases relaxed, ((h univ - h B) + ((∑ i ∈ B, h {i}) - h B))) +
        ∑ F ∈ fanoFlats relaxed, (h F - h (fanoLineBasis F)) := by
  exact pairing_integerMatroidPenalty _ _ _ _

/-- Both explicit penalties are Shannon-type. -/
theorem fanoCoefficients_shannon (relaxed : Bool) : fanoCoefficients relaxed ∈ shannonDual 7 := by
  intro h hh
  rw [pairing_fanoCoefficients]
  apply add_nonneg
  · exact sum_nonneg fun B _ =>
      add_nonneg (sub_nonneg.mpr (hh.2.1 _ _ (subset_univ _)))
        (sub_nonneg.mpr (polymatroid_le_sum_singletons hh B))
  · exact sum_nonneg fun F _ => sub_nonneg.mpr (hh.2.1 _ _ (fanoLineBasis_subset F))

private theorem fanoCoefficients_rank (relaxed : Bool) :
    pairing (fanoCoefficients relaxed) (fun S => (fanoRankNat relaxed S : ℝ)) = 0 := by
  rw [pairing_fanoCoefficients]
  have hbasis : (∑ B ∈ fanoBases relaxed,
      (((fanoRankNat relaxed univ : ℝ) - fanoRankNat relaxed B) +
        ((∑ i ∈ B, (fanoRankNat relaxed {i} : ℝ)) - fanoRankNat relaxed B))) = 0 := by
    apply sum_eq_zero
    intro B hB
    obtain ⟨hc, hr⟩ := (mem_filter.1 hB).2
    simp [fano_top_rank, hr, fano_singleton_rank, hc]
  have hline : (∑ F ∈ fanoFlats relaxed,
      ((fanoRankNat relaxed F : ℝ) - fanoRankNat relaxed (fanoLineBasis F))) = 0 := by
    apply sum_eq_zero
    intro F hF
    simp [(mem_filter.1 hF).2.2, fano_line_values relaxed F hF]
  rw [hbasis, hline, add_zero]

/-- A normalized finite-field rank vector belongs to the entropy slice. -/
theorem fano_normalized_mem_slice (relaxed : Bool) :
    (1 / 3 : ℝ) • (fun S => (fanoRankNat relaxed S : ℝ)) ∈ slice 7 := by
  refine ⟨?_, ?_⟩
  · cases relaxed
    · exact almostEntropic_smul (entropic_almostEntropic fano_entropic) (by norm_num)
    · have hlog : 0 < log2 3 := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
      have h := almostEntropic_smul (entropic_almostEntropic nonFano_entropic)
        (show 0 ≤ (1 / 3 : ℝ) / log2 3 by positivity)
      convert h using 1
      funext S
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hlog.ne']
  · change (1 / 3 : ℝ) * fanoRankNat relaxed univ = 1
    rw [fano_top_rank]
    norm_num

/-- The explicit binary and ternary laws certify zero margin for both face inequalities. -/
theorem fano_support_zero (relaxed : Bool) :
    support (fanoCoefficients relaxed) = 0 := by
  refine le_antisymm ?_ ((mem_dual_iff_support_nonneg (by decide : 0 < 7)).1
    (shannonDual_subset_dual 7 (fanoCoefficients_shannon relaxed)))
  have hs := support_le (by decide : 0 < 7) (c := fanoCoefficients relaxed)
    (fano_normalized_mem_slice relaxed)
  rwa [pairing_smul_right, fanoCoefficients_rank, mul_zero] at hs

/-- The Fano and non-Fano face coefficients are on the boundary of the dual cone. -/
theorem fano_coefficients_frontier (relaxed : Bool) :
    fanoCoefficients relaxed ∈ frontier (dual 7) :=
  (frontier_iff_support_zero (by decide : 0 < 7)).2 (fano_support_zero relaxed)

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.fanoCoefficients_shannon,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.fano_normalized_mem_slice,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.fano_support_zero,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.fano_coefficients_frontier] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
