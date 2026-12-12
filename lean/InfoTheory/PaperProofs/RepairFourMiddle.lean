import InfoTheory.Known.Certificates.RegeneratingCodesExactRepair
import InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

/-! # Reduction to the middle facet for reconstruction from four nodes

The known Shannon inequalities and the proposed middle inequality imply that
each feasible point dominates a point on one of the three adjacent Cascade
segments. The middle inequality is a hypothesis of this reduction.
-/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.RepairFourMiddle

open InfoTheory.Problems.RegeneratingCodesExactRepair
open InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

/-- The proposed middle inequality for `k = 4` and `t = d - 4`. -/
def MiddleInequality (t α β : ℝ) : Prop :=
  3 * t ^ 2 + 8 * t + 6 ≤
    (8 * t ^ 2 + 21 * t + 15) * α + (4 * t ^ 3 + 15 * t ^ 2 + 20 * t + 10) * β

/-- Normalized storage and bandwidth at mode three of the Cascade construction with `k = 4`. -/
noncomputable def cascadeModeThreePoint (t : ℝ) : ℝ × ℝ :=
  let F := 4 * t ^ 3 + 16 * t ^ 2 + 24 * t + 15
  ((t ^ 3 + 4 * t ^ 2 + 6 * t + 4) / F, (t ^ 2 + 3 * t + 3) / F)

/-- Mode four is the minimum-storage point. -/
noncomputable def cascadeModeFourPoint (t : ℝ) : ℝ × ℝ :=
  (1 / 4, 1 / (4 * (t + 1)))

/-- The point `(α, β)` dominates a point of the closed segment `[p, q]` in both coordinates. -/
def DominatesSegment (α β : ℝ) (p q : ℝ × ℝ) : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
    (1 - θ) * p.1 + θ * q.1 ≤ α ∧ (1 - θ) * p.2 + θ * q.2 ≤ β

/-- The mode-two parameters lie on the proposed middle line. -/
theorem mode_two_middle_equality {t : ℝ} (ht : 0 ≤ t) :
    (8 * t ^ 2 + 21 * t + 15) * (cascadeModeTwoPoint 4 t).1 +
      (4 * t ^ 3 + 15 * t ^ 2 + 20 * t + 10) * (cascadeModeTwoPoint 4 t).2 =
        3 * t ^ 2 + 8 * t + 6 := by
  have hF : 0 < modeTwoFile 4 t := by unfold modeTwoFile; positivity
  unfold cascadeModeTwoPoint
  dsimp only
  field_simp [hF.ne']
  unfold modeTwoFile modeTwoStorage
  ring

/-- The mode-three parameters lie on the proposed middle line. -/
theorem mode_three_middle_equality {t : ℝ} (ht : 0 ≤ t) :
    (8 * t ^ 2 + 21 * t + 15) * (cascadeModeThreePoint t).1 +
      (4 * t ^ 3 + 15 * t ^ 2 + 20 * t + 10) * (cascadeModeThreePoint t).2 =
        3 * t ^ 2 + 8 * t + 6 := by
  have hF : 0 < 4 * t ^ 3 + 16 * t ^ 2 + 24 * t + 15 := by positivity
  unfold cascadeModeThreePoint
  dsimp only
  field_simp [hF.ne']
  ring

private theorem mode_three_cut_set_equality {t : ℝ} (ht : 0 ≤ t) :
    3 * (cascadeModeThreePoint t).1 + (t + 1) * (cascadeModeThreePoint t).2 = 1 := by
  have hF : 0 < 4 * t ^ 3 + 16 * t ^ 2 + 24 * t + 15 := by positivity
  unfold cascadeModeThreePoint
  dsimp only
  field_simp [hF.ne']
  ring

private theorem mode_four_cut_set_equality {t : ℝ} (ht : 0 ≤ t) :
    3 * (cascadeModeFourPoint t).1 + (t + 1) * (cascadeModeFourPoint t).2 = 1 := by
  have ht' : 0 < t + 1 := by positivity
  unfold cascadeModeFourPoint
  dsimp only
  field_simp
  ring

private theorem prefixRank_le {d : ℕ} {α β : ℝ} (R : RepairRank d 4 α β)
    {q : ℕ} (hq : q ≤ d + 1) : prefixRank R q ≤ (q : ℝ) * α := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep := R.rank.cond_mono (A := {Sum.inl (node d q)})
      (D := storage (initial d q)) (empty_subset _)
    rw [Rank.cond, Rank.cond, union_empty, R.rank.empty, sub_zero, ← insert_eq] at hstep
    have hnext : insert (Sum.inl (node d q)) (storage (initial d q)) =
        storage (initial d (q + 1)) := by
      simp [storage, initial_succ (by omega : q ≤ d)]
    rw [hnext] at hstep
    change prefixRank R (q + 1) - prefixRank R q ≤ _ at hstep
    push_cast
    linarith [ih (by omega), R.store_le (node d q)]

private theorem cut_set {d : ℕ} {α β : ℝ} {R : RepairRank d 4 α β}
    (hR : R.Symmetric) (hkd : 4 ≤ d) {q : ℕ} (hq : q < 4) :
    1 ≤ (q : ℝ) * α + ((4 - (q : ℝ)) * (2 * (d : ℝ) - q - 4 + 1) / 2) * β := by
  have hs := ordered_suffix hR hkd hq
  rw [prefixRank_full R hkd] at hs
  have hsum : 0 ≤ ∑ i ∈ Ico (q + 1) 4, ((i - q : ℕ) : ℝ) * overlapRank R i := by
    exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (R.rank.cond_nonneg _ _)
  have hq' : (q : ℝ) ≤ 4 := by exact_mod_cast hq.le
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hkd
  have hcoeff₁ : 0 ≤ 4 - (q : ℝ) := by linarith only [hq']
  have hcoeff₂ : 0 ≤ 2 * (d : ℝ) - q - 4 + 1 := by linarith only [hq', hd']
  have hgood := mul_le_mul_of_nonneg_left (outgoingRank_help_le R (by omega))
    (show 0 ≤ (4 - (q : ℝ)) * (2 * (d : ℝ) - q - 4 + 1) / 2 by positivity)
  norm_num only [Nat.cast_ofNat] at hs
  linarith only [hs, hsum, hgood, prefixRank_le R (by omega : q ≤ d + 1)]

private theorem dominatesSegment_of_line {α β a b c : ℝ} {p q : ℝ × ℝ}
    (hlow : q.1 ≤ α) (hhigh : α < p.1) (hb : 0 < b)
    (hline : c ≤ a * α + b * β)
    (hp : a * p.1 + b * p.2 = c) (hq : a * q.1 + b * q.2 = c) :
    DominatesSegment α β p q := by
  have hden : 0 < p.1 - q.1 := sub_pos.mpr (hlow.trans_lt hhigh)
  let θ := (p.1 - α) / (p.1 - q.1)
  have hweight : θ * (p.1 - q.1) = p.1 - α := div_mul_cancel₀ _ hden.ne'
  have hstorage : (1 - θ) * p.1 + θ * q.1 = α := by nlinarith only [hweight]
  have hbandwidth :
      a * α + b * ((1 - θ) * p.2 + θ * q.2) = c := by
    rw [← hstorage]
    calc
      _ = (1 - θ) * (a * p.1 + b * p.2) + θ * (a * q.1 + b * q.2) := by ring
      _ = c := by rw [hp, hq]; ring
  refine ⟨θ, div_nonneg (sub_nonneg.mpr hhigh.le) hden.le,
    (div_le_one hden).mpr (sub_le_sub_left hlow p.1), hstorage.le, ?_⟩
  exact (mul_le_mul_iff_right₀ hb).mp (by linarith only [hbandwidth, hline])

/-- With the middle inequality, the Shannon outer region lies above the closed
    segments joining Cascade modes one to two, two to three, and three to four. -/
theorem dominates_cascade_of_middle {n d : ℕ} {α β : ℝ} (hkd : 4 ≤ d) (hdn : d < n)
    (h : InShannonRepairOuterBound n 4 d α β) (hmid : MiddleInequality ((d : ℝ) - 4) α β) :
    let t := (d : ℝ) - 4
    DominatesSegment α β (mbrPoint 4 t) (cascadeModeTwoPoint 4 t) ∨
      DominatesSegment α β (cascadeModeTwoPoint 4 t) (cascadeModeThreePoint t) ∨
      DominatesSegment α β (cascadeModeThreePoint t) (cascadeModeFourPoint t) := by
  let t := (d : ℝ) - 4
  change DominatesSegment α β (mbrPoint 4 t) (cascadeModeTwoPoint 4 t) ∨
    DominatesSegment α β (cascadeModeTwoPoint 4 t) (cascadeModeThreePoint t) ∨
    DominatesSegment α β (cascadeModeThreePoint t) (cascadeModeFourPoint t)
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hkd)
  obtain ⟨R, hR⟩ := exists_symmetric_repairRank hdn h
  by_cases h₁ : (mbrPoint 4 t).1 ≤ α
  · have hcut := cut_set hR hkd (q := 0) (by decide)
    have hF : 0 < mbrFile 4 t := by unfold mbrFile; positivity
    have hb : (mbrPoint 4 t).2 ≤ β := by
      change 1 / mbrFile 4 t ≤ β
      apply (div_le_iff₀ hF).mpr
      unfold mbrFile
      dsimp [t]
      nlinarith only [hcut]
    left
    refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩ <;> simpa
  · by_cases h₂ : (cascadeModeTwoPoint 4 t).1 ≤ α
    · left
      have hmbr := universal_mbr_adjacent_facet (k := 4) (by decide) hkd hdn h
      have hline : fileSlope 4 t ≤ storageSlope 4 t * α + bandwidthSlope 4 t * β := by
        norm_num [t, fileSlope, storageSlope, bandwidthSlope,
          show (4 + 1 : ℕ).choose 2 = 10 by decide] at hmbr ⊢
        exact hmbr
      exact dominatesSegment_of_line h₂ (lt_of_not_ge h₁)
        (by unfold bandwidthSlope; positivity) hline
        (mbr_endpoint_equality (by norm_num) ht)
        (cascade_mode_two_endpoint_equality (by norm_num) ht)
    · by_cases h₃ : (cascadeModeThreePoint t).1 ≤ α
      · right
        left
        exact dominatesSegment_of_line h₃ (lt_of_not_ge h₂) (by positivity) hmid
          (mode_two_middle_equality ht) (mode_three_middle_equality ht)
      · right
        right
        have hcut := cut_set hR hkd (q := 3) (by decide)
        have hline : 1 ≤ 3 * α + (t + 1) * β := by
          dsimp [t]
          nlinarith only [hcut]
        have hα := InfoTheory.Known.Certificates.RegeneratingCodesExactRepair.outer_one_le_k_mul_alpha
          (by omega : 4 ≤ n) h
        have hlow : (cascadeModeFourPoint t).1 ≤ α := by
          change 1 / 4 ≤ α
          norm_num only [Nat.cast_ofNat] at hα
          linarith only [hα]
        exact dominatesSegment_of_line hlow (lt_of_not_ge h₃) (by positivity) hline
          (mode_three_cut_set_equality ht) (mode_four_cut_set_equality ht)

/-- At `d = 8`, the proposed middle line is `227 α + 586 β = 86`. -/
theorem middleInequality_eight (α β : ℝ) :
    MiddleInequality ((8 : ℝ) - 4) α β ↔ 86 ≤ 227 * α + 586 * β := by
  norm_num [MiddleInequality]

/-- A nonnegative deficit in the middle inequality can be absorbed by increasing
    the normalized per-helper bandwidth by the deficit divided by its coefficient. -/
theorem dominates_cascade_of_approximate_middle {n d : ℕ} {α β ε : ℝ}
    (hkd : 4 ≤ d) (hdn : d < n) (h : InShannonRepairOuterBound n 4 d α β) (hε : 0 ≤ ε)
    (hmid : let t := (d : ℝ) - 4
      3 * t ^ 2 + 8 * t + 6 - ε ≤
        (8 * t ^ 2 + 21 * t + 15) * α + (4 * t ^ 3 + 15 * t ^ 2 + 20 * t + 10) * β) :
    let t := (d : ℝ) - 4
    let β' := β + ε / (4 * t ^ 3 + 15 * t ^ 2 + 20 * t + 10)
    DominatesSegment α β' (mbrPoint 4 t) (cascadeModeTwoPoint 4 t) ∨
      DominatesSegment α β' (cascadeModeTwoPoint 4 t) (cascadeModeThreePoint t) ∨
      DominatesSegment α β' (cascadeModeThreePoint t) (cascadeModeFourPoint t) := by
  let t := (d : ℝ) - 4
  let b := 4 * t ^ 3 + 15 * t ^ 2 + 20 * t + 10
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hkd)
  have hb : 0 < b := by dsimp [b]; positivity
  have hβ_le : β ≤ β + ε / b := le_add_of_nonneg_right (div_nonneg hε hb.le)
  have h' : InShannonRepairOuterBound n 4 d α (β + ε / b) := by
    obtain ⟨hα, hβ, Nvar, rank, nodeIdx, helpIdx, hp, hfile, hstore, hhelp,
      hdet, hrepair, hrec⟩ := h
    exact ⟨hα, hβ.trans_le hβ_le, Nvar, rank, nodeIdx, helpIdx, hp, hfile, hstore,
      fun i H j hi hcard hj => (hhelp i H j hi hcard hj).trans hβ_le,
      hdet, hrepair, hrec⟩
  apply dominates_cascade_of_middle hkd hdn h'
  change 3 * t ^ 2 + 8 * t + 6 ≤ (8 * t ^ 2 + 21 * t + 15) * α + b * (β + ε / b)
  change 3 * t ^ 2 + 8 * t + 6 - ε ≤ (8 * t ^ 2 + 21 * t + 15) * α + b * β at hmid
  rw [mul_add, mul_div_cancel₀ _ hb.ne']
  linarith only [hmid]

/-- At `d = 8`, a deficit of `ε` in the middle bound costs at most `ε / 586`
    in normalized per-helper bandwidth. -/
theorem dominates_cascade_of_approximate_middle_eight {n : ℕ} {α β ε : ℝ} (hdn : 8 < n)
    (h : InShannonRepairOuterBound n 4 8 α β) (hε : 0 ≤ ε)
    (hmid : 86 - ε ≤ 227 * α + 586 * β) :
    let β' := β + ε / 586
    DominatesSegment α β' (mbrPoint 4 4) (cascadeModeTwoPoint 4 4) ∨
      DominatesSegment α β' (cascadeModeTwoPoint 4 4) (cascadeModeThreePoint 4) ∨
      DominatesSegment α β' (cascadeModeThreePoint 4) (cascadeModeFourPoint 4) := by
  have hdom := dominates_cascade_of_approximate_middle (by decide : 4 ≤ 8) hdn h hε
    (by
      norm_num
      linarith only [hmid])
  norm_num at hdom
  exact hdom

run_cmd do
  for result in #[``mode_two_middle_equality, ``mode_three_middle_equality,
      ``dominates_cascade_of_middle, ``middleInequality_eight,
      ``dominates_cascade_of_approximate_middle, ``dominates_cascade_of_approximate_middle_eight] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RepairFourMiddle
