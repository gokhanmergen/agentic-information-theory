import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.CycleRefinement
import InfoTheory.Bridge.UniversalCoding
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The optimized input-dependent rank-flag functional. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y J F : Type*} [Fintype X] [Fintype Y] [Fintype J] [Field F]

/-- A split of a channel by a finite flag law, with one fitting matrix per flag. -/
structure RankFlagSplit (W : DMC X Y) (F J : Type*) [Field F] [Fintype J] where
  law : DMC X J
  mass : X → J → Y → ℝ
  nonneg : ∀ x j y, 0 ≤ mass x j y
  left : ∀ x j, (∑ y, mass x j y) = law.trans x j
  right : ∀ x y, (∑ j, mass x j y) = W.trans x y
  matrix : J → Matrix X Y F
  supported : ∀ j x y, W.trans x y = 0 → matrix j x y = 0
  fits : ∀ x j y, 0 < mass x j y → matrix j x y ≠ 0

/-- The average logarithmic rank in an input row. -/
noncomputable def rankFlagRow {W : DMC X Y} (R : RankFlagSplit W F J) (x : X) : ℝ :=
  ∑ j, R.law.trans x j * log2 ((R.matrix j).rank : ℝ)

/-- Rank-flag information cost, optimized over input laws for one split. -/
noncomputable def rankFlagScore {W : DMC X Y} (R : RankFlagSplit W F J) : ℝ :=
  sSup (Set.range fun P : ProbDist X =>
    R.law.mutualInfo P + ∑ x, P.pmf x * rankFlagRow R x)

/-- The rank-flag bound over a field, minimizing over finite splits. -/
noncomputable def rankFlagBound (W : DMC X Y) (F : Type*) [Field F] : ℝ :=
  sInf {b | ∃ (k : ℕ) (R : RankFlagSplit W F (Fin k)), b = rankFlagScore R}

theorem log2_nat_nonneg (n : ℕ) : 0 ≤ log2 (n : ℝ) := by
  unfold log2
  cases n with
  | zero => simp
  | succ n =>
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n))
      (Real.log_nonneg (by norm_num))

theorem log2_nat_mono {m n : ℕ} (h : m ≤ n) : log2 (m : ℝ) ≤ log2 (n : ℝ) := by
  by_cases hm : m = 0
  · simpa [hm, log2, Real.log_zero] using log2_nat_nonneg n
  · exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (by exact_mod_cast h))
      (Real.log_nonneg (by norm_num))

private theorem rankFlagScore_nonneg {W : DMC X Y} [Nonempty X] (R : RankFlagSplit W F J) :
    0 ≤ rankFlagScore R := by
  apply Real.sSup_nonneg
  rintro _ ⟨P,rfl⟩
  refine add_nonneg (Known.dmc_mutualInfo_nonneg _ _) (Finset.sum_nonneg fun x _ => ?_)
  exact mul_nonneg (P.nonneg x) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (R.law.nonneg x j) (log2_nat_nonneg _))

def rankFlagLawRow {W : DMC X Y} (R : RankFlagSplit W F J) (x : X) : ProbDist J :=
  ⟨R.law.trans x,R.law.nonneg x,R.law.sum_one x⟩

/-- One reference flag distribution bounds the optimized cost through
the maximum row divergence plus logarithmic rank. -/
theorem rankFlagBound_le_of_reference {W : DMC X Y} [Nonempty X] {k : ℕ}
    (R : RankFlagSplit W F (Fin k)) (Q : ProbDist (Fin k)) (hQ : ∀ j, 0 < Q.pmf j)
    {c : ℝ} (hr : ∀ x, klDivergence (rankFlagLawRow R x) Q + rankFlagRow R x ≤ c) :
    rankFlagBound W F ≤ c := by
  have hB : BddBelow {b | ∃ (k : ℕ) (R : RankFlagSplit W F (Fin k)), b = rankFlagScore R} :=
    ⟨0, fun b h => by
      obtain ⟨k,S,he⟩ := h
      change b = rankFlagScore S at he
      rw [he]
      exact rankFlagScore_nonneg S⟩
  refine (csInf_le hB ⟨k,R,rfl⟩).trans ?_
  unfold rankFlagScore
  have hne : (Set.range fun P : ProbDist X =>
      R.law.mutualInfo P + ∑ x, P.pmf x * rankFlagRow R x).Nonempty :=
    ⟨_, ProbDist.uniform, rfl⟩
  apply csSup_le hne
  rintro _ ⟨P,rfl⟩
  have h := (Bridge.redundancy_ge_mutualInfo P (rankFlagLawRow R) Q
    (fun _ _ j hj => ((hQ j).ne' hj).elim)).1
  calc
    _ ≤ (∑ x, P.pmf x * klDivergence (rankFlagLawRow R x) Q) + ∑ x, P.pmf x * rankFlagRow R x :=
      add_le_add_left h _
    _ = ∑ x, P.pmf x * (klDivergence (rankFlagLawRow R x) Q + rankFlagRow R x) := by
      simp_rw [mul_add,Finset.sum_add_distrib]
    _ ≤ ∑ x, P.pmf x * c := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr x) (P.nonneg x)
    _ = c := by rw [← Finset.sum_mul,P.sum_one,one_mul]

/-- The reference-law upper bound on any finite alphabet of flags. -/
theorem rankFlagBound_le_of_finite_reference {W : DMC X Y} [Nonempty X]
    (R : RankFlagSplit W F J) (Q : ProbDist J) (hQ : ∀ j, 0 < Q.pmf j)
    {c : ℝ} (hr : ∀ x, klDivergence (rankFlagLawRow R x) Q + rankFlagRow R x ≤ c) :
    rankFlagBound W F ≤ c := by
  let e := (Fintype.equivFin J).symm
  let f : DMC X (Fin (Fintype.card J)) :=
    ⟨fun x j => R.law.trans x (e j), fun x j => R.law.nonneg x (e j),
      fun x => (Equiv.sum_comp e (R.law.trans x)).trans (R.law.sum_one x)⟩
  let R' : RankFlagSplit W F (Fin (Fintype.card J)) :=
    ⟨f, fun x j y => R.mass x (e j) y, fun x j y => R.nonneg x (e j) y,
      fun x j => R.left x (e j), fun x y => (Equiv.sum_comp e
        (fun j => R.mass x j y)).trans (R.right x y), fun j => R.matrix (e j),
      fun j => R.supported (e j), fun x j y => R.fits x (e j) y⟩
  let Q' : ProbDist (Fin (Fintype.card J)) :=
    ⟨fun j => Q.pmf (e j), fun j => Q.nonneg (e j), (Equiv.sum_comp e Q.pmf).trans Q.sum_one⟩
  apply rankFlagBound_le_of_reference R' Q' (fun j => hQ (e j))
  intro x
  have h₁ : klDivergence (rankFlagLawRow R' x) Q' = klDivergence (rankFlagLawRow R x) Q :=
    Equiv.sum_comp e (fun j => if (rankFlagLawRow R x).pmf j ≤ 0 then 0 else
      (rankFlagLawRow R x).pmf j * log2 ((rankFlagLawRow R x).pmf j / Q.pmf j))
  have h₂ : rankFlagRow R' x = rankFlagRow R x :=
    Equiv.sum_comp e (fun j => R.law.trans x j * log2 ((R.matrix j).rank : ℝ))
  rw [h₁,h₂]
  exact hr x

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
