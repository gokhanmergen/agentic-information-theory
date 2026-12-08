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

private theorem rankFlag_nonempty (W : DMC X Y) (F : Type*) [Field F] :
    {b | ∃ (k : ℕ) (R : RankFlagSplit W F (Fin k)), b = rankFlagScore R}.Nonempty := by
  classical
  let e := (Fintype.equivFin Y).symm
  let C : DMC X (Fin (Fintype.card Y)) :=
    ⟨fun x j => W.trans x (e j),fun x j => W.nonneg x (e j),
      fun x => (Equiv.sum_comp e (W.trans x)).trans (W.sum_one x)⟩
  let K (x : X) (j : Fin (Fintype.card Y)) (y : Y) := if y=e j then W.trans x y else 0
  let A (j : Fin (Fintype.card Y)) : Matrix X Y F :=
    Matrix.of fun x y => if y=e j ∧ 0 < W.trans x y then 1 else 0
  let R : RankFlagSplit W F (Fin (Fintype.card Y)) :=
    ⟨C,K,fun x j y => by unfold K; split_ifs <;> first | exact W.nonneg _ _ | rfl,
      fun x j => by simp [K,C],
      fun x y => by
        unfold K
        rw [Equiv.sum_comp e (fun z => if y=z then W.trans x y else 0)]
        simp,
      A,fun j x y h => by simp [A,h],
      fun x j y h => by
        have hh : y=e j := by by_contra hn; simp [K,hn] at h
        simp [K,hh] at h
        simp [A,hh,h]⟩
  exact ⟨_,_,R,rfl⟩

/-- A matrix-weighted lower bound on the rank score at the uniform input law.
The tested weight in each row may be chosen independently over its nonzero
matrix entries. -/
theorem rankFlagBound_ge_of_weights {W : DMC X Y} [Nonempty X] [Nonempty Y]
    (w : X → Y → ℝ) (hw : ∀ x y, 0 < w x y)
    (hf : ∀ A : Matrix X Y F, (∀ x y, W.trans x y = 0 → A x y = 0) →
      ∀ (S : Finset X) (y : X → Y), (∀ x ∈ S, A x (y x) ≠ 0) →
        (∑ x ∈ S, w x (y x)) ≤ A.rank) :
    log2 (Fintype.card X : ℝ) +
      (∑ x, ∑ y, (ProbDist.uniform : ProbDist X).pmf x * W.trans x y * log2 (w x y)) ≤
        rankFlagBound W F := by
  classical
  let P : ProbDist X := ProbDist.uniform
  let N : ℝ := Fintype.card X
  apply le_csInf (rankFlag_nonempty W F)
  rintro _ ⟨k,R,rfl⟩
  let H := R.law.joint P
  let r (j : Fin k) : ℝ := (R.matrix j).rank
  let S (j : Fin k) (x : X) := Finset.univ.filter fun y => R.matrix j x y ≠ 0
  have hselect (j : Fin k) (x : X) : ∃ y, (S j x).Nonempty →
      y ∈ S j x ∧ ∀ z ∈ S j x, w x z ≤ w x y := by
    by_cases h : (S j x).Nonempty
    · obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image _ (w x) h
      exact ⟨y,fun _ => ⟨hy,hmax⟩⟩
    · exact ⟨Classical.arbitrary Y,fun h' => (h h').elim⟩
  choose y hy using hselect
  let m (j : Fin k) (x : X) := if (S j x).Nonempty then w x (y j x) else 0
  have hm (j : Fin k) (x : X) : 0 ≤ m j x := by unfold m; split_ifs <;> first | exact (hw _ _).le | rfl
  have htotal (j : Fin k) : (∑ x, m j x) ≤ r j := by
    unfold m
    rw [← Finset.sum_filter]
    exact hf (R.matrix j) (R.supported j) _ (y j) fun x hx =>
      (Finset.mem_filter.mp ((hy j x (Finset.mem_filter.mp hx).2).1)).2
  have hdom (x : X) (j : Fin k) (z : Y) (h : 0 < R.mass x j z) : w x z ≤ m j x := by
    have hz : z ∈ S j x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.fits x j z h⟩
    have hn : (S j x).Nonempty := ⟨z,hz⟩
    unfold m
    rw [if_pos hn]
    exact (hy j x hn).2 z hz
  have hrow (x : X) (j : Fin k) : (∑ z, P.pmf x * R.mass x j z) = H.pmf (x,j) := by
    rw [← Finset.mul_sum, R.left]
    rfl
  have hcol (j : Fin k) : (∑ x, H.pmf (x,j)) = H.snd.pmf j := rfl
  have hposM (x : X) (j : Fin k) (h : 0 < H.pmf (x,j)) : 0 < m j x := by
    by_contra! hn
    have ht (z : Y) : R.mass x j z ≤ 0 := le_of_not_gt fun hh =>
      ((hw x z).trans_le (hdom x j z hh)).not_ge hn
    have hh : (∑ z, P.pmf x * R.mass x j z) ≤ 0 :=
      Finset.sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (P.nonneg x) (ht z)
    rw [hrow] at hh
    exact h.not_ge hh
  let cost (j : Fin k) := ∑ x, ∑ z, P.pmf x * R.mass x j z * log2 (w x z)
  have hcost (j : Fin k) :
      cost j ≤ ∑ x, H.pmf (x,j) * log2 (m j x) := by
    unfold cost
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← hrow, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases h : 0 < R.mass x j z
    · have hl := div_le_div_of_nonneg_right (Real.log_le_log (hw x z) (hdom x j z h))
        (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      exact mul_le_mul_of_nonneg_left hl (mul_nonneg (P.nonneg x) h.le)
    · simp [le_antisymm (le_of_not_gt h) (R.nonneg x j z)]
  let ce (j : Fin k) :=
    if h : 0 < H.snd.pmf j then H.snd.pmf j *
      shannonEntropy (InfoTheory.Solutions.CommonInformationExactVsWyner.condDist H j h) else 0
  have hce : (∑ j, ce j) = condEntropy H :=
    (InfoTheory.Solutions.CommonInformationExactVsWyner.condEntropy_eq_sum_condDist H).symm
  have hflag (j : Fin k) : cost j + ce j ≤ H.snd.pmf j * log2 (r j) := by
    by_cases hp : 0 < H.snd.pmf j
    · obtain ⟨x,hx⟩ : ∃ x, 0 < H.pmf (x,j) := by
        by_contra! h
        exact hp.not_ge (show ∑ x, H.pmf (x,j) ≤ 0 from Finset.sum_nonpos fun x _ => h x)
      have hr : 0 < r j := ((hposM x j hx).trans_le
        (Finset.single_le_sum (fun i _ => hm j i) (Finset.mem_univ x))).trans_le (htotal j)
      let Q := InfoTheory.Solutions.CommonInformationExactVsWyner.condDist H j hp
      have hl := entropy_le_crossWeight Q (fun x => m j x / r j)
        (fun x => div_nonneg (hm j x) hr.le) (by rw [← Finset.sum_div]; exact (div_le_one hr).mpr (htotal j))
        (fun x h => div_pos (hposM x j ((div_pos_iff_of_pos_right hp).mp h)) hr)
      have hh : ce j ≤ ∑ x, H.pmf (x,j) * (log2 (r j)-log2 (m j x)) := by
        unfold ce
        rw [dif_pos hp]
        refine (mul_le_mul_of_nonneg_left hl hp.le).trans_eq ?_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : 0 < H.pmf (x,j)
        · have he : -log2 (m j x / r j) = log2 (r j)-log2 (m j x) := by
            unfold log2
            rw [Real.log_div (hposM x j h).ne' hr.ne',sub_div]
            ring
          rw [he,← mul_assoc]
          change (H.snd.pmf j * (H.pmf (x,j)/H.snd.pmf j)) * _ = _
          field_simp [hp.ne']
        · have hz := le_antisymm (le_of_not_gt h) (H.nonneg (x,j))
          change H.snd.pmf j * (H.pmf (x,j)/H.snd.pmf j * _) = _
          simp [hz]
      calc
        _ ≤ (∑ x, H.pmf (x,j) * log2 (m j x)) +
            ∑ x, H.pmf (x,j) * (log2 (r j)-log2 (m j x)) := add_le_add (hcost j) hh
        _ = _ := by rw [← Finset.sum_add_distrib, ← hcol, Finset.sum_mul]; congr 1; funext x; ring
    · have he := le_antisymm (le_of_not_gt hp) (H.snd.nonneg j)
      have hz (x : X) : H.pmf (x,j) = 0 := le_antisymm
        ((Finset.single_le_sum (fun i _ => H.nonneg (i,j)) (Finset.mem_univ x)).trans_eq (hcol j |>.trans he))
        (H.nonneg _)
      have hc := hcost j
      simp only [hz,zero_mul,Finset.sum_const_zero] at hc
      simpa only [ce,dif_neg hp,add_zero,he,zero_mul] using hc
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hflag j)
  rw [Finset.sum_add_distrib,hce] at hsum
  have hcostAll : (∑ j, cost j) =
      ∑ x, ∑ z, P.pmf x * W.trans x z * log2 (w x z) := by
    unfold cost
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.sum_mul, ← Finset.mul_sum, R.right]
  have hRankAll : (∑ j, H.snd.pmf j * log2 (r j)) =
      ∑ x, P.pmf x * rankFlagRow R x := by
    simp_rw [← hcol,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [rankFlagRow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_assoc _ _ _
  rw [hcostAll,hRankAll] at hsum
  have hInfo : R.law.mutualInfo P = log2 N - condEntropy H := by
    change mutualInfo H = _
    unfold mutualInfo condEntropy
    rw [show shannonEntropy H.fst = log2 N from by
      rw [Known.shannonEntropy_joint_fst,Known.shannonEntropy_uniform]]
    ring
  have hmem : R.law.mutualInfo P + ∑ x, P.pmf x*rankFlagRow R x ∈
      Set.range (fun A : ProbDist X => R.law.mutualInfo A + ∑ x, A.pmf x*rankFlagRow R x) := ⟨P,rfl⟩
  have hb : BddAbove (Set.range fun A : ProbDist X =>
      R.law.mutualInfo A + ∑ x, A.pmf x * rankFlagRow R x) := by
    refine ⟨log2 N + log2 (Fintype.card Y : ℝ),?_⟩
    rintro _ ⟨A,rfl⟩
    apply add_le_add (Known.dmc_mutualInfo_le_log_card_input _ _)
    have hrank (x : X) : rankFlagRow R x ≤ log2 (Fintype.card Y : ℝ) := by
      unfold rankFlagRow
      refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (log2_nat_mono (R.matrix j).rank_le_card_width) (R.law.nonneg x j)).trans_eq ?_
      rw [← Finset.sum_mul,R.law.sum_one,one_mul]
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrank x) (A.nonneg x)).trans_eq ?_
    rw [← Finset.sum_mul,A.sum_one,one_mul]
  refine le_trans ?_ (le_csSup hb hmem)
  rw [hInfo]
  change log2 N + ∑ x, ∑ z, P.pmf x * W.trans x z * log2 (w x z) ≤ _
  linarith

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
