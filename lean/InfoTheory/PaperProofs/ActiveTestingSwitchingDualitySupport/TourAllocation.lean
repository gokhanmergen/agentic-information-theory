module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourBudgets
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourExpectedCost

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]

theorem routeSamples_length_eq_sum {U B : Type*} (a : U → B) (count : U → ℕ) (xs : List U) :
    (routeSamples a count xs).length = (xs.map count).sum := by
  simp [routeSamples,List.length_flatMap]

theorem directedSwitchCost_le_const {A : Type*} (w : A → A → ℝ) (a : A)
    (xs : List A) {C : ℝ} (hw : ∀ a b, w a b ≤ C) :
    directedSwitchCost w a xs ≤ xs.length * C := by
  induction xs generalizing a with
  | nil => simp [directedSwitchCost]
  | cons b bs ih =>
    simp only [directedSwitchCost,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [hw a b,ih b]

namespace AdaptiveTree

variable {D : A → H → H → ℝ} {a₀ : A} (t : AdaptiveTree D a₀)

def tourCount (q : ℝ≥0∞) (ε L : ℝ) (u : ℕ) : ℕ :=
  inflatedDwellCount L ε (tourProbeBudget q L) (t.dwell u)

def tourFallback (q : ℝ≥0∞) (L : ℝ) : List A :=
  routeSamples id (fun _ : A => tourFallbackBudget q L) (Finset.univ : Finset A).toList

def tourThreshold (L : ℝ) : ℝ := L+Real.log (2*(Fintype.card H:ℝ))

theorem tourCount_pos (q : ℝ≥0∞) (ε L : ℝ) (u : ℕ) : 0 < t.tourCount q ε L u :=
  (tourProbeBudget_pos q L).trans_le (Nat.le_add_right _ _)

theorem tourFallback_occurs (q : ℝ≥0∞) (L : ℝ) (a : A) :
    tourFallbackBudget q L ≤ (tourFallback q L).count a :=
  routeSamples_count_ge_of_mem id (fun _ => tourFallbackBudget q L) _ (by simp)

theorem tourFallback_length (q : ℝ≥0∞) (L : ℝ) :
    (tourFallback (A := A) q L).length = Fintype.card A * tourFallbackBudget q L := by
  simp [tourFallback,routeSamples_length_eq_sum,List.sum_replicate,Nat.mul_comm]

theorem tourCount_upper {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) {ε L : ℝ}
    (hε : 0 ≤ ε) (hL : 1 ≤ L) (u : ℕ) :
    (t.tourCount q ε L u:ℝ) ≤
      ((1+ε)*t.dwell u + (3/(-Real.log q.toReal)+3))*L := by
  have h := (inflatedDwellCount_bounds (zero_le_one.trans hL) hε (t.nonnegative u) (tourProbeBudget q L)).2
  have hlog : Real.log (L+1) ≤ L := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < L+1 by linarith)
    linarith
  have hcount := tourProbe_count_upper hq hql (zero_le_one.trans hL)
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 3))
    (affinity_log_pos hq hql).le
  change (t.tourCount q ε L u:ℝ) ≤ (1+ε)*L*t.dwell u+(tourProbeBudget q L:ℝ)+1 at h
  have hb : (tourProbeBudget q L:ℝ)+1 ≤ (3/(-Real.log q.toReal)+3)*L := by
    rw [show (3/(-Real.log q.toReal)+3)*L = 3*L/(-Real.log q.toReal)+3*L by ring]
    linarith only [hcount,hh,hL]
  calc
    _ ≤ (1+ε)*L*t.dwell u + ((tourProbeBudget q L:ℝ)+1) := by linarith only [h]
    _ ≤ (1+ε)*L*t.dwell u + (3/(-Real.log q.toReal)+3)*L := add_le_add le_rfl hb
    _ = _ := by ring

/-- The total sample horizon and the duration cap are both linear in the
log confidence, with constants uniform over hypotheses. -/
theorem exists_tour_duration_bounds {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (initial : H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L ≥ 1,
      let T := t.deploy (t.tourCount q ε L) (tourFallback q L) initial (tourThreshold (H := H) L)
      ((T.durationBound initial:ℝ) ≤ B*L) ∧
        ∀ i, (T.blockTime i (t.topology.path i).length:ℝ) ≤ B*L := by
  classical
  let Dn := (Finset.univ : Finset H).sup (fun i => (t.topology.path i).length)
  let dMax := ∑ u ∈ t.topology.nodes, t.dwell u
  let C := (1+ε)*dMax + (3/(-Real.log q.toReal)+3)
  let F := (Fintype.card A:ℝ)*(2/(-Real.log q.toReal)+2)
  let B := (Dn:ℝ)*(C+1)+C+F+1
  have hdMax : 0 ≤ dMax := Finset.sum_nonneg fun u _ => t.nonnegative u
  have hLog := affinity_log_pos hq hql
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨B,by dsimp [B]; positivity,fun L hL => ?_⟩
  let T := t.deploy (t.tourCount q ε L) (tourFallback q L) initial (tourThreshold (H := H) L)
  have hNum : 0 ≤ C*L := mul_nonneg hC (zero_le_one.trans hL)
  have hc : (T.countBound:ℝ) ≤ C*L := by
    change (Nat.cast (t.topology.nodes.sup (t.tourCount q ε L)) : ℝ) ≤ C*L
    have hOne (u : ℕ) (hu : u ∈ t.topology.nodes) : (t.tourCount q ε L u:ℝ) ≤ C*L := by
      have hdu : t.dwell u ≤ dMax := Finset.single_le_sum (fun v _ => t.nonnegative v) hu
      refine (t.tourCount_upper hq hql hε hL u).trans ?_
      exact mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hdu (add_nonneg zero_le_one hε)) le_rfl)
        (zero_le_one.trans hL)
    by_cases hNodes : t.topology.nodes.Nonempty
    · obtain ⟨u,hu,hmax⟩ := Finset.exists_mem_eq_sup t.topology.nodes hNodes (t.tourCount q ε L)
      rw [hmax]
      exact hOne u hu
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNodes,Finset.sup_empty]
      simpa only [bot_eq_zero,Nat.cast_zero] using hNum
  have hFallback : (T.fallback.length:ℝ) ≤ F*L := by
    change ((tourFallback (A := A) q L).length:ℝ) ≤ _
    rw [tourFallback_length,Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_left (tourFallback_count_upper hq hql hL)
      (show 0 ≤ (Fintype.card A:ℝ) by positivity)
    simpa only [F,mul_assoc] using h
  have hLen (i : H) : (t.topology.path i).length ≤ Dn :=
    t.deploy_depth (t.tourCount q ε L) (tourFallback q L) initial (tourThreshold (H := H) L) i
  change (T.durationBound initial:ℝ) ≤ B*L ∧
    ∀ i, (T.blockTime i (t.topology.path i).length:ℝ) ≤ B*L
  refine ⟨?_,fun i => ?_⟩
  · have hm₀ : (Nat.cast (min T.countBound (T.count (T.node initial 0))):ℝ) ≤ (T.countBound:ℝ) := by
      exact_mod_cast min_le_left T.countBound (T.count (T.node initial 0))
    have hmin := hm₀.trans hc
    have hm := mul_le_mul_of_nonneg_left (add_le_add hc hL) (Nat.cast_nonneg Dn)
    change (T.durationBound initial:ℝ) ≤ B*L
    simp only [TreeControllerPlan.durationBound,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    change (Dn:ℝ)*((T.countBound:ℝ)+1) + _ + _ + 1 ≤ _
    dsimp only [B]
    nlinarith only [hmin,hFallback,hL,hm]
  · have hBound : (T.blockTime i (t.topology.path i).length:ℝ) ≤
        (t.topology.path i).length*(T.countBound:ℝ) := by
      change ((routeSamples t.topology.action (t.tourCount q ε L)
        ((t.topology.path i).take (t.topology.path i).length)).length:ℝ) ≤ _
      rw [List.take_length,routeSamples_length_eq_sum]
      have hn : (((t.topology.path i).map (t.tourCount q ε L)).sum : ℕ) ≤
          (t.topology.path i).length*T.countBound := by
        have hS : ∀ u ∈ t.topology.path i, t.tourCount q ε L u ≤ T.countBound :=
          fun u hu => Finset.le_sup (f := t.tourCount q ε L)
            (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,List.mem_toFinset.mpr hu⟩)
        have hsum := List.sum_le_sum (l := t.topology.path i) hS
        simpa [List.sum_replicate,Nat.mul_comm] using hsum
      exact_mod_cast hn
    refine hBound.trans ?_
    have hh := mul_le_mul (show ((t.topology.path i).length:ℝ) ≤ Dn by exact_mod_cast hLen i)
      hc (Nat.cast_nonneg _) (Nat.cast_nonneg Dn)
    refine hh.trans ?_
    have hCoeff : (Dn:ℝ)*C ≤ B := by
      dsimp only [B]
      have hd : 0 ≤ (Dn:ℝ) := Nat.cast_nonneg _
      nlinarith only [hC,hF,hd]
    calc
      _ = ((Dn:ℝ)*C)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (zero_le_one.trans hL)

end AdaptiveTree

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
