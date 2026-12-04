module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CanonicalEpochCoordinates
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroModel
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.GraphPeeling
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.LocalRewardMGF

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A] [MeasurableSpace A]
  [MeasurableSpace Y] (M : MacroscopicExperiment H A Y) (i : H)

abbrev Rival (i : H) := {j : H // j ≠ i}

/-- The paper's strictly non-degenerate optimal Chernoff basis. The
inverse conditions are written with the two matrix products unfolded. -/
structure FixedChernoffBasis where
  support : Finset A
  active : Finset (Rival i)
  size : 2 ≤ support.card
  square : support.card = active.card
  count : A → ℝ
  dual : active → ℝ
  inverse : support → active → ℝ
  count_positive : ∀ a ∈ support, 0 < count a
  count_zero : ∀ a ∉ support, count a = 0
  dual_positive : ∀ j, 0 < dual j
  tight : ∀ j : active, ∑ a, M.divergence a i j.val.val * count a = 1
  primal_slack : ∀ j : Rival i, j ∉ active → 1 < ∑ a, M.divergence a i j.val * count a
  dual_tight : ∀ a ∈ support, ∑ j : active, M.divergence a i j.val.val * dual j = M.sampling a
  dual_slack : ∀ a ∉ support, ∑ j : active, M.divergence a i j.val.val * dual j < M.sampling a
  inverse_left : ∀ a b : support, ∑ j : active, inverse a j*M.divergence b.val i j.val.val =
    if a=b then 1 else 0
  inverse_right : ∀ j k : active, ∑ a : support, M.divergence a.val i j.val.val*inverse a k =
    if j=k then 1 else 0

namespace FixedChernoffBasis

variable {M i} (B : FixedChernoffBasis M i)

theorem rival_nonempty (basis : FixedChernoffBasis M i) : Nonempty (Rival i) := by
  have h : 0 < basis.active.card := by rw [← basis.square]; have := basis.size; omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h
  exact ⟨j⟩

def rate : ℝ := by
  letI := B.rival_nonempty
  exact sSup (chernoffRateSet (fun a (j : Rival i) => M.divergence a i j.val) M.sampling)

def ratio (a : A) (j : B.active) (y : Y) : ℝ :=
  CausalPolicy.actionLogRatio (M.law i) (M.law j.val.val) a y

def coordinate (L : ℝ) (score : B.active → ℝ) (a : B.support) :=
  ∑ j, B.inverse a j*(L-score j)

def reward (action : A) (a : B.support) (y : Y) : ℝ :=
  canonicalCoordinateReward B.inverse B.ratio a action y

def transverseEdge (a b : B.support) : Prop :=
  a ≠ b ∧ 0 < variance (B.reward a.val b) (M.law i a.val)

def core : Finset B.support := peelingCore B.transverseEdge Finset.univ

theorem ratio_measurable (a : A) (j : B.active) : Measurable (B.ratio a j) :=
  (CausalPolicy.measurable_actionLogRatio (M.law i) (M.law j.val.val)).comp
    (measurable_const.prodMk measurable_id)

theorem ratio_memLp (a : A) (j : B.active) : MemLp (B.ratio a j) 2 (M.law i a) := by
  exact (memLp_congr_ae (CausalPolicy.actionLogRatio_eq_llr (M.law i) (M.law j.val.val) a
    (M.absolutelyContinuous i j.val.val a))).mpr (M.logRatioL2 i j.val.val a)

theorem ratio_mean (a : A) (j : B.active) :
    (∫ y, B.ratio a j y ∂M.law i a) = M.divergence a i j.val.val :=
  CausalTrace.actionExpectedLogRatio_eq_klDiv (M.law i) (M.law j.val.val) a (M.absolutelyContinuous i j.val.val a)

theorem primal_feasible : DwellFeasible (fun a (j : Rival i) => M.divergence a i j.val) B.count := by
  constructor
  · intro a
    by_cases ha : a ∈ B.support
    · exact (B.count_positive a ha).le
    · simp [B.count_zero a ha]
  · intro j
    by_cases hj : j ∈ B.active
    · exact (B.tight ⟨j,hj⟩).ge
    · exact (B.primal_slack j hj).le

theorem rate_eq_dual :
    B.rate = 1/(∑ j : B.active, B.dual j) := by
  letI : Nonempty (B.support) := by
    rw [← Fintype.card_pos_iff,Fintype.card_coe]
    have := B.size
    omega
  letI : Nonempty (B.active) := by
    rw [← Fintype.card_pos_iff,Fintype.card_coe,← B.square]
    have := B.size
    omega
  letI : Nonempty (Rival i) := ⟨(Classical.choice (inferInstance : Nonempty (B.active))).val⟩
  letI : Nonempty A := ⟨(Classical.choice (inferInstance : Nonempty (B.support))).val⟩
  exact (chernoff_rate_of_active_support
    (fun a (j : Rival i) => M.divergence a i j.val) M.sampling M.samplingPositive
    B.support B.active B.count B.dual B.dual_positive B.primal_feasible B.count_zero B.tight
    (fun a => by
      by_cases ha : a ∈ B.support
      · exact (B.dual_tight a ha).le
      · exact (B.dual_slack a ha).le)
    B.dual_tight).csSup_eq

theorem coordinate_zero_score (L : ℝ) (a : B.support) :
    B.coordinate L (fun _ => 0) a = L*B.count a.val := by
  have hTight (j : B.active) :
      ∑ b : B.support, M.divergence b.val i j.val.val*B.count b.val = 1 := by
    rw [Finset.sum_coe_sort B.support (fun b : A => M.divergence b i j.val.val*B.count b)]
    rw [← B.tight j]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    rw [B.count_zero b hb,mul_zero]
  simpa [coordinate] using canonicalCoordinates_initial B.inverse
    (fun b j => M.divergence b.val i j.val.val) (fun b => B.count b.val) L hTight B.inverse_left a

theorem reward_mean (a b : B.support) :
    (∫ y, B.reward b.val a y ∂M.law i b.val) = -(if a=b then 1 else 0) :=
  canonicalCoordinateReward_mean (M.law i) Subtype.val B.inverse
    (fun b j => M.divergence b.val i j.val.val) B.ratio
    (fun b j => (B.ratio_memLp b.val j).integrable (by norm_num))
    (fun b j => B.ratio_mean b.val j) B.inverse_left a b

theorem reward_memLp (a : B.support) (b : A) : MemLp (B.reward b a) 2 (M.law i b) := by
  unfold reward canonicalCoordinateReward
  exact (memLp_finsetSum _ fun j _ => (B.ratio_memLp b j).const_mul _).neg

theorem reward_measurable (a : B.support) (b : A) : Measurable (B.reward b a) := by
  unfold reward canonicalCoordinateReward
  exact (Finset.measurable_fun_sum _ fun j _ => (B.ratio_measurable b j).const_mul _).neg

/-- Removed support actions have drift and variance zero in each core
coordinate, hence leave it unchanged almost surely. -/
theorem reward_peeled_zero_ae (b a : B.support) (hb : b ∉ B.core) (ha : a ∈ B.core) :
    ∀ᵐ y ∂M.law i b.val, B.reward b.val a y = 0 := by
  have hne : a ≠ b := fun he => hb (he ▸ ha)
  have hDrift : (∫ y, B.reward b.val a y ∂M.law i b.val) = 0 := by
    simp [B.reward_mean a b,hne]
  have hn : ¬B.transverseEdge b a :=
    no_edge_from_peeled_to_core _ (Finset.mem_univ b) hb ha
  have hv : variance (B.reward b.val a) (M.law i b.val) = 0 := by
    apply le_antisymm _ (variance_nonneg _ _)
    exact le_of_not_gt (fun hp => hn ⟨Ne.symm hne,hp⟩)
  simpa only [hDrift] using ae_eq_integral_of_variance_eq_zero (B.reward_memLp a b.val) hv

theorem reward_interior_exp (a : B.support) (b : A)
    (hExp : ∀ j : B.active, 0 ∈ interior (integrableExpSet (B.ratio b j) (M.law i b))) :
    0 ∈ interior (integrableExpSet (B.reward b a) (M.law i b)) := by
  have hSum := reward_exp_interior_finsetSum (μ := M.law i b) Finset.univ
    (fun j : B.active => fun y => B.inverse a j*B.ratio b j y)
    (fun j _ => reward_exp_interior_smul _ _ (hExp j))
  have he : B.reward b a = fun y => (-1:ℝ)*((∑ j : B.active,
      fun y => B.inverse a j*B.ratio b j y) y) := by
    funext y
    simp [reward,canonicalCoordinateReward,Finset.sum_apply]
  rw [he]
  exact reward_exp_interior_smul _ _ hSum

end FixedChernoffBasis

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
