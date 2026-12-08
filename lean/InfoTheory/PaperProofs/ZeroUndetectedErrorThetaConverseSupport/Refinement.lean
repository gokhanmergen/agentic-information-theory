import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.SupportCoupling
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.FiniteInformationRadius

/-! Comparison with Shannon capacity and the output-set refinement bound. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

private abbrev Reachable (W : DMC X Y) := {y : Y // ∃ x, 0 < W.trans x y}

private noncomputable instance (W : DMC X Y) : Fintype (Reachable W) := Fintype.ofFinite _

private theorem sum_reachable (W : DMC X Y) (f : Y → ℝ)
    (h : ∀ y, (¬ ∃ x, 0 < W.trans x y) → f y = 0) :
    (∑ y : Reachable W, f y.val) = ∑ y, f y := by
  classical
  calc
    _ = ∑ y ∈ Finset.univ.filter (fun y => ∃ x, 0 < W.trans x y), f y :=
      (Finset.sum_subtype _ (fun y => by simp) f).symm
    _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy =>
      h y (fun hp => hy (by simp [hp]))

private def restrictOutput (W : DMC X Y) : DMC X (Reachable W) where
  trans x y := W.trans x y.val
  nonneg x y := W.nonneg x y.val
  sum_one x := by
    rw [sum_reachable W (W.trans x) (fun y h => le_antisymm
      (le_of_not_gt fun hp => h ⟨x, hp⟩) (W.nonneg x y)), W.sum_one]

private theorem restrictOutput_capacity (W : DMC X Y) :
    (restrictOutput W).capacity = W.capacity := by
  unfold DMC.capacity
  congr 1
  ext r
  have he (P : ProbDist X) : (restrictOutput W).mutualInfo P = W.mutualInfo P := by
    rw [Known.mutualInfo_eq_entropy_output_sub, Known.mutualInfo_eq_entropy_output_sub]
    have hzero (y : Y) (h : ¬ ∃ x, 0 < W.trans x y) (x : X) : W.trans x y = 0 :=
      le_antisymm (le_of_not_gt fun hp => h ⟨x, hp⟩) (W.nonneg x y)
    congr 1
    · unfold shannonEntropy
      change (∑ y : Reachable W, negPLogP (∑ x, P.pmf x * W.trans x y.val)) =
        ∑ y, negPLogP (∑ x, P.pmf x * W.trans x y)
      exact sum_reachable W (fun y => negPLogP (∑ x, P.pmf x * W.trans x y))
        (fun y hy => by simp [hzero y hy, negPLogP])
    · refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      exact sum_reachable W (fun y => negPLogP (W.trans x y))
        (fun y hy => by simp [hzero y hy, negPLogP])
  simp only [Set.mem_setOf_eq, he]

/-- The channel theta functional is at most Shannon capacity, also for channels
with unreachable output symbols. -/
theorem thetaCirc_le_capacity (W : DMC X Y) [Nonempty X] : thetaCirc W ≤ W.capacity := by
  classical
  obtain ⟨Q, hp, hQ⟩ := InfoTheory.Solutions.DnaStorageUnorderedChannel.finite_information_radius
    (restrictOutput W) (fun y => y.property)
  let q (y : Y) := if h : ∃ x, 0 < W.trans x y then Q.pmf ⟨y, h⟩ else 0
  have hq (y : Reachable W) : q y.val = Q.pmf y := by simp [q, y.property]
  let Q' : ProbDist Y :=
    ⟨q, fun y => by unfold q; split <;> first | exact Q.nonneg _ | exact le_rfl, by
      rw [← sum_reachable W q (fun y h => by simp [q, h])]
      simp [hq, Q.sum_one]⟩
  let w (p : Supp W) := Q'.pmf p.val.2
  have hw : InThetaBody (compatGraph W)ᶜ w := outputLaw_thetaBody W Q'
  have hwp (p : Supp W) : 0 < w p := by
    change 0 < q p.val.2
    rw [show q p.val.2 = Q.pmf (⟨p.val.2, ⟨p.val.1, p.property⟩⟩ : Reachable W) from hq ⟨p.val.2, ⟨p.val.1, p.property⟩⟩]
    exact hp _
  refine (thetaCirc_le_witnessCost W hw hwp).trans ?_
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  unfold rowCost logLikelihood log2
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← restrictOutput_capacity W]
  refine le_trans (le_of_eq ?_) (hQ x)
  rw [← sum_reachable W (fun y => W.trans x y * Real.log (W.trans x y / supportWeight W w x y))
    (fun y h => by
      have hz := le_antisymm (le_of_not_gt fun hp => h ⟨x, hp⟩) (W.nonneg x y)
      simp [hz])]
  refine Finset.sum_congr rfl fun y _ => ?_
  change W.trans x y.val * Real.log (W.trans x y.val / supportWeight W w x y.val) =
    W.trans x y.val * Real.log (W.trans x y.val / Q.pmf y)
  by_cases h : 0 < W.trans x y.val
  · rw [supportWeight_of_pos _ h]
    exact congrArg (fun a => W.trans x y.val * Real.log (W.trans x y.val / a)) (hq y)
  · have hz := le_antisymm (le_of_not_gt h) (W.nonneg x y.val)
    simp [hz]

/-- An output-set refinement splits each column into labels that are subsets of
the original column's input support. -/
structure OutputRefinement (W : DMC X Y) where
  refined : DMC X (Finset X)
  route : SupportCoupling refined W
  label : ∀ x a, 0 < refined.trans x a → x ∈ a
  subset : ∀ x a y, 0 < route.mass x a y → ∀ x' ∈ a, 0 < W.trans x' y

/-- The output-set refinement converse. -/
noncomputable def U (W : DMC X Y) : ℝ :=
  sInf (Set.range fun R : OutputRefinement W => R.refined.capacity)

private noncomputable def column (W : DMC X Y) (y : Y) : Finset X :=
  Finset.univ.filter fun x => 0 < W.trans x y

private noncomputable def mapOutput {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (W : DMC X A) (f : A → B) : DMC X B where
  trans x b := ∑ a, if b = f a then W.trans x a else 0
  nonneg x b := Finset.sum_nonneg fun a _ => by
    split_ifs <;> first | exact W.nonneg _ _ | exact le_rfl
  sum_one x := by
    rw [Finset.sum_comm]
    simp [W.sum_one]

private noncomputable def columnChannel (W : DMC X Y) : DMC X (Finset X) :=
  mapOutput W (column W)

private noncomputable def columnRefinement (W : DMC X Y) : OutputRefinement W where
  refined := columnChannel W
  route :=
    { mass := fun x A y => if A = column W y then W.trans x y else 0
      nonneg := fun x A y => by split_ifs <;> first | exact W.nonneg _ _ | exact le_rfl
      left := fun _ _ => rfl
      right := fun _ _ => by simp
      includes := by
        intro x A y h a ha
        have hA : A = column W y := by by_contra hn; simp [hn] at h
        change 0 < ∑ z, if A = column W z then W.trans a z else 0 at ha
        by_contra! hh
        have he (z : Y) : (if A = column W z then W.trans a z else 0) ≤ 0 := by
          split_ifs with hz
          · by_contra! hp
            exact hh.not_gt (Finset.mem_filter.mp (show a ∈ column W y by
              rw [← hA, hz]; simp [column, hp])).2
          · exact le_rfl
        exact ha.not_ge (Finset.sum_nonpos fun z _ => he z) }
  label := by
    intro x A h
    by_contra hn
    change 0 < ∑ y, if A = column W y then W.trans x y else 0 at h
    have he (y : Y) : (if A = column W y then W.trans x y else 0) ≤ 0 := by
      split_ifs with hy
      · by_contra! hx
        exact hn (by simp [hy, column, hx])
      · exact le_rfl
    exact h.not_ge (Finset.sum_nonpos fun y _ => he y)
  subset := by
    intro x A y h a ha
    have hA : A = column W y := by by_contra hn; simp [hn] at h
    simpa [hA, column] using ha

theorem outputRefinement_nonempty (W : DMC X Y) :
    (Set.range fun R : OutputRefinement W => R.refined.capacity).Nonempty :=
  ⟨_, columnRefinement W, rfl⟩

/-- Output-set refinement sits between the theta bound and Shannon capacity. -/
theorem thetaCirc_le_U (W : DMC X Y) [Nonempty X] : thetaCirc W ≤ U W := by
  unfold U
  have hne : (Set.range fun R : OutputRefinement W => R.refined.capacity).Nonempty :=
    ⟨_, ⟨columnRefinement W, rfl⟩⟩
  apply le_csInf hne
  rintro _ ⟨R, rfl⟩
  exact (thetaCirc_mono_coupling R.route).trans (thetaCirc_le_capacity R.refined)


private theorem mapOutput_capacity_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (W : DMC X A) [Nonempty X] (f : A → B) : (mapOutput W f).capacity ≤ W.capacity := by
  classical
  apply csSup_le (Known.capacity_set_nonempty (mapOutput W f))
  rintro _ ⟨P, rfl⟩
  have hJ : (mapOutput W f).joint P = (W.joint P).map (Prod.map id f) := by
    have extPMF {D E : ProbDist (X × B)} (h : ∀ p, D.pmf p = E.pmf p) : D = E := by
      cases D
      cases E
      congr
      exact funext h
    apply extPMF
    rintro ⟨x, b⟩
    simp only [ProbDist.map, DMC.joint, mapOutput]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [Prod.map, Finset.mul_sum, mul_ite, eq_comm]
    · intro z _ hz
      simp [Prod.map, hz]
    · simp
  exact (show (mapOutput W f).mutualInfo P ≤ W.mutualInfo P by
    unfold DMC.mutualInfo
    rw [hJ]
    exact Bridge.mutualInfo_map_right_le _ _).trans
      (Known.mutualInfo_le_capacity W P)

/-- A labeled channel with a route that obeys the output-set inclusion
conditions gives an admissible upper bound on the refinement infimum. -/
theorem U_le_labeled_capacity {A : Type*} [Fintype A] [Nonempty X]
    (W : DMC X Y) (V : DMC X A) (L : A → Finset X) (mass : X → A → Y → ℝ)
    (hn : ∀ x a y, 0 ≤ mass x a y)
    (hleft : ∀ x a, (∑ y, mass x a y) = V.trans x a)
    (hright : ∀ x y, (∑ a, mass x a y) = W.trans x y)
    (hmem : ∀ x a, 0 < V.trans x a → x ∈ L a)
    (hsub : ∀ x a y, 0 < mass x a y → ∀ z ∈ L a, 0 < W.trans z y) :
    U W ≤ V.capacity := by
  classical
  let m (x : X) (b : Finset X) (y : Y) := ∑ a, if b = L a then mass x a y else 0
  have hloc (x : X) (b : Finset X) (y : Y) (hm : 0 < m x b y) :
      ∃ a, b = L a ∧ 0 < mass x a y := by
    by_contra! h
    exact hm.not_ge (Finset.sum_nonpos fun a _ => by
      split_ifs with he
      · exact h a he
      · exact le_rfl)
  have hhas (x : X) (b : Finset X) (hp : 0 < (mapOutput V L).trans x b) : x ∈ b := by
    by_contra h
    exact hp.not_ge (Finset.sum_nonpos fun a _ => by
      split_ifs with he
      · exact le_of_not_gt (fun hr => h (he ▸ hmem x a hr))
      · rfl)
  let R : OutputRefinement W :=
    { refined := mapOutput V L
      route :=
        { mass := m
          nonneg := fun x b y => Finset.sum_nonneg fun a _ => by split_ifs <;> first | exact hn _ _ _ | exact le_rfl
          left := fun x b => by
            unfold m mapOutput
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a _
            split_ifs with h <;> simp [h, hleft]
          right := fun x y => by unfold m; rw [Finset.sum_comm]; simp [hright]
          includes := fun x b y h z hz => by
            obtain ⟨a, ha, hp⟩ := hloc x b y h
            exact hsub x a y hp z (ha ▸ hhas z b hz) }
      label := hhas
      subset := fun x b y h z hz => by
        obtain ⟨a, ha, hp⟩ := hloc x b y h
        exact hsub x a y hp z (ha ▸ hz) }
  have hb : BddBelow (Set.range fun R : OutputRefinement W => R.refined.capacity) :=
    ⟨0, fun _ ⟨O, hr⟩ => hr ▸ Known.capacity_nonneg O.refined⟩
  exact (csInf_le hb ⟨R, rfl⟩).trans (mapOutput_capacity_le V L)

/-- Relabeling original outputs by their column support is an admissible refinement. -/
theorem U_le_capacity (W : DMC X Y) [Nonempty X] : U W ≤ W.capacity := by
  have hb : BddBelow (Set.range fun R : OutputRefinement W => R.refined.capacity) :=
    ⟨0, fun _ ⟨R, hr⟩ => hr ▸ Known.capacity_nonneg R.refined⟩
  exact (csInf_le hb ⟨columnRefinement W, rfl⟩).trans (mapOutput_capacity_le W (column W))

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
