import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.FiniteLaw

/-! Product reference laws and their conditional KL decomposition. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.ShearerGibbsStability

variable {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]

/-- The conditional law of the first component, given the second. -/
noncomputable def conditionalRow (J : ProbDist (S × U)) (u : U) : ProbDist S :=
  dmcRow (condChannelOfJoint (J.map Prod.swap)) u

theorem conditionalRow_mul (J : ProbDist (S × U)) (u : U) (x : S) :
    J.snd.pmf u * (conditionalRow J u).pmf x = J.pmf (x, u) := by
  have h := condChannelOfJoint_mul (J.map Prod.swap) u x
  rw [fst_map_swap] at h
  unfold conditionalRow dmcRow
  change J.snd.pmf u * (condChannelOfJoint (J.map Prod.swap)).trans u x = _
  rw [h]
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (x, u)]
  · simp
  · intro z _ hz
    have hne : Prod.swap z ≠ (u, x) := fun e => hz (congrArg Prod.swap e)
    simp [hne]
  · simp

theorem condEntropy_as_mean (J : ProbDist (S × U)) :
    condEntropy J = ∑ u, J.snd.pmf u * shannonEntropy (conditionalRow J u) := by
  have h := dmc_joint_shannonEntropy (condChannelOfJoint (J.map Prod.swap)) (J.map Prod.swap).fst
  rw [cond_of_joint, fst_map_swap, shannonEntropy_swap] at h
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm, conditionalRow] using h)

theorem conditionalRow_map (J : ProbDist (S × U)) (f : S → V) (u : U)
    (hu : J.snd.pmf u ≠ 0) :
    conditionalRow (J.map (fun p => (f p.1, p.2))) u = (conditionalRow J u).map f := by
  let Q := J.map (fun p => (f p.1, p.2))
  have hs : Q.snd = J.snd := by
    simp only [Q, ← map_snd_eq_snd, map_comp_eq]
    rfl
  classical
  refine probDist_eq_of_pmf fun v => ?_
  apply mul_left_cancel₀ hu
  rw [← hs, conditionalRow_mul, hs]
  change Q.pmf (v, u) = J.snd.pmf u * ∑ s, if f s = v then (conditionalRow J u).pmf s else 0
  rw [Finset.mul_sum]
  simp only [Q, ProbDist.map]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : f s = v
  · simp only [Prod.mk.injEq, h, true_and, ite_true, conditionalRow_mul]
    simp
  · simp [h]

theorem coord_condEntropy_as_mean (J : ProbDist (S × U)) (f : S → V) :
    condEntropy (J.map fun p => (f p.1, p.2)) =
      ∑ u, J.snd.pmf u * shannonEntropy ((conditionalRow J u).map f) := by
  rw [condEntropy_as_mean]
  have hs : (J.map (fun p => (f p.1, p.2))).snd = J.snd := by
    simp only [← map_snd_eq_snd, map_comp_eq]
    rfl
  rw [hs]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : J.snd.pmf u = 0
  · simp [h]
  · rw [conditionalRow_map J f u h]

variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]

/-- Independent product of finite laws with coordinate-dependent alphabets. -/
def productLaw (q : ∀ i, ProbDist (A i)) : ProbDist (∀ i, A i) where
  pmf x := ∏ i, (q i).pmf (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (q i).nonneg (x i)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp only [ProbDist.sum_one, Finset.prod_const_one]

/-- Product of the coordinate marginals. -/
noncomputable def marginalProduct (P : ProbDist (∀ i, A i)) : ProbDist (∀ i, A i) :=
  productLaw (fun i => P.map (fun x => x i))

/-- Total correlation in bits. -/
noncomputable def totalCorrelation (P : ProbDist (∀ i, A i)) : ℝ :=
  (∑ i, shannonEntropy (P.map fun x => x i)) - shannonEntropy P

theorem map_mass_positive (P : ProbDist S) (f : S → V) (x : S)
    (hp : 0 < P.pmf x) : 0 < (P.map f).pmf (f x) := by
  classical
  unfold ProbDist.map
  exact hp.trans_le (by
    simpa using (Finset.single_le_sum
      (f := fun y => if f y = f x then P.pmf y else 0)
      (fun y _ => by split_ifs; exact P.nonneg y; exact le_rfl) (Finset.mem_univ x)))

theorem absCont_marginalProduct (P : ProbDist (∀ i, A i)) : AbsCont P (marginalProduct P) := by
  intro x hx
  by_contra hp
  change (∏ i, (P.map fun z => z i).pmf (x i)) = 0 at hx
  have h := Finset.prod_pos (s := Finset.univ) (fun i _ => map_mass_positive P (fun z => z i) x
    (lt_of_le_of_ne (P.nonneg x) (Ne.symm hp)))
  exact h.ne' hx

theorem mass_log_eq_neg_entropy (P : ProbDist S) :
    (∑ x, P.pmf x * log2 (P.pmf x)) = -shannonEntropy P := by
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases (P.nonneg x).eq_or_lt with h | h
  · simp [← h, negPLogP]
  · simp [negPLogP, h.not_ge]

theorem kl_eq_log_sub (P Q : ProbDist S) (h : AbsCont P Q) :
    klDivergence P Q = -shannonEntropy P - ∑ x, P.pmf x * log2 (Q.pmf x) := by
  unfold klDivergence
  rw [← mass_log_eq_neg_entropy, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases (P.nonneg x).eq_or_lt with hp | hp
  · simp [← hp]
  · have hq : Q.pmf x ≠ 0 := fun e => hp.ne' (h x e)
    simp only [ite_eq_right hp.not_ge, log2, Real.log_div hp.ne' hq, sub_div, mul_sub]

set_option maxHeartbeats 700000 in
theorem totalCorrelation_eq_kl (P : ProbDist (∀ i, A i)) :
    totalCorrelation P = klDivergence P (marginalProduct P) := by
  rw [kl_eq_log_sub _ _ (absCont_marginalProduct P)]
  have hcross : (∑ x, P.pmf x * log2 ((marginalProduct P).pmf x)) =
      ∑ x, ∑ i, P.pmf x * log2 ((P.map fun z => z i).pmf (x i)) := by
    apply Finset.sum_congr rfl
    intro x _
    rcases (P.nonneg x).eq_or_lt with hp | hp
    · simp [← hp]
    · change P.pmf x * log2 (∏ i, (P.map fun z => z i).pmf (x i)) = _
      rw [log2, Real.log_prod (fun i _ => (map_mass_positive P (fun z => z i) x hp).ne'),
        Finset.sum_div, Finset.mul_sum]
      rfl
  rw [hcross, Finset.sum_comm]
  have hsite (i : Fin n) : (∑ x, P.pmf x * log2 ((P.map fun z => z i).pmf (x i))) =
      -shannonEntropy (P.map fun z => z i) := by
    let f : (∀ j, A j) → A i := fun z => z i
    let Q := P.map f
    change (∑ x, P.pmf x * log2 (Q.pmf (f x))) = -shannonEntropy Q
    rw [sum_pmf_mul_comp P f (fun a => log2 (Q.pmf a))]
    exact mass_log_eq_neg_entropy Q
  simp_rw [hsite]
  rw [Finset.sum_neg_distrib]
  unfold totalCorrelation
  ring

/-- A family of laws with an explicit mixing distribution. -/
def taggedLaw (w : ProbDist U) (K : U → ProbDist S) : ProbDist (S × U) where
  pmf z := w.pmf z.2 * (K z.2).pmf z.1
  nonneg z := mul_nonneg (w.nonneg z.2) ((K z.2).nonneg z.1)
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.mul_sum, ProbDist.sum_one, mul_one, ProbDist.sum_one]

theorem taggedLaw_conditionalRow (J : ProbDist (S × U)) :
    taggedLaw J.snd (conditionalRow J) = J :=
  probDist_eq_of_pmf fun z => conditionalRow_mul J z.2 z.1

theorem absCont_taggedLaw (J : ProbDist (S × U)) (Q : U → ProbDist S)
    (h : ∀ u, J.snd.pmf u ≠ 0 → AbsCont (conditionalRow J u) (Q u)) :
    AbsCont J (taggedLaw J.snd Q) := by
  rintro ⟨x, u⟩ hq
  change J.snd.pmf u * (Q u).pmf x = 0 at hq
  rw [← conditionalRow_mul]
  rcases mul_eq_zero.mp hq with hw | hq
  · rw [hw, zero_mul]
  · by_cases hw : J.snd.pmf u = 0
    · rw [hw, zero_mul]
    · rw [h u hw x hq, mul_zero]

/-- KL chain rule for two tagged laws with the same tag marginal. -/
theorem kl_taggedLaw (J : ProbDist (S × U)) (Q : U → ProbDist S) :
    klDivergence J (taggedLaw J.snd Q) =
      ∑ u, J.snd.pmf u * klDivergence (conditionalRow J u) (Q u) := by
  classical
  unfold klDivergence
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← conditionalRow_mul J u x]
  change (if J.snd.pmf u * (conditionalRow J u).pmf x ≤ 0 then 0 else
    J.snd.pmf u * (conditionalRow J u).pmf x *
      log2 ((J.snd.pmf u * (conditionalRow J u).pmf x) / (J.snd.pmf u * (Q u).pmf x))) = _
  rcases (J.snd.nonneg u).eq_or_lt with hw | hw
  · simp [← hw]
  rcases ((conditionalRow J u).nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  simp only [ite_eq_right (mul_pos hw hx).not_ge, ite_eq_right hx.not_ge,
    mul_div_mul_left _ _ hw.ne', mul_assoc]

/-- Average of the divergences from the row distributions to the source marginal. -/
theorem conditionalRow_kl_to_marginal (J : ProbDist (S × U)) :
    (∑ u, J.snd.pmf u * klDivergence (conditionalRow J u) J.fst) = mutualInfo J := by
  rw [← kl_taggedLaw, mutualInfo_eq_klDivergence]
  congr 1
  refine probDist_eq_of_pmf fun z => ?_
  change J.snd.pmf z.2 * J.fst.pmf z.1 = J.fst.pmf z.1 * J.snd.pmf z.2
  exact mul_comm _ _

theorem conditionalRow_absCont_fst (J : ProbDist (S × U)) (u : U) (hu : J.snd.pmf u ≠ 0) :
    AbsCont (conditionalRow J u) J.fst := by
  intro x hx
  have h := InfoTheory.Bridge.absCont_prod_marginals J (x, u) (by simp [ProbDist.prod, hx])
  exact (mul_eq_zero.mp ((conditionalRow_mul J u x).trans h)).resolve_left hu

end InfoTheory.PaperProofs.ShearerGibbsStability
