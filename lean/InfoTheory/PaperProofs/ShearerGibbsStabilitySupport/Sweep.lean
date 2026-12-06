import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.FiniteLaw

/-! Single-site heat-bath updates and the entropy of the stationary scan. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.ShearerGibbsStability

variable {n : ℕ} {A : Fin n → Type*}

abbrev Configuration (A : Fin n → Type*) := ∀ i, A i
abbrev Complement (A : Fin n → Type*) (i : Fin n) := ∀ j : {j // j ≠ i}, A j

/-- Delete a coordinate. -/
def dropSite (i : Fin n) (x : Configuration A) : Complement A i := fun j => x j

/-- Insert a value into a configuration with one coordinate omitted. -/
def putSite (i : Fin n) (c : Complement A i) (a : A i) : Configuration A :=
  (Equiv.piSplitAt i A).symm (a, c)

@[simp] theorem insert_at (i : Fin n) (c : Complement A i) (a : A i) :
    putSite i c a i = a :=
  congrArg Prod.fst ((Equiv.piSplitAt i A).apply_symm_apply (a, c))

@[simp] theorem insert_away (i : Fin n) (c : Complement A i) (a : A i)
    (j : Fin n) (hj : j ≠ i) : putSite i c a j = c ⟨j, hj⟩ :=
  congrFun (congrArg Prod.snd ((Equiv.piSplitAt i A).apply_symm_apply (a, c))) ⟨j, hj⟩

@[simp] theorem insert_omit (i : Fin n) (x : Configuration A) :
    putSite i (dropSite i x) (x i) = x :=
  (Equiv.piSplitAt i A).symm_apply_apply x

variable [∀ i, Fintype (A i)]

/-- The conditional entropy of a coordinate given its complement. -/
noncomputable def siteEntropy (μ : ProbDist (Configuration A)) (i : Fin n) : ℝ :=
  condEntropy (μ.map fun x => (x i, dropSite i x))

/-- Dual total correlation, in bits. -/
noncomputable def shearerDeficit (μ : ProbDist (Configuration A)) : ℝ :=
  shannonEntropy μ - ∑ i, siteEntropy μ i

/-- The single-site conditional sampling channel, with the library's null-row convention. -/
noncomputable def siteChannel (μ : ProbDist (Configuration A)) (i : Fin n) :
    DMC (Complement A i) (A i) :=
  condChannelOfJoint (μ.map fun x => (dropSite i x, x i))

private theorem siteChannel_joint (μ : ProbDist (Configuration A)) (i : Fin n) :
    (siteChannel μ i).joint (μ.map (dropSite i)) = μ.map (fun x => (dropSite i x, x i)) := by
  unfold siteChannel
  have hf : (μ.map (fun x => (dropSite i x, x i))).fst = μ.map (dropSite i) := by
    rw [← map_fst_eq_fst, map_comp_eq]
    rfl
  rw [← hf, cond_of_joint]

/-- The mass of a complement times the heat-bath transition is the
mass of the corresponding complete configuration. -/
theorem siteChannel_weighted (μ : ProbDist (Configuration A)) (i : Fin n)
    (c : Complement A i) (a : A i) :
    (μ.map (dropSite i)).pmf c * (siteChannel μ i).trans c a = μ.pmf (putSite i c a) := by
  have h := congrArg (fun Q : ProbDist (Complement A i × A i) => Q.pmf (c, a))
    (siteChannel_joint μ i)
  let e := (Equiv.piSplitAt i A).trans (Equiv.prodComm _ _)
  change _ = (μ.map e).pmf (c, a) at h
  exact h.trans (map_equiv_pmf μ e (c, a))

/-- Each heat-bath update obeys detailed balance on its complement fiber. -/
theorem siteChannel_detailedBalance (μ : ProbDist (Configuration A)) (i : Fin n)
    (c : Complement A i) (a b : A i) :
    μ.pmf (putSite i c a) * (siteChannel μ i).trans c b =
      μ.pmf (putSite i c b) * (siteChannel μ i).trans c a := by
  rw [← siteChannel_weighted μ i c a, ← siteChannel_weighted μ i c b]
  ring

theorem siteEntropy_as_mean (μ : ProbDist (Configuration A)) (i : Fin n) :
    siteEntropy μ i = ∑ c, (μ.map (dropSite i)).pmf c * shannonEntropy (dmcRow (siteChannel μ i) c) := by
  have h := dmc_joint_shannonEntropy (siteChannel μ i) (μ.map (dropSite i))
  rw [siteChannel_joint] at h
  have hswap := shannonEntropy_swap (μ.map fun x => (dropSite i x, x i))
  simp only [map_comp_eq, Function.comp_def, Prod.swap] at hswap
  have hsnd : (μ.map (fun x => (x i, dropSite i x))).snd = μ.map (dropSite i) := by
    rw [← map_snd_eq_snd, map_comp_eq]
    rfl
  unfold siteEntropy condEntropy
  rw [hsnd]
  change shannonEntropy (μ.map (fun x => (x i, dropSite i x))) - _ = _
  linarith [hswap]

/-- Update the second component at one site, leaving the first component fixed. -/
noncomputable def siteStep (μ : ProbDist (Configuration A)) (i : Fin n)
    (P : ProbDist (Configuration A × Configuration A)) :
    ProbDist (Configuration A × Configuration A) :=
  ((dmcPrecomp (siteChannel μ i) (fun p => dropSite i p.2)).joint P).map
    (fun pa => (pa.1.1, putSite i (dropSite i pa.1.2) pa.2))

theorem siteStep_fst (μ : ProbDist (Configuration A)) (i : Fin n)
    (P : ProbDist (Configuration A × Configuration A)) :
    (siteStep μ i P).fst = P.fst := by
  unfold siteStep
  rw [← map_fst_eq_fst, map_comp_eq]
  exact (joint_map_ignore P _ Prod.fst).trans (map_fst_eq_fst P)

private theorem map_identity {S : Type*} [Fintype S] (P : ProbDist S) : P.map id = P := by
  classical
  unfold ProbDist.map
  congr
  funext s
  simp

theorem siteStep_stationary (μ : ProbDist (Configuration A)) (i : Fin n)
    (P : ProbDist (Configuration A × Configuration A)) (hP : P.snd = μ) :
    (siteStep μ i P).snd = μ := by
  unfold siteStep
  rw [← map_snd_eq_snd, map_comp_eq]
  change (((dmcPrecomp (siteChannel μ i) (fun p => dropSite i p.2)).joint P).map
    ((fun ca => putSite i ca.1 ca.2) ∘ (fun pa => (dropSite i pa.1.2, pa.2)))) = μ
  rw [← map_comp_eq _ (fun pa : (Configuration A × Configuration A) × A i =>
    (dropSite i pa.1.2, pa.2)) (fun ca => putSite i ca.1 ca.2),
    joint_precomp_map P (fun p => dropSite i p.2) (siteChannel μ i)]
  change ((siteChannel μ i).joint (P.map (dropSite i ∘ Prod.snd))).map _ = μ
  rw [← map_comp_eq _ Prod.snd (dropSite i), map_snd_eq_snd, hP, siteChannel_joint, map_comp_eq]
  exact (map_congr_on_mass μ _ id (fun x _ => insert_omit i x)).trans (map_identity μ)

theorem siteStep_map_unchanged {S : Type*} [Fintype S]
    (μ : ProbDist (Configuration A)) (i : Fin n)
    (P : ProbDist (Configuration A × Configuration A)) (f : Configuration A × Configuration A → S)
    (h : ∀ p a, f (p.1, putSite i (dropSite i p.2) a) = f p) :
    (siteStep μ i P).map f = P.map f := by
  unfold siteStep
  rw [map_comp_eq]
  refine (map_congr_on_mass _ _ (fun pa => f pa.1) (fun pa _ => h pa.1 pa.2)).trans ?_
  exact joint_map_ignore P _ f

/-- When the coordinate being updated still agrees with the original source,
the law at any endpoint is given by the previous mass times the heat-bath entry. -/
theorem siteStep_pmf (μ : ProbDist (Configuration A)) (i : Fin n)
    (P : ProbDist (Configuration A × Configuration A))
    (hP : ∀ p, P.pmf p ≠ 0 → p.2 i = p.1 i)
    (x y : Configuration A) :
    (siteStep μ i P).pmf (x, y) =
      P.pmf (x, putSite i (dropSite i y) (x i)) * (siteChannel μ i).trans (dropSite i y) (y i) := by
  classical
  have hdrop (c : Complement A i) (b : A i) : dropSite i (putSite i c b) = c := by
    funext j
    exact insert_away i c b j j.property
  unfold siteStep ProbDist.map
  dsimp only
  let z := ((x, putSite i (dropSite i y) (x i)), y i)
  rw [Finset.sum_eq_single z]
  · simp [z, hdrop, insert_omit, DMC.joint, dmcPrecomp]
  · rintro ⟨⟨v, w⟩, a⟩ _ hne
    by_cases hw : P.pmf (v, w) = 0
    · simp [DMC.joint, hw]
    · have hh : (v, putSite i (dropSite i w) a) ≠ (x, y) := by
        intro he
        have hx : v = x := congrArg Prod.fst he
        have hy : putSite i (dropSite i w) a = y := congrArg Prod.snd he
        have hc : dropSite i w = dropSite i y := by rw [← hy, hdrop]
        have ha : a = y i := by rw [← hy, insert_at]
        have hwv : w i = v i := hP (v, w) hw
        apply hne
        have hw' : w = putSite i (dropSite i y) (x i) := by
          rw [← hx, ← hwv, ← hc, insert_omit]
        simp [hx, ha, hw', z]
      simp [hh]
  · simp

theorem siteStep_entropy (μ : ProbDist (Configuration A)) (i : Fin n)
    (P : ProbDist (Configuration A × Configuration A)) (hm : P.snd = μ)
    (hP : ∀ p, P.pmf p ≠ 0 → p.2 i = p.1 i) :
    shannonEntropy (siteStep μ i P) = shannonEntropy P + siteEntropy μ i := by
  unfold siteStep
  rw [entropy_map_recover _ _
    (fun p => ((p.1, putSite i (dropSite i p.2) (p.1 i)), p.2 i))]
  · rw [dmc_joint_shannonEntropy, siteEntropy_as_mean]
    congr 1
    change (∑ p, P.pmf p * shannonEntropy (dmcRow (siteChannel μ i) (dropSite i p.2))) = _
    have hmap : P.map (dropSite i ∘ Prod.snd) = μ.map (dropSite i) := by
      rw [← map_comp_eq, map_snd_eq_snd, hm]
    have hh := sum_pmf_mul_comp P (dropSite i ∘ Prod.snd)
      (fun c => shannonEntropy (dmcRow (siteChannel μ i) c))
    rw [hmap] at hh
    exact hh
  · rintro ⟨⟨x, y⟩, a⟩ h
    have hy : P.pmf (x, y) ≠ 0 := by
      intro hz
      exact h (show P.pmf (x, y) * _ = 0 by rw [hz, zero_mul])
    have he : dropSite i (putSite i (dropSite i y) a) = dropSite i y := by
      funext j
      exact insert_away i _ _ j j.property
    change ((x, putSite i (dropSite i (putSite i (dropSite i y) a)) (x i)), putSite i (dropSite i y) a i) =
      ((x, y), a)
    have hxy : y i = x i := hP (x, y) hy
    rw [he, ← hxy, insert_omit, insert_at]

/-- The stationary scan through the first `k` sites, capped at the dimension. -/
noncomputable def partialSweep (μ : ProbDist (Configuration A)) :
    ℕ → ProbDist (Configuration A × Configuration A)
  | 0 => μ.map (fun x => (x, x))
  | k + 1 => if h : k < n then siteStep μ ⟨k, h⟩ (partialSweep μ k) else partialSweep μ k

/-- The original configuration and the endpoint of a complete left-to-right scan. -/
noncomputable def gibbsSweep (μ : ProbDist (Configuration A)) :
    ProbDist (Configuration A × Configuration A) :=
  partialSweep μ n

theorem partialSweep_fst (μ : ProbDist (Configuration A)) (k : ℕ) :
    (partialSweep μ k).fst = μ := by
  induction k with
  | zero =>
    rw [partialSweep, ← map_fst_eq_fst, map_comp_eq]
    exact map_identity μ
  | succ k ih =>
    rw [partialSweep]
    split
    · rw [siteStep_fst, ih]
    · exact ih

theorem partialSweep_snd (μ : ProbDist (Configuration A)) (k : ℕ) :
    (partialSweep μ k).snd = μ := by
  induction k with
  | zero =>
    rw [partialSweep, ← map_snd_eq_snd, map_comp_eq]
    exact map_identity μ
  | succ k ih =>
    rw [partialSweep]
    split
    · exact siteStep_stationary μ _ _ ih
    · exact ih

theorem partialSweep_unupdated (μ : ProbDist (Configuration A)) (k : ℕ) (i : Fin n)
    (hi : k ≤ i.val) (p : Configuration A × Configuration A)
    (hp : (partialSweep μ k).pmf p ≠ 0) : p.2 i = p.1 i := by
  induction k generalizing p with
  | zero =>
    classical
    by_contra hn
    apply hp
    change (μ.map (fun x => (x, x))).pmf p = 0
    unfold ProbDist.map
    apply Finset.sum_eq_zero
    intro x _
    have hx : (x, x) ≠ p := fun e => hn (by rw [← e])
    simp [hx]
  | succ k ih =>
    have hk : k < n := lt_of_lt_of_le (by omega : k < i.val) i.isLt.le
    rw [partialSweep, dite_eq_left hk] at hp
    classical
    by_contra hn
    apply hp
    unfold siteStep ProbDist.map
    apply Finset.sum_eq_zero
    intro pa _
    by_cases hz : (partialSweep μ k).pmf pa.1 = 0
    · simp [DMC.joint, hz]
    · have he : (pa.1.1, putSite ⟨k, hk⟩ (dropSite ⟨k, hk⟩ pa.1.2) pa.2) ≠ p := by
        intro e
        apply hn
        rw [← e]
        change putSite ⟨k, hk⟩ (dropSite ⟨k, hk⟩ pa.1.2) pa.2 i = pa.1.1 i
        rw [insert_away _ _ _ _ (by intro h; have hv : i.val = k := congrArg Fin.val h; omega)]
        exact ih (by omega) pa.1 hz
      simp [he]

theorem partialSweep_entropy (μ : ProbDist (Configuration A)) (k : ℕ) :
    shannonEntropy (partialSweep μ k) =
      shannonEntropy μ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), siteEntropy μ i := by
  induction k with
  | zero =>
    change shannonEntropy (μ.map (fun x => (x, x))) = _
    rw [entropy_map_recover μ _ Prod.fst (fun _ _ => rfl)]
    simp
  | succ k ih =>
    rw [partialSweep]
    by_cases hk : k < n
    · rw [dite_eq_left hk, siteStep_entropy μ ⟨k, hk⟩ _ (partialSweep_snd μ k)
        (partialSweep_unupdated μ k ⟨k, hk⟩ le_rfl), ih]
      have hfilter : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [Fin.ext_iff]
        change i.val < k + 1 ↔ i.val = k ∨ i.val < k
        omega
      rw [hfilter, Finset.sum_insert (by simp)]
      ring
    · rw [dite_eq_right hk, ih]
      have hfilter : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          Finset.univ.filter (fun i : Fin n => i.val < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := i.isLt
        omega
      rw [hfilter]

end InfoTheory.PaperProofs.ShearerGibbsStability
