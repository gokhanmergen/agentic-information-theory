import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Sweep

/-! Prefix entropy telescoping and the old-coordinate marginals of the sweep. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.ShearerGibbsStability

variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]

abbrev Initial (A : Fin n → Type*) (k : ℕ) := ∀ j : {j : Fin n // j.val < k}, A j

/-- Restriction to the coordinates strictly before `k`. -/
def takePrefix (k : ℕ) (x : Configuration A) : Initial A k := fun j => x j

/-- Conditional entropy of a coordinate given an ordinary prefix. -/
noncomputable def prefixEntropy (μ : ProbDist (Configuration A)) (i : Fin n) : ℝ :=
  condEntropy (μ.map fun x => (x i, takePrefix i.val x))

private def splitPrefix (i : Fin n) : Initial A (i.val + 1) ≃ A i × Initial A i.val where
  toFun x := (x ⟨i, Nat.lt_succ_self _⟩, fun j => x ⟨j, Nat.lt_succ_of_lt j.property⟩)
  invFun y j := if h : j.val = i then h.symm ▸ y.1
    else y.2 ⟨j, by
      have hn : j.val.val ≠ i.val := fun eq => h (Fin.ext eq)
      have := j.property
      omega⟩
  left_inv x := by
    funext ⟨j, hj⟩
    dsimp
    split
    · next h => subst j; rfl
    · rfl
  right_inv y := by
    apply Prod.ext
    · simp
    · funext j
      have hj : j.val ≠ i := by
        intro eq
        exact (Nat.ne_of_lt j.property) (congrArg Fin.val eq)
      simp [hj]

private theorem prefixEntropy_step (μ : ProbDist (Configuration A)) (i : Fin n) :
    prefixEntropy μ i = shannonEntropy (μ.map (takePrefix (i.val + 1))) -
      shannonEntropy (μ.map (takePrefix i.val)) := by
  have h := shannonEntropy_map_equiv (splitPrefix (A := A) i) (μ.map (takePrefix (i.val + 1)))
  rw [map_comp_eq] at h
  unfold prefixEntropy condEntropy
  rw [← map_snd_eq_snd, map_comp_eq]
  exact congrArg₂ (· - ·) h rfl

private def fullPrefix : Initial A n ≃ Configuration A where
  toFun x i := x ⟨i, i.isLt⟩
  invFun := takePrefix n
  left_inv _ := rfl
  right_inv _ := rfl

theorem prefixEntropy_sum (μ : ProbDist (Configuration A)) :
    ∑ i, prefixEntropy μ i = shannonEntropy μ := by
  have aux (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), prefixEntropy μ i) =
        shannonEntropy (μ.map (takePrefix k)) := by
    induction k with
    | zero =>
      have : Unique (Initial A 0) :=
        { default := fun j => (Nat.not_lt_zero _ j.property).elim
          uniq := fun x => funext fun j => (Nat.not_lt_zero _ j.property).elim }
      classical
      have hle := shannonEntropy_le_log2_card (μ.map (takePrefix 0))
      have hnon := shannonEntropy_nonneg (μ.map (takePrefix 0))
      simp [Fintype.card_unique, log2] at hle
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      exact le_antisymm hnon hle
    | succ k ih =>
      have hkn : k < n := by omega
      have hfilter : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ⟨k, hkn⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilter, Finset.sum_insert (by simp), ih (by omega), prefixEntropy_step]
      simp
  have h := aux n le_rfl
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt)] at h
  exact h.trans (shannonEntropy_map_equiv (fullPrefix (A := A)).symm μ)

/-- The source coordinate and the old prefix at its update have their original
joint law. The sweep leaves the already sampled prefix unchanged thereafter. -/
theorem gibbsSweep_old_prefix (μ : ProbDist (Configuration A)) (i : Fin n) :
    (gibbsSweep μ).map (fun p => (p.1 i, takePrefix i.val p.2)) =
      μ.map (fun x => (x i, takePrefix i.val x)) := by
  have hs (k : ℕ) (hk : i.val ≤ k) :
      (partialSweep μ k).map (fun p => (p.1 i, takePrefix i.val p.2)) =
        μ.map (fun x => (x i, takePrefix i.val x)) := by
    induction k with
    | zero =>
      have hh := partialSweep_unupdated μ 0 i (Nat.zero_le _)
      refine (map_congr_on_mass _ _ (fun p => (p.2 i, takePrefix i.val p.2))
        (fun p hp => by rw [hh p hp])).trans ?_
      change (partialSweep μ 0).map ((fun x => (x i, takePrefix i.val x)) ∘ Prod.snd) = _
      rw [← map_comp_eq, map_snd_eq_snd, partialSweep_snd]
    | succ k ih =>
      by_cases hki : i.val ≤ k
      · rw [partialSweep]
        split
        · rw [siteStep_map_unchanged _ _ _ _ (fun p a => ?_), ih hki]
          apply congrArg (Prod.mk (p.1 i))
          funext j
          exact insert_away _ _ _ _ (by intro eq; have hv : j.val.val = k := congrArg Fin.val eq; have := j.property; omega)
        · exact ih hki
      · have hh := partialSweep_unupdated μ (k + 1) i (by omega)
        refine (map_congr_on_mass _ _ (fun p => (p.2 i, takePrefix i.val p.2))
          (fun p hp => by rw [hh p hp])).trans ?_
        change (partialSweep μ (k + 1)).map ((fun x => (x i, takePrefix i.val x)) ∘ Prod.snd) = _
        rw [← map_comp_eq, map_snd_eq_snd, partialSweep_snd]
  exact hs n i.isLt.le

end InfoTheory.PaperProofs.ShearerGibbsStability
