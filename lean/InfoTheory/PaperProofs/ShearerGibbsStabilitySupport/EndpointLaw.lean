import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Sweep

/-! Pointwise forward and reverse factorizations of the endpoint law. -/

open scoped BigOperators
open InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.ShearerGibbsStability

variable {n : ℕ} {A : Fin n → Type*}

/-- The configuration after copying the first `k` coordinates from `u` to `x`. -/
def hybrid (k : ℕ) (x u : Configuration A) : Configuration A :=
  fun i => if i.val < k then u i else x i

private theorem hybrid_zero (x u : Configuration A) : hybrid 0 x u = x := by
  funext i
  simp [hybrid]

private theorem hybrid_full (x u : Configuration A) : hybrid n x u = u := by
  funext i
  simp [hybrid, i.isLt]

private theorem hybrid_restore (i : Fin n) (x u : Configuration A) :
    putSite i (dropSite i (hybrid (i.val + 1) x u)) (x i) = hybrid i.val x u := by
  funext j
  by_cases h : j = i
  · subst j
    simp [hybrid]
  · rw [insert_away _ _ _ _ h]
    have hv : j.val ≠ i.val := fun he => h (Fin.ext he)
    have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [hybrid, dropSite, he]

private theorem hybrid_replace (i : Fin n) (x u : Configuration A) :
    putSite i (dropSite i (hybrid (i.val + 1) x u)) (u i) = hybrid (i.val + 1) x u := by
  have he : hybrid (i.val + 1) x u i = u i := by simp [hybrid]
  rw [← he, insert_omit]

private theorem hybrid_complement (i : Fin n) (x u : Configuration A) :
    dropSite i (hybrid (i.val + 1) x u) = dropSite i (hybrid i.val x u) := by
  funext j
  have h : j.val.val ≠ i.val := fun he => j.property (Fin.ext he)
  have he : j.val.val < i.val + 1 ↔ j.val.val < i.val := by omega
  simp [dropSite, hybrid, he]

private theorem scanSites_succ (k : ℕ) (hk : k < n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k + 1)) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

variable [∀ i, Fintype (A i)]

private noncomputable def pathFactor (μ : ProbDist (Configuration A))
    (x u v : Configuration A) (i : Fin n) : ℝ :=
  (siteChannel μ i).trans (dropSite i (hybrid i.val x u)) (v i)

private theorem partialSweep_path (μ : ProbDist (Configuration A)) (x u : Configuration A)
    (k : ℕ) (hk : k ≤ n) :
    (partialSweep μ k).pmf (x, hybrid k x u) =
      μ.pmf x * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), pathFactor μ x u u i := by
  induction k with
  | zero =>
    classical
    rw [hybrid_zero]
    simp [partialSweep, ProbDist.map]
  | succ k ih =>
    have hk' : k < n := hk
    let i : Fin n := ⟨k, hk'⟩
    rw [partialSweep, dite_eq_left hk', scanSites_succ k hk', Finset.prod_insert (by simp)]
    have h := siteStep_pmf μ i (partialSweep μ k)
      (partialSweep_unupdated μ k i le_rfl) x (hybrid (k + 1) x u)
    rw [h, hybrid_restore i x u, ih hk'.le, hybrid_complement i x u]
    have hu : hybrid (k + 1) x u i = u i := by
      simp [hybrid, i]
    rw [hu]
    unfold pathFactor
    ring

private theorem path_reversal (μ : ProbDist (Configuration A)) (x u : Configuration A)
    (k : ℕ) (hk : k ≤ n) :
    μ.pmf x * (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), pathFactor μ x u u i) =
      μ.pmf (hybrid k x u) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), pathFactor μ x u x i) := by
  induction k with
  | zero => simp [hybrid_zero]
  | succ k ih =>
    have hk' : k < n := hk
    let i : Fin n := ⟨k, hk'⟩
    have h := siteChannel_detailedBalance μ i (dropSite i (hybrid (k + 1) x u))
      (x i) (u i)
    rw [hybrid_restore i x u, hybrid_replace i x u, hybrid_complement i x u] at h
    change μ.pmf (hybrid k x u) * pathFactor μ x u u i =
      μ.pmf (hybrid (k + 1) x u) * pathFactor μ x u x i at h
    rw [scanSites_succ k hk', Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    let F := ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), pathFactor μ x u u j
    let R := ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), pathFactor μ x u x j
    change μ.pmf x * (pathFactor μ x u u i * F) =
      μ.pmf (hybrid (k + 1) x u) * (pathFactor μ x u x i * R)
    calc
      _ = (μ.pmf x * F) * pathFactor μ x u u i := by ring
      _ = (μ.pmf (hybrid k x u) * R) * pathFactor μ x u u i := by rw [show μ.pmf x * F = _ from ih hk'.le]
      _ = (μ.pmf (hybrid k x u) * pathFactor μ x u u i) * R := by ring
      _ = _ := by rw [h]; ring

/-- Both pointwise likelihood factorizations of the stationary endpoint law.
The reverse product uses the same hybrid complements and the old site values. -/
theorem gibbsSweep_forward_reverse (μ : ProbDist (Configuration A)) (x u : Configuration A) :
    (gibbsSweep μ).pmf (x, u) =
      μ.pmf x * (∏ i, (siteChannel μ i).trans (dropSite i (hybrid i.val x u)) (u i)) ∧
    (gibbsSweep μ).pmf (x, u) =
      μ.pmf u * (∏ i, (siteChannel μ i).trans (dropSite i (hybrid i.val x u)) (x i)) := by
  have hf := Finset.filter_true_of_mem (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => i.val < n) (fun i _ => i.isLt)
  have h := partialSweep_path μ x u n le_rfl
  have hr := path_reversal μ x u n le_rfl
  rw [hf, hybrid_full] at h hr
  exact ⟨h, h.trans hr⟩

end InfoTheory.PaperProofs.ShearerGibbsStability
