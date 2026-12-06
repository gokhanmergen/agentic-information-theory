import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.RunTagEntropy
import InfoTheory.Known.Operational

/-!
# Information in run lengths and their revealed tags
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

open Bridge

variable {A B C E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype E]

private theorem map_right_fst (P : ProbDist (A × B)) (f : B → C) :
    (P.map (fun x => (x.1, f x.2))).fst = P.fst := by
  rw [← Known.Operational.map_fst_eq_fst, map_comp_eq]
  exact Known.Operational.map_fst_eq_fst P

private theorem map_right_snd (P : ProbDist (A × B)) (f : B → C) :
    (P.map (fun x => (x.1, f x.2))).snd = P.snd.map f := by
  rw [← Known.Operational.map_snd_eq_snd, map_comp_eq, ← Known.Operational.map_snd_eq_snd P, map_comp_eq]
  rfl

/-- Revealing a finite deterministic tag costs at most its entropy in
mutual information, provided the observation and tag recover the output. -/
theorem mutualInfo_le_observed_add_tag (P : ProbDist (A × B))
    (obs : B → C) (tags : B → E) (restore : C × E → B)
    (hrestore : ∀ a b, P.pmf (a, b) ≠ 0 → restore (obs b, tags b) = b) :
    mutualInfo P ≤ mutualInfo (P.map (fun x => (x.1, obs x.2))) +
      shannonEntropy (P.snd.map tags) := by
  classical
  let Q := P.map (fun x => (x.1, (obs x.2, tags x.2)))
  let V := P.map (fun x => (x.1, obs x.2))
  have hrecover : Q.map (fun x => (x.1, restore x.2)) = P := by
    rw [map_comp_eq]
    unfold ProbDist.map
    congr 1
    funext x
    calc
      _ = ∑ z : A × B, if z = x then P.pmf z else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : P.pmf z = 0
        · simp [hz]
        · obtain ⟨a, b⟩ := z
          simp [Function.comp_apply, hrestore a b hz]
      _ = _ := by simp
  have hV : Q.map (fun x => (x.1, x.2.1)) = V := by rw [map_comp_eq]; rfl
  have hfirst : V.fst = Q.fst := by rw [← hV, map_right_fst]
  have hY : Q.snd.fst = V.snd := by rw [← hV, map_right_snd, Known.Operational.map_fst_eq_fst]
  have hE : Q.snd.snd = P.snd.map tags := by
    dsimp only [Q]
    have hh := map_right_snd P (fun b => (obs b, tags b))
    rw [hh, ← Known.Operational.map_snd_eq_snd, map_comp_eq]
    rfl
  have hproj : shannonEntropy V ≤ shannonEntropy Q := by
    rw [← hV]
    exact shannonEntropy_map_le _ _
  have hsub : shannonEntropy Q.snd ≤ shannonEntropy V.snd + shannonEntropy (P.snd.map tags) := by
    have h := mutualInfo_nonneg Q.snd
    unfold mutualInfo at h
    rw [hY, hE] at h
    linarith
  have hdata := mutualInfo_map_right_le Q restore
  change mutualInfo (Q.map (fun x => (x.1, restore x.2))) ≤ mutualInfo Q at hdata
  rw [hrecover] at hdata
  apply hdata.trans
  change mutualInfo Q ≤ mutualInfo V + _
  unfold mutualInfo
  rw [hfirst]
  linarith

private theorem shannonEntropy_iid {T : Type*} [Fintype T] (Q : ProbDist T) (n : ℕ) :
    shannonEntropy (iidDist Q n) = (n : ℝ) * shannonEntropy Q := by
  change shannonEntropy (piProdDist fun _ : Fin n => Q) = _
  rw [shannonEntropy_piProdDist]
  simp

/-- The mutual information in independent copies of a pair is additive. -/
theorem mutualInfo_jointIidDist (P : ProbDist (A × B)) (n : ℕ) :
    mutualInfo (jointIidDist P n) = (n : ℝ) * mutualInfo P := by
  have he : shannonEntropy (jointIidDist P n) = shannonEntropy (iidDist P n) := by
    let e := (zipEquiv A B n).symm
    have heq : jointIidDist P n = (iidDist P n).map e := by
      classical
      apply Known.Operational.probDist_eq_of_pmf
      intro x
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (e.symm x)]
      · rw [ite_eq_left (e.apply_symm_apply x)]
        rfl
      · intro y _ hy
        exact ite_eq_right (fun hh => hy (e.injective (hh.trans (e.apply_symm_apply x).symm)))
      · simp
    rw [heq]
    exact shannonEntropy_map_equiv e _
  unfold mutualInfo
  rw [jointIidDist_fst, jointIidDist_snd, he]
  simp only [shannonEntropy_iid]
  ring

/-- For a decoded bit, the error flag and the observation recover the
original bit. The original and error-flag conditional entropies coincide. -/
theorem bit_mutualInfo_ge_one_sub_errorEntropy (P : ProbDist (Bool × B)) (dec : B → Bool)
    (hunif : P.fst = ProbDist.uniform) :
    1 - binaryEntropy (estErrorProb P dec) ≤ mutualInfo P := by
  classical
  let flag (x : Bool × B) := (x.1 != dec x.2, x.2)
  have hself : Function.Involutive flag := by
    rintro ⟨x, y⟩
    cases x <;> cases h : dec y <;> simp [flag, h]
  let e : (Bool × B) ≃ (Bool × B) := ⟨flag, flag, hself, hself⟩
  let Q := P.map e
  have hsnd : Q.snd = P.snd := by
    rw [← Known.Operational.map_snd_eq_snd, map_comp_eq]
    exact Known.Operational.map_snd_eq_snd P
  have hQ : shannonEntropy Q = shannonEntropy P := shannonEntropy_map_equiv e P
  let p := estErrorProb P dec
  have hp₀ : 0 ≤ p := estErrorProb_nonneg P dec
  have hp₁ : p ≤ 1 := estErrorProb_le_one P dec
  have htrue : Q.fst.pmf true = p := by
    rw [← Known.Operational.map_fst_eq_fst, map_comp_eq]
    simp only [ProbDist.map]
    unfold p estErrorProb
    apply Finset.sum_congr rfl
    intro z hz
    have he' : (Prod.fst ∘ e) z = (z.1 != dec z.2) := rfl
    rw [he']
    by_cases h : z.1 = dec z.2
    · simp [h]
    · simp [h, Ne.symm h]
  have herr : Q.fst = ProbDist.bernoulli p hp₀ hp₁ := by
    apply Known.Operational.probDist_eq_of_pmf
    intro b
    cases b with
    | true => exact htrue
    | false =>
      have h := Q.fst.sum_one
      rw [Fintype.sum_bool, htrue] at h
      change Q.fst.pmf false = 1 - p
      linarith
  have hH : shannonEntropy P.fst = 1 := by
    rw [hunif]
    norm_num [ProbDist.uniform, shannonEntropy, Fintype.sum_bool, negPLogP, log2,
      Real.log_div, show Real.log 2 ≠ 0 by exact (Real.log_pos (by norm_num)).ne']
  have h := condEntropy_le_shannonEntropy Q
  unfold condEntropy at h
  rw [hQ, hsnd, herr, Known.shannonEntropy_bernoulli] at h
  unfold mutualInfo
  rw [hH]
  linarith

run_cmd do
  for decl in [``mutualInfo_le_observed_add_tag, ``mutualInfo_jointIidDist, ``bit_mutualInfo_ge_one_sub_errorEntropy] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
