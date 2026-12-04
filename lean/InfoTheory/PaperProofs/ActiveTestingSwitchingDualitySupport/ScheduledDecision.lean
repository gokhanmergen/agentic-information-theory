module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.MacroProbe

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {A H : Type*} {R Y : Type u} [MeasurableSpace A] [Countable A]
  [MeasurableSpace R] [MeasurableSpace Y]

/-- The causal log-likelihood sum agrees with the likelihood ratio
of the finite history laws. -/
theorem historyLaw_logLikelihood_eq_llr (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a) (n : ℕ) :
    policy.logLikelihood P Q n =ᵐ[policy.historyLaw P n]
      llr (policy.historyLaw P n) (policy.historyLaw Q n) := by
  have hac : policy.historyLaw P n ≪ policy.historyLaw Q n := by
    rw [policy.historyLaw_withDensity Q P hQP hPQ n]
    exact withDensity_absolutelyContinuous _ _
  have hfor := policy.historyLaw_withDensity P Q hPQ hQP n
  let e x := ENNReal.ofReal (Real.exp (-policy.logLikelihood P Q n x))
  have he : Measurable e := (policy.measurable_logLikelihood P Q n).neg.exp.ennreal_ofReal
  change policy.historyLaw Q n = (policy.historyLaw P n).withDensity e at hfor
  have hd := (policy.historyLaw P n).rnDeriv_withDensity he
  rw [← hfor] at hd
  filter_upwards [hd, neg_llr hac] with x hx hx'
  have ht : llr (policy.historyLaw Q n) (policy.historyLaw P n) x =
      -policy.logLikelihood P Q n x := by
    rw [llr, hx]
    exact congrArg Real.log (ENNReal.toReal_ofReal (Real.exp_pos _).le) |>.trans (Real.log_exp _)
  change -llr (policy.historyLaw P n) (policy.historyLaw Q n) x = _ at hx'
  linarith only [ht,hx']

theorem historyLaw_logLikelihood_antisymm (policy : CausalPolicy R Y A)
    (P Q : Kernel A Y) [IsMarkovKernel P] [IsMarkovKernel Q]
    (hPQ : ∀ a, P a ≪ Q a) (hQP : ∀ a, Q a ≪ P a) (n : ℕ) :
    ∀ᵐ x ∂policy.historyLaw P n,
      policy.logLikelihood P Q n x + policy.logLikelihood Q P n x = 0 := by
  have hac : policy.historyLaw P n ≪ policy.historyLaw Q n := by
    rw [policy.historyLaw_withDensity Q P hQP hPQ n]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [policy.historyLaw_logLikelihood_eq_llr P Q hPQ hQP n,
    hac.ae_le (policy.historyLaw_logLikelihood_eq_llr Q P hQP hPQ n), neg_llr hac] with x hx hy hz
  change -llr (policy.historyLaw P n) (policy.historyLaw Q n) x = _ at hz
  linarith only [hx,hy,hz]

variable [Fintype H] [MeasurableSpace H]

private def firstAccepted {X : Type*} (accepted : H → Set X)
    (default : H) : List H → X → H
  | [], _ => default
  | i::is, x => by
      classical
      exact if x ∈ accepted i then i else firstAccepted accepted default is x

private theorem measurable_firstAccepted {X : Type*} [MeasurableSpace X]
    (accepted : H → Set X) (hmeas : ∀ i, MeasurableSet (accepted i)) (default : H) :
    ∀ is, Measurable (firstAccepted accepted default is)
  | [] => measurable_const
  | i::is => measurable_const.ite (hmeas i) (measurable_firstAccepted accepted hmeas default is)

private theorem firstAccepted_eq_of_unique {X : Type*} (accepted : H → Set X)
    (default i : H) (x : X) (hx : x ∈ accepted i)
    (hno : ∀ j, j ≠ i → x ∉ accepted j) :
    ∀ is, i ∈ is → firstAccepted accepted default is x = i
  | [], hi => False.elim (List.not_mem_nil hi)
  | j::js, hi => by
    classical
    by_cases he : j = i
    · subst j
      exact ite_eq_left hx
    · unfold firstAccepted
      rw [ite_eq_right (hno j he)]
      exact firstAccepted_eq_of_unique accepted default i x hx hno js
        ((List.mem_cons.mp hi).resolve_left (fun hh => he hh.symm))

/-- Choose a label with strictly positive pairwise scores whenever one
exists. On the true law, the error is bounded by the sum of all pairwise
sign errors, with every rival included. -/
theorem exists_measurable_score_decision [DecidableEq H] (policy : CausalPolicy R Y A)
    (P : H → Kernel A Y) [∀ i, IsMarkovKernel (P i)]
    (hAC : ∀ i j a, P i a ≪ P j a) (n : ℕ) (default : H) :
    ∃ decide : CausalHistory R Y n → H, Measurable decide ∧ ∀ i,
      policy.historyLaw (P i) n {x | decide x ≠ i} ≤
        ∑ j : {j // j ≠ i}, policy.historyLaw (P i) n
          {x | policy.logLikelihood (P i) (P j.val) n x ≤ 0} := by
  classical
  let accept (i : H) : Set (CausalHistory R Y n) :=
    ⋂ (j : {j // j ≠ i}), {x | 0 < policy.logLikelihood (P i) (P j.val) n x}
  have hm (i : H) : MeasurableSet (accept i) := MeasurableSet.iInter fun j =>
    measurableSet_lt measurable_const (policy.measurable_logLikelihood _ _ _)
  let candidates := (Finset.univ : Finset H).toList
  let decide := firstAccepted accept default candidates
  refine ⟨decide,measurable_firstAccepted accept hm default candidates,fun i => ?_⟩
  have hscore : ∀ᵐ x ∂policy.historyLaw (P i) n, ∀ j : H,
      policy.logLikelihood (P i) (P j) n x + policy.logLikelihood (P j) (P i) n x = 0 :=
    ae_all_iff.mpr fun j => policy.historyLaw_logLikelihood_antisymm (P i) (P j)
      (hAC i j) (hAC j i) n
  have hone : ∀ᵐ x ∂policy.historyLaw (P i) n, x ∈ {x | decide x ≠ i} →
      x ∈ ⋃ j : {j // j ≠ i}, {x | policy.logLikelihood (P i) (P j.val) n x ≤ 0} := by
    filter_upwards [hscore] with x hscore hx
    by_contra hnot
    have hi : x ∈ accept i := by
      apply Set.mem_iInter.mpr
      intro j
      change 0 < policy.logLikelihood (P i) (P j.val) n x
      exact lt_of_not_ge (fun h => hnot (Set.mem_iUnion.mpr ⟨j,h⟩))
    have hno (j : H) (hj : j ≠ i) : x ∉ accept j := by
      intro h
      have hij := Set.mem_iInter.mp hi (⟨j,hj⟩ : {j // j ≠ i})
      have hji := Set.mem_iInter.mp h (⟨i,hj.symm⟩ : {i // i ≠ j})
      change 0 < policy.logLikelihood (P i) (P j) n x at hij
      change 0 < policy.logLikelihood (P j) (P i) n x at hji
      linarith only [hij,hji,hscore j]
    exact hx (firstAccepted_eq_of_unique accept default i x hi hno candidates (by simp [candidates]))
  exact (measure_mono_ae hone).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
