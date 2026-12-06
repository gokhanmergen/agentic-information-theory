import InfoTheory.Solutions.MacWithFeedbackSupport.FlaggedInformation

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (negPLogP_mul)

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Entropy of a distribution described by a conditioning variable and its conditional laws. -/
private theorem entropy_of_context {D : Type*} [Fintype D]
    (p : ProbDist C) (Q : C → ProbDist A) (J : ProbDist D) (e : C × A ≃ D)
    (h : ∀ c a, J.pmf (e (c, a)) = p.pmf c * (Q c).pmf a) :
    shannonEntropy J = shannonEntropy p + ∑ c, p.pmf c * shannonEntropy (Q c) := by
  unfold shannonEntropy
  rw [← Fintype.sum_equiv e (fun ca => negPLogP (J.pmf (e ca)))
    (fun d => negPLogP (J.pmf d)) (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [h, negPLogP_mul (p.nonneg _) ((Q _).nonneg _),
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (Q _).sum_one, one_mul]
  exact add_comm _ _

open Classical in
/-- Conditional entropy is the average entropy of the conditional laws of
positive-mass contexts. The supplied laws at zero-mass contexts are immaterial. -/
theorem context_condEntropy (p : ProbDist C) (Q : C → ProbDist A)
    (J : ProbDist (A × C)) (h : ∀ a c, J.pmf (a, c) = p.pmf c * (Q c).pmf a) :
    condEntropy J = ∑ c, p.pmf c * shannonEntropy (Q c) := by
  have hs : J.snd = p := by
    have hc (c : C) : J.snd.pmf c = p.pmf c := by
      simp only [ProbDist.snd, h, ← Finset.mul_sum, (Q c).sum_one, mul_one]
    cases p
    generalize J.snd = K at *
    cases K
    congr 1
    exact funext hc
  rw [condEntropy, hs, entropy_of_context p Q J (Equiv.prodComm C A) (fun c a => h a c)]
  ring

open Classical in
/-- Conditional mutual information averages over conditional laws with a known product
factorization. Values assigned to zero-mass contexts have no effect. -/
theorem context_condMutualInfo (p : ProbDist C) (Q : C → ProbDist (A × B))
    (J : ProbDist (A × B × C))
    (h : ∀ a b c, J.pmf (a, b, c) = p.pmf c * (Q c).pmf (a, b)) :
    condMutualInfo J = ∑ c, p.pmf c * mutualInfo (Q c) := by
  let exz : C × A ≃ A × C := Equiv.prodComm C A
  let eyz : C × B ≃ B × C := Equiv.prodComm C B
  let exyz : C × (A × B) ≃ A × B × C :=
    { toFun := fun t => (t.2.1, t.2.2, t.1)
      invFun := fun t => (t.2.2, t.1, t.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hxz (c : C) (a : A) :
      (J.map fun t => (t.1, t.2.2)).pmf (exz (c, a)) = p.pmf c * (Q c).fst.pmf a := by
    simp only [ProbDist.map, Fintype.sum_prod_type, exz, Equiv.prodComm_apply, Prod.mk.injEq,
      h, Prod.fst, Prod.snd, ProbDist.fst]
    rw [Finset.sum_eq_single a]
    · simp [← Finset.mul_sum]
    · intro a' _ ha'
      simp [ha']
    · simp
  have hyz (c : C) (b : B) :
      (J.map fun t => (t.2.1, t.2.2)).pmf (eyz (c, b)) = p.pmf c * (Q c).snd.pmf b := by
    simp only [ProbDist.map, Fintype.sum_prod_type, eyz, Equiv.prodComm_apply, Prod.mk.injEq,
      h, Prod.fst, Prod.snd, ProbDist.snd]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      simp [hb']
    · simp
  have hz : J.map (fun t => t.2.2) = p := by
    have hp (c : C) : (J.map (fun t => t.2.2)).pmf c = p.pmf c := by
      simp only [ProbDist.map, Fintype.sum_prod_type, h, Prod.fst, Prod.snd]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type', (Q c).sum_one, mul_one]
    cases p
    generalize J.map (fun t => t.2.2) = K at *
    cases K
    congr 1
    exact funext hp
  dsimp only [condMutualInfo]
  rw [entropy_of_context p (fun c => (Q c).fst) _ exz hxz,
    entropy_of_context p (fun c => (Q c).snd) _ eyz hyz,
    entropy_of_context p Q J exyz (fun c ab => h ab.1 ab.2 c), hz]
  unfold mutualInfo
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.context_condEntropy,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.context_condMutualInfo] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
