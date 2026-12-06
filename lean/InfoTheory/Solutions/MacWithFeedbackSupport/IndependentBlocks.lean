import InfoTheory.Solutions.MacWithFeedbackSupport.MacSymbolMaps

open scoped BigOperators

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open InfoTheory.Bridge (dmcRow dmcPrecomp dmcPrecomp_mutualInfo_eq shannonEntropy_prod)

variable {A B C D Y Z U V : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]

private theorem average_prod_add (P : ProbDist A) (Q : ProbDist B)
    (f : A → ℝ) (g : B → ℝ) :
    ∑ x : A × B, (P.prod Q).pmf x * (f x.1 + g x.2) =
      (∑ a, P.pmf a * f a) + ∑ b, Q.pmf b * g b := by
  rw [Fintype.sum_prod_type]
  have hf (a : A) : ∑ b, (P.pmf a * Q.pmf b) * f a = P.pmf a * f a := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Q.sum_one, mul_one]
  have hg (a : A) : ∑ b, (P.pmf a * Q.pmf b) * g b =
      P.pmf a * ∑ b, Q.pmf b * g b := by
    simp only [mul_assoc, Finset.mul_sum]
  simp_rw [ProbDist.prod, mul_add, Finset.sum_add_distrib, hf, hg]
  rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- Product of two channels across independent blocks. -/
def independentDMC (W : DMC A Y) (R : DMC B Z) : DMC (A × B) (Y × Z) where
  trans x y := W.trans x.1 y.1 * R.trans x.2 y.2
  nonneg _ _ := mul_nonneg (W.nonneg _ _) (R.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, R.sum_one, mul_one, W.sum_one]

/-- Mutual information adds across independent channels driven by independent block inputs. -/
theorem independentDMC_mutualInfo (W : DMC A Y) (R : DMC B Z)
    (p : ProbDist A) (q : ProbDist B) :
    mutualInfo ((independentDMC W R).joint (p.prod q)) =
      mutualInfo (W.joint p) + mutualInfo (R.joint q) := by
  have hy : ((independentDMC W R).joint (p.prod q)).snd =
      (W.joint p).snd.prod (R.joint q).snd := by
    unfold ProbDist.snd DMC.joint ProbDist.prod
    congr 1
    funext ⟨y, z⟩
    simp only [Fintype.sum_prod_type, independentDMC]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hrow (x : A × B) : dmcRow (independentDMC W R) x =
      (dmcRow W x.1).prod (dmcRow R x.2) := rfl
  simp only [mutualInfo_eq_output_sub_rows, hy, hrow, shannonEntropy_prod]
  rw [average_prod_add p q (fun a => shannonEntropy (dmcRow W a))
    (fun b => shannonEntropy (dmcRow R b))]
  ring

private def blockInputEquiv : ((A × C) × (B × D)) ≃ (A × B) × (C × D) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Parallel blocks labeled by a strategy for each user in each constituent block. -/
def independentMAC (W : MACChannel A B Y) (R : MACChannel C D Z) :
    MACChannel (A × C) (B × D) (Y × Z) :=
  dmcPrecomp (independentDMC W R) blockInputEquiv

private theorem independentMAC_first_slice (W : MACChannel A B Y) (R : MACChannel C D Z)
    (b : B × D) :
    dmcPrecomp (independentMAC W R) (fun a => (a, b)) =
      independentDMC (dmcPrecomp W (fun a => (a, b.1))) (dmcPrecomp R (fun a => (a, b.2))) := rfl

private theorem independentMAC_second_slice (W : MACChannel A B Y) (R : MACChannel C D Z)
    (a : A × C) :
    dmcPrecomp (independentMAC W R) (fun b => (a, b)) =
      independentDMC (dmcPrecomp W (fun b => (a.1, b))) (dmcPrecomp R (fun b => (a.2, b))) := rfl

/-- The first private information of two independent blocks adds. -/
theorem independentMAC_firstPrivate (W : MACChannel A B Y) (R : MACChannel C D Z)
    (p : ProbDist U) (q : ProbDist V)
    (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) (q₁ : V → ProbDist C) (q₂ : V → ProbDist D) :
    firstPrivate (independentMAC W R) (p.prod q)
      (fun u => (p₁ u.1).prod (q₁ u.2)) (fun u => (p₂ u.1).prod (q₂ u.2)) =
      firstPrivate W p p₁ p₂ + firstPrivate R q q₁ q₂ := by
  unfold firstPrivate
  simp_rw [independentMAC_first_slice, independentDMC_mutualInfo]
  let F (u : U) (b : B) := mutualInfo ((dmcPrecomp W (fun a => (a, b))).joint (p₁ u))
  let G (v : V) (b : D) := mutualInfo ((dmcPrecomp R (fun a => (a, b))).joint (q₁ v))
  change (∑ z : U × V, (p.prod q).pmf z * ∑ b : B × D, ((p₂ z.1).prod (q₂ z.2)).pmf b *
    (F z.1 b.1 + G z.2 b.2)) =
    (∑ u, p.pmf u * ∑ b, (p₂ u).pmf b * F u b) + ∑ v, q.pmf v * ∑ b, (q₂ v).pmf b * G v b
  have h (z : U × V) := average_prod_add (p₂ z.1) (q₂ z.2) (F z.1) (G z.2)
  simp_rw [h]
  exact average_prod_add p q (fun u => ∑ b, (p₂ u).pmf b * F u b)
    (fun v => ∑ b, (q₂ v).pmf b * G v b)

/-- The second private information of two independent blocks adds. -/
theorem independentMAC_secondPrivate (W : MACChannel A B Y) (R : MACChannel C D Z)
    (p : ProbDist U) (q : ProbDist V)
    (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) (q₁ : V → ProbDist C) (q₂ : V → ProbDist D) :
    secondPrivate (independentMAC W R) (p.prod q)
      (fun u => (p₁ u.1).prod (q₁ u.2)) (fun u => (p₂ u.1).prod (q₂ u.2)) =
      secondPrivate W p p₁ p₂ + secondPrivate R q q₁ q₂ := by
  unfold secondPrivate
  simp_rw [independentMAC_second_slice, independentDMC_mutualInfo]
  let F (u : U) (b : A) := mutualInfo ((dmcPrecomp W (fun a => (b, a))).joint (p₂ u))
  let G (v : V) (b : C) := mutualInfo ((dmcPrecomp R (fun a => (b, a))).joint (q₂ v))
  change (∑ z : U × V, (p.prod q).pmf z * ∑ b : A × C, ((p₁ z.1).prod (q₁ z.2)).pmf b *
    (F z.1 b.1 + G z.2 b.2)) =
    (∑ u, p.pmf u * ∑ b, (p₁ u).pmf b * F u b) + ∑ v, q.pmf v * ∑ b, (q₁ v).pmf b * G v b
  have h (z : U × V) := average_prod_add (p₁ z.1) (q₁ z.2) (F z.1) (G z.2)
  simp_rw [h]
  exact average_prod_add p q (fun u => ∑ b, (p₁ u).pmf b * F u b)
    (fun v => ∑ b, (q₁ v).pmf b * G v b)

open Classical in
private theorem mixture_blockInputEquiv (p : ProbDist U) (q : ProbDist V)
    (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) (q₁ : V → ProbDist C) (q₂ : V → ProbDist D) :
    (macInputMixture (p.prod q) (fun u => (p₁ u.1).prod (q₁ u.2))
        (fun u => (p₂ u.1).prod (q₂ u.2))).map blockInputEquiv =
      (macInputMixture p p₁ p₂).prod (macInputMixture q q₁ q₂) := by
  unfold ProbDist.map
  congr 1
  funext z
  rw [Finset.sum_eq_single (blockInputEquiv.symm z)]
  · simp only [Equiv.apply_symm_apply, ite_true, ProbDist.prod, macInputMixture,
      Fintype.sum_prod_type]
    rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [blockInputEquiv, Equiv.symm_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change p.pmf u * q.pmf v * ((p₁ u).pmf a * (q₁ v).pmf c) *
      ((p₂ u).pmf b * (q₂ v).pmf d) = _
    ring
  · intro x _ hx
    have he : blockInputEquiv x ≠ z := fun h => hx (blockInputEquiv.eq_symm_apply.mpr h)
    simp [he]
  · simp

/-- The joint information also adds after independently sampling each block's common
auxiliary and the two conditional priors. -/
theorem independentMAC_jointInformation (W : MACChannel A B Y) (R : MACChannel C D Z)
    (p : ProbDist U) (q : ProbDist V)
    (p₁ : U → ProbDist A) (p₂ : U → ProbDist B) (q₁ : V → ProbDist C) (q₂ : V → ProbDist D) :
    mutualInfo ((independentMAC W R).joint
      (macInputMixture (p.prod q) (fun u => (p₁ u.1).prod (q₁ u.2))
        (fun u => (p₂ u.1).prod (q₂ u.2)))) =
      mutualInfo (W.joint (macInputMixture p p₁ p₂)) + mutualInfo (R.joint (macInputMixture q q₁ q₂)) := by
  unfold independentMAC
  rw [dmcPrecomp_mutualInfo_eq, mixture_blockInputEquiv, independentDMC_mutualInfo]

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  for decl in [``InfoTheory.Solutions.MacWithFeedbackSupport.independentMAC_firstPrivate,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.independentMAC_secondPrivate,
      ``InfoTheory.Solutions.MacWithFeedbackSupport.independentMAC_jointInformation] do
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"{decl} depends on non-standard axiom {ax}"
