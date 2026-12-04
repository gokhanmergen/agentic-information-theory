import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorCapacity

/-! A fully realizable pair of binary projections yields the same gap on any input alphabet. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.WiretapChannelCompoundSecrecy
open InfoTheory.Solutions.WiretapChannelCompoundSecrecy
  (pairCode selectorChannel selectorWitnessBounds)
open InfoTheory.Known.Certificates.WiretapChannelCompoundSecrecy (lkps_bddAbove)

namespace InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof

private def inputMap {A X X' : Type*} (f : X → X') : A × X → A × X' :=
  fun (a,x) => (a,f x)

private def jointInputMap {A X X' O : Type*} (f : X → X') : A × X × O → A × X' × O :=
  fun (a,x,o) => (a,f x,o)

private theorem map_channel_joint {A X X' O : Type*}
    [Fintype A] [Fintype X] [Fintype X'] [Fintype O]
    (f : X → X') (W : DMC X' O) (P : ProbDist (A × X)) (J : ProbDist (A × X × O))
    (h : ∀ t, J.pmf t = P.pmf (t.1,t.2.1) * W.trans (f t.2.1) t.2.2)
    (t : A × X' × O) :
    (J.map (jointInputMap f)).pmf t =
      (P.map (inputMap f)).pmf (t.1,t.2.1) * W.trans t.2.1 t.2.2 := by
  classical
  obtain ⟨a,x',o⟩ := t
  simp only [ProbDist.map,inputMap,jointInputMap,Fintype.sum_prod_type,Prod.mk.injEq,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : b = a ∧ f x = x'
  · rw [ite_eq_left hx, Finset.sum_eq_single o]
    · rw [ite_eq_left ⟨hx.1,hx.2,rfl⟩,h, hx.2]
    · intro p _ hp
      simp [hp]
    · simp
  · rw [ite_eq_right hx,zero_mul]
    exact Finset.sum_eq_zero fun p _ => by
      rw [ite_eq_right]
      exact fun hp => hx ⟨hp.1,hp.2.1⟩

private theorem map_channel_joint_cond {U V X X' O : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype X'] [Fintype O]
    (f : X → X') (W : DMC X' O) (P : ProbDist (U × V × X)) (J : ProbDist (U × V × X × O))
    (h : ∀ t, J.pmf t = P.pmf (t.1,t.2.1,t.2.2.1) * W.trans (f t.2.2.1) t.2.2.2)
    (t : U × V × X' × O) :
    (J.map (fun t => (t.1,t.2.1,f t.2.2.1,t.2.2.2))).pmf t =
      (P.map (fun t => (t.1,t.2.1,f t.2.2))).pmf (t.1,t.2.1,t.2.2.1) *
        W.trans t.2.2.1 t.2.2.2 := by
  classical
  obtain ⟨u,v,x',o⟩ := t
  simp only [ProbDist.map,Fintype.sum_prod_type,Prod.mk.injEq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : a = u ∧ b = v ∧ f x = x'
  · rw [ite_eq_left hx,Finset.sum_eq_single o]
    · rw [ite_eq_left ⟨hx.1,hx.2.1,hx.2.2,rfl⟩,h,hx.2.2]
    · intro p _ hp
      simp [hp]
    · simp
  · rw [ite_eq_right hx,zero_mul]
    exact Finset.sum_eq_zero fun p _ => by
      rw [ite_eq_right]
      exact fun hp => hx ⟨hp.1,hp.2.1,hp.2.2.1⟩

private def precompose {X X' Y Z : Type*} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    {kS : ℕ} (W : Fin kS → WiretapChannel X' Y Z) (f : X → X') :
    Fin kS → WiretapChannel X Y Z :=
  fun s => dmcPrecomp (W s) f

private noncomputable def blockValues {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {kS : ℕ} (W : Fin kS → WiretapChannel X Y Z) (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (kV : ℕ) (P : ProbDist (Fin kV × (Fin n → X)))
    (J : Fin kS → ProbDist (Fin kV × (Fin n → X) × (Fin n → Y × Z))),
    (∀ s t, (J s).pmf t = P.pmf (t.1,t.2.1) * ((W s).power n).trans t.2.1 t.2.2) ∧
    r = sInf {a : ℝ | ∃ s : Fin kS,
      a = mutualInfo ((J s).map (fun t => (t.1,fun i => (t.2.2 i).1)))} -
      sSup {b : ℝ | ∃ s : Fin kS,
        b = mutualInfo ((J s).map (fun t => (t.1,fun i => (t.2.2 i).2)))} }

private noncomputable def conditionedValues {X Y Z : Type*} [Fintype X] [Fintype Y]
    [Fintype Z] {kS : ℕ} (W : Fin kS → WiretapChannel X Y Z) : Set ℝ :=
  { r : ℝ | ∃ (kU kV : ℕ) (P : ProbDist (Fin kU × Fin kV × X))
    (J : Fin kS → ProbDist (Fin kU × Fin kV × X × (Y × Z))),
    (∀ s t, (J s).pmf t = P.pmf (t.1,t.2.1,t.2.2.1) * (W s).trans t.2.2.1 t.2.2.2) ∧
    r = sInf {a : ℝ | ∃ s : Fin kS,
      a = condMutualInfo ((J s).map (fun t => (t.2.1,t.2.2.2.1,t.1)))} -
      sSup {b : ℝ | ∃ s : Fin kS,
        b = condMutualInfo ((J s).map (fun t => (t.2.1,t.2.2.2.2,t.1)))} }

private theorem blockValues_subset {X X' Y Z : Type*} [Fintype X] [Fintype X']
    [Fintype Y] [Fintype Z] {kS : ℕ} (W : Fin kS → WiretapChannel X' Y Z)
    (f : X → X') (n : ℕ) :
    blockValues (precompose W f) n ⊆ blockValues W n := by
  let g : (Fin n → X) → (Fin n → X') := fun x i => f (x i)
  rintro r ⟨k,P,J,hJ,rfl⟩
  refine ⟨k,P.map (inputMap g),fun s => (J s).map (jointInputMap g),
    fun s t => map_channel_joint g ((W s).power n) P (J s) (hJ s) t,?_⟩
  simp only [map_comp_eq]
  rfl

private theorem conditionedValues_subset {X X' Y Z : Type*} [Fintype X] [Fintype X']
    [Fintype Y] [Fintype Z] {kS : ℕ} (W : Fin kS → WiretapChannel X' Y Z) (f : X → X') :
    conditionedValues (precompose W f) ⊆ conditionedValues W := by
  rintro r ⟨k,l,P,J,hJ,rfl⟩
  refine ⟨k,l,P.map (fun t => (t.1,t.2.1,f t.2.2)),
    fun s => (J s).map (fun t => (t.1,t.2.1,f t.2.2.1,t.2.2.2)),
    fun s t => map_channel_joint_cond f (W s) P (J s) (hJ s) t,?_⟩
  simp only [map_comp_eq]
  rfl

private theorem precompose_section {X X' Y Z : Type*} [Fintype X] [Fintype X']
    [Fintype Y] [Fintype Z] {kS : ℕ} (W : Fin kS → WiretapChannel X' Y Z)
    (f : X → X') (g : X' → X) (h : Function.RightInverse g f) :
    precompose (precompose W f) g = W := by
  funext s
  change dmcPrecomp (dmcPrecomp (W s) f) g = W s
  generalize W s = K
  cases K with
  | mk trans nonneg sum_one =>
    simp only [dmcPrecomp]
    congr 1
    funext x o
    rw [h x]

/-- If the two binary observations jointly realize all four patterns, the
arbitrary physical input labels do not affect any block objective or the
conditioned one-use objective. -/
theorem selector_precompose_values {X : Type*} [Fintype X] (f : X → Fin 4)
    (hf : Function.Surjective f) :
    let W := precompose selectorChannel f
    (∀ n, compoundWiretapRateN W n = compoundWiretapRateN selectorChannel n) ∧
      lkpsSingleLetterBound W = lkpsSingleLetterBound selectorChannel := by
  let g := Function.surjInv hf
  have hg := precompose_section selectorChannel f g (Function.rightInverse_surjInv hf)
  constructor
  · intro n
    change sSup (blockValues (precompose selectorChannel f) n) =
      sSup (blockValues selectorChannel n)
    apply congrArg sSup
    apply Set.Subset.antisymm (blockValues_subset selectorChannel f n)
    simpa only [hg] using blockValues_subset (precompose selectorChannel f) g n
  · change sSup (conditionedValues (precompose selectorChannel f)) =
      sSup (conditionedValues selectorChannel)
    apply congrArg sSup
    apply Set.Subset.antisymm (conditionedValues_subset selectorChannel f)
    simpa only [hg] using conditionedValues_subset (precompose selectorChannel f) g

/-- Bob observes a fresh fair index and the corresponding binary projection,
and Eve observes one projection in her fixed state. -/
noncomputable def projectedSelector {X : Type*} [Fintype X] (a b : X → Fin 2) :
    Fin 2 → WiretapChannel X (Fin 4) (Fin 2) :=
  precompose selectorChannel (fun x => pairCode (a x,b x))

/-- Arbitrary restrictions on the two possible input coordinates preserve
the upper bound of zero for the conditioned one-use expression. -/
theorem projected_selector_conditioned_le_zero {X : Type*} [Fintype X] (a b : X → Fin 2) :
    lkpsSingleLetterBound (projectedSelector a b) ≤ 0 := by
  change sSup (conditionedValues (precompose selectorChannel (fun x => pairCode (a x,b x)))) ≤ 0
  refine Real.sSup_le (fun r hr => ?_) le_rfl
  have hB : BddAbove (conditionedValues selectorChannel) := lkps_bddAbove (by decide) selectorChannel
  exact (le_csSup hB (conditionedValues_subset selectorChannel _ hr)).trans selectorWitnessBounds.1

/-- The capacity and the conditioned one-use rate are unchanged when the input
alphabet realizes every pair of projection values. -/
theorem projected_selector_values {X : Type*} [Fintype X] (a b : X → Fin 2)
    (h : Function.Surjective (fun x => (a x,b x))) :
    compoundSecrecyCapacity (projectedSelector a b) = (1:ℝ)/2 ∧
      lkpsSingleLetterBound (projectedSelector a b) = lkpsSingleLetterBound selectorChannel := by
  have hf : Function.Surjective (fun x => pairCode (a x,b x)) := pairCode.surjective.comp h
  obtain ⟨hblock,hcond⟩ := selector_precompose_values _ hf
  refine ⟨?_,hcond⟩
  rw [← selector_capacity_exact]
  unfold compoundSecrecyCapacity
  change sSup {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = compoundWiretapRateN
    (precompose selectorChannel (fun x => pairCode (a x,b x))) n / (n:ℝ)} = _
  simp only [hblock]

end InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof
