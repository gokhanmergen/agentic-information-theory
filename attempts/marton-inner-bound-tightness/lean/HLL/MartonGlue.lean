import InfoTheory.Bridge.MartonCoding
import HLL.Blocking

/-!
# Marton-side glue for the HLL disproof

For a two-receiver DMBC `W` and a single-letter law `P` of `(W_aux, U, V, X)` we name the seven
Marton quantities exactly as they occur in `InfoTheory.martonInnerBound` (and, verbatim, in the
frozen `MartonInnerBoundTightness.martonCommonInnerBound`), and define

* `martonSumRate W P` — the minimum of the two sum-rate constraints of `martonInnerBound`;
* `hllMarton W P` — Huang–Liu–Liu's functional (2),
  `min {I(W;Y₁), I(W;Y₂)} + I(U;Y₁|W) + I(V;Y₂|W) − I(U;V|W)` (in bits).

Main results (all fully proved, standard axioms only):
* `martonSumRate_eq_hllMarton` — the two agree (chain rule).
* `sum_le_of_mem_martonInnerBound`, `sum_le_of_mem_martonCommonInnerBound` — a uniform bound
  `martonSumRate W P ≤ c` over all finite-auxiliary laws bounds `R₁ + R₂` on Marton's region and
  `R₀ + R₁ + R₂` on the common-message Marton region (closures included).
* `exists_mem_martonInnerBound` — conversely, a law with `martonSumRate W P = S ≥ 0` gives a point
  of `martonInnerBound W` with `R₁ + R₂ = S`.
* `hllMarton_relabel` — invariance under bijective relabelling of all alphabets.
-/

open scoped BigOperators Topology

namespace InfoTheory.HLL

open InfoTheory InfoTheory.Bridge

/-! ### Entropy toolkit -/

section EntropyTools

variable {α β γ α' β' γ' : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype α']
  [Fintype β'] [Fintype γ']

theorem pd_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

theorem map_fst_eq (R : ProbDist (α × β)) : R.map Prod.fst = R.fst := by
  classical
  refine pd_ext fun a => ?_
  simp only [ProbDist.map, ProbDist.fst]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ h; simp [h]
  · simp

theorem map_snd_eq (R : ProbDist (α × β)) : R.map Prod.snd = R.snd := by
  classical
  refine pd_ext fun b => ?_
  simp only [ProbDist.map, ProbDist.snd]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
  · simp
  · intro b' _ h; simp [h]
  · simp

theorem map_id_eq' (P : ProbDist α) : P.map id = P := by
  classical
  refine pd_ext fun a => ?_
  simp only [ProbDist.map, id]
  rw [Finset.sum_ite_eq']
  simp

theorem map_equiv_pmf (P : ProbDist α) (e : α ≃ β) (b : β) :
    (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ hne
    have : e a ≠ b := fun h => hne (by rw [← h]; simp)
    simp [this]
  · simp

theorem map_equiv_symm_map (P : ProbDist β) (e : α ≃ β) : (P.map e.symm).map e = P := by
  rw [map_comp_eq]
  have : (⇑e ∘ ⇑e.symm) = id := by funext b; simp
  rw [this, map_id_eq']

/-- Entropy is invariant under injective relabelling. -/
theorem entropy_map_inj (f : α → β) (hf : Function.Injective f) (P : ProbDist α) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  classical
  have himg : ∀ a, (P.map f).pmf (f a) = P.pmf a := by
    intro a
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne
      simp [hf.ne hne]
    · simp
  have hout : ∀ b ∉ Finset.univ.image f, (P.map f).pmf b = 0 := by
    intro b hb
    simp only [ProbDist.map]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
    simp [hne]
  unfold shannonEntropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun b _ hb => by rw [hout b hb, negPLogP_zero])]
  rw [Finset.sum_image (fun a _ a' _ h => hf h)]
  simp only [himg]

/-- Mutual information is invariant under injective relabelling of both coordinates. -/
theorem mutualInfo_map_inj (K : ProbDist (α × β)) {f : α → α'} {g : β → β'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    mutualInfo (K.map (Prod.map f g)) = mutualInfo K := by
  unfold mutualInfo
  have h1 : (K.map (Prod.map f g)).fst = K.fst.map f := by
    rw [← map_fst_eq, ← map_fst_eq, map_comp_eq, map_comp_eq]; rfl
  have h2 : (K.map (Prod.map f g)).snd = K.snd.map g := by
    rw [← map_snd_eq, ← map_snd_eq, map_comp_eq, map_comp_eq]; rfl
  rw [h1, h2, entropy_map_inj f hf, entropy_map_inj g hg,
    entropy_map_inj _ (hf.prodMap hg)]

/-- Conditional mutual information is invariant under injective relabelling. -/
theorem condMutualInfo_map_inj (K : ProbDist (α × β × γ)) {f : α → α'} {g : β → β'}
    {h : γ → γ'} (hf : Function.Injective f) (hg : Function.Injective g)
    (hh : Function.Injective h) :
    condMutualInfo (K.map (Prod.map f (Prod.map g h))) = condMutualInfo K := by
  unfold condMutualInfo
  dsimp only
  have e1 : (K.map (Prod.map f (Prod.map g h))).map (fun t => (t.1, t.2.2)) =
      (K.map (fun t => (t.1, t.2.2))).map (Prod.map f h) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  have e2 : (K.map (Prod.map f (Prod.map g h))).map (fun t => (t.2.1, t.2.2)) =
      (K.map (fun t => (t.2.1, t.2.2))).map (Prod.map g h) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  have e3 : (K.map (Prod.map f (Prod.map g h))).map (fun t => t.2.2) =
      (K.map (fun t => t.2.2)).map h := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [e1, e2, e3, entropy_map_inj _ (hf.prodMap hh), entropy_map_inj _ (hg.prodMap hh),
    entropy_map_inj _ hh, entropy_map_inj _ (hf.prodMap (hg.prodMap hh))]

/-- `I(U;V|W)` written through entropies (with `P` a law of `(W, U, V)`). -/
theorem cmi_triple_eq (P : ProbDist (α × β × γ)) :
    condMutualInfo (P.map (fun t => (t.2.1, t.2.2, t.1))) =
      shannonEntropy (P.map (fun t => (t.1, t.2.1))) +
      shannonEntropy (P.map (fun t => (t.1, t.2.2))) -
      shannonEntropy P -
      shannonEntropy (P.map (fun t => t.1)) := by
  let eAll : (α × β × γ) ≃ (β × γ × α) :=
    { toFun := fun t => (t.2.1, t.2.2, t.1)
      invFun := fun t => (t.2.2, t.1, t.2.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 : (P.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.1, t.2.2)) =
      (P.map (fun t => (t.1, t.2.1))).map Prod.swap := by
    rw [map_comp_eq, map_comp_eq]; rfl
  have h2 : (P.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => (t.2.1, t.2.2)) =
      (P.map (fun t => (t.1, t.2.2))).map Prod.swap := by
    rw [map_comp_eq, map_comp_eq]; rfl
  have h3 : (P.map (fun t => (t.2.1, t.2.2, t.1))).map (fun t => t.2.2) =
      P.map (fun t => t.1) := by
    rw [map_comp_eq]; rfl
  have h4 : P.map (fun t => (t.2.1, t.2.2, t.1)) = P.map eAll := rfl
  unfold condMutualInfo; dsimp only
  rw [h1, h2, h3, h4, shannonEntropy_swap, shannonEntropy_swap, shannonEntropy_map_equiv eAll]

/-- Chain rule `I(W; Y) + I(U; Y | W) = I(W, U; Y)` (with `P` a law of `(W, U, Y)`). -/
theorem mi_chain_rule (P : ProbDist (α × β × γ)) :
    mutualInfo (P.map (fun t => (t.1, t.2.2))) +
      condMutualInfo (P.map (fun t => (t.2.1, t.2.2, t.1))) =
    mutualInfo (P.map (fun t => ((t.1, t.2.1), t.2.2))) := by
  rw [cmi_triple_eq]
  let e : (α × β × γ) ≃ ((α × β) × γ) :=
    { toFun := fun t => ((t.1, t.2.1), t.2.2)
      invFun := fun t => (t.1.1, t.1.2, t.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have h1 : (P.map (fun t => (t.1, t.2.2))).fst = P.map (fun t => t.1) := by
    rw [← map_fst_eq, map_comp_eq]; rfl
  have h2 : (P.map (fun t => (t.1, t.2.2))).snd = P.map (fun t => t.2.2) := by
    rw [← map_snd_eq, map_comp_eq]; rfl
  have h3 : (P.map (fun t => ((t.1, t.2.1), t.2.2))).fst = P.map (fun t => (t.1, t.2.1)) := by
    rw [← map_fst_eq, map_comp_eq]; rfl
  have h4 : (P.map (fun t => ((t.1, t.2.1), t.2.2))).snd = P.map (fun t => t.2.2) := by
    rw [← map_snd_eq, map_comp_eq]; rfl
  have h5 : P.map (fun t => ((t.1, t.2.1), t.2.2)) = P.map e := rfl
  unfold mutualInfo
  rw [h1, h2, h3, h4, h5, shannonEntropy_map_equiv e]
  ring

end EntropyTools

/-! ### The Marton quantities and functionals -/

section MartonQuantities

variable {A B C X Y₁ Y₂ : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype X]
  [Fintype Y₁] [Fintype Y₂]

/-- `I(W, U; Y₁)`. -/
noncomputable def iWU₁ (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) : ℝ :=
  mutualInfo ((martonJoint W P).map (fun z => ((z.1.1, z.1.2.1), z.2.1)))

/-- `I(W, V; Y₂)`. -/
noncomputable def iWV₂ (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) : ℝ :=
  mutualInfo ((martonJoint W P).map (fun z => ((z.1.1, z.1.2.2.1), z.2.2)))

/-- `I(U; Y₁ | W)`. -/
noncomputable def iU₁W (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) : ℝ :=
  condMutualInfo ((martonJoint W P).map (fun z => (z.1.2.1, z.2.1, z.1.1)))

/-- `I(V; Y₂ | W)`. -/
noncomputable def iV₂W (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) : ℝ :=
  condMutualInfo ((martonJoint W P).map (fun z => (z.1.2.2.1, z.2.2, z.1.1)))

/-- `I(U; V | W)`. -/
noncomputable def iUVW (P : ProbDist (A × B × C × X)) : ℝ :=
  condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1)))

/-- `I(W; Y₁)`. -/
noncomputable def iW₁ (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) : ℝ :=
  mutualInfo ((martonJoint W P).map (fun z => (z.1.1, z.2.1)))

/-- `I(W; Y₂)`. -/
noncomputable def iW₂ (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) : ℝ :=
  mutualInfo ((martonJoint W P).map (fun z => (z.1.1, z.2.2)))

/-- Marton's sum-rate functional: the smaller of the two sum-rate constraints of
    `martonInnerBound` (equivalently of the frozen `martonCommonInnerBound`). -/
noncomputable def martonSumRate (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) :
    ℝ :=
  min (iWU₁ W P + iV₂W W P - iUVW P) (iU₁W W P + iWV₂ W P - iUVW P)

/-- **Huang–Liu–Liu's functional (2)** (in bits):
    `M_W(P) = min {I(W;Y₁), I(W;Y₂)} + I(U;Y₁|W) + I(V;Y₂|W) − I(U;V|W)`. -/
noncomputable def hllMarton (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) : ℝ :=
  min (iW₁ W P) (iW₂ W P) + iU₁W W P + iV₂W W P - iUVW P

theorem iW₁_add_iU₁W (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) :
    iW₁ W P + iU₁W W P = iWU₁ W P := by
  have h := mi_chain_rule ((martonJoint W P).map (fun z => (z.1.1, z.1.2.1, z.2.1)))
  simpa [iW₁, iU₁W, iWU₁, map_comp_eq, Function.comp_def] using h

theorem iW₂_add_iV₂W (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X)) :
    iW₂ W P + iV₂W W P = iWV₂ W P := by
  have h := mi_chain_rule ((martonJoint W P).map (fun z => (z.1.1, z.1.2.2.1, z.2.2)))
  simpa [iW₂, iV₂W, iWV₂, map_comp_eq, Function.comp_def] using h

theorem martonSumRate_eq_hllMarton (W : BroadcastChannel X Y₁ Y₂)
    (P : ProbDist (A × B × C × X)) : martonSumRate W P = hllMarton W P := by
  unfold martonSumRate hllMarton
  rw [← iW₁_add_iU₁W, ← iW₂_add_iV₂W]
  rcases le_total (iW₁ W P) (iW₂ W P) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

end MartonQuantities

/-! ### Marton regions versus the sum-rate functional -/

section Regions

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- A uniform bound on the sum-rate functional bounds `R₁ + R₂` on `martonInnerBound W`. -/
theorem sum_le_of_mem_martonInnerBound (W : BroadcastChannel X Y₁ Y₂) {c : ℝ}
    (H : ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
      martonSumRate W P ≤ c) :
    ∀ r ∈ martonInnerBound W, r.1 + r.2 ≤ c := by
  have hcl : IsClosed {r : ℝ × ℝ | r.1 + r.2 ≤ c} :=
    isClosed_le (by fun_prop) continuous_const
  intro r hr
  refine closure_minimal ?_ hcl hr
  rintro ⟨R₁, R₂⟩ ⟨_, _, kW, kU, kV, P, _, _, h3, h4⟩
  exact le_trans (le_min h3 h4) (H kW kU kV P)

/-- A uniform bound on the sum-rate functional bounds `R₀ + R₁ + R₂` on the frozen
    common-message Marton region. -/
theorem sum_le_of_mem_martonCommonInnerBound (W : BroadcastChannel X Y₁ Y₂) {c : ℝ}
    (H : ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
      martonSumRate W P ≤ c) :
    ∀ r ∈ InfoTheory.Problems.MartonInnerBoundTightness.martonCommonInnerBound W,
      r.1 + r.2.1 + r.2.2 ≤ c := by
  have hcl : IsClosed {r : ℝ × ℝ × ℝ | r.1 + r.2.1 + r.2.2 ≤ c} :=
    isClosed_le (by fun_prop) continuous_const
  intro r hr
  refine closure_minimal ?_ hcl hr
  rintro ⟨R₀, R₁, R₂⟩ ⟨_, _, _, k₀, k₁, k₂, P, _, _, h3, h4, _⟩
  exact le_trans (le_min h3 h4) (H k₀ k₁ k₂ P)

/-- A law with nonnegative sum-rate functional `S` yields a point of `martonInnerBound W` with
    `R₁ + R₂ = S`. -/
theorem exists_mem_martonInnerBound (W : BroadcastChannel X Y₁ Y₂) {kW kU kV : ℕ}
    (P : ProbDist (Fin kW × Fin kU × Fin kV × X)) (hS : 0 ≤ martonSumRate W P) :
    ∃ r ∈ martonInnerBound W, r.1 + r.2 = martonSumRate W P := by
  set S := martonSumRate W P with hS_def
  have ha : 0 ≤ iWU₁ W P := mutualInfo_nonneg _
  have hW2 : 0 ≤ iW₂ W P := mutualInfo_nonneg _
  have hc : 0 ≤ iUVW P := condMutualInfo_nonneg _
  have hV : 0 ≤ iV₂W W P := condMutualInfo_nonneg _
  have hchain := iW₂_add_iV₂W W P
  have hS1 : S ≤ iWU₁ W P + iV₂W W P - iUVW P := min_le_left _ _
  have hS2 : S ≤ iU₁W W P + iWV₂ W P - iUVW P := min_le_right _ _
  refine ⟨(min (iWU₁ W P) S, S - min (iWU₁ W P) S), subset_closure ?_, by ring⟩
  refine ⟨le_min ha hS, by linarith [min_le_right (iWU₁ W P) S], kW, kU, kV, P, ?_⟩
  show min (iWU₁ W P) S ≤ iWU₁ W P ∧ S - min (iWU₁ W P) S ≤ iWV₂ W P ∧
    min (iWU₁ W P) S + (S - min (iWU₁ W P) S) ≤ iWU₁ W P + iV₂W W P - iUVW P ∧
    min (iWU₁ W P) S + (S - min (iWU₁ W P) S) ≤ iU₁W W P + iWV₂ W P - iUVW P
  refine ⟨min_le_left _ _, ?_, by linarith, by linarith⟩
  rcases le_total (iWU₁ W P) S with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

end Regions

/-! ### Relabelling invariance -/

section Relabel

variable {A B C X Y₁ Y₂ A' B' C' X' Y₁' Y₂' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype A'] [Fintype B'] [Fintype C'] [Fintype X']
  [Fintype Y₁'] [Fintype Y₂']

theorem bcRelabel_refl (W : BroadcastChannel X Y₁ Y₂) :
    bcRelabel W (Equiv.refl X) (Equiv.refl Y₁) (Equiv.refl Y₂) = W := rfl

/-- The law relabelling `(a, b, c, x) ↦ (fA a, fB b, fC c, eX x)`. -/
def lawEquiv (fA : A ≃ A') (fB : B ≃ B') (fC : C ≃ C') (eX : X ≃ X') :
    (A × B × C × X) ≃ (A' × B' × C' × X') :=
  fA.prodCongr (fB.prodCongr (fC.prodCongr eX))

theorem martonJoint_relabel (W : BroadcastChannel X Y₁ Y₂) (eX : X ≃ X') (e₁ : Y₁ ≃ Y₁')
    (e₂ : Y₂ ≃ Y₂') (fA : A ≃ A') (fB : B ≃ B') (fC : C ≃ C') (P : ProbDist (A × B × C × X)) :
    martonJoint (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) =
      (martonJoint W P).map ((lawEquiv fA fB fC eX).prodCongr (e₁.prodCongr e₂)) := by
  refine pd_ext fun z => ?_
  rw [map_equiv_pmf (martonJoint W P)]
  simp only [martonJoint]
  rw [map_equiv_pmf P]
  rfl

variable (W : BroadcastChannel X Y₁ Y₂) (eX : X ≃ X') (e₁ : Y₁ ≃ Y₁') (e₂ : Y₂ ≃ Y₂')
  (fA : A ≃ A') (fB : B ≃ B') (fC : C ≃ C') (P : ProbDist (A × B × C × X))

theorem iWU₁_relabel :
    iWU₁ (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) = iWU₁ W P := by
  unfold iWU₁
  rw [martonJoint_relabel]
  have : ((martonJoint W P).map ((lawEquiv fA fB fC eX).prodCongr (e₁.prodCongr e₂))).map
      (fun z => ((z.1.1, z.1.2.1), z.2.1)) =
      ((martonJoint W P).map (fun z => ((z.1.1, z.1.2.1), z.2.1))).map
        (Prod.map (Prod.map fA fB) e₁) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [this, mutualInfo_map_inj _ (fA.injective.prodMap fB.injective) e₁.injective]

theorem iWV₂_relabel :
    iWV₂ (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) = iWV₂ W P := by
  unfold iWV₂
  rw [martonJoint_relabel]
  have : ((martonJoint W P).map ((lawEquiv fA fB fC eX).prodCongr (e₁.prodCongr e₂))).map
      (fun z => ((z.1.1, z.1.2.2.1), z.2.2)) =
      ((martonJoint W P).map (fun z => ((z.1.1, z.1.2.2.1), z.2.2))).map
        (Prod.map (Prod.map fA fC) e₂) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [this, mutualInfo_map_inj _ (fA.injective.prodMap fC.injective) e₂.injective]

theorem iW₁_relabel :
    iW₁ (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) = iW₁ W P := by
  unfold iW₁
  rw [martonJoint_relabel]
  have : ((martonJoint W P).map ((lawEquiv fA fB fC eX).prodCongr (e₁.prodCongr e₂))).map
      (fun z => (z.1.1, z.2.1)) =
      ((martonJoint W P).map (fun z => (z.1.1, z.2.1))).map (Prod.map fA e₁) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [this, mutualInfo_map_inj _ fA.injective e₁.injective]

theorem iW₂_relabel :
    iW₂ (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) = iW₂ W P := by
  unfold iW₂
  rw [martonJoint_relabel]
  have : ((martonJoint W P).map ((lawEquiv fA fB fC eX).prodCongr (e₁.prodCongr e₂))).map
      (fun z => (z.1.1, z.2.2)) =
      ((martonJoint W P).map (fun z => (z.1.1, z.2.2))).map (Prod.map fA e₂) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [this, mutualInfo_map_inj _ fA.injective e₂.injective]

theorem iU₁W_relabel :
    iU₁W (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) = iU₁W W P := by
  unfold iU₁W
  rw [martonJoint_relabel]
  have : ((martonJoint W P).map ((lawEquiv fA fB fC eX).prodCongr (e₁.prodCongr e₂))).map
      (fun z => (z.1.2.1, z.2.1, z.1.1)) =
      ((martonJoint W P).map (fun z => (z.1.2.1, z.2.1, z.1.1))).map
        (Prod.map fB (Prod.map e₁ fA)) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [this, condMutualInfo_map_inj _ fB.injective e₁.injective fA.injective]

theorem iV₂W_relabel :
    iV₂W (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) = iV₂W W P := by
  unfold iV₂W
  rw [martonJoint_relabel]
  have : ((martonJoint W P).map ((lawEquiv fA fB fC eX).prodCongr (e₁.prodCongr e₂))).map
      (fun z => (z.1.2.2.1, z.2.2, z.1.1)) =
      ((martonJoint W P).map (fun z => (z.1.2.2.1, z.2.2, z.1.1))).map
        (Prod.map fC (Prod.map e₂ fA)) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [this, condMutualInfo_map_inj _ fC.injective e₂.injective fA.injective]

theorem iUVW_relabel : iUVW (P.map (lawEquiv fA fB fC eX)) = iUVW P := by
  unfold iUVW
  have : (P.map (lawEquiv fA fB fC eX)).map (fun t => (t.2.1, t.2.2.1, t.1)) =
      (P.map (fun t => (t.2.1, t.2.2.1, t.1))).map (Prod.map fB (Prod.map fC fA)) := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [this, condMutualInfo_map_inj _ fB.injective fC.injective fA.injective]

theorem martonSumRate_relabel :
    martonSumRate (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) = martonSumRate W P := by
  unfold martonSumRate
  rw [iWU₁_relabel, iWV₂_relabel, iU₁W_relabel, iV₂W_relabel, iUVW_relabel]

theorem hllMarton_relabel :
    hllMarton (bcRelabel W eX e₁ e₂) (P.map (lawEquiv fA fB fC eX)) = hllMarton W P := by
  unfold hllMarton
  rw [iW₁_relabel, iW₂_relabel, iU₁W_relabel, iV₂W_relabel, iUVW_relabel]

end Relabel

end InfoTheory.HLL
