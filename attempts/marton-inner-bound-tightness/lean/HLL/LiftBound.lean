import HLL.Lifting

/-!
# The lifting lower bound (HLL (51)–(52)), assembled

`hllMarton_lift_ge`: for every finite base DMBC `T` on `Fin d`, weights `λ, δ`, shaping map `ι`,
label count `N ≥ 1` and law `P` for `T^{⊗2}`,

  `λ² (min{I(W;Y²), I(W;Z²)} + I(U;Y²|W) + I(V;Z²|W)) + log₂ N · liftCredit δ ι P − I(U;V|W)`
  `≤ hllMarton (bcPow (mixtureBC T λ δ ι) 2) (liftLaw P)`,

where `liftCredit δ ι P = Σ_ℓ Σ_a P(a) Σ_i δ_i [x_ℓ(a) = ι i]` is the expected number of exposed
labels per selector draw. All quantities are the Core ones (bits).
-/

open scoped BigOperators

namespace InfoTheory.HLL

open InfoTheory InfoTheory.Bridge

variable {d S N : ℕ} {Y Z A B C : Type} [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq Y] [DecidableEq Z]

/-- Expected number of exposed labels: `Σ_ℓ Σ_i δ_i P(X_ℓ = ι i)`. -/
noncomputable def liftCredit (δ : Fin S → ℝ) (ι : Fin S → Fin d)
    (P : ProbDist (A × B × C × (Fin 2 → Fin d))) : ℝ :=
  ∑ ℓ : Fin 2, ∑ a, P.pmf a * ∑ i, δ i * (if a.2.2.2 ℓ = ι i then 1 else 0)

/-- The common auxiliary `W̃ = (W, K)` on the selector-free probability space. -/
def lfW (ω : ((A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))) × (Fin 2 → Fin N)) :
    A × (Fin 2 → Fin N) :=
  (ω.1.1.1, ω.2)

/-- The two-letter outputs for selector pair `s`. -/
def lfOut (ι : Fin S → Fin d)
    (ω : ((A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))) × (Fin 2 → Fin N))
    (s : Fin 2 → Option (Fin S)) : (Fin 2 → MixOut Y S N) × (Fin 2 → MixOut Z S N) :=
  powOut (mixOut ι) 2 (fun ℓ => (ω.1.1.2.2.2 ℓ, ω.2 ℓ)) ω.1.2 s

/-- Activity pattern of selector pair `s` on the base inputs. -/
def lfAct (ι : Fin S → Fin d) (s : Fin 2 → Option (Fin S))
    (j : (A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))) : Fin 2 → Bool :=
  fun ℓ => act ι (s ℓ) (j.1.2.2.2 ℓ)

theorem lfOut_sel_fst (ι : Fin S → Fin d)
    (ω : ((A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))) × (Fin 2 → Fin N))
    (s : Fin 2 → Option (Fin S)) :
    (fun y : Fin 2 → MixOut Y S N => fun ℓ => selOf (y ℓ)) (lfOut ι ω s).1 = s := by
  funext ℓ
  exact selOf_mixOut_fst ι _ _ (s ℓ)

theorem lfOut_sel_snd (ι : Fin S → Fin d)
    (ω : ((A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))) × (Fin 2 → Fin N))
    (s : Fin 2 → Option (Fin S)) :
    (fun y : Fin 2 → MixOut Z S N => fun ℓ => selOf (y ℓ)) (lfOut ι ω s).2 = s := by
  funext ℓ
  exact selOf_mixOut_snd ι _ _ (s ℓ)

theorem lfOut_lab_fst (ι : Fin S → Fin d)
    (ω : ((A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))) × (Fin 2 → Fin N))
    (s : Fin 2 → Option (Fin S)) :
    (fun y : Fin 2 → MixOut Y S N => fun ℓ => labOf (y ℓ)) (lfOut ι ω s).1 =
      mask (lfAct ι s ω.1) ω.2 := by
  funext ℓ
  exact labOf_mixOut_fst ι _ _ (s ℓ)

theorem lfOut_lab_snd (ι : Fin S → Fin d)
    (ω : ((A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))) × (Fin 2 → Fin N))
    (s : Fin 2 → Option (Fin S)) :
    (fun y : Fin 2 → MixOut Z S N => fun ℓ => labOf (y ℓ)) (lfOut ι ω s).2 =
      mask (lfAct ι s ω.1) ω.2 := by
  funext ℓ
  exact labOf_mixOut_snd ι _ _ (s ℓ)

/-- Per-selector label credit for an output that exposes the labels `mask (lfAct ι s j) K`. -/
theorem lf_credit_le [NeZero N] (ι : Fin S → Fin d)
    (J : ProbDist ((A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))))
    {O : Type*} [Fintype O]
    (out : ((A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z))) × (Fin 2 → Fin N) → O)
    (lab : O → Fin 2 → Option (Fin N))
    (s : Fin 2 → Option (Fin S))
    (hlab : ∀ ω, lab (out ω) = mask (lfAct ι s ω.1) ω.2) :
    log2 N * ∑ j, J.pmf j * cnt (lfAct ι s j) ≤
      mutualInfo ((J.prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map
        (fun ω => (lfW ω, out ω))) := by
  have h1 : mutualInfo ((J.prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map
      (fun ω => ((lfW ω).2, lab (out ω)))) ≤
      mutualInfo ((J.prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map
        (fun ω => (lfW ω, out ω))) :=
    lf_mi_map_le _ lfW out Prod.snd lab
  have hfun : (J.prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map
      (fun ω => ((lfW ω).2, lab (out ω))) =
      (J.prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map
        (fun ω => (ω.2, mask (lfAct ι s ω.1) ω.2)) := by
    congr 1
    funext ω
    rw [hlab]
    rfl
  have h2 : (J.prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map
      (fun ω => (ω.2, mask (lfAct ι s ω.1) ω.2)) =
      ((J.map (lfAct ι s)).prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map
        (fun q => (q.2, mask q.1 q.2)) :=
    lf_prod_map_left J ProbDist.uniform (lfAct ι s) (fun e k => (k, mask e k))
  have h3 : log2 N * ∑ e, (J.map (lfAct ι s)).pmf e * cnt e ≤
      mutualInfo (((J.map (lfAct ι s)).prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map
        (fun q => (q.2, mask q.1 q.2))) :=
    lf_label_credit (J.map (lfAct ι s))
  have h4 : ∑ e, (J.map (lfAct ι s)).pmf e * cnt e = ∑ j, J.pmf j * cnt (lfAct ι s j) :=
    lf_sum_map_mul J (lfAct ι s) cnt
  rw [h4, ← h2, ← hfun] at h3
  exact h3.trans h1

/-- Averaging a letterwise function over the i.i.d. selector pair. -/
theorem lf_credit_avg (sel : ProbDist (Option (Fin S))) (g : Fin 2 → Option (Fin S) → ℝ) :
    ∑ s, (iidDist sel 2).pmf s * ∑ ℓ, g ℓ (s ℓ) = ∑ ℓ, ∑ σ, sel.pmf σ * g ℓ σ := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ => iidDist_sum_coord sel (g ℓ) ℓ

theorem lf_sel_act (lam : ℝ) (δ : Fin S → ℝ) (ι : Fin S → Fin d) (hlam : 0 ≤ lam)
    (hδ : ∀ i, 0 ≤ δ i) (hsum : lam + ∑ i, δ i = 1) (x : Fin d) :
    ∑ σ, (selDist lam δ hlam hδ hsum).pmf σ * (if act ι σ x then (1 : ℝ) else 0) =
      ∑ i, δ i * (if x = ι i then 1 else 0) := by
  rw [Fintype.sum_option]
  simp [selDist, act]

/-- The total label credit, averaged over selector pairs. -/
theorem lf_credit_total (T : BroadcastChannel (Fin d) Y Z) (lam : ℝ) (δ : Fin S → ℝ)
    (ι : Fin S → Fin d) (hlam : 0 ≤ lam) (hδ : ∀ i, 0 ≤ δ i) (hsum : lam + ∑ i, δ i = 1)
    (P : ProbDist (A × B × C × (Fin 2 → Fin d))) (L : ℝ) :
    ∑ s, (iidDist (selDist lam δ hlam hδ hsum) 2).pmf s *
        (L * ∑ j, (martonJoint (bcPow T 2) P).pmf j * cnt (lfAct ι s j)) =
      L * liftCredit δ ι P := by
  set sel := selDist lam δ hlam hδ hsum
  set J := martonJoint (bcPow T 2) P
  have e1 : ∀ s, (iidDist sel 2).pmf s * (L * ∑ j, J.pmf j * cnt (lfAct ι s j)) =
      L * ∑ j, J.pmf j * ((iidDist sel 2).pmf s * cnt (lfAct ι s j)) := by
    intro s
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl fun s _ => e1 s, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have e2 : ∀ j : (A × B × C × (Fin 2 → Fin d)) × ((Fin 2 → Y) × (Fin 2 → Z)),
      ∑ s, J.pmf j * ((iidDist sel 2).pmf s * cnt (lfAct ι s j)) =
        J.pmf j * ∑ ℓ, ∑ i, δ i * (if j.1.2.2.2 ℓ = ι i then 1 else 0) := by
    intro j
    rw [← Finset.mul_sum]
    congr 1
    have h := lf_credit_avg sel (fun ℓ σ => if act ι σ (j.1.2.2.2 ℓ) then (1 : ℝ) else 0)
    refine h.trans ?_
    exact Finset.sum_congr rfl fun ℓ _ => lf_sel_act lam δ ι hlam hδ hsum (j.1.2.2.2 ℓ)
  rw [Finset.sum_congr rfl fun j _ => e2 j]
  rw [lf_martonJoint_sum (bcPow T 2) P
    (fun a => ∑ ℓ, ∑ i, δ i * (if a.2.2.2 ℓ = ι i then 1 else 0))]
  unfold liftCredit
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ### The lifting bound, quantity by quantity -/

section Main

variable [NeZero N] (T : BroadcastChannel (Fin d) Y Z) (lam : ℝ) (δ : Fin S → ℝ)
  (ι : Fin S → Fin d) (hlam : 0 ≤ lam) (hδ : ∀ i, 0 ≤ δ i) (hsum : lam + ∑ i, δ i = 1)
  (P : ProbDist (A × B × C × (Fin 2 → Fin d)))

/-- The selector-free probability space `martonJoint (T^{⊗2}) P ⊗ Unif(K)`. -/
noncomputable abbrev lfOmega : ProbDist (((A × B × C × (Fin 2 → Fin d)) ×
    ((Fin 2 → Y) × (Fin 2 → Z))) × (Fin 2 → Fin N)) :=
  (martonJoint (bcPow T 2) P).prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))

theorem lf_pi0 : (iidDist (selDist lam δ hlam hδ hsum) 2).pmf (fun _ => none) = lam ^ 2 := by
  simp [iidDist, Fin.prod_univ_two, selDist, sq]

theorem lf_cr0 (L : ℝ) :
    L * ∑ j, (martonJoint (bcPow T 2) P).pmf j * cnt (lfAct ι (fun _ => none) j) = 0 := by
  simp [cnt, lfAct, act]

theorem lf_avg_ge0 {σ : Type*} [Fintype σ] [DecidableEq σ] (π : ProbDist σ) (s0 : σ)
    (m : σ → ℝ) (base : ℝ) (h0 : m s0 = base) (hm : ∀ s, 0 ≤ m s) :
    π.pmf s0 * base ≤ ∑ s, π.pmf s * m s := by
  have h := lf_avg_ge π s0 m (fun _ => 0) base h0 rfl hm
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
  exact h

theorem lift_joint_eq' :
    martonJoint (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      ((lfOmega (N := N) T P).prod (iidDist (selDist lam δ hlam hδ hsum) 2)).map
        (fun p => (liftG (p.1.1.1, p.1.2),
          powOut (mixOut ι) 2 (fun ℓ => (p.1.1.1.2.2.2 ℓ, p.1.2 ℓ)) p.1.1.2 p.2)) :=
  liftJoint_eq T lam δ ι hlam hδ hsum P

set_option maxHeartbeats 1000000 in
theorem lift_W1_split :
    iW₁ (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      ∑ s, (iidDist (selDist lam δ hlam hδ hsum) 2).pmf s *
        mutualInfo ((lfOmega (N := N) T P).map (fun ω => (lfW ω, (lfOut ι ω s).1))) := by
  have h : iW₁ (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      mutualInfo (((lfOmega (N := N) T P).prod (iidDist (selDist lam δ hlam hδ hsum) 2)).map
        (fun p => (lfW p.1, (lfOut ι p.1 p.2).1))) := by
    unfold iW₁; rw [lift_joint_eq', map_comp_eq]; rfl
  rw [h]
  exact lf_mi_selector (lfOmega (N := N) T P) (iidDist (selDist lam δ hlam hδ hsum) 2) lfW (fun ω s => (lfOut ι ω s).1) (fun y ℓ => selOf (y ℓ))
    (lfOut_sel_fst ι)

set_option maxHeartbeats 1000000 in
theorem lift_W2_split :
    iW₂ (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      ∑ s, (iidDist (selDist lam δ hlam hδ hsum) 2).pmf s *
        mutualInfo ((lfOmega (N := N) T P).map (fun ω => (lfW ω, (lfOut ι ω s).2))) := by
  have h : iW₂ (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      mutualInfo (((lfOmega (N := N) T P).prod (iidDist (selDist lam δ hlam hδ hsum) 2)).map
        (fun p => (lfW p.1, (lfOut ι p.1 p.2).2))) := by
    unfold iW₂; rw [lift_joint_eq', map_comp_eq]; rfl
  rw [h]
  exact lf_mi_selector (lfOmega (N := N) T P) (iidDist (selDist lam δ hlam hδ hsum) 2) lfW (fun ω s => (lfOut ι ω s).2) (fun y ℓ => selOf (y ℓ))
    (lfOut_sel_snd ι)

set_option maxHeartbeats 1000000 in
theorem lift_U_split :
    iU₁W (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      ∑ s, (iidDist (selDist lam δ hlam hδ hsum) 2).pmf s *
        condMutualInfo ((lfOmega (N := N) T P).map
          (fun ω => (ω.1.1.2.1, (lfOut ι ω s).1, lfW ω))) := by
  have h : iU₁W (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      condMutualInfo (((lfOmega (N := N) T P).prod (iidDist (selDist lam δ hlam hδ hsum) 2)).map
        (fun p => (p.1.1.1.2.1, (lfOut ι p.1 p.2).1, lfW p.1))) := by
    unfold iU₁W; rw [lift_joint_eq', map_comp_eq]; rfl
  rw [h]
  exact lf_cmi_selector (lfOmega (N := N) T P) (iidDist (selDist lam δ hlam hδ hsum) 2) (fun ω => ω.1.1.2.1) (fun ω s => (lfOut ι ω s).1) lfW
    (fun y ℓ => selOf (y ℓ)) (lfOut_sel_fst ι)

set_option maxHeartbeats 1000000 in
theorem lift_V_split :
    iV₂W (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      ∑ s, (iidDist (selDist lam δ hlam hδ hsum) 2).pmf s *
        condMutualInfo ((lfOmega (N := N) T P).map
          (fun ω => (ω.1.1.2.2.1, (lfOut ι ω s).2, lfW ω))) := by
  have h : iV₂W (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      condMutualInfo (((lfOmega (N := N) T P).prod (iidDist (selDist lam δ hlam hδ hsum) 2)).map
        (fun p => (p.1.1.1.2.2.1, (lfOut ι p.1 p.2).2, lfW p.1))) := by
    unfold iV₂W; rw [lift_joint_eq', map_comp_eq]; rfl
  rw [h]
  exact lf_cmi_selector (lfOmega (N := N) T P) (iidDist (selDist lam δ hlam hδ hsum) 2) (fun ω => ω.1.1.2.2.1) (fun ω s => (lfOut ι ω s).2) lfW
    (fun y ℓ => selOf (y ℓ)) (lfOut_sel_snd ι)

theorem lift_UVW_eq : iUVW (liftLaw (N := N) P) = iUVW P := by
  unfold iUVW liftLaw
  rw [map_comp_eq]
  exact lf_cmi_indep P _ (fun a => a.2.1) (fun a => a.2.2.1) (fun a => a.1)

set_option maxHeartbeats 1000000 in
theorem lift_W1_base :
    mutualInfo ((lfOmega (N := N) T P).map (fun ω => (lfW ω, (lfOut ι ω (fun _ => none)).1))) =
      iW₁ (bcPow T 2) P := by
  have hinj : Function.Injective (fun (y : Fin 2 → Y) ℓ => (Sum.inl (y ℓ) : MixOut Y S N)) :=
    fun y y' h => funext fun ℓ => Sum.inl_injective (congrFun h ℓ)
  have h : (lfOmega (N := N) T P).map (fun ω => (lfW ω, (lfOut ι ω (fun _ => none)).1)) =
      ((lfOmega (N := N) T P).map (fun ω => ((ω.1.1.1, ω.2), ω.1.2.1))).map
        (Prod.map id (fun (y : Fin 2 → Y) ℓ => (Sum.inl (y ℓ) : MixOut Y S N))) := by
    rw [map_comp_eq]; rfl
  rw [h, mutualInfo_map_inj _ Function.injective_id hinj]
  exact lf_mi_indep (martonJoint (bcPow T 2) P) (ProbDist.uniform : ProbDist (Fin 2 → Fin N)) (fun j => j.1.1) (fun j => j.2.1)

set_option maxHeartbeats 1000000 in
theorem lift_W2_base :
    mutualInfo ((lfOmega (N := N) T P).map (fun ω => (lfW ω, (lfOut ι ω (fun _ => none)).2))) =
      iW₂ (bcPow T 2) P := by
  have hinj : Function.Injective (fun (z : Fin 2 → Z) ℓ => (Sum.inl (z ℓ) : MixOut Z S N)) :=
    fun z z' h => funext fun ℓ => Sum.inl_injective (congrFun h ℓ)
  have h : (lfOmega (N := N) T P).map (fun ω => (lfW ω, (lfOut ι ω (fun _ => none)).2)) =
      ((lfOmega (N := N) T P).map (fun ω => ((ω.1.1.1, ω.2), ω.1.2.2))).map
        (Prod.map id (fun (z : Fin 2 → Z) ℓ => (Sum.inl (z ℓ) : MixOut Z S N))) := by
    rw [map_comp_eq]; rfl
  rw [h, mutualInfo_map_inj _ Function.injective_id hinj]
  exact lf_mi_indep (martonJoint (bcPow T 2) P) (ProbDist.uniform : ProbDist (Fin 2 → Fin N)) (fun j => j.1.1) (fun j => j.2.2)

set_option maxHeartbeats 1000000 in
theorem lift_U_base :
    condMutualInfo ((lfOmega (N := N) T P).map
      (fun ω => (ω.1.1.2.1, (lfOut ι ω (fun _ => none)).1, lfW ω))) = iU₁W (bcPow T 2) P := by
  have hinj : Function.Injective (fun (y : Fin 2 → Y) ℓ => (Sum.inl (y ℓ) : MixOut Y S N)) :=
    fun y y' h => funext fun ℓ => Sum.inl_injective (congrFun h ℓ)
  have h : (lfOmega (N := N) T P).map
      (fun ω => (ω.1.1.2.1, (lfOut ι ω (fun _ => none)).1, lfW ω)) =
      ((lfOmega (N := N) T P).map (fun ω => (ω.1.1.2.1, ω.1.2.1, (ω.1.1.1, ω.2)))).map
        (Prod.map id (Prod.map (fun (y : Fin 2 → Y) ℓ => (Sum.inl (y ℓ) : MixOut Y S N)) id)) := by
    rw [map_comp_eq]; rfl
  rw [h, condMutualInfo_map_inj _ Function.injective_id hinj Function.injective_id]
  exact lf_cmi_indep (martonJoint (bcPow T 2) P) (ProbDist.uniform : ProbDist (Fin 2 → Fin N)) (fun j => j.1.2.1) (fun j => j.2.1) (fun j => j.1.1)

set_option maxHeartbeats 1000000 in
theorem lift_V_base :
    condMutualInfo ((lfOmega (N := N) T P).map
      (fun ω => (ω.1.1.2.2.1, (lfOut ι ω (fun _ => none)).2, lfW ω))) = iV₂W (bcPow T 2) P := by
  have hinj : Function.Injective (fun (z : Fin 2 → Z) ℓ => (Sum.inl (z ℓ) : MixOut Z S N)) :=
    fun z z' h => funext fun ℓ => Sum.inl_injective (congrFun h ℓ)
  have h : (lfOmega (N := N) T P).map
      (fun ω => (ω.1.1.2.2.1, (lfOut ι ω (fun _ => none)).2, lfW ω)) =
      ((lfOmega (N := N) T P).map (fun ω => (ω.1.1.2.2.1, ω.1.2.2, (ω.1.1.1, ω.2)))).map
        (Prod.map id (Prod.map (fun (z : Fin 2 → Z) ℓ => (Sum.inl (z ℓ) : MixOut Z S N)) id)) := by
    rw [map_comp_eq]; rfl
  rw [h, condMutualInfo_map_inj _ Function.injective_id hinj Function.injective_id]
  exact lf_cmi_indep (martonJoint (bcPow T 2) P) (ProbDist.uniform : ProbDist (Fin 2 → Fin N)) (fun j => j.1.2.2.1) (fun j => j.2.2) (fun j => j.1.1)

set_option maxHeartbeats 1000000 in
theorem lift_W1_ge :
    lam ^ 2 * iW₁ (bcPow T 2) P + log2 N * liftCredit δ ι P ≤
      iW₁ (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) := by
  rw [lift_W1_split, ← lf_credit_total T lam δ ι hlam hδ hsum P (log2 N),
    ← lf_pi0 lam δ hlam hδ hsum]
  exact lf_avg_ge _ (fun _ => none) _
    (fun s => log2 N * ∑ j, (martonJoint (bcPow T 2) P).pmf j * cnt (lfAct ι s j)) _
    (lift_W1_base (N := N) T ι P) (lf_cr0 T ι P (log2 N))
    (fun s => lf_credit_le ι _ (fun ω => (lfOut ι ω s).1) (fun y ℓ => labOf (y ℓ)) s
      (fun ω => lfOut_lab_fst ι ω s))

set_option maxHeartbeats 1000000 in
theorem lift_W2_ge :
    lam ^ 2 * iW₂ (bcPow T 2) P + log2 N * liftCredit δ ι P ≤
      iW₂ (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) := by
  rw [lift_W2_split, ← lf_credit_total T lam δ ι hlam hδ hsum P (log2 N),
    ← lf_pi0 lam δ hlam hδ hsum]
  exact lf_avg_ge _ (fun _ => none) _
    (fun s => log2 N * ∑ j, (martonJoint (bcPow T 2) P).pmf j * cnt (lfAct ι s j)) _
    (lift_W2_base (N := N) T ι P) (lf_cr0 T ι P (log2 N))
    (fun s => lf_credit_le ι _ (fun ω => (lfOut ι ω s).2) (fun y ℓ => labOf (y ℓ)) s
      (fun ω => lfOut_lab_snd ι ω s))

theorem lift_U_ge :
    lam ^ 2 * iU₁W (bcPow T 2) P ≤
      iU₁W (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) := by
  rw [lift_U_split, ← lf_pi0 lam δ hlam hδ hsum]
  exact lf_avg_ge0 _ (fun _ => none) _ _ (lift_U_base (N := N) T ι P)
    (fun s => condMutualInfo_nonneg _)

theorem lift_V_ge :
    lam ^ 2 * iV₂W (bcPow T 2) P ≤
      iV₂W (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) := by
  rw [lift_V_split, ← lf_pi0 lam δ hlam hδ hsum]
  exact lf_avg_ge0 _ (fun _ => none) _ _ (lift_V_base (N := N) T ι P)
    (fun s => condMutualInfo_nonneg _)

end Main

theorem lf_min_combine {l2 a b L A B : ℝ} (hl : 0 ≤ l2) (h1 : l2 * a + L ≤ A)
    (h2 : l2 * b + L ≤ B) : l2 * min a b + L ≤ min A B := by
  rw [mul_min_of_nonneg _ _ hl, ← min_add_add_right]
  exact min_le_min h1 h2

theorem lf_combine {l2 a b c d L e A B C D : ℝ} (hmin : l2 * min a b + L ≤ min A B)
    (h3 : l2 * c ≤ C) (h4 : l2 * d ≤ D) :
    l2 * (min a b + c + d) + L - e ≤ min A B + C + D - e := by
  linarith

/-- **The lifting lower bound** (HLL (51)–(52), both-shaping selector pairs included). -/
theorem hllMarton_lift_ge [NeZero N] (T : BroadcastChannel (Fin d) Y Z) (lam : ℝ)
    (δ : Fin S → ℝ) (ι : Fin S → Fin d) (hlam : 0 ≤ lam) (hδ : ∀ i, 0 ≤ δ i)
    (hsum : lam + ∑ i, δ i = 1) (P : ProbDist (A × B × C × (Fin 2 → Fin d))) :
    lam ^ 2 * (min (iW₁ (bcPow T 2) P) (iW₂ (bcPow T 2) P) + iU₁W (bcPow T 2) P +
        iV₂W (bcPow T 2) P) + log2 N * liftCredit δ ι P - iUVW P ≤
      hllMarton (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) := by
  have hmin := lf_min_combine (sq_nonneg lam) (lift_W1_ge (N := N) T lam δ ι hlam hδ hsum P)
    (lift_W2_ge (N := N) T lam δ ι hlam hδ hsum P)
  have h := lf_combine (e := iUVW P) hmin (lift_U_ge (N := N) T lam δ ι hlam hδ hsum P)
    (lift_V_ge (N := N) T lam δ ι hlam hδ hsum P)
  unfold hllMarton
  rw [lift_UVW_eq]
  exact h

end InfoTheory.HLL
