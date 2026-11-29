import HLL.LiftTools
import HLL.Channel

/-!
# The lifting lower bound for the two-letter receiver-revealed mixture (HLL (51)–(52))

Let `T` be a finite DMBC with input `Fin d`, and `T̃ = mixtureBC T λ δ ι` its receiver-revealed
mixture with `N` labels (`HLL/Channel.lean`). For a law `P` of `(W, U, V, X₁X₂)` for `T^{⊗2}`, the
**lifted law** `liftLaw P` draws labels `K = (K₁, K₂)` uniformly on `Fin 2 → Fin N`, independent of
`P`, and sets `W̃ = (W, K)`, `X̃_ℓ = (X_ℓ, K_ℓ)`. The main theorem is

  `hllMarton_lift_ge`:
  `λ² (min{I(W;Y²), I(W;Z²)} + I(U;Y²|W) + I(V;Z²|W)) + log₂ N · Σ_ℓ Σ_i δ_i P(X_ℓ = ι i) − I(U;V|W)`
  `≤ hllMarton (T̃^{⊗2}) (liftLaw P)`,

all quantities in bits, the left side about `T^{⊗2}` and `P`. This is HLL (51)–(52) with the
both-shaping selector pairs included (2026-11-27 lifting-verification file, Details §4).

Proof structure:
1. `liftJoint_eq` — the joint law of `T̃^{⊗2}` under `liftLaw P` is a pushforward of
   `(J ⊗ Unif(K)) ⊗ π²`, where `J = martonJoint (T^{⊗2}) P` and `π²` is the i.i.d. law of the two
   selectors. It is assembled from: channel pushforwards (`IsPushforward`), the mixture as a
   pushforward of the label-blind base channel (`mixtureBC_isPushforward`), and tensorisation
   (`isPushforward_bcPow`).
2. The selectors are revealed by the outputs, so every Marton quantity is the `π²`-average of the
   per-selector-pair quantities (`lf_mi_selector`, `lf_cmi_selector`).
3. Selector pair `(base, base)`: the quantities of `T^{⊗2}` and `P` (labels independent).
4. Every selector pair: `I(W̃; Ỹ_s) ≥ I(K; G_s) = log₂ N · E[#active labels]` (`lf_label_credit`).
-/

open scoped BigOperators

namespace InfoTheory.HLL

open InfoTheory InfoTheory.Bridge

/-! ### Channel pushforwards -/

section Pushforward

variable {X Y₁ Y₂ Y₁' Y₂' A B C γ σ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₁']
  [Fintype Y₂'] [Fintype A] [Fintype B] [Fintype C] [Fintype γ] [Fintype σ] [DecidableEq Y₁']
  [DecidableEq Y₂']

/-- `W'` is the pushforward of `W ⊗ π` under `ψ`: the output of `W'` on input `x` is
    `ψ x o s` with `o ~ W(·|x)` and an independent `s ~ π`. -/
def IsPushforward (W' : BroadcastChannel X Y₁' Y₂') (W : BroadcastChannel X Y₁ Y₂)
    (π : ProbDist σ) (ψ : X → Y₁ × Y₂ → σ → Y₁' × Y₂') : Prop :=
  ∀ x o', W'.trans x o' = ∑ o, ∑ s, if ψ x o s = o' then W.trans x o * π.pmf s else 0

/-- Joint law of a source `c ~ Q` and the output of `W` on input `xf c`. -/
def inJoint (W : BroadcastChannel X Y₁ Y₂) (xf : γ → X) (Q : ProbDist γ) :
    ProbDist (γ × (Y₁ × Y₂)) where
  pmf z := Q.pmf z.1 * W.trans (xf z.1) z.2
  nonneg z := mul_nonneg (Q.nonneg _) (W.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one, Q.sum_one]

theorem martonJoint_map_law (W : BroadcastChannel X Y₁ Y₂) (Q : ProbDist γ)
    (g : γ → A × B × C × X) :
    martonJoint W (Q.map g) = (inJoint W (fun c => (g c).2.2.2) Q).map (Prod.map g id) := by
  classical
  refine pd_ext fun z => ?_
  rcases z with ⟨a, o⟩
  show (Q.map g).pmf a * W.trans a.2.2.2 o =
    ((inJoint W (fun c => (g c).2.2.2) Q).map (Prod.map g id)).pmf (a, o)
  rw [lf_map_pmf (inJoint W _ Q), lf_map_pmf Q, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single o]
  · by_cases h : g c = a
    · subst h; simp [inJoint]
    · simp [h]
  · intro o' _ ho
    simp [ho]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem inJoint_pushforward {W' : BroadcastChannel X Y₁' Y₂'} {W : BroadcastChannel X Y₁ Y₂}
    {π : ProbDist σ} {ψ : X → Y₁ × Y₂ → σ → Y₁' × Y₂'} (hW : IsPushforward W' W π ψ)
    (xf : γ → X) (Q : ProbDist γ) :
    inJoint W' xf Q =
      ((inJoint W xf Q).prod π).map (fun p => (p.1.1, ψ (xf p.1.1) p.1.2 p.2)) := by
  classical
  refine pd_ext fun z => ?_
  rcases z with ⟨c, o'⟩
  have hR := lf_prod_map_pmf (inJoint W xf Q) π (fun b s => (b.1, ψ (xf b.1) b.2 s)) (c, o')
  beta_reduce at hR
  rw [hR, Fintype.sum_prod_type (f := fun b : γ × (Y₁ × Y₂) => (inJoint W xf Q).pmf b *
    ∑ s, if (b.1, ψ (xf b.1) b.2 s) = (c, o') then π.pmf s else 0), Finset.sum_eq_single c]
  · show Q.pmf c * W'.trans (xf c) o' = _
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    show _ = Q.pmf c * W.trans (xf c) o * _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : ψ (xf c) o s = o'
    · simp [h, mul_assoc]
    · simp [h]
  · intro c' _ hc
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [Finset.sum_eq_zero, mul_zero]
    intro s _
    simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Letterwise output map of the `k`-fold product of a pushforward. -/
def powOut (ψ : X → Y₁ × Y₂ → σ → Y₁' × Y₂') (k : ℕ) (x : Fin k → X)
    (o : (Fin k → Y₁) × (Fin k → Y₂)) (s : Fin k → σ) : (Fin k → Y₁') × (Fin k → Y₂') :=
  (fun ℓ => (ψ (x ℓ) (o.1 ℓ, o.2 ℓ) (s ℓ)).1, fun ℓ => (ψ (x ℓ) (o.1 ℓ, o.2 ℓ) (s ℓ)).2)

/-- Words of output pairs and selectors versus words of `(output pair, selector)`. -/
def powEquiv (k : ℕ) (Y₁ Y₂ σ : Type*) :
    ((Fin k → Y₁) × (Fin k → Y₂)) × (Fin k → σ) ≃ (Fin k → (Y₁ × Y₂) × σ) where
  toFun p ℓ := ((p.1.1 ℓ, p.1.2 ℓ), p.2 ℓ)
  invFun τ := ((fun ℓ => (τ ℓ).1.1, fun ℓ => (τ ℓ).1.2), fun ℓ => (τ ℓ).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Tensorisation: the `k`-fold product of a pushforward is a pushforward. -/
theorem isPushforward_bcPow {W' : BroadcastChannel X Y₁' Y₂'} {W : BroadcastChannel X Y₁ Y₂}
    {π : ProbDist σ} {ψ : X → Y₁ × Y₂ → σ → Y₁' × Y₂'} (hW : IsPushforward W' W π ψ) (k : ℕ) :
    IsPushforward (bcPow W' k) (bcPow W k) (iidDist π k) (powOut ψ k) := by
  classical
  intro x o'
  let G : Fin k → (Y₁ × Y₂) × σ → ℝ := fun ℓ t =>
    if ψ (x ℓ) t.1 t.2 = (o'.1 ℓ, o'.2 ℓ) then W.trans (x ℓ) t.1 * π.pmf t.2 else 0
  have hL : (bcPow W' k).trans x o' = ∏ ℓ, ∑ t, G ℓ t := by
    show ∏ ℓ, W'.trans (x ℓ) (o'.1 ℓ, o'.2 ℓ) = _
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [hW, Fintype.sum_prod_type (f := G ℓ)]
  rw [hL, Fintype.prod_sum]
  symm
  rw [← Fintype.sum_prod_type' (γ := ℝ)]
  refine Fintype.sum_equiv (powEquiv k Y₁ Y₂ σ) _ _ fun p => ?_
  rcases p with ⟨o, s⟩
  have hcond : (∀ ℓ, ψ (x ℓ) (o.1 ℓ, o.2 ℓ) (s ℓ) = (o'.1 ℓ, o'.2 ℓ)) ↔
      powOut ψ k x o s = o' := by
    constructor
    · intro h
      ext ℓ
      · simp [powOut, h ℓ]
      · simp [powOut, h ℓ]
    · intro h ℓ
      rw [← h]
      rfl
  by_cases hc : powOut ψ k x o s = o'
  · rw [ite_eq_left hc]
    have hall := hcond.mpr hc
    have hG : ∀ ℓ, G ℓ ((powEquiv k Y₁ Y₂ σ) (o, s) ℓ) =
        W.trans (x ℓ) (o.1 ℓ, o.2 ℓ) * π.pmf (s ℓ) := fun ℓ => by
      show (if ψ (x ℓ) (o.1 ℓ, o.2 ℓ) (s ℓ) = (o'.1 ℓ, o'.2 ℓ) then _ else _) = _
      rw [ite_eq_left (hall ℓ)]
      rfl
    rw [Finset.prod_congr rfl fun ℓ _ => hG ℓ, Finset.prod_mul_distrib]
    rfl
  · rw [ite_eq_right hc]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ¬ ψ (x ℓ) (o.1 ℓ, o.2 ℓ) (s ℓ) = (o'.1 ℓ, o'.2 ℓ) := by
      by_contra hne
      simp only [not_exists, not_not] at hne
      exact hc (hcond.mp hne)
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
    show (if ψ (x ℓ) (o.1 ℓ, o.2 ℓ) (s ℓ) = (o'.1 ℓ, o'.2 ℓ) then _ else _) = 0
    rw [ite_eq_right hℓ]

end Pushforward

/-! ### The mixture as a pushforward of the label-blind base channel -/

section Mixture

variable {d S N : ℕ} {Y Z : Type} [Fintype Y] [Fintype Z]

/-- The base channel with the label ignored. -/
def liftBase (T : BroadcastChannel (Fin d) Y Z) (N : ℕ) :
    BroadcastChannel (Fin d × Fin N) Y Z where
  trans xk o := T.trans xk.1 o
  nonneg xk o := T.nonneg _ _
  sum_one xk := T.sum_one _

/-- The selector law: the base component with probability `λ`, shaping component `i` with
    probability `δ i`. -/
def selDist (lam : ℝ) (δ : Fin S → ℝ) (hlam : 0 ≤ lam) (hδ : ∀ i, 0 ≤ δ i)
    (hsum : lam + ∑ i, δ i = 1) : ProbDist (Option (Fin S)) where
  pmf σ := Option.elim σ lam δ
  nonneg σ := by cases σ <;> simp [hlam, hδ]
  sum_one := by rw [Fintype.sum_option]; simpa using hsum

/-- Output of the mixture for input `xk`, base outputs `o` and selector `σ`. -/
def mixOut (ι : Fin S → Fin d) (xk : Fin d × Fin N) (o : Y × Z) (σ : Option (Fin S)) :
    MixOut Y S N × MixOut Z S N :=
  match σ with
  | none => (Sum.inl o.1, Sum.inl o.2)
  | some i => (Sum.inr (i, shapeOut ι i xk.1 xk.2), Sum.inr (i, shapeOut ι i xk.1 xk.2))

theorem mixtureBC_isPushforward [DecidableEq Y] [DecidableEq Z] (T : BroadcastChannel (Fin d) Y Z)
    (lam : ℝ) (δ : Fin S → ℝ)
    (ι : Fin S → Fin d) (hlam : 0 ≤ lam) (hδ : ∀ i, 0 ≤ δ i) (hsum : lam + ∑ i, δ i = 1) :
    IsPushforward (mixtureBC (N := N) T lam δ ι hlam hδ hsum) (liftBase T N)
      (selDist lam δ hlam hδ hsum) (mixOut ι) := by
  intro xk o'
  rcases o' with ⟨y' | q, z' | q'⟩
  · show lam * T.trans xk.1 (y', z') = _
    rw [Finset.sum_eq_single (y', z')]
    · rw [Fintype.sum_option]
      simp [mixOut, selDist, liftBase, mul_comm]
    · intro o _ ho
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [ite_eq_right]
      intro h
      cases σ with
      | none =>
        exact ho (Prod.ext (Sum.inl_injective (congrArg Prod.fst h))
          (Sum.inl_injective (congrArg Prod.snd h)))
      | some i => simp [mixOut] at h
    · intro h; exact absurd (Finset.mem_univ _) h
  · show (0 : ℝ) = _
    symm
    refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun σ _ => ?_
    cases σ <;> simp [mixOut]
  · show (0 : ℝ) = _
    symm
    refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun σ _ => ?_
    cases σ <;> simp [mixOut]
  · show (if q = q' ∧ q.2 = shapeOut ι q.1 xk.1 xk.2 then δ q.1 else 0) = _
    have hσ : ∀ o : Y × Z, ∀ σ : Option (Fin S),
        (if mixOut ι xk o σ = (Sum.inr q, Sum.inr q') then
          (liftBase T N).trans xk o * (selDist lam δ hlam hδ hsum).pmf σ else 0) =
        if σ = some q.1 then
          (if q = q' ∧ q.2 = shapeOut ι q.1 xk.1 xk.2 then T.trans xk.1 o * δ q.1 else 0)
        else 0 := by
      intro o σ
      rcases q with ⟨j, g⟩
      cases σ with
      | none => simp [mixOut]
      | some i =>
        by_cases hij : i = j
        · subst hij
          by_cases h1 : (i, g) = q' ∧ g = shapeOut ι i xk.1 xk.2
          · obtain ⟨rfl, rfl⟩ := h1
            simp [mixOut, liftBase, selDist]
          · rw [ite_eq_right, ite_eq_left rfl, ite_eq_right h1]
            intro h
            have e1 : ((i, shapeOut ι i xk.1 xk.2) : Fin S × Option (Fin N)) = (i, g) :=
              Sum.inr_injective (show (Sum.inr (i, shapeOut ι i xk.1 xk.2) : MixOut Y S N) =
                Sum.inr (i, g) from congrArg Prod.fst h)
            have e2 : ((i, shapeOut ι i xk.1 xk.2) : Fin S × Option (Fin N)) = q' :=
              Sum.inr_injective (show (Sum.inr (i, shapeOut ι i xk.1 xk.2) : MixOut Z S N) =
                Sum.inr q' from congrArg Prod.snd h)
            exact h1 ⟨e1.symm.trans e2, (congrArg Prod.snd e1).symm⟩
        · rw [ite_eq_right, ite_eq_right]
          · intro h; exact hij (Option.some_injective _ h)
          · intro h
            have e1 : ((i, shapeOut ι i xk.1 xk.2) : Fin S × Option (Fin N)) = (j, g) :=
              Sum.inr_injective (show (Sum.inr (i, shapeOut ι i xk.1 xk.2) : MixOut Y S N) =
                Sum.inr (j, g) from congrArg Prod.fst h)
            exact hij (congrArg Prod.fst e1)
    simp_rw [hσ, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    split_ifs
    · rw [← Finset.sum_mul, T.sum_one, one_mul]
    · simp

/-- Selector revealed by a mixture output. -/
def selOf {Y : Type} : MixOut Y S N → Option (Fin S)
  | Sum.inl _ => none
  | Sum.inr q => some q.1

/-- Label carried by a mixture output (`none` for base outputs and erasures). -/
def labOf {Y : Type} : MixOut Y S N → Option (Fin N)
  | Sum.inl _ => none
  | Sum.inr q => q.2

/-- Whether selector `σ` exposes the label on input `x`. -/
def act (ι : Fin S → Fin d) : Option (Fin S) → Fin d → Bool
  | none, _ => false
  | some i, x => decide (x = ι i)

theorem selOf_mixOut_fst (ι : Fin S → Fin d) (xk : Fin d × Fin N) (o : Y × Z)
    (σ : Option (Fin S)) : selOf (mixOut ι xk o σ).1 = σ := by
  cases σ <;> rfl

theorem selOf_mixOut_snd (ι : Fin S → Fin d) (xk : Fin d × Fin N) (o : Y × Z)
    (σ : Option (Fin S)) : selOf (mixOut ι xk o σ).2 = σ := by
  cases σ <;> rfl

theorem labOf_mixOut_fst (ι : Fin S → Fin d) (xk : Fin d × Fin N) (o : Y × Z)
    (σ : Option (Fin S)) :
    labOf (mixOut ι xk o σ).1 = if act ι σ xk.1 then some xk.2 else none := by
  cases σ <;> simp [mixOut, labOf, act, shapeOut]

theorem labOf_mixOut_snd (ι : Fin S → Fin d) (xk : Fin d × Fin N) (o : Y × Z)
    (σ : Option (Fin S)) :
    labOf (mixOut ι xk o σ).2 = if act ι σ xk.1 then some xk.2 else none := by
  cases σ <;> simp [mixOut, labOf, act, shapeOut]

end Mixture

/-! ### The label credit -/

section Credit

variable {m N : ℕ}

/-- The labels exposed by an activity pattern `e`. -/
def mask (e : Fin m → Bool) (k : Fin m → Fin N) : Fin m → Option (Fin N) :=
  fun ℓ => if e ℓ then some (k ℓ) else none

/-- Number of active coordinates. -/
def cnt (e : Fin m → Bool) : ℝ := ∑ ℓ, if e ℓ then 1 else 0

theorem lf_fiber_card (e : Fin m → Bool) (g : Fin m → Option (Fin N)) :
    (Finset.univ.filter (fun k : Fin m → Fin N => mask e k = g)).card ≤
      N ^ (Finset.univ.filter (fun ℓ => ¬ e ℓ = true)).card := by
  classical
  set S := Finset.univ.filter (fun ℓ : Fin m => ¬ e ℓ = true)
  calc (Finset.univ.filter (fun k : Fin m → Fin N => mask e k = g)).card
      ≤ (Finset.univ : Finset (S → Fin N)).card := by
        refine Finset.card_le_card_of_injOn (fun k ℓ => k ℓ.1) (by intro x _; simp) ?_
        intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk₁ hk₂
        funext ℓ
        by_cases hℓ : e ℓ = true
        · have h1 := congrFun hk₁ ℓ
          have h2 := congrFun hk₂ ℓ
          simp only [mask, hℓ, ite_true] at h1 h2
          exact Option.some_injective _ (h1.trans h2.symm)
        · have hS : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩
          exact congrFun h ⟨ℓ, hS⟩
    _ = N ^ S.card := by simp [Fintype.card_fun]

theorem lf_entropy_mask [NeZero N] (e : Fin m → Bool) :
    cnt e * log2 N ≤
      shannonEntropy ((ProbDist.uniform : ProbDist (Fin m → Fin N)).map (fun k => mask e k)) := by
  classical
  set a := (Finset.univ.filter (fun ℓ => e ℓ = true)).card
  set b := (Finset.univ.filter (fun ℓ => ¬ e ℓ = true)).card
  have hab : a + b = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun ℓ => e ℓ = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hcnt : cnt e = a := by
    unfold cnt
    rw [Finset.sum_boole]
  have hpmf : ∀ g, ((ProbDist.uniform : ProbDist (Fin m → Fin N)).map
      (fun k => mask e k)).pmf g ≤ ((N : ℝ) ^ a)⁻¹ := by
    intro g
    rw [lf_map_pmf]
    simp only [ProbDist.uniform]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hfib : ((Finset.univ.filter (fun k : Fin m → Fin N => mask e k = g)).card : ℝ) ≤
        (N : ℝ) ^ b := by exact_mod_cast lf_fiber_card e g
    have hpow : ((N ^ m : ℕ) : ℝ) = (N : ℝ) ^ a * (N : ℝ) ^ b := by
      rw [← hab, pow_add]; push_cast; ring
    rw [hpow, one_div, mul_inv, ← mul_assoc]
    have hb : 0 < (N : ℝ) ^ b := pow_pos hN b
    have ha : 0 < ((N : ℝ) ^ a)⁻¹ := inv_pos.mpr (pow_pos hN a)
    calc ((Finset.univ.filter (fun k : Fin m → Fin N => mask e k = g)).card : ℝ) *
          ((N : ℝ) ^ a)⁻¹ * ((N : ℝ) ^ b)⁻¹
        ≤ (N : ℝ) ^ b * ((N : ℝ) ^ a)⁻¹ * ((N : ℝ) ^ b)⁻¹ := by gcongr
      _ = ((N : ℝ) ^ a)⁻¹ := by field_simp
  have h := lf_entropy_ge_of_pmf_le _ (inv_pos.mpr (pow_pos hN a)) hpmf
  rw [hcnt]
  have hl : -log2 (((N : ℝ) ^ a)⁻¹) = (a : ℝ) * log2 N := by
    unfold log2
    rw [Real.log_inv, Real.log_pow]
    ring
  linarith

/-- **Label credit.** With labels `K` uniform on `Fin m → Fin N`, independent of an activity
    pattern `e ~ ε`, the exposed labels `G = mask e K` carry `I(K; G) ≥ log₂ N · E[#active]`. -/
theorem lf_label_credit [NeZero N] (ε : ProbDist (Fin m → Bool)) :
    log2 N * ∑ e, ε.pmf e * cnt e ≤
      mutualInfo ((ε.prod (ProbDist.uniform : ProbDist (Fin m → Fin N))).map
        (fun q => (q.2, mask q.1 q.2))) := by
  classical
  set U : ProbDist (Fin m → Fin N) := ProbDist.uniform
  rw [lf_mi_eq (ε.prod U) (fun q => q.2) (fun q => mask q.1 q.2)]
  have e1 : (ε.prod U).map (fun q => q.2) = U := by
    have h := lf_prod_map_snd ε U id
    rw [map_id_eq'] at h
    exact h
  have hinj : Function.Injective
      (fun q : (Fin m → Bool) × (Fin m → Fin N) => (q.2, mask q.1 q.2)) := by
    rintro ⟨e, k⟩ ⟨e', k'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    refine Prod.ext ?_ rfl
    funext ℓ
    have h3 := congrFun h2 ℓ
    simp only [mask] at h3
    cases he : e ℓ <;> cases he' : e' ℓ <;> simp_all
  have e3 : shannonEntropy ((ε.prod U).map (fun q => (q.2, mask q.1 q.2))) =
      shannonEntropy ε + shannonEntropy U := by
    rw [entropy_map_inj _ hinj, shannonEntropy_prod]
  have hswap : (ε.prod U).map (fun q => mask q.1 q.2) = (U.prod ε).map (fun p => mask p.2 p.1) := by
    have hs : ε.prod U = (U.prod ε).map (Equiv.prodComm _ _) := by
      refine pd_ext fun z => ?_
      rw [map_equiv_pmf]
      simp [ProbDist.prod, mul_comm]
    rw [hs, map_comp_eq]
    rfl
  have hr : ∀ (k : Fin m → Fin N) (e : Fin m → Bool),
      (fun g : Fin m → Option (Fin N) => fun ℓ => (g ℓ).isSome) (mask e k) = e := by
    intro k e
    funext ℓ
    simp only [mask]
    cases e ℓ <;> rfl
  have e2 : shannonEntropy ((ε.prod U).map (fun q => mask q.1 q.2)) =
      shannonEntropy ε + ∑ e, ε.pmf e * shannonEntropy (U.map (fun k => mask e k)) := by
    rw [hswap]
    exact lf_entropy_selector U ε (fun k e => mask e k) (fun g ℓ => (g ℓ).isSome) hr
  rw [e1, e2, e3]
  have hmask : ∀ e, cnt e * log2 N ≤ shannonEntropy (U.map (fun k => mask e k)) :=
    fun e => lf_entropy_mask e
  calc log2 N * ∑ e, ε.pmf e * cnt e = ∑ e, ε.pmf e * (cnt e * log2 N) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
    _ ≤ ∑ e, ε.pmf e * shannonEntropy (U.map (fun k => mask e k)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hmask e) (ε.nonneg e)
    _ = _ := by ring

end Credit

/-! ### Averaging over selector pairs -/

theorem lf_avg_ge {σ : Type*} [Fintype σ] [DecidableEq σ] (π : ProbDist σ) (s0 : σ)
    (m cr : σ → ℝ) (base : ℝ) (h0 : m s0 = base) (hcr0 : cr s0 = 0) (hcr : ∀ s, cr s ≤ m s) :
    π.pmf s0 * base + ∑ s, π.pmf s * cr s ≤ ∑ s, π.pmf s * m s := by
  have hterm : ∀ s, π.pmf s * ((if s = s0 then base else 0) + cr s) ≤ π.pmf s * m s := by
    intro s
    apply mul_le_mul_of_nonneg_left _ (π.nonneg s)
    by_cases hs : s = s0
    · subst hs; simp [h0, hcr0]
    · simp [hs, hcr s]
  calc π.pmf s0 * base + ∑ s, π.pmf s * cr s =
        ∑ s, π.pmf s * ((if s = s0 then base else 0) + cr s) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
    _ ≤ _ := Finset.sum_le_sum fun s _ => hterm s

/-- Summing a function of the law part against the full Marton joint. -/
theorem lf_martonJoint_sum {X Y₁ Y₂ A B C : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [Fintype A] [Fintype B] [Fintype C] (W : BroadcastChannel X Y₁ Y₂)
    (P : ProbDist (A × B × C × X)) (φ : A × B × C × X → ℝ) :
    ∑ j, (martonJoint W P).pmf j * φ j.1 = ∑ a, P.pmf a * φ a := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  show ∑ o, P.pmf a * W.trans a.2.2.2 o * φ a = _
  rw [← Finset.sum_mul, ← Finset.mul_sum, W.sum_one, mul_one]

/-! ### The lifted law and its joint -/

section Lift

variable {d S N : ℕ} {Y Z A B C : Type} [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq Y] [DecidableEq Z]

/-- The lifting map `((w,u,v,x), k) ↦ ((w,k), u, v, (x_ℓ, k_ℓ)_ℓ)`. -/
def liftG (c : (A × B × C × (Fin 2 → Fin d)) × (Fin 2 → Fin N)) :
    (A × (Fin 2 → Fin N)) × B × C × (Fin 2 → Fin d × Fin N) :=
  ((c.1.1, c.2), c.1.2.1, c.1.2.2.1, fun ℓ => (c.1.2.2.2 ℓ, c.2 ℓ))

/-- **The lifted law** (HLL Thm 4 (2)): labels `K` uniform on `Fin 2 → Fin N`, independent of
    `P`; `W̃ = (W, K)` and `X̃_ℓ = (X_ℓ, K_ℓ)`. -/
noncomputable def liftLaw [NeZero N] (P : ProbDist (A × B × C × (Fin 2 → Fin d))) :
    ProbDist ((A × (Fin 2 → Fin N)) × B × C × (Fin 2 → Fin d × Fin N)) :=
  (P.prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).map liftG

theorem inJoint_liftBase (T : BroadcastChannel (Fin d) Y Z)
    (P : ProbDist (A × B × C × (Fin 2 → Fin d))) (R : ProbDist (Fin 2 → Fin N)) :
    inJoint (bcPow (liftBase T N) 2) (fun c => (liftG c).2.2.2) (P.prod R) =
      ((martonJoint (bcPow T 2) P).prod R).map (lfSwapEquiv _ _ _) := by
  refine pd_ext fun z => ?_
  rcases z with ⟨⟨a, k⟩, o⟩
  rw [map_equiv_pmf]
  show P.pmf a * R.pmf k * (∏ ℓ, T.trans (a.2.2.2 ℓ) (o.1 ℓ, o.2 ℓ)) =
    P.pmf a * (∏ ℓ, T.trans (a.2.2.2 ℓ) (o.1 ℓ, o.2 ℓ)) * R.pmf k
  ring

/-- The joint law of `T̃^{⊗2}` under the lifted law, as a pushforward of
    `(martonJoint (T^{⊗2}) P ⊗ Unif(K)) ⊗ π²`. -/
theorem liftJoint_eq [NeZero N] (T : BroadcastChannel (Fin d) Y Z) (lam : ℝ) (δ : Fin S → ℝ)
    (ι : Fin S → Fin d) (hlam : 0 ≤ lam) (hδ : ∀ i, 0 ≤ δ i) (hsum : lam + ∑ i, δ i = 1)
    (P : ProbDist (A × B × C × (Fin 2 → Fin d))) :
    martonJoint (bcPow (mixtureBC (N := N) T lam δ ι hlam hδ hsum) 2) (liftLaw P) =
      (((martonJoint (bcPow T 2) P).prod (ProbDist.uniform : ProbDist (Fin 2 → Fin N))).prod
          (iidDist (selDist lam δ hlam hδ hsum) 2)).map
        (fun p => (liftG (p.1.1.1, p.1.2),
          powOut (mixOut ι) 2 (fun ℓ => (p.1.1.1.2.2.2 ℓ, p.1.2 ℓ)) p.1.1.2 p.2)) := by
  rw [liftLaw, martonJoint_map_law,
    inJoint_pushforward (isPushforward_bcPow (mixtureBC_isPushforward T lam δ ι hlam hδ hsum) 2),
    inJoint_liftBase, lf_map_prod, map_comp_eq, map_comp_eq]
  rfl

end Lift

end InfoTheory.HLL
