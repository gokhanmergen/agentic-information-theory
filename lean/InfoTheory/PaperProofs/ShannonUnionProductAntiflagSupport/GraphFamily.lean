import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity
import Mathlib.Analysis.Subadditive

/-! Finite graph families and their capacities. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known Filter Set
open scoped Topology

variable {I : Type*} {V : I → Type*}

/-- Equality or adjacency, the reflexive relation used coordinatewise in a strong product. -/
private def Close {W : Type*} (G : SimpleGraph W) (x y : W) : Prop := x = y ∨ G.Adj x y

/-- The strong product of a family, on the dependent function type of its vertices. -/
def familyProduct (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (∀ i, V i) where
  Adj x y := x ≠ y ∧ ∀ i, Close (G i) (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The disjoint union of a family, on the dependent sum of its vertices. -/
def familyUnion (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj x y := ∃ h : y.1 = x.1, (G x.1).Adj x.2 (h ▸ y.2)
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, ha⟩
    change j = i at h
    subst j
    exact ⟨rfl, ha.symm⟩⟩
  loopless := ⟨by rintro ⟨i, x⟩ ⟨_, h⟩; exact (G i).irrefl h⟩

private theorem familyProduct_close (G : ∀ i, SimpleGraph (V i)) (x y : ∀ i, V i) :
    Close (familyProduct G) x y ↔ ∀ i, Close (G i) (x i) (y i) := by
  classical
  constructor
  · rintro (rfl | h)
    · exact fun _ => Or.inl rfl
    · exact h.2
  · intro h
    exact (eq_or_ne x y).elim Or.inl fun hne => Or.inr ⟨hne, h⟩

private theorem familyUnion_close (G : ∀ i, SimpleGraph (V i)) {i j : I} (x : V i) (y : V j) :
    Close (familyUnion G) ⟨i, x⟩ ⟨j, y⟩ ↔ ∃ h : j = i, Close (G i) x (h ▸ y) := by
  constructor
  · rintro (h | ⟨h, ha⟩)
    · cases h
      exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨h, Or.inr ha⟩
  · rintro ⟨rfl, h | h⟩
    · exact Or.inl (by cases h; rfl)
    · exact Or.inr ⟨rfl, h⟩

private theorem strongProd_close {A B : Type*} (GA : SimpleGraph A) (GB : SimpleGraph B)
    (x y : A × B) :
    Close (strongProd GA GB) x y ↔ Close GA x.1 y.1 ∧ Close GB x.2 y.2 := by
  classical
  by_cases h : x = y
  · subst y
    simp [Close]
  · simp [Close, strongProd, h]

private def iso_of_close {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (e : X ≃ Y) (h : ∀ x y, Close H (e x) (e y) ↔ Close G x y) : G ≃g H := by
  refine ⟨e, fun {x y} => ?_⟩
  by_cases he : x = y
  · subst y
    simp
  · simpa [Close, he, e.injective.ne he] using h x y

theorem family_indep_relabel {X Y : Type*} [Fintype X] [Fintype Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H) :
    indepNumber G = indepNumber H :=
  le_antisymm (indepNumber_le_of_injective e e.injective fun _ _ => e.map_rel_iff.mp)
    (indepNumber_le_of_injective e.symm e.symm.injective fun _ _ => e.symm.map_rel_iff.mp)

theorem product_indep_ge_prod [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) :
    (∏ i, indepNumber (G i)) ≤ indepNumber (familyProduct G) := by
  classical
  choose S hS hc using fun i => exists_indepSet_card_eq_indepNumber (G i)
  let e : (∀ i, S i) ↪ (∀ i, V i) :=
    ⟨fun x i => x i, fun x y h => funext fun i => Subtype.ext (congrFun h i)⟩
  let T := Finset.univ.map e
  have hT : IsIndepSet (familyProduct G) T := by
    intro x hx y hy ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy
    exact ha.1 (funext fun i => (ha.2 i).resolve_right (hS i _ (u i).2 _ (v i).2))
  simpa [T, Fintype.card_pi, hc] using card_le_indepNumber hT

private theorem dependent_union_indep [Fintype I] [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) :
    indepNumber (familyUnion G) = ∑ i, indepNumber (G i) := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := exists_indepSet_card_eq_indepNumber (familyUnion G)
    let fiber (i : I) := S.filter (fun x => x.1 = i)
    have hf (i : I) : (fiber i).card ≤ indepNumber (G i) := by
      let e : V i ↪ (Σ j, V j) := ⟨Sigma.mk i, fun _ _ h => by simpa using h⟩
      let T := S.preimage e (Set.injOn_of_injective e.injective)
      have hEq : T.map e = fiber i := by
        ext x
        rcases x with ⟨j, x⟩
        by_cases hij : j = i
        · subst j
          constructor
          · intro hx
            obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hx
            exact Finset.mem_filter.mpr ⟨he ▸ Finset.mem_preimage.mp hy, rfl⟩
          · intro hx
            exact Finset.mem_map.mpr ⟨x, Finset.mem_preimage.mpr (Finset.mem_filter.mp hx).1, rfl⟩
        · constructor
          · intro hx
            obtain ⟨y, _, he⟩ := Finset.mem_map.mp hx
            exact (hij (congrArg Sigma.fst he).symm).elim
          · intro hx
            exact (hij (Finset.mem_filter.mp hx).2).elim
      have hT : IsIndepSet (G i) T := by
        intro x hx y hy ha
        exact hS _ (Finset.mem_preimage.mp hx) _ (Finset.mem_preimage.mp hy) ⟨rfl, ha⟩
      rw [← hEq, Finset.card_map]
      exact card_le_indepNumber hT
    rw [← hc, show S.card = ∑ i, (fiber i).card from
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_le_sum fun i _ => hf i
  · choose S hS hc using fun i => exists_indepSet_card_eq_indepNumber (G i)
    let T := Finset.univ.sigma S
    have hT : IsIndepSet (familyUnion G) T := by
      rintro ⟨i, x⟩ hx ⟨j, y⟩ hy ⟨h, ha⟩
      change j = i at h
      subst j
      exact hS i x (Finset.mem_sigma.mp hx).2 y (Finset.mem_sigma.mp hy).2 ha
    simpa [T, Finset.card_sigma, hc] using card_le_indepNumber hT

theorem log_indep_root_tendsto {W : Type*} [Fintype W] [Nonempty W] (G : SimpleGraph W) :
    Tendsto (fun n : ℕ => Real.log (indepNumber (strongPower G n) : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.log (shannonCapacity G))) := by
  let u (n : ℕ) := -Real.log (indepNumber (strongPower G n) : ℝ)
  have hp (n : ℕ) : (0 : ℝ) < indepNumber (strongPower G n) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber (strongPower G n))
  have hc : 0 < shannonCapacity G := zero_lt_one.trans_le (one_le_shannonCapacity G)
  have hs : Subadditive u := by
    intro a b
    dsimp [u]
    rw [← neg_add, neg_le_neg_iff, ← Real.log_mul (hp a).ne' (hp b).ne']
    exact Real.log_le_log (mul_pos (hp a) (hp b)) (by exact_mod_cast indepNumber_strongPower_add_ge G a b)
  have hb (n : ℕ) : -Real.log (shannonCapacity G) ≤ u n / (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using Real.log_nonneg (one_le_shannonCapacity G)
    · rw [le_div_iff₀ (Nat.cast_pos.mpr hn), neg_mul, neg_le_neg_iff, mul_comm,
        ← Real.log_pow]
      exact Real.log_le_log (hp n) (indep_power_le_capacity_pow G n)
  have hv : hs.lim = -Real.log (shannonCapacity G) := by
    apply le_antisymm
    · suffices h : shannonCapacity G ≤ Real.exp (-hs.lim) by
        have he := Real.log_le_log hc h
        rw [Real.log_exp] at he
        linarith
      apply (shannonCapacity_le_iff G).2
      intro n hn
      have hle := hs.lim_le_div ⟨_, by rintro _ ⟨j, rfl⟩; exact hb j⟩ hn.ne'
      rw [← Real.exp_log (hp n), ← Real.exp_mul]
      apply Real.exp_le_exp.mpr
      dsimp [u] at hle
      rw [neg_div] at hle
      linarith only [hle, show Real.log (indepNumber (strongPower G n) : ℝ) *
        (1 / (n : ℝ)) = Real.log (indepNumber (strongPower G n) : ℝ) / (n : ℝ) by ring]
    · rw [Subadditive.lim]
      exact le_csInf ⟨_, 1, by simp, rfl⟩ (by rintro _ ⟨n, hn, rfl⟩; exact hb n)
  simpa [hv, u, neg_div] using (hs.tendsto_lim ⟨_, by rintro _ ⟨n, rfl⟩; exact hb n⟩).neg

private theorem indep_root_tendsto {W : Type*} [Fintype W] [Nonempty W] (G : SimpleGraph W) :
    Tendsto (fun n : ℕ => (indepNumber (strongPower G n) : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (shannonCapacity G)) := by
  have hpos (n : ℕ) : (0 : ℝ) < indepNumber (strongPower G n) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber (strongPower G n))
  have h := Real.continuous_exp.continuousAt.tendsto.comp (log_indep_root_tendsto G)
  change Tendsto (fun n : ℕ => Real.exp (Real.log (indepNumber (strongPower G n) : ℝ) / n))
    atTop (𝓝 (Real.exp (Real.log (shannonCapacity G)))) at h
  rw [Real.exp_log (zero_lt_one.trans_le (one_le_shannonCapacity G))] at h
  refine h.congr fun n => ?_
  rw [Real.rpow_def_of_pos (hpos n)]
  congr 1
  ring

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- Transpose component and time coordinates. -/
def familyPowerIso (G : ∀ i, SimpleGraph (V i)) (n : ℕ) :
    familyProduct (fun i => strongPower (G i) n) ≃g strongPower (familyProduct G) n := by
  let e : (∀ i, Fin n → V i) ≃ (Fin n → ∀ i, V i) :=
    ⟨fun x t i => x i t, fun y i t => y t i, fun _ => rfl, fun _ => rfl⟩
  exact iso_of_close e fun x y => by
    change Close (familyProduct (fun _ : Fin n => familyProduct G)) _ _ ↔ _
    simp only [familyProduct_close]
    change (∀ t i, Close (G i) (x i t) (y i t)) ↔
      (∀ i, Close (familyProduct (fun _ : Fin n => G i)) _ _)
    simp only [familyProduct_close]
    exact ⟨fun h i t => h t i, fun h t i => h i t⟩

/-- Codes can be used independently in every coordinate of the strong product. -/
theorem product_capacity_ge_prod (G : ∀ i, SimpleGraph (V i)) :
    (∏ i, shannonCapacity (G i)) ≤ shannonCapacity (familyProduct G) := by
  have hroot (n : ℕ) : (∏ i, (indepNumber (strongPower (G i) n) : ℝ) ^ (1 / (n : ℝ))) ≤
      (indepNumber (strongPower (familyProduct G) n) : ℝ) ^ (1 / (n : ℝ)) := by
    let E := familyPowerIso G n
    rw [← family_indep_relabel E, Real.finsetProd_rpow Finset.univ
      (fun i => (indepNumber (strongPower (G i) n) : ℝ)) (fun _ _ => Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast product_indep_ge_prod (fun i => strongPower (G i) n)
  exact le_of_tendsto_of_tendsto'
    (tendsto_finsetProd _ fun i _ => indep_root_tendsto (G i)) (indep_root_tendsto _) hroot

/-- Taking a fixed strong power raises capacity to the corresponding power. -/
theorem capacity_strongPower {W : Type*} [Fintype W] [Nonempty W] (G : SimpleGraph W) (k : ℕ) :
    shannonCapacity (strongPower G k) = shannonCapacity G ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact le_antisymm (by simpa using shannonCapacity_le_card (strongPower G 0))
      (by simpa using one_le_shannonCapacity (strongPower G 0))
  have hsub : Tendsto (fun n : ℕ => k * n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (eventually_ge_atTop b).mono fun n hn => hn.trans (Nat.le_mul_of_pos_left n hk)
  have hpos (H : SimpleGraph W) : 0 < shannonCapacity H :=
    zero_lt_one.trans_le (one_le_shannonCapacity _)
  apply (Real.strictMonoOn_log.injOn (show 0 < shannonCapacity (strongPower G k) from
    zero_lt_one.trans_le (one_le_shannonCapacity _)) (pow_pos (hpos G) _))
  change Real.log (shannonCapacity (strongPower G k)) = Real.log (shannonCapacity G ^ k)
  rw [Real.log_pow]
  apply tendsto_nhds_unique (log_indep_root_tendsto (strongPower G k))
  refine ((log_indep_root_tendsto G).comp hsub |>.const_mul (k : ℝ)).congr fun n => ?_
  let e : (Fin n → Fin k → W) ≃ (Fin (k * n) → W) :=
    (Equiv.curry (Fin n) (Fin k) W).symm.trans <|
      Equiv.arrowCongr ((Equiv.prodComm _ _).trans finProdFinEquiv) (Equiv.refl W)
  let E : strongPower (strongPower G k) n ≃g strongPower G (k * n) :=
    iso_of_close e fun x y => by
      change Close (familyProduct (fun _ : Fin (k * n) => G)) _ _ ↔
        Close (familyProduct (fun _ : Fin n => strongPower G k)) _ _
      simp only [familyProduct_close]
      change (∀ t, Close G (e x t) (e y t)) ↔
        (∀ a, Close (familyProduct (fun _ : Fin k => G)) (x a) (y a))
      simp only [familyProduct_close]
      let f : Fin n × Fin k ≃ Fin (k * n) := (Equiv.prodComm _ _).trans finProdFinEquiv
      exact ⟨fun h a b => by simpa [e, f] using h (f (a, b)),
        fun h t => by simpa [e, f] using h (f.symm t).1 (f.symm t).2⟩
  change (k : ℝ) * (Real.log (indepNumber (strongPower G (k * n)) : ℝ) /
    (k * n : ℕ)) = _
  rw [family_indep_relabel E, Nat.cast_mul]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp

/-- Each tag word specifies the product of the graphs at its coordinates. -/
private def taggedPowerIso (G : ∀ i, SimpleGraph (V i)) (n : ℕ) :
    familyUnion (fun t : Fin n → I => familyProduct (fun j => G (t j))) ≃g
      strongPower (familyUnion G) n := by
  let e : (Σ t : Fin n → I, ∀ j, V (t j)) ≃ (Fin n → Σ i, V i) :=
    ⟨fun x j => ⟨x.1 j, x.2 j⟩, fun x => ⟨fun j => (x j).1, fun j => (x j).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  apply iso_of_close e
  rintro ⟨t, x⟩ ⟨s, y⟩
  change Close (familyProduct (fun _ : Fin n => familyUnion G)) _ _ ↔ _
  rw [familyProduct_close]
  change (∀ j, Close (familyUnion G) ⟨t j, x j⟩ ⟨s j, y j⟩) ↔ _
  rw [familyUnion_close]
  simp only [familyUnion_close]
  constructor
  · intro h
    have he : s = t := funext fun j => (h j).choose
    subst s
    exact ⟨rfl, (familyProduct_close _ _ _).2 fun j => (h j).choose_spec⟩
  · rintro ⟨h, hc⟩ j
    subst s
    exact ⟨rfl, (familyProduct_close _ _ _).1 hc j⟩

omit [DecidableEq I] [∀ i, Nonempty (V i)] in
/-- Partition a union power into its tag words. -/
theorem indep_union_power_eq_sum (G : ∀ i, SimpleGraph (V i)) (n : ℕ) :
    indepNumber (strongPower (familyUnion G) n) =
      ∑ t : Fin n → I, indepNumber (familyProduct (fun j => G (t j))) :=
  (family_indep_relabel (taggedPowerIso G n)).symm.trans (dependent_union_indep _)

/-- The product for one tag word is a product of strong powers of each component. -/
noncomputable def tagSlotsIso (G : ∀ i, SimpleGraph (V i)) {n : ℕ} (t : Fin n → I) :
    familyProduct (fun i => strongPower (G i) (Fintype.card {j : Fin n // t j = i})) ≃g
      familyProduct (fun j => G (t j)) := by
  let f (i : I) := Fintype.equivFin {j : Fin n // t j = i}
  let transport (i : I) (j : {j : Fin n // t j = i}) : V (t j) ≃ V i :=
    Equiv.cast (congrArg V j.property)
  let e : (∀ i, Fin (Fintype.card {j : Fin n // t j = i}) → V i) ≃ (∀ j, V (t j)) :=
    (Equiv.piCongrFiberwise (f := t) (fun i =>
      (Equiv.piCongrRight (transport i)).trans (Equiv.arrowCongr (f i) (Equiv.refl (V i))))).symm
  apply iso_of_close e
  intro x y
  simp only [familyProduct_close]
  change (∀ j, Close (G (t j)) (x (t j) (f _ ⟨j, rfl⟩)) (y (t j) (f _ ⟨j, rfl⟩))) ↔
    (∀ i, Close (familyProduct (fun _ : Fin (Fintype.card {j : Fin n // t j = i}) => G i)) (x i) (y i))
  simp only [familyProduct_close]
  constructor
  · intro h i k
    obtain ⟨⟨j, hj⟩, he⟩ := (f i).surjective k
    subst i
    rw [← he]
    exact h j
  · exact fun h j => h (t j) _

/-- Split a common initial block from the coordinate powers. -/
def mixedPowerIso (G : ∀ i, SimpleGraph (V i)) (a b : I → ℕ) :
    familyProduct (fun i => strongPower (G i) (a i + b i)) ≃g
      strongProd (familyProduct (fun i => strongPower (G i) (a i)))
        (familyProduct (fun i => strongPower (G i) (b i))) := by
  let f (i : I) := Equiv.arrowCongr (finSumFinEquiv (m := a i) (n := b i)).symm (Equiv.refl (V i)) |>.trans
    (Equiv.sumArrowEquivProdArrow (Fin (a i)) (Fin (b i)) (V i))
  let e : (∀ i, Fin (a i + b i) → V i) ≃ ((∀ i, Fin (a i) → V i) × (∀ i, Fin (b i) → V i)) :=
    ⟨fun x => (fun i => (f i (x i)).1, fun i => (f i (x i)).2),
      fun y i => (f i).symm (y.1 i, y.2 i),
      fun x => funext fun i => (f i).symm_apply_apply (x i),
      fun y => Prod.ext (funext fun i => congrArg Prod.fst ((f i).apply_symm_apply _))
        (funext fun i => congrArg Prod.snd ((f i).apply_symm_apply _))⟩
  apply iso_of_close e
  intro x y
  rw [strongProd_close]
  simp only [familyProduct_close]
  change ((∀ i, Close (familyProduct (fun _ : Fin (a i) => G i)) ((e x).1 i) ((e y).1 i)) ∧
      (∀ i, Close (familyProduct (fun _ : Fin (b i) => G i)) ((e x).2 i) ((e y).2 i))) ↔
    (∀ i, Close (familyProduct (fun _ : Fin (a i + b i) => G i)) (x i) (y i))
  simp only [familyProduct_close]
  constructor
  · rintro ⟨h₁, h₂⟩ i j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · exact h₁ i j
    · exact h₂ i j
  · exact fun h => ⟨fun i j => h i (finSumFinEquiv (Sum.inl j)),
      fun i j => h i (finSumFinEquiv (Sum.inr j))⟩

section Binary

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Product codes from independent sets in the two factors. -/
theorem strongProd_indep_ge (G : SimpleGraph A) (H : SimpleGraph B) :
    indepNumber G * indepNumber H ≤ indepNumber (strongProd G H) := by
  classical
  obtain ⟨S, hS, hs⟩ := exists_indepSet_card_eq_indepNumber G
  obtain ⟨T, hT, ht⟩ := exists_indepSet_card_eq_indepNumber H
  rw [← hs, ← ht, ← Finset.card_product]
  apply card_le_indepNumber
  intro x hx y hy h
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_product.mp hy
  exact h.1 (Prod.ext (h.2.1.resolve_right (hS _ hx₁ _ hy₁))
    (h.2.2.resolve_right (hT _ hx₂ _ hy₂)))

/-- Supermultiplicativity of Shannon capacity for the binary strong product. -/
theorem strongProd_capacity_ge [Nonempty A] [Nonempty B] (G : SimpleGraph A) (H : SimpleGraph B) :
    shannonCapacity G * shannonCapacity H ≤ shannonCapacity (strongProd G H) := by
  refine le_of_tendsto_of_tendsto' ((indep_root_tendsto G).mul (indep_root_tendsto H))
    (indep_root_tendsto _) fun n => ?_
  let e : ((Fin n → A) × (Fin n → B)) ≃ (Fin n → A × B) :=
    ⟨fun x j => (x.1 j, x.2 j), fun x => (fun j => (x j).1, fun j => (x j).2),
      fun _ => rfl, fun _ => rfl⟩
  let E : strongProd (strongPower G n) (strongPower H n) ≃g strongPower (strongProd G H) n :=
    iso_of_close e fun x y => by
      change Close (familyProduct (fun _ : Fin n => strongProd G H)) _ _ ↔ _
      rw [familyProduct_close, strongProd_close]
      change (∀ j, Close (strongProd G H) (x.1 j, x.2 j) (y.1 j, y.2 j)) ↔
        Close (familyProduct (fun _ : Fin n => G)) x.1 y.1 ∧
          Close (familyProduct (fun _ : Fin n => H)) x.2 y.2
      simp only [familyProduct_close, strongProd_close, forall_and]
  change (indepNumber (strongPower G n) : ℝ) ^ (1 / (n : ℝ)) *
    (indepNumber (strongPower H n) : ℝ) ^ (1 / (n : ℝ)) ≤ _
  rw [← family_indep_relabel E, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast strongProd_indep_ge (strongPower G n) (strongPower H n)) (by positivity)

end Binary

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
