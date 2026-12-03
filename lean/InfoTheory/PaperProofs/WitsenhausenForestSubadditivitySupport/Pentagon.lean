import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.GraphProducts
import InfoTheory.Known.ZeroError

open InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V W : Type*}

open scoped BigOperators

abbrev Pentagon := ZMod 5
abbrev pentagon := cycleGraph 5
abbrev twoPentagons := orProd pentagon pentagon

theorem orProd_indepNumber [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    indepNumber (orProd G H) = indepNumber G * indepNumber H := by
  classical
  apply le_antisymm
  · apply indepNumber_le_iff.mpr
    intro S hS
    have hproj₁ : IsIndepSet G (S.image Prod.fst) := by
      intro x hx y hy ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hS u hu v hv (Or.inl ha)
    have hproj₂ : IsIndepSet H (S.image Prod.snd) := by
      intro x hx y hy ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hS u hu v hv (Or.inr ha)
    calc
      S.card ≤ (S.image Prod.fst ×ˢ S.image Prod.snd).card :=
        Finset.card_le_card fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      _ ≤ _ := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul (card_le_indepNumber hproj₁) (card_le_indepNumber hproj₂)
  · obtain ⟨S, hS, hs⟩ := exists_indepSet_card_eq_indepNumber G
    obtain ⟨T, hT, ht⟩ := exists_indepSet_card_eq_indepNumber H
    apply le_indepNumber_iff.mpr
    refine ⟨S ×ˢ T, ?_, by rw [Finset.card_product, hs, ht]⟩
    intro a ha b hb hadj
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
    rcases hadj with h | h
    · exact hS _ ha₁ _ hb₁ h
    · exact hT _ ha₂ _ hb₂ h

private theorem strongPower_cons_card_le_of_cliques {V C : Type*} [Fintype V] [Fintype C]
    (G : SimpleGraph V) (q : V → C) (hq : ∀ a b, q a = q b → a = b ∨ G.Adj a b)
    (k : ℕ) :
    indepNumber (strongPower G (k + 1)) ≤ Fintype.card C * indepNumber (strongPower G k) := by
  classical
  apply indepNumber_le_iff.mpr
  intro S hS
  let fiber : C → Finset (Fin (k + 1) → V) := fun c => S.filter (fun x => q (x 0) = c)
  have cover : Finset.univ.biUnion fiber = S := by
    ext x
    simp [fiber]
  have disj : (↑(Finset.univ : Finset C) : Set C).PairwiseDisjoint fiber := by
    intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact hne (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
  have bound (c : C) : (fiber c).card ≤ indepNumber (strongPower G k) := by
    have hhead (x y) (hx : x ∈ fiber c) (hy : y ∈ fiber c) :=
      hq (x 0) (y 0) ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hinj : Set.InjOn Fin.tail (↑(fiber c) : Set (Fin (k + 1) → V)) := by
      intro x hx y hy heq
      by_contra hn
      apply hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      exact ⟨hn, Fin.cases (hhead x y hx hy) fun i => Or.inl (congrFun heq i)⟩
    rw [← Finset.card_image_of_injOn hinj]
    apply card_le_indepNumber
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    apply hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    exact ⟨fun h => hab.ne (congrArg Fin.tail h), Fin.cases (hhead x y hx hy) hab.2⟩
  rw [← cover, Finset.card_biUnion disj]
  simpa using Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => bound c)

private theorem twoPentagons_clique_partition (a b : Pentagon × Pentagon)
    (h : a.2 - 2 * a.1 = b.2 - 2 * b.1) : a = b ∨ twoPentagons.Adj a b := by
  change a = b ∨ pentagon.Adj a.1 b.1 ∨ pentagon.Adj a.2 b.2
  revert a b
  decide

private theorem pentagon_double_nonedge :
    ∀ a b : Pentagon, pentagon.Adj a b → 2 * a ≠ 2 * b ∧ ¬ pentagon.Adj (2 * a) (2 * b) := by
  decide

private theorem strongPower_one_indepNumber (G : SimpleGraph V) [Fintype V] :
    indepNumber (strongPower G 1) = indepNumber G := by
  apply le_antisymm ?_ (indepNumber_le_indepNumber_strongPower_one G)
  apply indepNumber_le_of_injective (fun x : Fin 1 → V => x 0)
  · intro x y h
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact h
  · intro x y h
    exact ⟨fun he => h.ne (congrFun he 0), fun i => Or.inr (by rwa [show i = 0 from Subsingleton.elim _ _])⟩

private theorem twoPentagons_upper (k : ℕ) :
    indepNumber (strongPower twoPentagons (k + 1)) ≤ 4 * 5 ^ k := by
  induction k with
  | zero => simp [strongPower_one_indepNumber, orProd_indepNumber, indepNumber_cycle5]
  | succ k ih =>
    have h := strongPower_cons_card_le_of_cliques twoPentagons
      (fun a => a.2 - 2 * a.1) twoPentagons_clique_partition (k + 1)
    have hc : Fintype.card Pentagon = 5 := by decide
    rw [hc] at h
    calc
      _ ≤ 5 * indepNumber (strongPower twoPentagons (k + 1)) := h
      _ ≤ 5 * (4 * 5 ^ k) := Nat.mul_le_mul_left _ ih
      _ = 4 * 5 ^ (k + 1) := by rw [pow_succ]; ac_rfl

private def pathVertices {k : ℕ} (a : Fin 2) (z : Fin k → Pentagon) (b : Fin 2) :
    Fin (k + 2) → Pentagon :=
  Fin.cons (a.val : Pentagon) (Fin.snoc (α := fun _ => Pentagon) z (2 * (b.val : Pentagon)))

private def pathWord {k : ℕ} (params : Fin 2 × (Fin k → Pentagon) × Fin 2) :
    Fin (k + 1) → Pentagon × Pentagon :=
  let u := pathVertices params.1 params.2.1 params.2.2
  fun i => (2 * u i.castSucc, u i.succ)

private theorem pathWord_param_injective {k : ℕ} :
    Function.Injective (@pathWord k) := by
  rintro ⟨a, z, b⟩ ⟨a', z', b'⟩ h
  have ha : ∀ a a' : Fin 2, 2 * (a.val : Pentagon) = 2 * (a'.val : Pentagon) → a = a' := by
    decide
  have ha' := congrArg Prod.fst (congrFun h 0)
  change 2 * (a.val : Pentagon) = 2 * (a'.val : Pentagon) at ha'
  have hb' := congrArg Prod.snd (congrFun h (Fin.last k))
  change Fin.snoc (α := fun _ => Pentagon) z (2 * (b.val : Pentagon)) (Fin.last k) =
    Fin.snoc (α := fun _ => Pentagon) z' (2 * (b'.val : Pentagon)) (Fin.last k) at hb'
  simp only [Fin.snoc_last] at hb'
  have hz : z = z' := by
    funext i
    have hi := congrArg Prod.snd (congrFun h i.castSucc)
    change Fin.snoc (α := fun _ => Pentagon) z (2 * (b.val : Pentagon)) i.castSucc =
      Fin.snoc (α := fun _ => Pentagon) z' (2 * (b'.val : Pentagon)) i.castSucc at hi
    simpa only [Fin.snoc_castSucc] using hi
  rw [ha a a' ha', ha b b' hb', hz]

private theorem pathWord_indep {k : ℕ} (p q : Fin 2 × (Fin k → Pentagon) × Fin 2) :
    ¬ (strongPower twoPentagons (k + 1)).Adj (pathWord p) (pathWord q) := by
  let u := pathVertices p.1 p.2.1 p.2.2
  let v := pathVertices q.1 q.2.1 q.2.2
  intro h
  have endpoint₀ : u 0 = v 0 ∨ pentagon.Adj (u 0) (v 0) := by
    have h₀ : ∀ a b : Fin 2, (a.val : Pentagon) = b.val ∨ pentagon.Adj (a.val : Pentagon) b.val := by
      decide
    exact h₀ p.1 q.1
  have endpoint₁ : ¬ pentagon.Adj (u (Fin.last (k + 1))) (v (Fin.last (k + 1))) := by
    have h₁ : ∀ a b : Fin 2, ¬ pentagon.Adj (2 * (a.val : Pentagon)) (2 * (b.val : Pentagon)) := by
      decide
    simpa [u, v, pathVertices] using h₁ p.2.2 q.2.2
  have next (i : Fin (k + 1)) (hi : u i.castSucc = v i.castSucc ∨
      pentagon.Adj (u i.castSucc) (v i.castSucc)) :
      (u i.succ = v i.succ ∨ pentagon.Adj (u i.succ) (v i.succ)) ∧
      (pentagon.Adj (u i.castSucc) (v i.castSucc) → pentagon.Adj (u i.succ) (v i.succ)) := by
    have hc := h.2 i
    change ((2 * u i.castSucc, u i.succ) = (2 * v i.castSucc, v i.succ)) ∨
      pentagon.Adj (2 * u i.castSucc) (2 * v i.castSucc) ∨
      pentagon.Adj (u i.succ) (v i.succ) at hc
    rcases hc with he | hfirst | hsecond
    · exact ⟨Or.inl (congrArg Prod.snd he),
        fun hadj => False.elim ((pentagon_double_nonedge _ _ hadj).1 (congrArg Prod.fst he))⟩
    · exfalso
      rcases hi with hi | hi
      · exact hfirst.ne (congrArg (2 * ·) hi)
      · exact (pentagon_double_nonedge _ _ hi).2 hfirst
    · exact ⟨Or.inr hsecond, fun _ => hsecond⟩
  have every (i : Fin (k + 2)) : u i = v i ∨ pentagon.Adj (u i) (v i) := by
    induction i using Fin.induction with
    | zero => exact endpoint₀
    | succ i ih => exact (next i ih).1
  have backward (i : Fin (k + 2)) : u i = v i := by
    induction i using Fin.reverseInduction with
    | last => exact (every _).resolve_right endpoint₁
    | cast i ih =>
      exact (every _).resolve_right fun hi => ((next i (every _)).2 hi).ne ih
  apply h.1
  funext i
  exact Prod.ext (congrArg (2 * ·) (backward i.castSucc)) (backward i.succ)

private theorem twoPentagons_lower (k : ℕ) :
    4 * 5 ^ k ≤ indepNumber (strongPower twoPentagons (k + 1)) := by
  classical
  let S := Finset.univ.image (@pathWord k)
  apply le_indepNumber_iff.mpr
  refine ⟨S, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    exact pathWord_indep a b
  · have hcard : Fintype.card Pentagon = 5 := by decide
    change _ ≤ (Finset.univ.image _).card
    rw [Finset.card_image_of_injective _ pathWord_param_injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, hcard]
    omega

/-- Theorem 4, exact all-powers formula. -/
theorem theorem4_indepNumber (k : ℕ) (hk : 0 < k) :
    indepNumber (strongPower twoPentagons k) = 4 * 5 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ k => simpa using le_antisymm (twoPentagons_upper k) (twoPentagons_lower k)

private theorem twoPentagons_blockRate (k : ℕ) (hk : 0 < k) :
    (indepNumber (strongPower twoPentagons k) : ℝ) ^ (1 / (k : ℝ)) =
      5 * (4 / 5 : ℝ) ^ (1 / (k : ℝ)) := by
  have hK : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hfactor : (indepNumber (strongPower twoPentagons k) : ℝ) = 5 ^ k * (4 / 5) := by
    cases k with
    | zero => omega
    | succ k =>
      rw [theorem4_indepNumber _ hk]
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      rw [pow_succ]
      ring
  rw [hfactor, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hK, Real.rpow_one]

/-- Theorem 4, the Shannon capacity consequence. -/
theorem theorem4_shannonCapacity : shannonCapacity twoPentagons = 5 := by
  apply le_antisymm
  · apply (shannonCapacity_le_iff _).mpr
    intro k hk
    rw [twoPentagons_blockRate k hk]
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 : ℝ) / 5 ≤ 1) (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
    rw [Real.one_rpow] at h
    linarith
  · have hdiv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hpow := (Real.continuousAt_const_rpow (a := (4 / 5 : ℝ)) (b := 0)
      (by norm_num)).tendsto.comp hdiv
    have hlim : Filter.Tendsto (fun k : ℕ => 5 * (4 / 5 : ℝ) ^ (1 / (k : ℝ)))
        Filter.atTop (nhds 5) := by
      simpa [Function.comp_def] using hpow.const_mul (5 : ℝ)
    apply le_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [← twoPentagons_blockRate k hk]
    exact indepNumber_strongPower_rpow_le_shannonCapacity _ hk

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
