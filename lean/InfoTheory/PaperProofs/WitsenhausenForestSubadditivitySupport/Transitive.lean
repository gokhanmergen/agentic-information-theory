import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Pentagon

open InfoTheory InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V W : Type*} [Fintype V] [Fintype W]

def VertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ v w, ∃ e : G ≃g G, e v = w

noncomputable def asymptoticChromatic (G : SimpleGraph V) : ℝ :=
  (2 : ℝ) ^ witsenhausenRate G

/-- Koulgi, Tuncel, Regunathan and Rose, Proc. Canadian Workshop on Information Theory,
2001, Sec. III, equation (12). This is the exponential form of
`R(G) + log₂ Θ(G) = log₂ |V|` for vertex-transitive graphs. -/
def TransitiveRateIdentity (V : Type*) [Fintype V] [Nonempty V] : Prop :=
  ∀ (G : SimpleGraph V), VertexTransitive G →
    asymptoticChromatic G * shannonCapacity G = Fintype.card V

omit [Fintype V] [Fintype W] in
theorem orProd_vertexTransitive {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : VertexTransitive G) (hH : VertexTransitive H) : VertexTransitive (orProd G H) := by
  rintro ⟨v, w⟩ ⟨v', w'⟩
  obtain ⟨e, he⟩ := hG v v'
  obtain ⟨f, hf⟩ := hH w w'
  let E : orProd G H ≃g orProd G H :=
    ⟨Equiv.prodCongr e.toEquiv f.toEquiv, by
      intro a b
      change G.Adj (e a.1) (e b.1) ∨ H.Adj (f a.2) (f b.2) ↔ G.Adj a.1 b.1 ∨ H.Adj a.2 b.2
      rw [e.map_adj_iff, f.map_adj_iff]⟩
  exact ⟨E, Prod.ext he hf⟩

/-- Proposition 2, the implication for the asymptotic chromatic number of an OR-product. -/
theorem orProd_chromatic_le_of_union_subadd (v : V) (w : W)
    (G : SimpleGraph V) (H : SimpleGraph W)
    (subadd : ∀ F J : SimpleGraph (V × W),
      witsenhausenRate (graphUnion F J) ≤ witsenhausenRate F + witsenhausenRate J) :
    asymptoticChromatic (orProd G H) ≤ asymptoticChromatic G * asymptoticChromatic H := by
  unfold asymptoticChromatic
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (orProd_rate_le_of_union_subadd v w G H subadd)

/-- Proposition 2, the Shannon capacity implication for vertex-transitive factors, using
the published vertex-transitive rate identity. -/
theorem orProd_capacity_ge_of_union_subadd [Nonempty V] [Nonempty W]
    (idV : TransitiveRateIdentity V) (idW : TransitiveRateIdentity W)
    (idVW : TransitiveRateIdentity (V × W))
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : VertexTransitive G) (hH : VertexTransitive H)
    (subadd : ∀ F J : SimpleGraph (V × W),
      witsenhausenRate (graphUnion F J) ≤ witsenhausenRate F + witsenhausenRate J) :
    shannonCapacity G * shannonCapacity H ≤ shannonCapacity (orProd G H) := by
  have hG' := idV G hG
  have hH' := idW H hH
  have hProd := idVW _ (orProd_vertexTransitive hG hH)
  push_cast [Fintype.card_prod] at hProd
  have hχ : 0 < asymptoticChromatic G * asymptoticChromatic H := by unfold asymptoticChromatic; positivity
  have hΘ := InfoTheory.Known.shannonCapacity_nonneg (orProd G H)
  apply le_of_mul_le_mul_left _ hχ
  calc
    asymptoticChromatic G * asymptoticChromatic H * (shannonCapacity G * shannonCapacity H) =
        (asymptoticChromatic G * shannonCapacity G) *
          (asymptoticChromatic H * shannonCapacity H) := by ring
    _ = asymptoticChromatic (orProd G H) * shannonCapacity (orProd G H) := by
      rw [hG', hH', hProd]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (orProd_chromatic_le_of_union_subadd (Classical.choice ‹Nonempty V›)
        (Classical.choice ‹Nonempty W›) G H subadd) hΘ

private theorem indepNumber_orProd_power_ge (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    indepNumber G ^ k * indepNumber (strongPower H k) ≤ indepNumber (strongPower (orProd G H) k) := by
  classical
  obtain ⟨A, hA, hAc⟩ := exists_indepSet_card_eq_indepNumber G
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber (strongPower H k)
  let pack (z : (Fin k → {v // v ∈ A}) × (Fin k → W)) : Fin k → V × W :=
    fun i => (z.1 i, z.2 i)
  have hinj : Function.Injective pack := by
    intro x y h
    exact Prod.ext (funext fun i => Subtype.ext (congrArg Prod.fst (congrFun h i)))
      (funext fun i => congrArg Prod.snd (congrFun h i))
  let T := (Finset.univ ×ˢ S).image pack
  apply le_indepNumber_iff.mpr
  refine ⟨T, ?_, ?_⟩
  · intro x hx y hy h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hz (i : Fin k) : a.2 i = b.2 i ∨ H.Adj (a.2 i) (b.2 i) := by
      rcases h.2 i with heq | hG | hH
      · exact Or.inl (congrArg Prod.snd heq)
      · exact False.elim (hA _ (a.1 i).2 _ (b.1 i).2 hG)
      · exact Or.inr hH
    have heq : a.2 = b.2 := by
      by_contra hne
      exact hS _ (Finset.mem_product.mp ha).2 _ (Finset.mem_product.mp hb).2 ⟨hne, hz⟩
    apply h.1
    funext i
    rcases h.2 i with he | hG | hH
    · exact he
    · exact False.elim (hA _ (a.1 i).2 _ (b.1 i).2 hG)
    · exact False.elim (hH.ne (congrFun heq i))
  · dsimp [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hAc, hSc]

private theorem orProd_indep_capacity_le [Nonempty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    (indepNumber G : ℝ) * shannonCapacity H ≤ shannonCapacity (orProd G H) := by
  have hG : 0 < (indepNumber G : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber G)
  rw [mul_comm, ← le_div_iff₀ hG]
  apply (shannonCapacity_le_iff H).mpr
  intro k hk
  rw [le_div_iff₀ hG, mul_comm]
  have hn : (indepNumber G : ℝ) ^ k * indepNumber (strongPower H k) ≤
      (indepNumber (strongPower (orProd G H) k) : ℝ) := by
    exact_mod_cast indepNumber_orProd_power_ge G H k
  have hp : (((indepNumber G : ℝ) ^ k) ^ (1 / (k : ℝ))) = indepNumber G := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le,
      mul_one_div_cancel (by exact_mod_cast hk.ne'), Real.rpow_one]
  have hc := Real.rpow_le_rpow (by positivity) hn (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), hp] at hc
  exact hc.trans (indepNumber_strongPower_rpow_le_shannonCapacity _ hk)

/-- The Shannon-capacity bound in Corollary 1. -/
theorem corollary1_or_capacity [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    max ((indepNumber G : ℝ) * shannonCapacity H) (shannonCapacity G * indepNumber H) ≤
      shannonCapacity (orProd G H) := by
  apply max_le (orProd_indep_capacity_le G H)
  rw [mul_comm]
  refine (orProd_indep_capacity_le H G).trans ?_
  apply (shannonCapacity_le_iff _).mpr
  intro k hk
  have hα : indepNumber (strongPower (orProd H G) k) ≤ indepNumber (strongPower (orProd G H) k) := by
    apply indepNumber_le_of_injective (fun x : Fin k → W × V => fun i => (x i).swap)
    · intro x y h
      funext i
      exact Prod.ext (congrArg Prod.snd (congrFun h i)) (congrArg Prod.fst (congrFun h i))
    · intro u v h
      refine ⟨fun he => h.ne (congrArg (fun x : Fin k → W × V => fun i => (x i).swap) he),
        fun i => (h.2 i).imp (fun he => Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
          (fun he => Or.symm (show G.Adj (u i).2 (v i).2 ∨ H.Adj (u i).1 (v i).1 from he))⟩
  exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hα) (by positivity)).trans
    (indepNumber_strongPower_rpow_le_shannonCapacity _ hk)

private theorem pentagon_vertexTransitive : VertexTransitive pentagon := by
  intro x y
  let c := y - x
  let e : pentagon ≃g pentagon :=
    ⟨Equiv.addRight c, by
      intro a b
      change pentagon.Adj (a + c) (b + c) ↔ pentagon.Adj a b
      simp [cycleGraph]⟩
  exact ⟨e, by change x + (y - x) = y; ring⟩

/-- Theorem 4, the asymptotic chromatic number of the OR-square, using the published
vertex-transitive rate identity and the kernel-checked Shannon capacity. -/
theorem theorem4_asymptoticChromatic (h : TransitiveRateIdentity (Pentagon × Pentagon)) :
    asymptoticChromatic twoPentagons = 5 := by
  have heq := h twoPentagons (orProd_vertexTransitive pentagon_vertexTransitive pentagon_vertexTransitive)
  have hcard : Fintype.card (Pentagon × Pentagon) = 25 := by decide
  rw [theorem4_shannonCapacity, hcard] at heq
  norm_num at heq
  linarith

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
