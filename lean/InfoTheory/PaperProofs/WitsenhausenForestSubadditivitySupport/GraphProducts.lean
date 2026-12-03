import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Perfect
import InfoTheory.Known.ZeroError

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

open InfoTheory InfoTheory.Known InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators Classical

variable {V W : Type*}

/-- The co-normal product, in which an edge in either factor is sufficient. -/
def orProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∨ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => h.elim (fun hG => Or.inl ((G.adj_comm _ _).mp hG)) (fun hH => Or.inr ((H.adj_comm _ _).mp hH))⟩
  loopless := ⟨fun _ h => h.elim G.irrefl H.irrefl⟩

/-- Replace each vertex by an independent set indexed by `W`. -/
def indepBlowup (G : SimpleGraph V) (W : Type*) : SimpleGraph (V × W) :=
  G.comap Prod.fst

def strongPower_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (k : ℕ) :
    strongPower G k →g strongPower H k :=
  ⟨fun x i => f (x i), by
    intro x y h
    refine ⟨?_, fun i => (h.2 i).imp (congrArg f) (fun h' => f.map_adj h')⟩
    intro heq
    apply h.1
    funext i
    rcases h.2 i with hi | hi
    · exact hi
    · exact False.elim ((f.map_adj hi).ne (congrFun heq i))⟩

private def blowupProjection (G : SimpleGraph V) (W : Type*) : indepBlowup G W →g G :=
  ⟨Prod.fst, fun h => h⟩

private def blowupSection (G : SimpleGraph V) (w : W) : G →g indepBlowup G W :=
  ⟨fun x => (x, w), fun h => h⟩

/-- The integral chromatic-number equality of Proposition 2. -/
theorem strongPower_blowup_chromatic_eq (G : SimpleGraph V) (w : W) (k : ℕ) :
    (strongPower (indepBlowup G W) k).chromaticNumber =
      (strongPower G k).chromaticNumber :=
  le_antisymm
    (SimpleGraph.chromaticNumber_mono_of_hom (strongPower_hom (blowupProjection G W) k))
    (SimpleGraph.chromaticNumber_mono_of_hom (strongPower_hom (blowupSection G w) k))

/-- A finite indexed family of independent sets with nonnegative weights covering each vertex.
Grouping identical sets adds their weights and gives the usual independent-set LP. -/
structure FractionalCover (G : SimpleGraph V) (n : ℕ) where
  sets : Fin n → Finset V
  indep : ∀ i, IsIndepSet G (sets i)
  weight : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  covers : ∀ v, 1 ≤ ∑ i with v ∈ sets i, weight i

noncomputable def fractionalChromatic [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (C : FractionalCover G n), r = ∑ i, C.weight i}

theorem FractionalCover.pullback [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {n : ℕ} (C : FractionalCover H n) :
    ∃ D : FractionalCover G n, D.weight = C.weight := by
  classical
  refine ⟨⟨fun i => Finset.univ.filter (fun v => f v ∈ C.sets i),
    ?_, C.weight, C.nonneg, ?_⟩, rfl⟩
  · intro i x hx y hy h
    exact C.indep i (f x) (Finset.mem_filter.mp hx).2 (f y)
      (Finset.mem_filter.mp hy).2 (f.map_adj h)
  · intro v
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using C.covers (f v)

private theorem fractionalCosts_bdd (G : SimpleGraph V) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (C : FractionalCover G n), r = ∑ i, C.weight i} :=
  ⟨0, by rintro _ ⟨n, C, rfl⟩; exact Finset.sum_nonneg fun i _ => C.nonneg i⟩

private theorem fractionalCosts_nonempty [Fintype V] (G : SimpleGraph V) :
    {r : ℝ | ∃ (n : ℕ) (C : FractionalCover G n), r = ∑ i, C.weight i}.Nonempty := by
  classical
  let e := Fintype.equivFin V
  let C : FractionalCover G (Fintype.card V) :=
    ⟨fun i => {e.symm i}, by
        intro i u hu v hv
        simp only [Finset.mem_singleton] at hu hv
        subst u v
        exact G.irrefl,
      fun _ => 1, fun _ => zero_le_one, by
        intro v
        have hmem : e v ∈ Finset.univ.filter (fun i => v ∈ ({e.symm i} : Finset V)) := by simp
        exact Finset.single_le_sum (fun _ _ => zero_le_one) hmem⟩
  exact ⟨_, _, C, rfl⟩

theorem fractionalChromatic_mono_hom [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    fractionalChromatic G ≤ fractionalChromatic H := by
  apply le_csInf (fractionalCosts_nonempty H)
  rintro _ ⟨n, C, rfl⟩
  obtain ⟨D, hD⟩ := C.pullback f
  exact csInf_le (fractionalCosts_bdd G) ⟨n, D, by rw [hD]⟩

/-- The fractional chromatic-number equality of Proposition 2. -/
theorem strongPower_blowup_fractional_eq [Fintype V] [Fintype W]
    (G : SimpleGraph V) (w : W) (k : ℕ) :
    fractionalChromatic (strongPower (indepBlowup G W) k) =
      fractionalChromatic (strongPower G k) :=
  le_antisymm
    (fractionalChromatic_mono_hom (strongPower_hom (blowupProjection G W) k))
    (fractionalChromatic_mono_hom (strongPower_hom (blowupSection G w) k))

private theorem coverSum_le_of_fiber_card {X : Type*} {G : SimpleGraph V}
    {n : ℕ} (C : FractionalCover G n) (S : Finset X) (f : X → V) (M : ℕ)
    (h : ∀ i, (S.filter (fun x => f x ∈ C.sets i)).card ≤ M) :
    (S.card : ℝ) ≤ (∑ i, C.weight i) * M := by
  classical
  calc
    (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ S, ∑ i with f x ∈ C.sets i, C.weight i :=
      Finset.sum_le_sum fun x _ => C.covers (f x)
    _ = ∑ i, ∑ x ∈ S with f x ∈ C.sets i, C.weight i := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ i, C.weight i * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm (C.weight i)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (C.nonneg i)
    _ = _ := (Finset.sum_mul ..).symm

/-- Rosenfeld–Hales fractional clique-slice inequality, as stated in the manuscript. -/
theorem indepNumber_strongProd_le_fractional [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (indepNumber (strongProd G H) : ℝ) ≤ fractionalChromatic Gᶜ * indepNumber H := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_indepSet_card_eq_indepNumber (strongProd G H)
  rw [← hScard]
  by_cases hzero : indepNumber H = 0
  · have hcard : S.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p _
      have hsingle : IsIndepSet H {p.2} := by
        intro x hx y hy
        simp only [Finset.mem_singleton] at hx hy
        subst x
        subst y
        exact H.irrefl
      have := card_le_indepNumber hsingle
      simpa [hzero] using this
    simp [hzero, hcard]
  have hpos : 0 < (indepNumber H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  apply (div_le_iff₀ hpos).mp
  apply le_csInf (fractionalCosts_nonempty Gᶜ)
  rintro _ ⟨n, C, rfl⟩
  apply (div_le_iff₀ hpos).mpr
  apply coverSum_le_of_fiber_card C S Prod.fst
  intro i
  let T := S.filter (fun x => x.1 ∈ C.sets i)
  have hhead (x y : V × W) (hx : x ∈ T) (hy : y ∈ T) : x.1 = y.1 ∨ G.Adj x.1 y.1 := by
    by_contra! hn
    exact C.indep i _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2
      ((G.compl_adj _ _).mpr hn)
  have hinj : Set.InjOn Prod.snd (↑T : Set (V × W)) := by
    intro x hx y hy hxy
    by_contra hn
    exact hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      ⟨hn, hhead x y hx hy, Or.inl hxy⟩
  change T.card ≤ _
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_indepNumber
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  exact hS p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
    ⟨fun he => hxy.ne (congrArg Prod.snd he), hhead p q hp hq, Or.inr hxy⟩

private theorem witsenhausenCosts_bdd [Fintype V] (G : SimpleGraph V) :
    BddBelow {r : ℝ | ∃ (k m : ℕ) (c : (Fin k → V) → Fin m), 0 < k ∧ 0 < m ∧
      (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (k : ℝ)} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨k, m, c, hk, hm, hc, rfl⟩
  exact div_nonneg (by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_nonneg (by norm_num))) (by positivity)

private theorem witsenhausenCosts_nonempty [Fintype V] (G : SimpleGraph V) :
    {r : ℝ | ∃ (k m : ℕ) (c : (Fin k → V) → Fin m), 0 < k ∧ 0 < m ∧
      (∀ x y, (strongPower G k).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (k : ℝ)}.Nonempty := by
  let e := Fintype.equivFin (Fin 1 → V)
  exact ⟨_, 1, Fintype.card (Fin 1 → V) + 1, Fin.castSucc ∘ e, one_pos,
    Nat.succ_pos _, fun x y h => fun he => h.ne (e.injective (Fin.castSucc_injective _ he)), rfl⟩

theorem witsenhausenRate_mono_hom [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    witsenhausenRate G ≤ witsenhausenRate H := by
  apply le_csInf (witsenhausenCosts_nonempty H)
  rintro _ ⟨k, m, c, hk, hm, hc, rfl⟩
  refine csInf_le (witsenhausenCosts_bdd G) ⟨k, m, c ∘ strongPower_hom f k, hk, hm, ?_, rfl⟩
  exact fun x y h => hc _ _ ((strongPower_hom f k).map_adj h)

theorem blowup_rate_eq [Fintype V] [Fintype W] (G : SimpleGraph V) (w : W) :
    witsenhausenRate (indepBlowup G W) = witsenhausenRate G :=
  le_antisymm (witsenhausenRate_mono_hom (blowupProjection G W))
    (witsenhausenRate_mono_hom (blowupSection G w))

/-- Witsenhausen-rate form of the OR-product implication in Proposition 2. -/
theorem orProd_rate_le_of_union_subadd [Fintype V] [Fintype W] (v : V) (w : W)
    (G : SimpleGraph V) (H : SimpleGraph W)
    (subadd : ∀ F J : SimpleGraph (V × W),
      witsenhausenRate (graphUnion F J) ≤ witsenhausenRate F + witsenhausenRate J) :
    witsenhausenRate (orProd G H) ≤ witsenhausenRate G + witsenhausenRate H := by
  let second : SimpleGraph (V × W) := H.comap Prod.snd
  have hout : orProd G H = graphUnion (indepBlowup G W) second := by ext; rfl
  have hr : witsenhausenRate second = witsenhausenRate H :=
    le_antisymm (witsenhausenRate_mono_hom ⟨Prod.snd, fun h => h⟩)
      (witsenhausenRate_mono_hom ⟨fun y => (v, y), fun h => h⟩)
  rw [hout, ← blowup_rate_eq G w, ← hr]
  exact subadd _ _

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
