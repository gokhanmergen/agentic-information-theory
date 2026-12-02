import InfoTheory.Known.ZeroError
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Theorem 1(a),(b),(c): Berge-hyperforest characterization and the Euler budget

Partitions `𝒫₁, …, 𝒫ₛ` of `[K]` are encoded by labellings `b j : Fin K → ι`; the blocks of
`𝒫ⱼ` are the non-empty fibres of `b j`. The incidence bipartite graph `incGraph b` lives on
`Fin K ⊕ (Fin s × ι)`, with `k ~ (j, i)` iff `b j k = i`. (Labels `(j, i)` with an empty fibre
are isolated vertices; they do not affect acyclicity.)

* `hyperforest_pair` (Thm 1(a), pairwise form): if `incGraph b` is acyclic and, for every block
  `B` of every `𝒫ⱼ`, `u_B` and `v_B` are equal or separated (distinct and non-adjacent in `Gⱼ`)
  at some coordinate of `B`, then `u, v` are not adjacent in `(G₁ ∪ ⋯ ∪ Gₛ)^{⊠K}`.
* `hyperforest_sufficiency` (Thm 1(a), set form): every block-factorized set
  `S({I_{j,B}})` built from independent sets `I_{j,B}` of `Gⱼ^{⊠|B|}` is independent in
  `(⨆ⱼ Gⱼ)^{⊠K}`.
* `hyperforest_necessity_pair`, `hyperforest_necessity` (Thm 1(b)): if every `Gⱼ` has a private
  edge and all block-factorized sets are independent, the incidence graph is acyclic. The cycle
  is read off Mathlib's `Walk.IsCycle` through its darts (`exists_orientation_of_not_isAcyclic`).
* `euler_budget` (Thm 1(c)): if `incGraph b` is acyclic and `K ≥ 1`, then
  `s·K + 1 ≤ K + ∑ⱼ |𝒫ⱼ|`, i.e. `∑ⱼ ∑_{B ∈ 𝒫ⱼ} (|B| - 1) ≤ K - 1`.

The proof of (a) is a counting version of the paper's orientation argument: the orientation
gives an injection from the vertex set `D ⊔ 𝒰` into the edges of the induced subgraph, and a
finite forest has fewer edges than vertices (`IsAcyclic.ncard_edgeSet_add_one_le_card`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

/-- Incidence relation: coordinate `k` lies in block `(j, i)` (i.e. `b j k = i`). -/
def incRel {K s : ℕ} {ι : Type*} (b : Fin s → Fin K → ι) : Fin K ⊕ (Fin s × ι) →
    Fin K ⊕ (Fin s × ι) → Prop
  | .inl k, .inr p => b p.1 k = p.2
  | _, _ => False

/-- The incidence bipartite graph `𝓘(𝓗)` of the hypergraph `([K], ⊔ⱼ 𝒫ⱼ)`. -/
def incGraph {K s : ℕ} {ι : Type*} (b : Fin s → Fin K → ι) :
    SimpleGraph (Fin K ⊕ (Fin s × ι)) where
  Adj p q := incRel b p q ∨ incRel b q p
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by rcases p with k | ⟨j, i⟩ <;> simp [incRel] at h⟩

/-- A finite non-empty set `W` with a map `N` sending each `w ∈ W` to a neighbour in `W`, never
straight back (`N (N w) ≠ w`), forces a cycle. -/
theorem not_isAcyclic_of_nxt {α : Type*} (H : SimpleGraph α) (W : Set α) (hW : W.Finite)
    (hne : W.Nonempty) (N : α → α) (hN : ∀ w ∈ W, N w ∈ W) (hadj : ∀ w ∈ W, H.Adj w (N w))
    (hback : ∀ w ∈ W, N (N w) ≠ w) : ¬ H.IsAcyclic := by
  intro hac
  have : Finite W := hW.to_subtype
  have : Nonempty W := hne.to_subtype
  have hbound := (hac.induce W).ncard_edgeSet_add_one_le_card
  let out : W → (H.induce W).edgeSet := fun w =>
    ⟨s(w, ⟨N w, hN w w.2⟩), (SimpleGraph.mem_edgeSet _).2 (hadj w w.2)⟩
  have hinj : Function.Injective out := by
    intro w w' h
    have h' : s(w, (⟨N w, hN w w.2⟩ : W)) = s(w', ⟨N w', hN w' w'.2⟩) :=
      congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have e1 : (w : α) = N w' := congrArg Subtype.val h1
      have e2 : N w = (w' : α) := congrArg Subtype.val h2
      apply hback w' w'.2
      rw [← e1, e2]
  have hcard := Nat.card_le_card_of_injective out hinj
  have := Nat.card_coe_set_eq (H.induce W).edgeSet
  omega

variable {V ι : Type*} {K s : ℕ}

/-- **Theorem 1(a), pairwise form** (any `s`, arbitrary graphs `G₁, …, Gₛ`). The hypothesis
`hblock` says exactly that for every block `B = (b j)⁻¹(i)`, the restrictions `u_B, v_B` are
equal or non-adjacent in `Gⱼ^{⊠|B|}`. -/
theorem hyperforest_pair [Finite ι] (G : Fin s → SimpleGraph V) (b : Fin s → Fin K → ι)
    (hacyc : (incGraph b).IsAcyclic) (u v : Fin K → V)
    (hblock : ∀ j i, (∃ k, b j k = i ∧ u k ≠ v k) →
      ∃ k, b j k = i ∧ u k ≠ v k ∧ ¬ (G j).Adj (u k) (v k)) :
    ¬ (strongPower (⨆ j, G j) K).Adj u v := by
  classical
  intro hadj
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hadj.1
  have hf : ∀ k, u k ≠ v k → ∃ j, (G j).Adj (u k) (v k) := by
    intro k hk
    rcases hadj.2 k with h | h
    · exact absurd h hk
    · exact SimpleGraph.iSup_adj.1 h
  have : Nonempty (Fin s) := ⟨(hf k₀ hk₀).choose⟩
  have : Nonempty (Fin K) := ⟨k₀⟩
  choose! f hf using hf
  choose! g hg using hblock
  -- the successor map on `Fin K ⊕ (Fin s × ι)` and the active vertex set `D ⊔ 𝒰`
  let N : Fin K ⊕ (Fin s × ι) → Fin K ⊕ (Fin s × ι) :=
    Sum.elim (fun k => Sum.inr (f k, b (f k) k)) (fun p => Sum.inl (g p.1 p.2))
  let W : Set (Fin K ⊕ (Fin s × ι)) :=
    {w | Sum.elim (fun k => u k ≠ v k) (fun p => ∃ k, b p.1 k = p.2 ∧ u k ≠ v k) w}
  refine not_isAcyclic_of_nxt (incGraph b) W (Set.toFinite W) ⟨.inl k₀, hk₀⟩ N ?_ ?_ ?_ hacyc
  · rintro (k | ⟨j, i⟩) hw
    · exact ⟨k, rfl, hw⟩
    · exact (hg j i hw).2.1
  · rintro (k | ⟨j, i⟩) hw
    · exact Or.inl (show b (f k) k = b (f k) k from rfl)
    · exact Or.inr (show b j (g j i) = i from (hg j i hw).1)
  · rintro (k | ⟨j, i⟩) hw heq
    · -- `N (N (inl k)) = inl (g (f k) (b (f k) k))`
      have hk : g (f k) (b (f k) k) = k := Sum.inl_injective heq
      have := (hg (f k) (b (f k) k) ⟨k, rfl, hw⟩).2.2
      rw [hk] at this
      exact this (hf k hw)
    · -- `N (N (inr (j, i))) = inr (f (g j i), b (f (g j i)) (g j i))`
      have hp := Sum.inr_injective heq
      simp only [Prod.mk.injEq] at hp
      obtain ⟨hgi, hgu, hgadj⟩ := hg j i hw
      have := hf (g j i) hgu
      rw [hp.1] at this
      exact hgadj this

/-- Restriction `v_B` of `v` to the block `B = (b j)⁻¹(i)`, as a tuple in `V^{|B|}` (via the
canonical enumeration `Fintype.equivFin` of the block). -/
noncomputable def restrictBlock [DecidableEq ι] (b : Fin s → Fin K → ι) (j : Fin s) (i : ι)
    (v : Fin K → V) : Fin (Fintype.card {k // b j k = i}) → V :=
  fun r => v ((Fintype.equivFin {k // b j k = i}).symm r).1

/-- The block-factorized set `S({I_{j,B}}) = {v : v_B ∈ I_{j,B} for all j, B}` (eq.
(block-fact)). -/
def blockFactorized [DecidableEq ι] (b : Fin s → Fin K → ι)
    (I : ∀ (j : Fin s) (i : ι), Finset (Fin (Fintype.card {k // b j k = i}) → V)) :
    Set (Fin K → V) :=
  { v | ∀ j i, restrictBlock b j i v ∈ I j i }

/-- **Theorem 1(a)** (sufficiency, arbitrary `G₁, …, Gₛ`, any `s`): if the incidence graph is
acyclic, every block-factorized set built from independent sets `I_{j,B}` of `Gⱼ^{⊠|B|}` is
independent in `(G₁ ∪ ⋯ ∪ Gₛ)^{⊠K}`. -/
theorem hyperforest_sufficiency [DecidableEq ι] [Finite ι] (G : Fin s → SimpleGraph V)
    (b : Fin s → Fin K → ι) (hacyc : (incGraph b).IsAcyclic)
    (I : ∀ (j : Fin s) (i : ι), Finset (Fin (Fintype.card {k // b j k = i}) → V))
    (hI : ∀ j i, IsIndepSet (strongPower (G j) _) (I j i)) :
    ∀ u ∈ blockFactorized b I, ∀ v ∈ blockFactorized b I,
      ¬ (strongPower (⨆ j, G j) K).Adj u v := by
  intro u hu v hv
  refine hyperforest_pair G b hacyc u v fun j i ⟨k, hk, hne⟩ => ?_
  have hind := hI j i _ (hu j i) _ (hv j i)
  -- the restrictions differ at the position of `k`
  have hdiff : restrictBlock b j i u ≠ restrictBlock b j i v := by
    intro h
    have := congrFun h (Fintype.equivFin {k // b j k = i} ⟨k, hk⟩)
    simp only [restrictBlock, Equiv.symm_apply_apply] at this
    exact hne this
  by_contra hcon
  push Not at hcon
  refine hind ⟨hdiff, fun r => ?_⟩
  set k' := ((Fintype.equivFin {k // b j k = i}).symm r) with hk'
  by_cases h : u k'.1 = v k'.1
  · exact Or.inl h
  · exact Or.inr (hcon k'.1 k'.2 h)

/-- The union `F ∪ G` is `⨆` over the two-element family `![F, G]`, so `hyperforest_pair` and
`hyperforest_sufficiency` specialise to the paper's `s = 2` setting. -/
theorem iSup_pair_eq_graphUnion (F G : SimpleGraph V) :
    (⨆ j, ![F, G] j) = F ⊔ G := by
  ext x y
  simp only [SimpleGraph.iSup_adj, SimpleGraph.sup_adj, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- **Theorem 1(c)** (Euler budget): if `incGraph b` is acyclic and `K ≥ 1`, then
`s·K + 1 ≤ K + ∑ⱼ |𝒫ⱼ|`, where `|𝒫ⱼ| = |image (b j)|` is the number of blocks of `𝒫ⱼ`.
Since `∑_{B ∈ 𝒫ⱼ} (|B| - 1) = K - |𝒫ⱼ|`, this is eq. (euler-budget); for `s = 2` it is
`p + q ≥ K + 1`. -/
theorem euler_budget [DecidableEq ι] (b : Fin s → Fin K → ι) (hacyc : (incGraph b).IsAcyclic)
    (hK : 0 < K) :
    s * K + 1 ≤ K + ∑ j, (Finset.univ.image (b j)).card := by
  classical
  let Wf : Finset (Fin K ⊕ (Fin s × ι)) := Finset.univ.image Sum.inl ∪
    Finset.univ.biUnion fun j => (Finset.univ.image (b j)).image fun i => Sum.inr (j, i)
  have hWcard : Wf.card ≤ K + ∑ j, (Finset.univ.image (b j)).card := by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => Finset.card_image_le)
  let W : Set (Fin K ⊕ (Fin s × ι)) := Wf
  have : Nonempty W := ⟨⟨.inl ⟨0, hK⟩, by simp [W, Wf]⟩⟩
  have hbound := (hacyc.induce W).ncard_edgeSet_add_one_le_card
  have hmemK : ∀ k : Fin K, (Sum.inl k : Fin K ⊕ (Fin s × ι)) ∈ W := fun k => by simp [W, Wf]
  have hmemB : ∀ (j : Fin s) (k : Fin K), (Sum.inr (j, b j k) : Fin K ⊕ (Fin s × ι)) ∈ W :=
    fun j k => by
      simp only [W, Wf, Finset.coe_union, Finset.coe_image, Finset.coe_biUnion, Set.mem_union,
        Set.mem_image, Set.mem_iUnion]
      exact Or.inr ⟨j, Finset.mem_coe.2 (Finset.mem_univ j), ⟨b j k, by simp, rfl⟩⟩
  let out : Fin s × Fin K → ((incGraph b).induce W).edgeSet := fun p =>
    ⟨s(⟨.inl p.2, hmemK p.2⟩, ⟨.inr (p.1, b p.1 p.2), hmemB p.1 p.2⟩),
      (SimpleGraph.mem_edgeSet _).2 (Or.inl (show b p.1 p.2 = b p.1 p.2 from rfl))⟩
  have hinj : Function.Injective out := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    have h' := congrArg Subtype.val h
    simp only [out] at h'
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have e1 := Sum.inl_injective (congrArg Subtype.val h1)
      have e2 := Sum.inr_injective (congrArg Subtype.val h2)
      simp only [Prod.mk.injEq] at e2
      rw [e1, e2.1]
    · exact absurd (congrArg Subtype.val h1) Sum.inl_ne_inr
  have : Finite ((incGraph b).induce W).edgeSet := Set.toFinite _
  have hcard := Nat.card_le_card_of_injective out hinj
  rw [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at hcard
  have hW : Nat.card W = Wf.card := by
    simp only [W]; rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  omega


/-! ## Theorem 1(b): necessity for graphs with private edges -/

lemma incGraph_adj_inr_iff (b : Fin s → Fin K → ι) (p : Fin s × ι) (z : Fin K ⊕ (Fin s × ι)) :
    (incGraph b).Adj z (.inr p) ↔ ∃ k, z = .inl k ∧ b p.1 k = p.2 := by
  rcases z with k | q
  · simp [incGraph, incRel]
  · simp [incGraph, incRel]

/-- A cycle of `incGraph b` yields a non-empty set `C` of coordinates and a "predecessor
partition" `p k` such that every block meeting `C` contains some `k' ∈ C` with `p k' ≠ ℓ`
(the combinatorial content of the paper's proof of Thm 1(b)). -/
theorem exists_orientation_of_not_isAcyclic (b : Fin s → Fin K → ι)
    (h : ¬ (incGraph b).IsAcyclic) :
    ∃ (C : Fin K → Prop) (p : Fin K → Fin s), (∃ k, C k) ∧
      ∀ ℓ i k, C k → b ℓ k = i → ∃ k', C k' ∧ b ℓ k' = i ∧ p k' ≠ ℓ := by
  classical
  obtain ⟨w, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.1 h
  -- every support vertex is the head of a dart of the cycle
  have hpred : ∀ z ∈ c.support, ∃ d ∈ c.darts, d.snd = z := by
    intro z hz
    have hz' : z ∈ c.support.tail := by
      rcases (c.mem_support_iff).1 hz with rfl | h'
      · exact SimpleGraph.Walk.end_mem_tail_support hc.not_nil
      · exact h'
    rw [← SimpleGraph.Walk.map_snd_darts] at hz'
    obtain ⟨d, hd, hdz⟩ := List.mem_map.1 hz'
    exact ⟨d, hd, hdz⟩
  -- every coordinate on the cycle has a predecessor block
  have hpk : ∀ k, (Sum.inl k : Fin K ⊕ (Fin s × ι)) ∈ c.support →
      ∃ j, ∃ d ∈ c.darts, d.snd = .inl k ∧ d.fst = .inr (j, b j k) := by
    intro k hk
    obtain ⟨d, hd, hdk⟩ := hpred _ hk
    have hadj := d.adj
    rw [hdk] at hadj
    rcases hfst : d.fst with k' | ⟨j, i⟩
    · rw [hfst] at hadj; simp [incGraph, incRel] at hadj
    · rw [hfst] at hadj
      have hi : b j k = i := by simpa [incGraph, incRel] using hadj
      exact ⟨j, d, hd, hdk, by rw [hi]; exact hfst⟩
  -- a coordinate on the cycle
  obtain ⟨d₀, hd₀⟩ : ∃ d, d ∈ c.darts := by
    rcases c with _ | ⟨hadj, p'⟩
    · exact absurd SimpleGraph.Walk.Nil.nil hc.not_nil
    · exact ⟨⟨(_, _), hadj⟩, by simp⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k, (Sum.inl k : Fin K ⊕ (Fin s × ι)) ∈ c.support := by
    have h1 := c.dart_fst_mem_support_of_mem_darts hd₀
    have h2 := c.dart_snd_mem_support_of_mem_darts hd₀
    have hadj := d₀.adj
    rcases hf : d₀.fst with k | q
    · exact ⟨k, hf ▸ h1⟩
    · rcases hs : d₀.snd with k | q'
      · exact ⟨k, hs ▸ h2⟩
      · rw [hf, hs] at hadj; simp [incGraph, incRel] at hadj
  have : Nonempty (Fin s) := ⟨(hpk k₀ hk₀).choose⟩
  choose! p hp using hpk
  refine ⟨fun k => (Sum.inl k : Fin K ⊕ (Fin s × ι)) ∈ c.support, p, ⟨k₀, hk₀⟩, ?_⟩
  intro ℓ i k hk hb
  by_cases hpkℓ : p k = ℓ
  swap
  · exact ⟨k, hk, hb, hpkℓ⟩
  obtain ⟨d, hd, hdsnd, hdfst⟩ := hp k hk
  rw [hpkℓ, hb] at hdfst
  have hβ : (Sum.inr (ℓ, i) : Fin K ⊕ (Fin s × ι)) ∈ c.support :=
    hdfst ▸ c.dart_fst_mem_support_of_mem_darts hd
  obtain ⟨dβ, hdβ, hdβsnd⟩ := hpred _ hβ
  have hadj := dβ.adj
  rw [hdβsnd, incGraph_adj_inr_iff] at hadj
  obtain ⟨k', hk'fst, hk'b⟩ := hadj
  have hk'C : (Sum.inl k' : Fin K ⊕ (Fin s × ι)) ∈ c.support :=
    hk'fst ▸ c.dart_fst_mem_support_of_mem_darts hdβ
  refine ⟨k', hk'C, hk'b, fun hp' => ?_⟩
  obtain ⟨d', hd', hd'snd, hd'fst⟩ := hp k' hk'C
  rw [hp', hk'b] at hd'fst
  -- `d'` and `dβ` are the two orientations of the same edge `{inl k', inr (ℓ, i)}`
  have hedge : d'.edge = dβ.edge := by
    simp only [SimpleGraph.Dart.edge, hd'snd, hd'fst, hdβsnd, hk'fst]
    exact Sym2.eq_swap
  have hnodup : (c.darts.map SimpleGraph.Dart.edge).Nodup := hc.edges_nodup
  have heq := List.inj_on_of_nodup_map hnodup hd' hdβ hedge
  have := congrArg (fun d : (incGraph b).Dart => d.snd) heq
  rw [hd'snd, hdβsnd] at this
  exact Sum.inl_ne_inr this

/-- **Theorem 1(b), pairwise form**: if every `Gⱼ` has a private edge and every pair `u, v`
satisfying the block condition of `hyperforest_pair` is non-adjacent in `(⨆ Gⱼ)^{⊠K}`, then
the incidence graph is acyclic. -/
theorem hyperforest_necessity_pair (G : Fin s → SimpleGraph V) (b : Fin s → Fin K → ι)
    (hpriv : ∀ j, ∃ x y, (G j).Adj x y ∧ ∀ ℓ, ℓ ≠ j → ¬ (G ℓ).Adj x y)
    (h : ∀ u v : Fin K → V, (∀ j i, (∃ k, b j k = i ∧ u k ≠ v k) →
      ∃ k, b j k = i ∧ u k ≠ v k ∧ ¬ (G j).Adj (u k) (v k)) →
      ¬ (strongPower (⨆ j, G j) K).Adj u v) :
    (incGraph b).IsAcyclic := by
  classical
  by_contra hcyc
  obtain ⟨C, p, ⟨k₀, hk₀⟩, hC⟩ := exists_orientation_of_not_isAcyclic b hcyc
  choose x y hxy hpr using hpriv
  let u : Fin K → V := fun k => if C k then x (p k) else x (p k₀)
  let v : Fin K → V := fun k => if C k then y (p k) else x (p k₀)
  have hdiff : ∀ k, u k ≠ v k → C k := by
    intro k hk
    by_contra hCk
    simp [u, v, hCk] at hk
  refine h u v (fun ℓ i ⟨k, hb, hne⟩ => ?_) ⟨fun huv => ?_, fun k => ?_⟩
  · obtain ⟨k', hk'C, hk'b, hk'p⟩ := hC ℓ i k (hdiff k hne) hb
    refine ⟨k', hk'b, ?_, ?_⟩
    · simp only [u, v, hk'C, ↓reduceIte]; exact (hxy (p k')).ne
    · simp only [u, v, hk'C, ↓reduceIte]; exact hpr (p k') ℓ (Ne.symm hk'p)
  · have := congrFun huv k₀
    simp only [u, v, hk₀, ↓reduceIte] at this
    exact (hxy (p k₀)).ne this
  · by_cases hCk : C k
    · refine Or.inr (SimpleGraph.iSup_adj.2 ⟨p k, ?_⟩)
      simp only [u, v, hCk, ↓reduceIte]; exact hxy (p k)
    · left; simp [u, v, hCk]

/-- **Theorem 1(b)** (necessity, set form): if every `Gⱼ` has a private edge and **every**
block-factorized set built from independent sets `I_{j,B}` of `Gⱼ^{⊠|B|}` is independent in
`(⨆ Gⱼ)^{⊠K}`, then the incidence graph is acyclic. -/
theorem hyperforest_necessity [DecidableEq ι] (G : Fin s → SimpleGraph V) (b : Fin s → Fin K → ι)
    (hpriv : ∀ j, ∃ x y, (G j).Adj x y ∧ ∀ ℓ, ℓ ≠ j → ¬ (G ℓ).Adj x y)
    (h : ∀ I : ∀ (j : Fin s) (i : ι), Finset (Fin (Fintype.card {k // b j k = i}) → V),
      (∀ j i, IsIndepSet (strongPower (G j) _) (I j i)) →
      ∀ u ∈ blockFactorized b I, ∀ v ∈ blockFactorized b I,
        ¬ (strongPower (⨆ j, G j) K).Adj u v) :
    (incGraph b).IsAcyclic := by
  classical
  refine hyperforest_necessity_pair G b hpriv fun u v hblock => ?_
  let I : ∀ (j : Fin s) (i : ι), Finset (Fin (Fintype.card {k // b j k = i}) → V) :=
    fun j i => {restrictBlock b j i u, restrictBlock b j i v}
  refine h I (fun j i => ?_) u (fun j i => by simp [I]) v (fun j i => by simp [I])
  -- `{u_B, v_B}` is independent in `Gⱼ^{⊠|B|}`
  have key : ¬ (strongPower (G j) _).Adj (restrictBlock b j i u) (restrictBlock b j i v) := by
    rintro ⟨hne, hall⟩
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
    obtain ⟨k', hk'b, hk'ne, hk'adj⟩ :=
      hblock j i ⟨((Fintype.equivFin {k // b j k = i}).symm r).1,
        ((Fintype.equivFin {k // b j k = i}).symm r).2, hr⟩
    rcases hall (Fintype.equivFin {k // b j k = i} ⟨k', hk'b⟩) with h' | h'
    · simp only [restrictBlock, Equiv.symm_apply_apply] at h'; exact hk'ne h'
    · simp only [restrictBlock, Equiv.symm_apply_apply] at h'; exact hk'adj h'
  intro a ha a' ha'
  simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha ha'
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
  · exact fun h' => h'.1 rfl
  · exact key
  · exact fun h' => key h'.symm
  · exact fun h' => h'.1 rfl

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
