import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.OrPower

/-!
# Certified instances of the frozen `Statement` (special case of Corollary 2)

If `F` has a proper `m`-colouring `c` and a clique cover by `s` cliques `q` with `m·s ≤ |V|`
(so `χ(F)·θ(F) = |V|`: e.g. cluster graphs `s·K_a` and balanced complete multipartite graphs),
then under the uniform law
* `coEntropy_uniform_eq_of_coloring_cliqueCover : H̄(F, Unif) = log₂ m`, and
* `coEntropy_union_le_of_coloring_cliqueCover : H̄(F ∪ G, Unif) ≤ H̄(F, Unif) + H̄(G, Unif)` for
  **every** graph `G` on `V`.

The lower bound uses only the map `x ↦ (c'(x), q ∘ x)`, which is injective on `U` for any
colouring `c'` proper on `F^{⊠t}[U]`; it does **not** use the paper's (false) claim that
independent sets of `F^{⊠K}` and `F̄^{⊠K}` meet in at most one vertex.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.GraphEntropySubadditivity
open InfoTheory.Known.Certificates.GraphEntropySubadditivity

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

section General

variable {V : Type*} [Fintype V]

/-- (L7) Block lower bound under the uniform law: if `q : V → Fin s` is a clique cover of `F` and
`m·s ≤ |V|`, every block is at least `log₂ m + log₂(1-ε)/t`. -/
theorem block_uniform_ge_of_cliqueCover [Nonempty V] (F : SimpleGraph V) {m s : ℕ} (hm : 0 < m)
    (q : V → Fin s) (hq : ∀ x y, x ≠ y → q x = q y → F.Adj x y)
    (hcard : m * s ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {t : ℕ} (ht : 0 < t) :
    log2 (m : ℝ) + log2 (1 - ε) / t ≤ coEntropyBlock F ProbDist.uniform ε t := by
  classical
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (q (Classical.arbitrary V)).2 (by omega)
    · exact h
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  refine le_powBlock (strongPower F) ProbDist.uniform hε0 fun U m' c hU hm' hc => ?_
  -- `x ↦ (c x, q ∘ x)` is injective on `U`.
  have hinj : Set.InjOn (fun x : Fin t → V => (c x, fun i => q (x i))) U := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    by_contra hne
    refine hc x hx y hy ⟨hne, fun i => ?_⟩ hxy.1
    by_cases h : x i = y i
    · exact Or.inl h
    · exact Or.inr (hq _ _ h (congrFun hxy.2 i))
  have hcardU : (U.card : ℝ) ≤ m' * (s : ℝ) ^ t := by
    have := Finset.card_le_card_of_injOn _ (fun x _ => Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  have hprob : iidProb (ProbDist.uniform : ProbDist V) t U =
      U.card * ((Fintype.card V : ℝ) ^ t)⁻¹ := by
    unfold iidProb
    simp [ProbDist.uniform, Finset.sum_const, Finset.prod_const]
  rw [hprob, lt_mul_inv_iff₀ (by positivity)] at hU
  have hms : (m : ℝ) ^ t * (s : ℝ) ^ t ≤ (Fintype.card V : ℝ) ^ t := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) t
  have hsR : (0 : ℝ) < (s : ℝ) ^ t := by positivity
  have h1 : (1 - ε) * (m : ℝ) ^ t * (s : ℝ) ^ t < m' * (s : ℝ) ^ t := by
    have := mul_le_mul_of_nonneg_left hms (by linarith : (0 : ℝ) ≤ 1 - ε)
    nlinarith
  have h2 : (1 - ε) * (m : ℝ) ^ t < m' := lt_of_mul_lt_mul_right h1 hsR.le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 : log2 ((1 - ε) * (m : ℝ) ^ t) ≤ log2 (m' : ℝ) := by
    unfold log2
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos (by linarith) (by positivity)) h2.le)
      (Real.log_pos one_lt_two).le
  have h4 : log2 ((1 - ε) * (m : ℝ) ^ t) = log2 (1 - ε) + t * log2 (m : ℝ) := by
    unfold log2
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    ring
  rw [le_div_iff₀ htR, add_mul, div_mul_cancel₀ _ htR.ne']
  linarith

/-- (L8) **`H̄(F, Unif) = log₂ m`** for `F` with a proper `m`-colouring and an `s`-clique cover,
`m·s ≤ |V|`. -/
theorem coEntropy_uniform_eq_of_coloring_cliqueCover [Nonempty V] (F : SimpleGraph V)
    {m s : ℕ} (hm : 0 < m) (c : V → Fin m) (hc : ∀ x y, F.Adj x y → c x ≠ c y)
    (q : V → Fin s) (hq : ∀ x y, x ≠ y → q x = q y → F.Adj x y)
    (hcard : m * s ≤ Fintype.card V) :
    complementaryGraphEntropy F ProbDist.uniform = log2 (m : ℝ) := by
  refine le_antisymm (coEntropy_le_log2_of_coloring F _ hm c hc) ?_
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hlim : log2 (m : ℝ) ≤ coEntropyLimsup F ProbDist.uniform (1 / 2) := by
    unfold coEntropyLimsup
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro s' ⟨N, rfl⟩
    refine le_of_forall_add_div_le (a := log2 (1 - 1 / 2)) (N := N) (fun t hNt ht => ?_) ?_
    · refine le_trans (block_uniform_ge_of_cliqueCover F hm q hq hcard hε0 hε1 ht)
        (le_csSup ⟨log2 (Fintype.card V : ℝ), ?_⟩ ⟨t, hNt, ht, rfl⟩)
      rintro r ⟨t', -, ht', rfl⟩
      exact block_le_log2_card _ _ hε0 t' ht'
    · unfold log2
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by norm_num) (by norm_num))
        (Real.log_pos one_lt_two).le
  refine le_trans hlim (le_csSup ⟨log2 (Fintype.card V : ℝ), ?_⟩ ⟨1 / 2, hε0, hε1, rfl⟩)
  rintro h ⟨ε, hε, -, rfl⟩
  exact limsup_le (block_le_log2_card _ _ hε)

/-- (L8) **Instance of the frozen inequality**: if `F` has an `m`-colouring and an `s`-clique
cover with `m·s ≤ |V|`, then `H̄(F ∪ G, Unif) ≤ H̄(F, Unif) + H̄(G, Unif)` for every `G`. -/
theorem coEntropy_union_le_of_coloring_cliqueCover [Nonempty V] (F G : SimpleGraph V)
    {m s : ℕ} (hm : 0 < m) (c : V → Fin m) (hc : ∀ x y, F.Adj x y → c x ≠ c y)
    (q : V → Fin s) (hq : ∀ x y, x ≠ y → q x = q y → F.Adj x y)
    (hcard : m * s ≤ Fintype.card V) :
    complementaryGraphEntropy (graphUnion F G) ProbDist.uniform ≤
      complementaryGraphEntropy F ProbDist.uniform +
        complementaryGraphEntropy G ProbDist.uniform := by
  rw [coEntropy_uniform_eq_of_coloring_cliqueCover F hm c hc q hq hcard]
  exact coEntropy_union_le_log2_coloring_add F G _ hm c hc

/-- The same instance with the special graph on the right: `H̄(G ∪ F) ≤ H̄(G) + H̄(F)`. -/
theorem coEntropy_union_le_of_coloring_cliqueCover' [Nonempty V] (F G : SimpleGraph V)
    {m s : ℕ} (hm : 0 < m) (c : V → Fin m) (hc : ∀ x y, F.Adj x y → c x ≠ c y)
    (q : V → Fin s) (hq : ∀ x y, x ≠ y → q x = q y → F.Adj x y)
    (hcard : m * s ≤ Fintype.card V) :
    complementaryGraphEntropy (graphUnion G F) ProbDist.uniform ≤
      complementaryGraphEntropy G ProbDist.uniform +
        complementaryGraphEntropy F ProbDist.uniform := by
  rw [graphUnion_comm, add_comm]
  exact coEntropy_union_le_of_coloring_cliqueCover F G hm c hc q hq hcard

end General

/-! ## Cluster graphs and balanced complete multipartite graphs -/

section Cluster

/-- The cluster graph `s · K_a` on `Fin (s * a)`: `x ~ y` iff `x ≠ y` lie in the same block
`⌊x / a⌋`. -/
def clusterGraph (s a : ℕ) : SimpleGraph (Fin (s * a)) where
  Adj x y := x ≠ y ∧ (x : ℕ) / a = (y : ℕ) / a
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The balanced complete `s`-partite graph `K_{a,…,a}` on `Fin (s * a)`: `x ~ y` iff they lie
in different blocks (the complement of `clusterGraph s a`). -/
def multipartiteGraph (s a : ℕ) : SimpleGraph (Fin (s * a)) where
  Adj x y := (x : ℕ) / a ≠ (y : ℕ) / a
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

variable {s a : ℕ}

lemma block_lt (ha : 0 < a) (x : Fin (s * a)) : (x : ℕ) / a < s :=
  (Nat.div_lt_iff_lt_mul ha).2 x.2

/-- Block index `⌊x / a⌋ : Fin s`. -/
def blockIdx (ha : 0 < a) (x : Fin (s * a)) : Fin s := ⟨(x : ℕ) / a, block_lt ha x⟩

/-- Position in block `x mod a : Fin a`. -/
def posIdx (ha : 0 < a) (x : Fin (s * a)) : Fin a := ⟨(x : ℕ) % a, Nat.mod_lt _ ha⟩

lemma eq_of_block_pos {x y : Fin (s * a)} (h1 : (x : ℕ) / a = (y : ℕ) / a)
    (h2 : (x : ℕ) % a = (y : ℕ) % a) : x = y := by
  apply Fin.ext
  rw [← Nat.div_add_mod (x : ℕ) a, ← Nat.div_add_mod (y : ℕ) a, h1, h2]

theorem coEntropy_clusterGraph_uniform (hs : 0 < s) (ha : 0 < a) :
    haveI : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
    complementaryGraphEntropy (clusterGraph s a) ProbDist.uniform = log2 a := by
  have : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
  refine coEntropy_uniform_eq_of_coloring_cliqueCover (clusterGraph s a) ha (posIdx ha) ?_
    (blockIdx ha) ?_ (by rw [Fintype.card_fin]; exact (Nat.mul_comm a s).le)
  · rintro x y ⟨hne, hb⟩ hp
    exact hne (eq_of_block_pos hb (congrArg Fin.val hp))
  · intro x y hne hb
    exact ⟨hne, congrArg Fin.val hb⟩

theorem coEntropy_multipartiteGraph_uniform (hs : 0 < s) (ha : 0 < a) :
    haveI : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
    complementaryGraphEntropy (multipartiteGraph s a) ProbDist.uniform = log2 s := by
  have : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
  refine coEntropy_uniform_eq_of_coloring_cliqueCover (multipartiteGraph s a) hs (blockIdx ha) ?_
    (posIdx ha) ?_ (Fintype.card_fin _).ge
  · intro x y hxy hb
    exact hxy (congrArg Fin.val hb)
  · intro x y hne hp hb
    exact hne (eq_of_block_pos hb (congrArg Fin.val hp))

/-- (T3) **Certified family of instances of the frozen `Statement`**: one graph a cluster graph
`s·K_a`, `P` uniform, the other graph arbitrary. -/
theorem statement_clusterGraph_left (hs : 0 < s) (ha : 0 < a) (G : SimpleGraph (Fin (s * a))) :
    haveI : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
    complementaryGraphEntropy (graphUnion (clusterGraph s a) G) ProbDist.uniform ≤
      complementaryGraphEntropy (clusterGraph s a) ProbDist.uniform +
        complementaryGraphEntropy G ProbDist.uniform := by
  have : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
  refine coEntropy_union_le_of_coloring_cliqueCover _ G ha (posIdx ha) ?_ (blockIdx ha) ?_
    (by rw [Fintype.card_fin]; exact (Nat.mul_comm a s).le)
  · rintro x y ⟨hne, hb⟩ hp
    exact hne (eq_of_block_pos hb (congrArg Fin.val hp))
  · intro x y hne hb
    exact ⟨hne, congrArg Fin.val hb⟩

/-- (T3) Same, with a balanced complete multipartite graph `K_{a,…,a}` (`s` parts). -/
theorem statement_multipartiteGraph_left (hs : 0 < s) (ha : 0 < a)
    (G : SimpleGraph (Fin (s * a))) :
    haveI : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
    complementaryGraphEntropy (graphUnion (multipartiteGraph s a) G) ProbDist.uniform ≤
      complementaryGraphEntropy (multipartiteGraph s a) ProbDist.uniform +
        complementaryGraphEntropy G ProbDist.uniform := by
  have : Nonempty (Fin (s * a)) := ⟨⟨0, Nat.mul_pos hs ha⟩⟩
  refine coEntropy_union_le_of_coloring_cliqueCover _ G hs (blockIdx ha) ?_ (posIdx ha) ?_
    (Fintype.card_fin _).ge
  · intro x y hxy hb
    exact hxy (congrArg Fin.val hb)
  · intro x y hne hp hb
    exact hne (eq_of_block_pos hb (congrArg Fin.val hp))

end Cluster

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
