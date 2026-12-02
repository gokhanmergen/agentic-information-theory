---
problem: graph-entropy-subadditivity
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a formalization blueprint for `paper/witsenhausen-forest-subadditivity/main.tex`. It
contains no Lean code and nothing in it was run through Lean. A later Lean agent can work from
it without re-reading the paper.

**Verdict.**
- **GO** for one focused session on a curated package:
  - (P1) Theorem 3(a) finite facts, plus a new analytic Ramsey proof of α(F⊠F) ≤ 5;
  - (P2) the $\bar H$ half of Corollary 1 in operational form, against the frozen
    `complementaryGraphEntropy`;
  - (P3) a certified infinite family of instances of the frozen `Statement` (the one-perfect-graph
    Corollary 2 for cluster graphs and the uniform $P$).
- **Optional, second session:** Theorem 1(a),(b) (Berge-hyperforest), for $s = 2$.
- **NO-GO:** Theorem 2(b) (the full Euler–forest bound for $\bar H$); Theorem 3(b),(c); Theorems 4–6.

**Two paper problems found (details in §6):**
1. **Corollary 2 rests on a false claim.** Its proof says "every independent set of
   $F^{\boxtimes K}$ meets every independent set of $\overline F^{\boxtimes K}$ in at most one
   vertex". This is false for $K \ge 2$. The corollary survives, but needs a different inequality.
2. **Theorem 3(a)'s computer search can be replaced by a short proof.** The paper certifies
   $\alpha(F^{\boxtimes 2}) \le 5$ by a branch-and-bound clique search. A 3-line Ramsey argument
   ($R(3,3)=6$) proves it. This matters because the strict caterpillar separation of Theorem 3(c)
   depends on this bound.

## 1. Main theorems, and which to formalize

| paper item | content | formalize? |
|---|---|---|
| Lemma 1 | $\bar H(G,P)=\inf_\ell \frac1\ell H(G^{\boxtimes\ell},P^{\otimes\ell})$ | NO. Needs Körner's coding theorem and the Koulgi et al. chromatic-entropy theorem |
| Prop. 1 | $\vartheta$ and minrank submultiplicativity under union | optional. The $\vartheta$ part could use `lovaszTheta` (Core/ZeroError.lean:78); not central |
| Prop. 2 | OR-product reduction (blowups preserve $\chi$) | optional, easy combinatorics |
| **Thm 1(a)** | acyclic incidence graph ⇒ block-factorized sets are independent in $(F\cup G)^{\boxtimes K}$ | YES (second session), $s=2$ |
| Thm 1(b),(c) | necessity with private edges; Euler budget | (b) yes, if (a) is done; (c) via the Mathlib forest edge count |
| Lemma 2 | bipartite forest realization | optional, ~400 lines of pure combinatorics |
| Thm 2(a),(c) | Euler–forest bound for $R_0$ and $\Theta$ | NO. The repo has no fractional chromatic number |
| **Thm 2(b)** | Euler–forest bound for $\bar H$ | NO in full: needs VP characterization, Körner entropy, AEP, Jensen and Lovász greedy covering |
| **Cor 1 ($\bar H$ part)** | $\bar H(F\cup G,P)\le H(F,P)+\bar H(G,P)$ | **YES**, operational form (§2, T2) |
| **Cor 2** | one perfect graph ⇒ Körner subadditivity | general case NO (needs CKLMS). Cluster-graph / uniform-$P$ instances **YES** (§2, T3) |
| Cor 3 | strong-square bound | integral version possible (§3, optional L9) |
| **Thm 3(a)** | $\alpha(F)=2$, $\alpha(F^{\boxtimes2})=5$, $\alpha(F^{\boxtimes3})\ge13$ | **YES** (§2, T1) |
| Thm 3(b),(c) | $\vartheta(F)$ via Gauss periods; caterpillar numbers | NO: cubic irrationals, $\chi_f$ |
| Thm 4–6 | $C_5\vee C_5$ powers, Paley violation, $C_5^{\vee s}$ ceiling | NO: not about the frozen objects; large searches |

For "manuscript backed by Lean", the faithful targets are P1, P2 and P3. P2 and P3 are stated
directly against the frozen `complementaryGraphEntropy`, so they back the paper's $\bar H$ claims.
P1 backs the one combinatorial computation in the paper that is load-bearing.

**Where the code goes.** These are new results, not textbook facts, so they belong neither in
`Known/` nor in `Solutions/` (the Statement stays open). Put them in
`attempts/graph-entropy-subadditivity/lean/` with a `build.sh`, as the cascade attempt does
(`attempts/cascade-rate-distortion-side-info/lean/build.sh`). Import
`InfoTheory.Known.Certificates.GraphEntropySubadditivity`, which brings in the frozen file and
`InfoTheory.Known`.

## 2. Faithful Lean statements against the repo's definitions

### Definitions used (quoted with file:line)

- `graphUnion F G` (Problems/GraphEntropySubadditivity.lean:8): `Adj u v := F.Adj u v ∨ G.Adj u v`.
  This is the paper's $F\cup G$.
- `strongPower G k` (Core/ZeroError.lean:30): `Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)`.
  This is the paper's $G^{\boxtimes k}$.
- `iidProb P t U = ∑ x ∈ U, ∏ i, P.pmf (x i)` (Problems file :17).
- `coEntropyBlock G P ε t = sInf {log2 m / t | U, m, c : (Fin t → V) → Fin m, 1-ε < iidProb P t U,
  0 < m, c proper on (strongPower G t) restricted to U}` (:23).
- `coEntropyLimsup G P ε = sInf_N sSup {coEntropyBlock G P ε t | N ≤ t, 0 < t}` (:31).
- `complementaryGraphEntropy G P = sSup {coEntropyLimsup G P ε | 0 < ε < 1}` (:40).
- `Statement` (:55): for all `n`, `F G : SimpleGraph (Fin n)` and `P`,
  `H̄(graphUnion F G, P) ≤ H̄(F, P) + H̄(G, P)`.
- `IsIndepSet` and `indepNumber` (Core/ZeroError.lean:41, :45); `log2` (Core/Entropy.lean:28);
  `ProbDist.uniform` (Core/Entropy.lean:57).
- `kornerGraphEntropy` (Core/ZeroError.lean:86) is the $I(X;W)$ formula. **Do not use it.** Its
  equality with the operational (OR-power) definition is Körner's theorem, which is not in the repo.

**Mismatches with the paper.**
- The paper's (5) uses $P^{\otimes K}(U)\ge1-\varepsilon$; the repo uses the strict `1 - ε <`.
  This does not matter.
- The paper's colourings live on $G^{\boxtimes K}[U]$; the repo's `c` is total but only proper on
  `U`. These are equivalent.
- The docstring of `witsenhausenRate` (Core/ZeroError.lean:93) calls it "(complementary graph
  entropy)". It is Witsenhausen's distribution-free $R_0$, not $\bar H$. Report this; do not edit
  Core in a solution PR.

### T1 — Theorem 3(a) and the Ramsey bound

```lean
/-- `F = Cay(Z₁₃, H₁ ∪ H₂)`: complement of the cubic-residue Cayley graph; H₀ = {1,5,8,12}. -/
def cubicF : SimpleGraph (ZMod 13) where
  Adj x y := x - y ∈ ({2, 3, 4, 6, 7, 9, 10, 11} : Finset (ZMod 13))
  symm := by decide      -- the set is closed under negation (2↔11, 3↔10, 4↔9, 6↔7)
  loopless := by decide  -- 0 ∉ set

theorem indepNumber_cubicF : indepNumber cubicF = 2
theorem indepNumber_strongPower_two_le_five_of_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : indepNumber G ≤ 2) : indepNumber (strongPower G 2) ≤ 5
theorem indepNumber_cubicF_sq : indepNumber (strongPower cubicF 2) = 5
theorem thirteen_le_indepNumber_cubicF_cube : 13 ≤ indepNumber (strongPower cubicF 3)
```

Witnesses, checked in Python (`itertools`, exact):
- the 5-set `{![0,0], ![1,2], ![2,5], ![3,1], ![8,10]}` is independent in `strongPower cubicF 2`;
- the 13-set `{![c, 2c, 4c] | c : ZMod 13}` is independent in `strongPower cubicF 3`;
- no 6-element independent set of the square exists (search from `(0,0)`).

### T2 — Corollary 1, $\bar H$ part, operational form

Local definitions:
```lean
/-- Co-normal (OR) power `G^{∨t}`: tuples adjacent iff adjacent in some coordinate. -/
def orPower {V : Type*} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (Fin t → V) where
  Adj x y := ∃ i, G.Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨i, h⟩ => G.loopless _ h⟩

/-- Generic typical-set colouring rate of a power family `Γ t` (copy of `coEntropyBlock`). -/
noncomputable def powBlock (Γ : ∀ t, SimpleGraph (Fin t → V)) (P : ProbDist V) (ε : ℝ) (t : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (U : Finset (Fin t → V)) (m : ℕ) (c : (Fin t → V) → Fin m),
    1 - ε < iidProb P t U ∧ 0 < m ∧
    (∀ x ∈ U, ∀ y ∈ U, (Γ t).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (t : ℝ) }
-- powLimsup, powEntropy: verbatim copies of coEntropyLimsup / complementaryGraphEntropy.
theorem complementaryGraphEntropy_eq_powEntropy :
    complementaryGraphEntropy G P = powEntropy (strongPower G) P := rfl
/-- Körner's 1973 operational graph entropy (OR powers). -/
noncomputable def kornerOpEntropy (G : SimpleGraph V) (P : ProbDist V) : ℝ := powEntropy (orPower G) P
```

Main theorem and corollary:
```lean
theorem coEntropy_union_le_kornerOp_add [Nonempty V] (F G : SimpleGraph V) (P : ProbDist V) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      kornerOpEntropy F P + complementaryGraphEntropy G P

theorem coEntropy_union_le_log2_coloring_add [Nonempty V] (F G : SimpleGraph V) (P : ProbDist V)
    {m : ℕ} (hm : 0 < m) (c : V → Fin m) (hc : ∀ x y, F.Adj x y → c x ≠ c y) :
    complementaryGraphEntropy (graphUnion F G) P ≤ log2 m + complementaryGraphEntropy G P
```

Faithfulness: `kornerOpEntropy F P` is Körner's original definition of $H(F,P)$. The equality
with the $I(X;W)$ formula is Körner's theorem [Korner73], which the paper cites. So T2 is the
paper's (19), second display, verbatim modulo that cited theorem.

### T3 — certified instances of `Statement` (Corollary 2 special case)

```lean
/-- Cluster graph `s · K_a` on `Fin (s * a)`: same block `x / a`, distinct. -/
def clusterGraph (s a : ℕ) : SimpleGraph (Fin (s * a)) where
  Adj x y := x ≠ y ∧ (x : ℕ) / a = (y : ℕ) / a

theorem coEntropy_clusterGraph_uniform (s a : ℕ) (hs : 0 < s) (ha : 0 < a) :
    complementaryGraphEntropy (clusterGraph s a) ProbDist.uniform = log2 a

/-- New certified family of the frozen inequality: one side a cluster graph, `P` uniform,
    the other graph arbitrary. -/
theorem statement_clusterGraph_left (s a : ℕ) (hs : 0 < s) (ha : 0 < a)
    (G : SimpleGraph (Fin (s * a))) :
    complementaryGraphEntropy (graphUnion (clusterGraph s a) G) ProbDist.uniform ≤
      complementaryGraphEntropy (clusterGraph s a) ProbDist.uniform +
        complementaryGraphEntropy G ProbDist.uniform
```

Generalization worth stating instead. For any `F` on `Fin n` with an `m`-colouring and
`∀ t > 0, indepNumber (strongPower F t) ≤ s ^ t` with `m * s = n`, the same instance holds for
all `G`. The cluster graph is the case `m = a`, `s = s`.

Why this is honest backing. Cluster graphs are perfect, so T3 is Corollary 2 in a special case:
- it is not covered by Marton's results, which need $F$, $G$ both perfect or $F\cup G$ perfect,
  while here $G$ is arbitrary;
- it is fully kernel-checked against the frozen definitions.

## 3. Lemma DAG with informal proofs and repo/Mathlib tools

Lemma names below were verified by grep. Paths are relative to `lean/InfoTheory/`, except Mathlib
paths, which are relative to `lean/.lake/packages/mathlib/Mathlib/`.

**L0 `orPower`/`strongPower` facts** (5 lines each).
- `(strongPower (graphUnion F G) t).Adj x y ∧ ¬ (orPower F t).Adj x y → (strongPower G t).Adj x y`.
  Proof: in each coordinate, `x i = y i`, or `F.Adj`, or `G.Adj`. The `F` case is excluded. Uses
  `graphUnion_adj` (Known/Certificates/GraphEntropySubadditivity.lean:134).

**L1 `powBlock` API.**
- Copy `block_le` (:231), `block_nonneg` (:241), `block_le_log2_of_coloring` (:250),
  `block_le_log2_card` (:272), `limsup_le` (:277), `limsup_nonneg` (:292), `coEntropy_le` (:303)
  and `coEntropy_nonneg` (:311) with `strongPower G` replaced by `Γ`. The proofs only use the
  set-builder shape.
- `block_le_log2_card` needs only that the identity colouring is proper on any graph.
- `block_le_log2_of_coloring` for `orPower` needs `c₀(x i) ≠ c₀(y i)` at the adjacent coordinate.
- Effort: about 150 lines (mostly copy, then `sed`).

**L2 block product inequality.** For `ε, ε' > 0` and `t > 0`:
`powBlock (strongPower (graphUnion F G)) P (ε + ε') t ≤ powBlock (orPower F) P ε t + coEntropyBlock G P ε' t`.

Proof:
1. Take witnesses `(U₁, m₁, c₁)` and `(U₂, m₂, c₂)`.
2. Put `U = U₁ ∩ U₂`. Then `iidProb P t U ≥ iidProb U₁ + iidProb U₂ - 1 > 1 - ε - ε'` (union bound).
   This needs `iidProb` additivity:
   - `iidProb_union_add_inter`, via `Finset.sum_union_inter`;
   - `iidProb_le_one`, via `iidProb_univ` (:225) and monotonicity.
3. Colour with `fun x => finProdFinEquiv (c₁ x, c₂ x)`, using `m₁ * m₂` colours. It is proper on
   `U` by L0.
4. `log2 (m₁ m₂)/t = log2 m₁/t + log2 m₂/t`, the same algebra as `rate_union_le_log2_mul` (:165).
5. Pass from "∀ witness pairs" to the `sInf`'s with `le_csInf_add`-style reasoning. Fix one side,
   then use `csInf_le` and `le_csInf` twice. Alternatively, argue by contradiction with
   `exists_lt_of_csInf_lt`.

Effort: about 120 lines.

**L3 limsup subadditivity in the repo's encoding.** If `a_t ≤ b_t + c_t` for all `t > 0`, and all
three sequences are bounded in `[0, B]`, then `sInf_N sSup_{t≥N} a ≤ sInf_N sSup_{t≥N} b + sInf_N sSup_{t≥N} c`.

Proof:
1. `sSup_{t≥N}(b+c) ≤ sSup_{t≥N} b + sSup_{t≥N} c` (`csSup_le` + `add_le_add` + `le_csSup`).
2. The tail sups are antitone in `N`.
3. For `ν > 0`, pick `N₁` and `N₂` within `ν` of the infima and take `N = max N₁ N₂`.

Effort: about 100 lines. Boundedness comes from L1 (`block_le_log2_card`).

**L4 `coEntropy_union_le_kornerOp_add` (T2).**
- Any `h` in the defining set of `H̄(F∪G)` is `coEntropyLimsup (F∪G) P ε` with `0 < ε < 1`.
- By L2 at `(ε/2, ε/2)`, then L3: `h ≤ powLimsup (orPower F) P (ε/2) + coEntropyLimsup G P (ε/2)`.
- Each term is `≤` its `sSup` (`le_csSup`, bounded by `log2 |V|`, since `ε/2 ∈ (0,1)`).
- Close with `csSup_le`.

Effort: about 60 lines.

**L5 `kornerOp_le_log2_coloring`.** The product colouring `x ↦ (c (x i))_i` is proper on
`orPower F t`. Encode it into `Fin (m^t)` with `Fintype.equivFin`, exactly as in
`block_le_log2_of_coloring` (:250). Then T2's corollary follows by `linarith`. Effort: about 40
lines.

**L6 `indepNumber_strongPower_clusterGraph_le` : `indepNumber (strongPower (clusterGraph s a) t) ≤ s ^ t`.**
- On an independent set `S`, the map `x ↦ (fun i => ⟨x i / a, _⟩ : Fin t → Fin s)` is injective.
- Suppose two distinct `x, y ∈ S` have the same block pattern. Then in every coordinate they are
  equal or same-block distinct, i.e. adjacent. So `x` and `y` are adjacent in the strong power,
  a contradiction.
- Use `Finset.card_le_card_of_injOn` into `univ : Finset (Fin t → Fin s)` and `Fintype.card_fun`,
  then `indepNumber_le_iff` (Known/ZeroError.lean:65).

Effort: about 60 lines.

**L7 `block_uniform_ge_of_indep_le`.** If `∀ S, IsIndepSet (strongPower F t) S → S.card ≤ s^t`,
then `log2 (n / s) + log2 (1-ε)/t ≤ coEntropyBlock F uniform ε t`.

Proof: generalize `block_top_uniform_ge` (:340).
1. Each colour class `c⁻¹{k} ∩ U` is independent in the strong power, so it has at most `s^t`
   elements.
2. Hence `U.card ≤ m * s^t` (`Finset.card_eq_sum_card_fiberwise`).
3. Also `iidProb uniform t U = U.card / n^t > 1-ε`. The `hprob` computation of (:365) is reusable.

Effort: about 80 lines.

**L8 T3.**
- Lower bound: L7, then the `le_of_forall_add_div_le` limsup argument verbatim from
  `coEntropy_top_uniform` (:384, :403).
- Upper bound: `coEntropy_le_log2_of_coloring` (:324) with `x ↦ x % a`, which is proper (same
  block and distinct ⇒ different residue).
- Then `statement_clusterGraph_left` = L4 + L5 (colouring `x % a`, `a` colours) + this equality.

Effort: about 80 lines.

**T1 proofs.**
- `indepNumber_cubicF ≤ 2`:
  - Use `indepNumber_le_iff` (Known/ZeroError.lean:65).
  - Given `S` with `2 < S.card`, get distinct `a b c` (`Finset.two_lt_card`).
  - Finish by `decide` on the closed statement `∀ a b c : ZMod 13, a ≠ b → a ≠ c → b ≠ c → cubicF.Adj a b ∨ cubicF.Adj a c ∨ cubicF.Adj b c`
    (2197 cases, about the size of the `indepNumber_cycle7` decide; it may need
    `set_option maxRecDepth`).
  - Paper alternative: $(H_0-1)\cap H_0=\emptyset$ after translating and scaling by $a^{-1}\in H_0$.
- `2 ≤`: `le_indepNumber_iff` (:74) with `{0,1}`, by `decide`.
- **Ramsey lemma** `indepNumber_strongPower_two_le_five_of_le_two`. Let `S` be independent in
  $G^{\boxtimes2}$ with `|S| ≥ 6`. Colour each pair `{x,y} ⊆ S` red if `x 0 ≠ y 0 ∧ ¬G.Adj (x 0) (y 0)`,
  blue otherwise. Independence of `S` means, for each pair, that some coordinate is distinct and
  non-adjacent. So a blue pair has coordinate 1 distinct and non-adjacent.
  - A red triangle gives 3 pairwise distinct, non-adjacent first coordinates: an independent
    3-set in `G`.
  - A blue triangle gives the same in the second coordinate.
  - Both contradict `α(G) ≤ 2`. With `R(3,3) = 6`, `|S| ≤ 5`.

  Prove `R(3,3) ≤ 6` by the textbook pigeonhole:
  1. Fix `v ∈ S`. Three of the other ≥5 vertices share a colour with `v`; use
     `Finset.exists_le_card_fiber_of_mul_le_card`.
  2. Among those three, a pair of the same colour closes a triangle with `v`. Otherwise all three
     pairs have the other colour.

  Do not `decide` over all 2^15 colourings of K₆. Effort: about 120 lines. The lemma is reusable,
  and also gives `α(C₅⊠C₅) ≤ 5` from `indepNumber_cycle5` (Known/ZeroError.lean:244).
- `indepNumber_cubicF_sq ≥ 5` and `thirteen_le_...`: `le_indepNumber_iff` with the explicit
  Finsets above, then `by decide`. The pattern is `indepNumber_strongPower_cycle5_two_ge`
  (Known/ZeroError.lean:251).

**Optional L9 (second session): Theorem 1(a) for s = 2, pairwise form.**
```lean
/-- Incidence graph of two block-label maps on `Fin K`. -/
def incGraph {K : ℕ} {ι κ : Type*} (bF : Fin K → ι) (bG : Fin K → κ) :
    SimpleGraph (Fin K ⊕ (ι ⊕ κ)) :=
  SimpleGraph.fromRel fun p q => match p, q with
    | .inl k, .inr (.inl i) => bF k = i
    | .inl k, .inr (.inr j) => bG k = j
    | _, _ => False

theorem hyperforest_pair (F G : SimpleGraph V) (bF : Fin K → ι) (bG : Fin K → κ)
    (hacyc : (incGraph bF bG).IsAcyclic) (x y : Fin K → V)
    (hF : ∀ i, (∃ k, bF k = i ∧ x k ≠ y k) → ∃ k, bF k = i ∧ x k ≠ y k ∧ ¬ F.Adj (x k) (y k))
    (hG : ∀ j, (∃ k, bG k = j ∧ x k ≠ y k) → ∃ k, bG k = j ∧ x k ≠ y k ∧ ¬ G.Adj (x k) (y k)) :
    ¬ (strongPower (graphUnion F G) K).Adj x y
```

The hypotheses `hF`/`hG` say exactly "`x_B, y_B` are equal or non-adjacent in `F^{⊠|B|}`" for
every block. This avoids sub-tuple types `Fin |B| → V` entirely.

Proof, following the paper. The successor function `next` on the finite set `D ⊔ U` is:
- for `k ∈ D`: the block of a graph in which `x k ~ y k`;
- for an active block: the coordinate supplied by `hF`/`hG`.

`next` never sends `a ↦ b ↦ a` (adjacent vs non-adjacent at the same coordinate). Then:
1. Iterating `next` gives `next^[i] v = next^[j] v` with `i < j`. Use pigeonhole,
   `Fintype.exists_ne_map_eq_of_card_lt` (Mathlib Data/Fintype/Pigeonhole.lean:47).
2. Take the minimal period. The iterates form a closed walk with distinct support of length ≥ 4.
3. Build `Walk` by recursion and prove `IsCycle`, contradicting `isAcyclic_iff_forall_not_isCycle`
   (Mathlib Combinatorics/SimpleGraph/Acyclic.lean:63).

The hard part is building the walk and its `IsCycle` proof, about 250 lines. Total about
450–700 lines. Part (b) is about 250 lines. Get the cycle from
`not_isAcyclic_iff_exists_isCycle` (Acyclic.lean:66), then build `u, v` as in the paper.

The interlaced path forest of Corollary 3 (blocks `{0},{1,2},…` vs `{0,1},{2,3},…`) can be done
without L9. Prove `hyperforest_pair` for it directly, by induction on the first differing
coordinate. Then the integral strong-square bound
`H̄(F∪G,P) ≤ ½ log2 χ(F^{⊠2}) + ½ log2 χ(G^{⊠2})` follows like L2–L4: the product colouring
over the path forest on `K = 2t+1`, plus one padded coordinate for even `K`, with `log2|V|/K → 0`
handled by `le_of_forall_add_div_le` (:384).

## 4. Numerics and certificates

- No real-number numerics are needed for T1–T3.
- Finite checks use `decide`: `ZMod 13` triples (2197 cases), 5- and 13-element explicit
  independent sets (≤ 78 pairs × 3 coordinates).
- Do **not** use `native_decide`: `verify_proof.py` rejects compiler-trust axioms.
- If the 2197-case `decide` is slow, use the paper's algebraic argument instead:
  1. translate `S` so that `0 ∈ S`;
  2. multiply by `a⁻¹`, using that `x ↦ h x` for `h ∈ H₀` is an automorphism (`decide` over 13
     elements);
  3. `decide` the 13-element statement `∀ b, b ∈ H₀ → b - 1 ∉ H₀`.
- Theorem 3(c)'s constants (e.g. `3.681579`) are **not** targeted. They need $\chi_f$ and
  $\vartheta(F)$.

## 5. Size, hardest step, GO/NO-GO

| package | lines | hardest step | verdict |
|---|---|---|---|
| T1 (Thm 3(a) + Ramsey) | 200–300 | `decide` performance on `ZMod 13` triples | GO |
| T2 (Cor 1, $\bar H$) | 450–600 | L3, the sInf/sSup limsup subadditivity bookkeeping | GO |
| T3 (cluster instances of `Statement`) | 200–300 | L7, the counting bound on colour classes | GO |
| L9 (Thm 1(a),(b)) | 700–950 | building `Walk`/`IsCycle` from iterates of `next` | second session |
| Thm 2(b) in full | ≥ 5,000 | Körner VP characterization + AEP + Lovász covering | NO-GO |

**Recommended order:** T1 → L1 → L2 → L3 → L4/L5 (T2) → L6–L8 (T3) → optionally L9. One focused
session should land T1–T3, about 1,000–1,200 lines.

## 6. Mathematical errors and gaps found in the paper

1. **[proved] Corollary 2's proof uses a false combinatorial claim.** The proof says
   "$\bar H(F,P)+\bar H(\overline F,P)\ge H(P)$ (as every independent set of $F^{\boxtimes K}$
   meets every independent set of $\overline F^{\boxtimes K}$ in at most one vertex)". The
   parenthetical is false for every $K\ge2$ whenever $F$ has an edge $ab$ and a non-edge $cd$
   ($c\ne d$).

   Counterexample: take $x=(a,c)$, $y=(b,d)$.
   - $\{x,y\}$ is independent in $F^{\boxtimes2}$: coordinate 2 is distinct and non-adjacent.
   - $\{x,y\}$ is independent in $\overline F^{\boxtimes2}$: coordinate 1 is distinct and
     non-adjacent in $\overline F$.

   Concretely, for $F=C_5$: $x=(0,0)$, $y=(1,2)$.

   *Repair (one line).* Use the mixed inequality $\bar H(F,P)+H(\overline F,P)\ge H(P)$. Its
   correct reason:
   - independent sets of $F^{\boxtimes K}$ are cliques of
     $\overline{F^{\boxtimes K}}=\overline F^{\vee K}$, so each meets each colour class of a
     colouring of $\overline F^{\vee K}$ in at most one vertex;
   - then apply Körner's coding theorem with typical-set counting.

   With CKLMS, $H(F)+H(\overline F)=H(P)$, this gives $\bar H(F,P)\ge H(F,P)$ for perfect $F$
   directly. The conclusion of Corollary 2 is unaffected. The stronger symmetric inequality may
   well hold as a literature fact (the 2026-12-01 audit attributes it to Körner–Longo via
   Simonyi §7.4), but the reason the paper gives does not prove it. The paper should cite it
   precisely or switch to the mixed inequality.
2. **[proved] Theorem 3(a): the computer search for $\alpha(F^{\boxtimes2})\le5$ is unnecessary.**
   For *every* graph with $\alpha(G)\le2$ we have $\alpha(G^{\boxtimes2})\le R(3,3)-1=5$. The proof
   is T1's Ramsey lemma above; it is the standard $\alpha(G\boxtimes H)<R(\alpha(G)+1,\alpha(H)+1)$.
   Replace the "branch-and-bound both with and without pivoting" sentence with this argument.

   This bound is **load-bearing**. If $\alpha(F^{\boxtimes2})$ were 6, then
   $r_2(F)+r_2(C_5)=\tfrac12\log_2(169/6)+\tfrac12\log_2 5\approx3.5688<3.681579$. The
   "caterpillar strictly beats $(\delta_2,\delta_2)$" claim of Theorem 3(c) would then be false.
3. Minor:
   - Lemma 1's statement $\bar H=\inf_\ell r_\ell(G,P)$ needs the reverse inequality
     $\bar H\ge\inf_\ell r_\ell$. That inequality comes only from (8), the Koulgi et al.
     chromatic-entropy identity, combined with the first sentence of the proof. The final sentence
     ("subadditive, so lim = inf = $\bar H$") reads as if subadditivity alone gave the equality.
     Reword it.
   - Everything else re-derived here is consistent:
     - Theorem 1(a),(b),(c);
     - Lemma 2's case analysis;
     - the rationalization step of Theorem 2;
     - Theorem 3(a)'s subgroup $L$;
     - Theorem 3(c)'s arithmetic ($2.466960+0.773976+0.440643=3.681579$).

## Verification

`python3` (itertools, exact) confirmed, for `cubicF` (adjacency differences
`{2,3,4,6,7,9,10,11}`):
- `α(F)=2`;
- the 5-set and the 13-set are independent;
- no independent 6-set exists in `F⊠F`.

No Lean was run (another agent holds the Lean slot).

## References

- `paper/witsenhausen-forest-subadditivity/main.tex` (Thms 1–3, Cors 1–3) and its `REVIEW.md`.
- `attempts/graph-entropy-subadditivity/2026-12-01-claude-opus-5-5-audit.md` (one-perfect-graph
  inequality audit; notes that a Lean version needs Körner's theorem).
- `lean/InfoTheory/Known/Certificates/GraphEntropySubadditivity.lean` (the block/limsup/sup API
  reused above).
- J. Körner, "Coding of an information source having ambiguous alphabet and the entropy of
  graphs," 6th Prague Conf., 1973 (operational definition of $H(G,P)$ used in T2).
