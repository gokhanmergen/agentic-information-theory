import InfoTheory.Problems.ChannelSimulationPermutationInvariant
import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Bridge.Coding

/-!
# Formal Resolution of `InfoTheory.Problems.ChannelSimulationPermutationInvariant.Statement`

We prove `InfoTheory.Problems.ChannelSimulationPermutationInvariant.Statement` (Polyanskiy & Wu,
2024, Chapter 25, Section 25.2*, p. 502): for every finite joint distribution `P` on
`Fin kA × Fin kB`, every rate `R > I(A; B)`, and every `ε > 0`, for all sufficiently large `n`
there exists a channel simulation protocol *without common randomness* of message size
`M = max(1, ⌊2^{n R}⌋)` whose induced joint law `Q = simJoint P n M enc dec` satisfies
`|Q(F) - P^{⊗ n}(F)| ≤ ε` uniformly over all permutation-invariant test events `F`.

## Proof Overview (Exact Type-Sampling + Doubly-Exponential Type-Covering)
1. **Orbit-Type Correspondence**: Two pairs `(a, b), (a', b') ∈ A^n × B^n` lie in the same
   simultaneous `S_n`-orbit iff they have the exact same joint empirical type. Hence any
   permutation-invariant event `F` is a disjoint union of joint type classes, and if `Q`
   dominates `P^{⊗ n}` on every joint type class `T(t)` for `t ∈ Good`, then
   `|Q(F) - P^{⊗ n}(F)| ≤ P^{⊗ n}(type ∉ Good)` for every permutation-invariant `F`.
2. **Typical Joint Types**: By `mutualInfo_continuity`, choose `η > 0` so that
   `TV(t, P) ≤ η → I(t) ≤ I(P) + δ/2` (where `δ = R - I(P) > 0`). By `pinsker_inequality` and
   `sanov_upper_bound`, `P^{⊗ n}(TV(type, P) > η) ≤ (n + 1)^{|A||B|} 2^{-n (2 η² / ln 2)} ≤ ε`
   for large `n`.
3. **Conditional Type-Class Lower Bound**: Using `typeClass_card_ge` and `typeClass_card_le`
   together with `|T(t)| = |T(t_A)| · |T_t(a)|`, every `a ∈ T(t_A)` satisfies
   `|T_t(a)| / |T(t_B)| ≥ (n + 1)^{-|A||B|} 2^{-n I(t)}`.
4. **Doubly-Exponential Type-Covering**: By a purely finite combinatorial counting argument, for
   each marginal type `t_B ∈ 𝒫_n(B)` there exists a sub-codebook `C_{t_B} ⊆ T(t_B)` of size
   `m = ⌈2^{n(I(P) + 3δ/4)}⌉` simultaneously hitting `T_t(a)` for every `t ∈ Good` with
   `t.snd = t_B` and every `a ∈ T(t.fst)`. Taking the disjoint union over `t_B ∈ 𝒫_n(B)` uses at
   most `(n + 1)^{|B|} m ≤ M` messages.
5. **Protocol Without Common Randomness**: The decoder is deterministic (`w ↦ cw w`). Given `a`,
   Alice samples `b' ~ P_{B|A}^{⊗ n}(· | a)` locally, computes `t = type(a, b')`, and if
   `t ∈ Good` sends the covering codeword index `msg a t` whose decoded word `cw(msg a t)` has
   exact joint type `t` with `a`. Thus `Q(type = t) ≥ P^{⊗ n}(type = t)` for all `t ∈ Good`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.ChannelSimulationPermutationInvariant

namespace InfoTheory.Solutions.ChannelSimulationPermutationInvariant

/-! ### 0. Basic Definitions and Identities -/

/-- Pair two length-`n` sequences coordinatewise into a length-`n` sequence of pairs. -/
private def pairSeq {n : ℕ} {A B : Type*} (a : Fin n → A) (b : Fin n → B) : Fin n → A × B :=
  fun i => (a i, b i)

/-- Point-mass distribution on a finite type. -/
private def pointMass {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : ProbDist α where
  pmf := fun a => if a = a₀ then 1 else 0
  nonneg := fun a => by split_ifs <;> norm_num
  sum_one := by simp

/-- Single-letter conditional distribution `P_{B | A = a}`, defaulting to a point mass on `0`
    when `P_A(a) = 0`. -/
private noncomputable def condDist {kA kB : ℕ} (hkB : 1 ≤ kB)
    (P : ProbDist (Fin kA × Fin kB)) (a : Fin kA) : ProbDist (Fin kB) := by
  classical
  exact
    { pmf := fun b =>
        if P.fst.pmf a = 0 then (if b = ⟨0, by omega⟩ then 1 else 0)
        else P.pmf (a, b) / P.fst.pmf a
      nonneg := fun b => by
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (P.nonneg (a, b)) (P.fst.nonneg a)
      sum_one := by
        by_cases h0 : P.fst.pmf a = 0
        · simp [h0]
        · simp only [h0, ite_false, ← Finset.sum_div]
          exact div_self h0 }

/-- Product conditional distribution `P_{B | A}^{⊗ n}(· | a)`. -/
private noncomputable def condProd {kA kB : ℕ} (hkB : 1 ≤ kB)
    (P : ProbDist (Fin kA × Fin kB)) {n : ℕ} (a : Fin n → Fin kA) :
    ProbDist (Fin n → Fin kB) where
  pmf := fun b => ∏ i : Fin n, (condDist hkB P (a i)).pmf (b i)
  nonneg := fun b => Finset.prod_nonneg (fun i _ => (condDist hkB P (a i)).nonneg _)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => (condDist hkB P (a i)).sum_one)

private lemma fst_mul_condProd {kA kB : ℕ} (hkB : 1 ≤ kB)
    (P : ProbDist (Fin kA × Fin kB)) {n : ℕ} (a : Fin n → Fin kA) (b : Fin n → Fin kB) :
    (∏ i : Fin n, P.fst.pmf (a i)) * (condProd hkB P a).pmf b = (prodJoint P n).pmf (a, b) := by
  simp only [condProd, prodJoint, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [condDist]
  by_cases h0 : P.fst.pmf (a i) = 0
  · simp only [h0, ite_true, zero_mul]
    have hle_fst : P.pmf (a i, b i) ≤ P.fst.pmf (a i) :=
      Finset.single_le_sum (f := fun b' => P.pmf (a i, b'))
        (fun b' _ => P.nonneg _) (Finset.mem_univ (b i))
    exact (le_antisymm (h0 ▸ hle_fst) (P.nonneg _)).symm
  · simp only [h0, ite_false]
    exact mul_div_cancel₀ _ h0

private lemma prodJoint_eq_iidDist {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (n : ℕ) (a : Fin n → A) (b : Fin n → B) :
    (prodJoint P n).pmf (a, b) = (iidDist P n).pmf (pairSeq a b) := rfl

/-! ### 1. Empirical Types, Marginals, and Permutation Orbits -/

section PermOrbits

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype α] in
private lemma typeCount_comp_perm {n : ℕ} (x : Fin n → α) (σ : Equiv.Perm (Fin n)) (a : α) :
    typeCount (x ∘ σ) a = typeCount x a := by
  classical
  unfold typeCount
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply]
    exact hj

private lemma empiricalType_comp_perm {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    empiricalType hn (x ∘ σ) = empiricalType hn x := by
  cases hx : empiricalType hn (x ∘ σ) with | mk p1 _ _ =>
  cases hy : empiricalType hn x with | mk p2 _ _ =>
  congr
  funext a
  have h1 : p1 a = (typeCount (x ∘ σ) a : ℝ) / (n : ℝ) := congrArg (fun P => P.pmf a) hx.symm
  have h2 : p2 a = (typeCount x a : ℝ) / (n : ℝ) := congrArg (fun P => P.pmf a) hy.symm
  rw [h1, h2, typeCount_comp_perm]

private lemma typeCount_eq_of_empiricalType_eq {n : ℕ} (hn : 0 < n) {x y : Fin n → α}
    (h : empiricalType hn x = empiricalType hn y) (a : α) :
    typeCount x a = typeCount y a := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hpmf := congrArg (fun P : ProbDist α => P.pmf a) h
  change (typeCount x a : ℝ) / (n : ℝ) = (typeCount y a : ℝ) / (n : ℝ) at hpmf
  have hcast : (typeCount x a : ℝ) = (typeCount y a : ℝ) := (div_left_inj₀ hn_ne).mp hpmf
  exact_mod_cast hcast

/-- Two sequences with the same empirical type differ by a coordinate permutation. -/
private lemma exists_perm_of_empiricalType_eq {n : ℕ} (hn : 0 < n) {x y : Fin n → α}
    (h : empiricalType hn x = empiricalType hn y) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  classical
  have hcard : ∀ a : α, Fintype.card {i : Fin n // y i = a} =
      Fintype.card {i : Fin n // x i = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (typeCount_eq_of_empiricalType_eq hn h a).symm
  let ea : ∀ a : α, {i : Fin n // y i = a} ≃ {i : Fin n // x i = a} :=
    fun a => Fintype.equivOfCardEq (hcard a)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight ea).trans (Equiv.sigmaFiberEquiv x))
  refine ⟨σ, funext fun i => ?_⟩
  change x ((ea (y i) ⟨i, rfl⟩).1) = y i
  exact (ea (y i) ⟨i, rfl⟩).2

private lemma empiricalType_pairSeq_fst {n : ℕ} (hn : 0 < n) (a : Fin n → α) (b : Fin n → β) :
    (empiricalType hn (pairSeq a b)).fst = empiricalType hn a := by
  classical
  cases h1 : (empiricalType hn (pairSeq a b)).fst with | mk p1 _ _ =>
  cases h2 : empiricalType hn a with | mk p2 _ _ =>
  congr
  funext x
  have hp1 : p1 x = ∑ y : β, (typeCount (pairSeq a b) (x, y) : ℝ) / (n : ℝ) :=
    congrArg (fun P => P.pmf x) h1.symm
  have hp2 : p2 x = (typeCount a x : ℝ) / (n : ℝ) :=
    congrArg (fun P => P.pmf x) h2.symm
  rw [hp1, hp2, ← Finset.sum_div, ← Nat.cast_sum]
  congr 1
  norm_cast
  unfold typeCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp [pairSeq]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairSeq, Prod.mk.injEq] at hi₁ hi₂
    exact hne (hi₁.2.symm.trans hi₂.2)

private lemma empiricalType_pairSeq_snd {n : ℕ} (hn : 0 < n) (a : Fin n → α) (b : Fin n → β) :
    (empiricalType hn (pairSeq a b)).snd = empiricalType hn b := by
  classical
  cases h1 : (empiricalType hn (pairSeq a b)).snd with | mk p1 _ _ =>
  cases h2 : empiricalType hn b with | mk p2 _ _ =>
  congr
  funext y
  have hp1 : p1 y = ∑ x : α, (typeCount (pairSeq a b) (x, y) : ℝ) / (n : ℝ) :=
    congrArg (fun P => P.pmf y) h1.symm
  have hp2 : p2 y = (typeCount b y : ℝ) / (n : ℝ) :=
    congrArg (fun P => P.pmf y) h2.symm
  rw [hp1, hp2, ← Finset.sum_div, ← Nat.cast_sum]
  congr 1
  norm_cast
  unfold typeCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp [pairSeq]
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairSeq, Prod.mk.injEq] at hi₁ hi₂
    exact hne (hi₁.1.symm.trans hi₂.1)

private lemma fst_mem_typesSet {n : ℕ} (hn : 0 < n) {t : ProbDist (α × β)}
    (ht : t ∈ typesSet (α × β) hn) : t.fst ∈ typesSet α hn := by
  classical
  simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at ht ⊢
  obtain ⟨z, rfl⟩ := ht
  refine ⟨fun i => (z i).1, ?_⟩
  have hz : z = pairSeq (fun i => (z i).1) (fun i => (z i).2) := funext fun i => rfl
  conv_rhs => rw [hz]
  exact (empiricalType_pairSeq_fst hn _ _).symm

private lemma snd_mem_typesSet {n : ℕ} (hn : 0 < n) {t : ProbDist (α × β)}
    (ht : t ∈ typesSet (α × β) hn) : t.snd ∈ typesSet β hn := by
  classical
  simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at ht ⊢
  obtain ⟨z, rfl⟩ := ht
  refine ⟨fun i => (z i).2, ?_⟩
  have hz : z = pairSeq (fun i => (z i).1) (fun i => (z i).2) := funext fun i => rfl
  conv_rhs => rw [hz]
  exact (empiricalType_pairSeq_snd hn _ _).symm

/-- A permutation-invariant event depends only on the joint empirical type. -/
private lemma isPermInvariant_iff_of_empiricalType_eq {n : ℕ} (hn : 0 < n)
    {F : Finset ((Fin n → α) × (Fin n → β))} (hF : IsPermInvariant F)
    {a a' : Fin n → α} {b b' : Fin n → β}
    (ht : empiricalType hn (pairSeq a b) = empiricalType hn (pairSeq a' b')) :
    (a, b) ∈ F ↔ (a', b') ∈ F := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalType_eq hn ht
  have ha : a ∘ σ = a' := funext fun i => congrArg Prod.fst (congrFun hσ i)
  have hb : b ∘ σ = b' := funext fun i => congrArg Prod.snd (congrFun hσ i)
  rw [← ha, ← hb]
  exact hF σ a b

/-- Joint type class in `(Fin n → α) × (Fin n → β)`. -/
private noncomputable def jointTypeClass {n : ℕ} (hn : 0 < n) (t : ProbDist (α × β)) :
    Finset ((Fin n → α) × (Fin n → β)) := by
  classical exact Finset.univ.filter (fun ab => empiricalType hn (pairSeq ab.1 ab.2) = t)

/-- If `Q` dominates `R` on every joint type class in `Good`, then for every permutation-invariant
    event `F`, `|Q(F) - R(F)| ≤ R(type ∉ Good)`. -/
private lemma permInv_abs_sum_le_of_type_ge {n : ℕ} (hn : 0 < n)
    [DecidableEq (ProbDist (α × β))]
    (Good : Finset (ProbDist (α × β)))
    (Q R : ProbDist ((Fin n → α) × (Fin n → β)))
    (hdom : ∀ t ∈ Good,
      ∑ ab ∈ jointTypeClass hn t, R.pmf ab ≤ ∑ ab ∈ jointTypeClass hn t, Q.pmf ab)
    (F : Finset ((Fin n → α) × (Fin n → β))) (hF : IsPermInvariant F) :
    |∑ ab ∈ F, Q.pmf ab - ∑ ab ∈ F, R.pmf ab| ≤
      ∑ ab ∈ Finset.univ.filter (fun ab => empiricalType hn (pairSeq ab.1 ab.2) ∉ Good),
        R.pmf ab := by
  classical
  let T := typesSet (α × β) hn
  let q : ProbDist (α × β) → ℝ := fun t => ∑ ab ∈ jointTypeClass hn t, Q.pmf ab
  let r : ProbDist (α × β) → ℝ := fun t => ∑ ab ∈ jointTypeClass hn t, R.pmf ab
  let FT : Finset (ProbDist (α × β)) :=
    F.image (fun ab => empiricalType hn (pairSeq ab.1 ab.2))
  have hFT_sub : FT ⊆ T := by
    intro t ht
    simp only [FT, Finset.mem_image] at ht
    obtain ⟨ab, _, rfl⟩ := ht
    simp only [T, typesSet, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨pairSeq ab.1 ab.2, rfl⟩
  have hF_eq_biUnion : F = FT.biUnion (jointTypeClass hn) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, FT, Finset.mem_image, jointTypeClass, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hab
      exact ⟨empiricalType hn (pairSeq a b), ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨⟨a', b'⟩, hab', ht'⟩, ht⟩
      exact (isPermInvariant_iff_of_empiricalType_eq hn hF (ht'.trans ht.symm)).mp hab'
  have hdisj : Set.PairwiseDisjoint (T : Set (ProbDist (α × β))) (jointTypeClass hn) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ab h1 h2
    simp only [jointTypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  have hdisj_FT : Set.PairwiseDisjoint (FT : Set (ProbDist (α × β))) (jointTypeClass hn) :=
    hdisj.subset (Finset.coe_subset.mpr hFT_sub)
  have huniv_eq : (Finset.univ : Finset ((Fin n → α) × (Fin n → β))) =
      T.biUnion (jointTypeClass hn) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_univ, Finset.mem_biUnion, T, typesSet, Finset.mem_image,
      jointTypeClass, Finset.mem_filter, true_and, true_iff]
    exact ⟨empiricalType hn (pairSeq a b), ⟨pairSeq a b, rfl⟩, rfl⟩
  have hsum_q : ∑ t ∈ T, q t = 1 := by
    calc ∑ t ∈ T, q t = ∑ ab ∈ T.biUnion (jointTypeClass hn), Q.pmf ab :=
          (Finset.sum_biUnion hdisj).symm
      _ = ∑ ab : (Fin n → α) × (Fin n → β), Q.pmf ab := by rw [← huniv_eq]
      _ = 1 := Q.sum_one
  have hsum_r : ∑ t ∈ T, r t = 1 := by
    calc ∑ t ∈ T, r t = ∑ ab ∈ T.biUnion (jointTypeClass hn), R.pmf ab :=
          (Finset.sum_biUnion hdisj).symm
      _ = ∑ ab : (Fin n → α) × (Fin n → β), R.pmf ab := by rw [← huniv_eq]
      _ = 1 := R.sum_one
  have hQF : ∑ ab ∈ F, Q.pmf ab = ∑ t ∈ FT, q t := by
    rw [hF_eq_biUnion, Finset.sum_biUnion hdisj_FT]
  have hRF : ∑ ab ∈ F, R.pmf ab = ∑ t ∈ FT, r t := by
    rw [hF_eq_biUnion, Finset.sum_biUnion hdisj_FT]
  have hbad_eq : ∑ t ∈ T \ Good, r t =
      ∑ ab ∈ Finset.univ.filter (fun ab => empiricalType hn (pairSeq ab.1 ab.2) ∉ Good),
        R.pmf ab := by
    rw [← Finset.sum_biUnion (hdisj.subset (Finset.coe_subset.mpr Finset.sdiff_subset))]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, T, typesSet, Finset.mem_image,
      jointTypeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨_, htG⟩, rfl⟩; exact htG
    · intro hnotG
      exact ⟨empiricalType hn (pairSeq a b), ⟨⟨pairSeq a b, rfl⟩, hnotG⟩, rfl⟩
  have hsub_bound : ∀ S ⊆ T, ∑ t ∈ S, (r t - q t) ≤ ∑ t ∈ T \ Good, r t := by
    intro S hST
    have hsplit : ∑ t ∈ S, (r t - q t) =
        ∑ t ∈ S ∩ Good, (r t - q t) + ∑ t ∈ S \ Good, (r t - q t) := by
      have hsu : S ∩ Good ∪ S \ Good = S := by
        ext x; by_cases hx : x ∈ Good <;> simp
      rw [← Finset.sum_union disjoint_inf_sdiff, hsu]
    rw [hsplit]
    have h1 : ∑ t ∈ S ∩ Good, (r t - q t) ≤ 0 :=
      Finset.sum_nonpos fun t ht => by
        have htG : t ∈ Good := (Finset.mem_inter.mp ht).2
        linarith [hdom t htG]
    have h2 : ∑ t ∈ S \ Good, (r t - q t) ≤ ∑ t ∈ T \ Good, r t := by
      calc ∑ t ∈ S \ Good, (r t - q t)
          ≤ ∑ t ∈ S \ Good, r t := Finset.sum_le_sum fun t _ => by
            have hq0 : 0 ≤ q t := Finset.sum_nonneg fun ab _ => Q.nonneg ab
            linarith
        _ ≤ ∑ t ∈ T \ Good, r t := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.sdiff_subset_sdiff hST Finset.Subset.rfl)
            (fun t _ _ => Finset.sum_nonneg fun ab _ => R.nonneg ab)
    linarith
  rw [hQF, hRF, ← hbad_eq, abs_le]
  constructor
  · have h1 := hsub_bound FT hFT_sub
    rw [Finset.sum_sub_distrib] at h1
    linarith
  · have hcomp : ∑ t ∈ FT, (q t - r t) = ∑ t ∈ T \ FT, (r t - q t) := by
      have htot : ∑ t ∈ T, (r t - q t) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_r, hsum_q, sub_self]
      have hpart := Finset.sum_sdiff hFT_sub (f := fun t => r t - q t)
      rw [htot] at hpart
      have hneg : ∑ t ∈ FT, (q t - r t) = -(∑ t ∈ FT, (r t - q t)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      linarith
    have h2 := hsub_bound (T \ FT) Finset.sdiff_subset
    rw [← hcomp, Finset.sum_sub_distrib] at h2
    exact h2

end PermOrbits

/-! ### 2. Conditional Type-Class Cardinality Lower Bound -/

section CondTypeClass

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Conditional type class `{b : Fin n → β | empiricalType (a, b) = t}`. -/
private noncomputable def condTypeClass {n : ℕ} (hn : 0 < n) (t : ProbDist (α × β))
    (a : Fin n → α) : Finset (Fin n → β) := by
  classical exact Finset.univ.filter (fun b => empiricalType hn (pairSeq a b) = t)

private lemma condTypeClass_subset_typeClass_snd {n : ℕ} (hn : 0 < n) (t : ProbDist (α × β))
    (a : Fin n → α) : condTypeClass hn t a ⊆ typeClass hn t.snd := by
  classical
  intro b hb
  simp only [condTypeClass, typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  rw [← hb, empiricalType_pairSeq_snd]

private lemma condTypeClass_card_comp_perm {n : ℕ} (hn : 0 < n) (t : ProbDist (α × β))
    (a : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    (condTypeClass hn t (a ∘ σ)).card = (condTypeClass hn t a).card := by
  classical
  refine Finset.card_bij (fun b _ => b ∘ σ.symm) ?_ ?_ ?_
  · intro b hb
    simp only [condTypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have hcomp : pairSeq a (b ∘ σ.symm) = (pairSeq (a ∘ σ) b) ∘ σ.symm := by
      funext i; simp [pairSeq]
    rw [hcomp, empiricalType_comp_perm, hb]
  · intro b₁ _ b₂ _ hEq
    funext i
    have h := congrFun hEq (σ i)
    simpa using h
  · intro b hb
    simp only [condTypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨b ∘ σ, ?_, ?_⟩
    · simp only [condTypeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcomp : pairSeq (a ∘ σ) (b ∘ σ) = (pairSeq a b) ∘ σ := rfl
      rw [hcomp, empiricalType_comp_perm, hb]
    · funext i; simp

private lemma jointTypeClass_card_eq_typeClass_card {n : ℕ} (hn : 0 < n)
    (t : ProbDist (α × β)) :
    (jointTypeClass hn t).card = (typeClass hn t).card := by
  classical
  refine Finset.card_bij (fun ab _ => pairSeq ab.1 ab.2) ?_ ?_ ?_
  · intro ab hab
    simp only [jointTypeClass, typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    exact hab
  · intro ab₁ _ ab₂ _ hEq
    ext i
    · exact congrArg Prod.fst (congrFun hEq i)
    · exact congrArg Prod.snd (congrFun hEq i)
  · intro z hz
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨(fun i => (z i).1, fun i => (z i).2), ?_, funext fun i => rfl⟩
    simp only [jointTypeClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hz

private lemma jointTypeClass_card_eq_mul {n : ℕ} (hn : 0 < n) (t : ProbDist (α × β))
    {a : Fin n → α} (ha : a ∈ typeClass hn t.fst) :
    (jointTypeClass hn t).card = (typeClass hn t.fst).card * (condTypeClass hn t a).card := by
  classical
  have hmaps : ∀ ab ∈ jointTypeClass hn t, ab.1 ∈ typeClass hn t.fst := by
    intro ab hab
    simp only [jointTypeClass, typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    rw [← hab, empiricalType_pairSeq_fst]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ a' ∈ typeClass hn t.fst,
      ((jointTypeClass hn t).filter (fun ab => ab.1 = a')).card =
        (condTypeClass hn t a).card := by
    intro a' ha'
    have hbij : ((jointTypeClass hn t).filter (fun ab => ab.1 = a')).card =
        (condTypeClass hn t a').card := by
      refine Finset.card_bij (fun ab _ => ab.2) ?_ ?_ ?_
      · intro ab hab
        simp only [Finset.mem_filter, jointTypeClass, condTypeClass, Finset.mem_univ,
          true_and] at hab ⊢
        rw [← hab.2]; exact hab.1
      · intro ab₁ hab₁ ab₂ hab₂ hEq
        simp only [Finset.mem_filter] at hab₁ hab₂
        exact Prod.ext (hab₁.2.trans hab₂.2.symm) hEq
      · intro b hb
        simp only [condTypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨(a', b), by simp [jointTypeClass, hb], rfl⟩
    rw [hbij]
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
    obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalType_eq hn (ha.trans ha'.symm)
    rw [← hσ]
    exact condTypeClass_card_comp_perm hn t a σ
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Lower bound on conditional type-class fraction:
    `|T_t(a)| ≥ (n + 1)^{-|α × β|} · 2^{-n I(t)} · |T(t_B)|`. -/
private lemma condTypeClass_card_ge {n : ℕ} (hn : 0 < n) {t : ProbDist (α × β)}
    (ht : t ∈ typesSet (α × β) hn) {a : Fin n → α} (ha : a ∈ typeClass hn t.fst) :
    ((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * mutualInfo t)) *
      ((typeClass hn t.snd).card : ℝ) ≤ ((condTypeClass hn t a).card : ℝ) := by
  have ha_pos : (0 : ℝ) < ((typeClass hn t.fst).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩)
  have hge_joint : ((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ *
      (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t) ≤ ((typeClass hn t).card : ℝ) :=
    typeClass_card_ge hn ht
  have hle_fst : ((typeClass hn t.fst).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.fst) :=
    typeClass_card_le hn t.fst
  have hle_snd : ((typeClass hn t.snd).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.snd) :=
    typeClass_card_le hn t.snd
  have hmul_eq : ((typeClass hn t).card : ℝ) =
      ((typeClass hn t.fst).card : ℝ) * ((condTypeClass hn t a).card : ℝ) := by
    rw [← jointTypeClass_card_eq_typeClass_card, jointTypeClass_card_eq_mul hn t ha, Nat.cast_mul]
  have hfactor_nonneg : 0 ≤ ((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ *
      (2 : ℝ) ^ (-((n : ℝ) * mutualInfo t)) := by positivity
  have hprod_le : ((typeClass hn t.fst).card : ℝ) * ((typeClass hn t.snd).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.fst) * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.snd) :=
    mul_le_mul hle_fst hle_snd (Nat.cast_nonneg _) (by positivity)
  have hexp : (2 : ℝ) ^ (-((n : ℝ) * mutualInfo t)) *
      ((2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.fst) *
       (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.snd)) =
      (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    unfold mutualInfo
    ring
  have hmain : ((typeClass hn t.fst).card : ℝ) *
      (((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * mutualInfo t)) *
        ((typeClass hn t.snd).card : ℝ)) ≤
      ((typeClass hn t.fst).card : ℝ) * ((condTypeClass hn t a).card : ℝ) := by
    calc ((typeClass hn t.fst).card : ℝ) *
          (((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * mutualInfo t)) *
            ((typeClass hn t.snd).card : ℝ))
        = (((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * mutualInfo t))) *
            (((typeClass hn t.fst).card : ℝ) * ((typeClass hn t.snd).card : ℝ)) := by ring
      _ ≤ (((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * mutualInfo t))) *
            ((2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.fst) *
             (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.snd)) :=
          mul_le_mul_of_nonneg_left hprod_le hfactor_nonneg
      _ = ((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ *
            ((2 : ℝ) ^ (-((n : ℝ) * mutualInfo t)) *
              ((2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.fst) *
               (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t.snd))) := by ring
      _ = ((n + 1 : ℝ) ^ (Fintype.card (α × β)))⁻¹ *
            (2 : ℝ) ^ ((n : ℝ) * shannonEntropy t) := by rw [hexp]
      _ ≤ ((typeClass hn t).card : ℝ) := hge_joint
      _ = ((typeClass hn t.fst).card : ℝ) * ((condTypeClass hn t a).card : ℝ) := hmul_eq
  exact le_of_mul_le_mul_left hmain ha_pos

end CondTypeClass

/-! ### 3. Purely Combinatorial Covering Lemma (Finite Counting) -/

/-- If every target set `E u ⊆ S` covers at least a `p`-fraction of `S` and `|U| (1 - p)^m < 1`,
    then there exist `m` elements of `S` hitting every `E u` for `u ∈ U`. -/
private lemma exists_covering_codebook {β ι : Type*} [DecidableEq β]
    (S : Finset β) (hS : 0 < S.card)
    (U : Finset ι) (E : ι → Finset β)
    (hsub : ∀ u ∈ U, E u ⊆ S)
    {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hcov : ∀ u ∈ U, p * (S.card : ℝ) ≤ ((E u).card : ℝ))
    (m : ℕ)
    (hbound : (U.card : ℝ) * (1 - p) ^ m < 1) :
    ∃ c : Fin m → β, (∀ j : Fin m, c j ∈ S) ∧ ∀ u ∈ U, ∃ j : Fin m, c j ∈ E u := by
  classical
  let All : Finset (Fin m → β) := Fintype.piFinset (fun _ : Fin m => S)
  let Bad : ι → Finset (Fin m → β) := fun u => Fintype.piFinset (fun _ : Fin m => S \ E u)
  have hAll_card : All.card = S.card ^ m := by
    simp [All]
  have hBad_card : ∀ u ∈ U, ((Bad u).card : ℝ) ≤ (1 - p) ^ m * (S.card : ℝ) ^ m := by
    intro u hu
    have hcard : (Bad u).card = (S \ E u).card ^ m := by
      simp [Bad]
    rw [hcard, Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ m
    have hsdiff : (S \ E u).card = S.card - (E u).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hsub u hu)]
    have hle_card : (E u).card ≤ S.card := Finset.card_le_card (hsub u hu)
    rw [hsdiff, Nat.cast_sub hle_card]
    linarith [hcov u hu]
  have hS_pow_pos : (0 : ℝ) < (S.card : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hS) m
  have hUnion_lt : ((U.biUnion Bad).card : ℝ) < (All.card : ℝ) := by
    calc ((U.biUnion Bad).card : ℝ)
        ≤ ((∑ u ∈ U, (Bad u).card : ℕ) : ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
      _ = ∑ u ∈ U, ((Bad u).card : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _u ∈ U, ((1 - p) ^ m * (S.card : ℝ) ^ m) := Finset.sum_le_sum hBad_card
      _ = (U.card : ℝ) * (1 - p) ^ m * (S.card : ℝ) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ < 1 * (S.card : ℝ) ^ m := mul_lt_mul_of_pos_right hbound hS_pow_pos
      _ = (All.card : ℝ) := by rw [one_mul, hAll_card, Nat.cast_pow]
  have hUnion_lt_nat : (U.biUnion Bad).card < All.card := Nat.cast_lt.mp hUnion_lt
  obtain ⟨c, hcAll, hcNotBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hUnion_lt_nat
  refine ⟨c, ?_, ?_⟩
  · intro j
    exact Fintype.mem_piFinset.mp hcAll j
  · intro u hu
    by_contra hnone
    push Not at hnone
    apply hcNotBad
    refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
    refine Fintype.mem_piFinset.mpr fun j => ?_
    exact Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hcAll j, hnone j⟩

/-! ### 4. Continuity of Mutual Information and Elementary Asymptotics -/

private lemma continuous_negPLogP : Continuous negPLogP := by
  have hcont_pos : Continuous (fun p : ℝ => -p * log2 p) := by
    have hmul : Continuous (fun p : ℝ => p * Real.log p) := Real.continuous_mul_log
    have hdiv : Continuous (fun p : ℝ => -(p * Real.log p) / Real.log 2) :=
      hmul.neg.div_const (Real.log 2)
    refine hdiv.congr fun p => ?_
    unfold log2; ring
  have hpiece : negPLogP = fun p => if p ≤ 0 then (0 : ℝ) else -p * log2 p := rfl
  rw [hpiece]
  refine Continuous.if_le continuous_const hcont_pos continuous_id continuous_const ?_
  intro p hp
  simp [hp]

private lemma continuous_binaryEntropy : Continuous binaryEntropy := by
  unfold binaryEntropy
  exact continuous_negPLogP.add (continuous_negPLogP.comp (continuous_const.sub continuous_id))

private lemma exists_tv_delta_mutualInfo {kA kB : ℕ}
    (P : ProbDist (Fin kA × Fin kB)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∀ Q : ProbDist (Fin kA × Fin kB),
      tvDistance Q P ≤ η → mutualInfo Q ≤ mutualInfo P + γ := by
  let g : ℝ → ℝ := fun t =>
    2 * t * Real.logb 2 (Fintype.card (Fin kA) : ℝ) +
      2 * (1 + t) * binaryEntropy (t / (1 + t))
  have hg_cont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun t : ℝ => 2 * t * Real.logb 2 (Fintype.card (Fin kA) : ℝ)) 0 :=
      ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
    have hdiv : ContinuousAt (fun t : ℝ => t / (1 + t)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id)
        (by change (1 + 0 : ℝ) ≠ 0; norm_num)
    have hbin : ContinuousAt (fun t : ℝ => binaryEntropy (t / (1 + t))) 0 :=
      continuous_binaryEntropy.continuousAt.comp hdiv
    have h2 : ContinuousAt (fun t : ℝ => 2 * (1 + t) * binaryEntropy (t / (1 + t))) 0 :=
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul hbin
    exact h1.add h2
  have hg0 : g 0 = 0 := by
    simp [g, binaryEntropy, negPLogP, log2]
  have htend : Filter.Tendsto g (nhds 0) (nhds 0) := by
    simpa [hg0] using hg_cont.tendsto
  have hmem := (Metric.tendsto_nhds.mp htend) γ hγ
  rw [Metric.eventually_nhds_iff] at hmem
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hmem
  refine ⟨η₀ / 2, half_pos hη₀_pos, fun Q hQ => ?_⟩
  have htv0 : 0 ≤ tvDistance P Q := tvDistance_nonneg P Q
  have htv_le : tvDistance P Q ≤ η₀ / 2 := by rwa [tvDistance_comm]
  have hdist : dist (tvDistance P Q) 0 < η₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htv0]
    linarith
  have hg_lt : g (tvDistance P Q) < γ := by
    have h := hη₀ hdist
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hmi := mutualInfo_continuity P Q
  rw [abs_le] at hmi
  linarith

/-- Any polynomial `C (n + 1)^d` is eventually strictly smaller than `2^{n c}` for `c > 0`. -/
private lemma eventually_poly_lt_rpow (C : ℝ) (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, C * ((n + 1 : ℝ) ^ d) < (2 : ℝ) ^ ((n : ℝ) * c) := by
  let r : ℝ := (2 : ℝ) ^ c
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) hc
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ d) / r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hr_gt1
  have htend1 : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ d) / r ^ (n + 1))
      Filter.atTop (nhds 0) :=
    htend.comp (Filter.tendsto_add_atTop_nat 1)
  let M : ℝ := max 1 |C| * r
  have hM_pos : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 |C|)) hr_pos
  have hev := (Metric.tendsto_atTop.mp htend1) (1 / M) (one_div_pos.mpr hM_pos)
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hrpow : (2 : ℝ) ^ ((n : ℝ) * c) = r ^ n := by
    calc (2 : ℝ) ^ ((n : ℝ) * c)
        = ((2 : ℝ) ^ c) ^ (n : ℝ) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ = r ^ n := Real.rpow_natCast r n
  rw [hrpow]
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  have hstep : ((n + 1 : ℝ) ^ d) / (r ^ n * r) < 1 / M := by
    simpa [Nat.cast_add, Nat.cast_one, pow_succ] using hdist
  have hstep2 : ((n + 1 : ℝ) ^ d) < (1 / M) * (r ^ n * r) :=
    (div_lt_iff₀ (mul_pos hrn_pos hr_pos)).mp hstep
  have hC_le : C ≤ max 1 |C| := le_trans (le_abs_self C) (le_max_right 1 |C|)
  have hC_lt : C * ((n + 1 : ℝ) ^ d) ≤ max 1 |C| * ((n + 1 : ℝ) ^ d) :=
    mul_le_mul_of_nonneg_right hC_le (by positivity)
  have hM_pos' : 0 < max 1 |C| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |C|)
  calc C * ((n + 1 : ℝ) ^ d)
      ≤ max 1 |C| * ((n + 1 : ℝ) ^ d) := hC_lt
    _ < max 1 |C| * ((1 / M) * (r ^ n * r)) := mul_lt_mul_of_pos_left hstep2 hM_pos'
    _ = r ^ n := by
        dsimp only [M]
        field_simp [ne_of_gt hM_pos', ne_of_gt hr_pos]

/-! ### 5. Main Theorem -/

/-- **Affirmative Resolution of Polyanskiy & Wu (2024, Section 25.2*, p. 502)**:
    Without common randomness, every rate `R > I(A; B)` achieves vanishing total-variation error
    uniformly over all permutation-invariant test events. -/
theorem proof : InfoTheory.Problems.ChannelSimulationPermutationInvariant.Statement := by
  classical
  intro kA kB hkA hkB P R hR ε hε
  set I := mutualInfo P
  have hI0 : 0 ≤ I := mutualInfo_nonneg P
  set δ := R - I
  have hδ : 0 < δ := sub_pos.mpr hR
  set R₁ := I + δ / 2
  set R₂ := I + 3 * δ / 4
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; linarith
  have hR_pos : 0 < R := by linarith
  -- Step 1: Choose TV radius `η > 0` so that `TV(t, P) ≤ η → I(t) ≤ I(P) + δ/2`.
  obtain ⟨η, hη_pos, hη_mi⟩ := exists_tv_delta_mutualInfo P (half_pos hδ)
  -- Step 2: Obtain blocklength thresholds for Sanov tail, codebook size, and covering union bound.
  set d_sanov := (2 * η ^ 2) / Real.log 2
  have hd_sanov : 0 < d_sanov := div_pos (by positivity) (Real.log_pos (by norm_num))
  obtain ⟨N₁, hN₁⟩ := eventually_poly_lt_rpow (1 / ε) (kA * kB) hd_sanov
  obtain ⟨N₂, hN₂⟩ := eventually_poly_lt_rpow 2 kB (by linarith : (0 : ℝ) < δ / 4)
  obtain ⟨N₃, hN₃⟩ :=
    eventually_poly_lt_rpow ((kA * kB + kA : ℕ) : ℝ) (kA * kB + 1) (by linarith : (0 : ℝ) < δ / 4)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hn)
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn2 : N₂ ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn3 : N₃ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  dsimp only
  set M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  -- Step 3: Define the typical joint types `Good` and bound `P^{⊗ n}(type ∉ Good) ≤ ε`.
  let Good : Finset (ProbDist (Fin kA × Fin kB)) :=
    (typesSet (Fin kA × Fin kB) hn_pos).filter (fun t => tvDistance t P ≤ η)
  have hGood_tail :
      ∑ ab ∈ Finset.univ.filter (fun ab : (Fin n → Fin kA) × (Fin n → Fin kB) =>
          empiricalType hn_pos (pairSeq ab.1 ab.2) ∉ Good),
        (prodJoint P n).pmf ab ≤ ε := by
    let E : Set (ProbDist (Fin kA × Fin kB)) := {Q | η < tvDistance Q P}
    have hhd : ∀ Q ∈ E, AbsCont Q P → d_sanov ≤ klDivergence Q P := by
      intro Q hQE hac
      have hpin := pinsker_inequality Q P hac
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsq : η ^ 2 ≤ (tvDistance Q P) ^ 2 := by
        have hlt : η < tvDistance Q P := hQE
        nlinarith [hη_pos]
      rw [div_le_iff₀ hlog2]
      linarith
    have hsanov := sanov_upper_bound hn_pos E P hhd
    have heq_sum :
        ∑ ab ∈ Finset.univ.filter (fun ab : (Fin n → Fin kA) × (Fin n → Fin kB) =>
            empiricalType hn_pos (pairSeq ab.1 ab.2) ∉ Good), (prodJoint P n).pmf ab =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Fin kA × Fin kB =>
            empiricalType hn_pos z ∈ E), (iidDist P n).pmf z := by
      refine Finset.sum_bij (fun ab _ => pairSeq ab.1 ab.2) ?_ ?_ ?_ ?_
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good, not_and, not_le] at hab
        have hmemT : empiricalType hn_pos (pairSeq ab.1 ab.2) ∈
            typesSet (Fin kA × Fin kB) hn_pos := by
          simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨pairSeq ab.1 ab.2, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, Set.mem_ofPred_eq]
        exact hab hmemT
      · intro ab₁ _ ab₂ _ hEq
        exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun hEq i))
                       (funext fun i => congrArg Prod.snd (congrFun hEq i))
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, Set.mem_ofPred_eq] at hz
        refine ⟨(fun i => (z i).1, fun i => (z i).2), ?_, funext fun i => rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good, not_and, not_le]
        intro _
        exact hz
      · intro ab _
        exact prodJoint_eq_iidDist P n ab.1 ab.2
    rw [heq_sum]
    have hcard_prod : Fintype.card (Fin kA × Fin kB) = kA * kB := by simp
    rw [hcard_prod] at hsanov
    have hlt1 := hN₁ n hn1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * d_sanov) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hneg_pow : (2 : ℝ) ^ (-((n : ℝ) * d_sanov)) = ((2 : ℝ) ^ ((n : ℝ) * d_sanov))⁻¹ :=
      Real.rpow_neg (by norm_num) _
    refine le_trans hsanov ?_
    rw [hneg_pow, ← div_eq_mul_inv, div_le_iff₀ hpow_pos]
    have h1 := mul_lt_mul_of_pos_left hlt1 hε
    have hcancel : ε * (1 / ε * (n + 1 : ℝ) ^ (kA * kB)) = (n + 1 : ℝ) ^ (kA * kB) := by
      field_simp [ne_of_gt hε]
    rw [hcancel] at h1
    linarith
  -- Step 4: Set sub-codebook size `m = ⌈2^{n R₂}⌉` and check total codebook size `|𝒫_n(B)| * m ≤ M`.
  set m := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R₂))
  have hm_ge : (2 : ℝ) ^ ((n : ℝ) * R₂) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₂) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hR₂_pos))
    have hlt : (m : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R₂) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  let TB : Finset (ProbDist (Fin kB)) := typesSet (Fin kB) hn_pos
  have htotal_le_M : TB.card * m ≤ M := by
    have hTB_card : TB.card ≤ (n + 1) ^ kB := by
      simpa using card_typesSet_le (Fin kB) hn_pos
    have h2 : 2 * ((n + 1 : ℝ) ^ kB) < (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := hN₂ n hn2
    have hcast_le : ((TB.card * m : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      rw [Nat.cast_mul]
      calc (TB.card : ℝ) * (m : ℝ)
          ≤ ((n + 1 : ℝ) ^ kB) * (2 * (2 : ℝ) ^ ((n : ℝ) * R₂)) :=
            mul_le_mul (by exact_mod_cast hTB_card) hm_le (Nat.cast_nonneg m) (by positivity)
        _ = (2 * ((n + 1 : ℝ) ^ kB)) * (2 : ℝ) ^ ((n : ℝ) * R₂) := by ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) * (2 : ℝ) ^ ((n : ℝ) * R₂) :=
            mul_le_mul_of_nonneg_right (le_of_lt h2) (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * R) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; dsimp [R₂, δ]; ring
    exact le_trans (Nat.le_floor hcast_le) (le_max_right 1 _)
  -- Step 5: For each marginal type `tB ∈ TB`, prove existence of a covering sub-codebook `cb tB`.
  have hcover_exists : ∀ tB ∈ TB,
      ∃ c : Fin m → (Fin n → Fin kB),
        (∀ j : Fin m, c j ∈ typeClass hn_pos tB) ∧
        ∀ t ∈ Good, t.snd = tB → ∀ a ∈ typeClass hn_pos t.fst,
          ∃ j : Fin m, empiricalType hn_pos (pairSeq a (c j)) = t := by
    intro tB htB
    have hS_pos : 0 < (typeClass hn_pos tB).card := by
      simp only [TB, typesSet, Finset.mem_image, Finset.mem_univ, true_and] at htB
      obtain ⟨b₀, rfl⟩ := htB
      exact Finset.card_pos.mpr ⟨b₀, by simp [typeClass]⟩
    let GoodB : Finset (ProbDist (Fin kA × Fin kB)) := Good.filter (fun t => t.snd = tB)
    let U : Finset (ProbDist (Fin kA × Fin kB) × (Fin n → Fin kA)) :=
      (GoodB ×ˢ (Finset.univ : Finset (Fin n → Fin kA))).filter
        (fun u => u.2 ∈ typeClass hn_pos u.1.fst)
    let E : (ProbDist (Fin kA × Fin kB) × (Fin n → Fin kA)) → Finset (Fin n → Fin kB) :=
      fun u => condTypeClass hn_pos u.1 u.2
    let p : ℝ := ((n + 1 : ℝ) ^ (kA * kB))⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * R₁))
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      have h1 : ((n + 1 : ℝ) ^ (kA * kB))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1))
      have h2 : (2 : ℝ) ^ (-((n : ℝ) * R₁)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hR₁_pos)))
      calc p = ((n + 1 : ℝ) ^ (kA * kB))⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * R₁)) := rfl
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hsub : ∀ u ∈ U, E u ⊆ typeClass hn_pos tB := by
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).1
      have htB_eq : u.1.snd = tB := (Finset.mem_filter.mp (Finset.mem_product.mp hu').1).2
      rw [← htB_eq]
      exact condTypeClass_subset_typeClass_snd hn_pos u.1 u.2
    have hcov : ∀ u ∈ U, p * ((typeClass hn_pos tB).card : ℝ) ≤ ((E u).card : ℝ) := by
      intro u hu
      have hu_mem := Finset.mem_filter.mp hu
      have hu_prod := Finset.mem_product.mp hu_mem.1
      have hu_goodB := Finset.mem_filter.mp hu_prod.1
      have hu_good := Finset.mem_filter.mp hu_goodB.1
      have ht_types : u.1 ∈ typesSet (Fin kA × Fin kB) hn_pos := hu_good.1
      have ht_tv : tvDistance u.1 P ≤ η := hu_good.2
      have ht_snd : u.1.snd = tB := hu_goodB.2
      have ha_mem : u.2 ∈ typeClass hn_pos u.1.fst := hu_mem.2
      have hmi_le : mutualInfo u.1 ≤ R₁ := hη_mi u.1 ht_tv
      have hge := condTypeClass_card_ge hn_pos ht_types ha_mem
      have hcard_eq : Fintype.card (Fin kA × Fin kB) = kA * kB := by simp
      rw [hcard_eq, ht_snd] at hge
      have hrpow_le : (2 : ℝ) ^ (-((n : ℝ) * R₁)) ≤ (2 : ℝ) ^ (-((n : ℝ) * mutualInfo u.1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (neg_le_neg (mul_le_mul_of_nonneg_left hmi_le (Nat.cast_nonneg n)))
      refine le_trans ?_ hge
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (Nat.cast_nonneg _)
    -- Prove `(U.card : ℝ) * (1 - p)^m < 1` via `1 - p ≤ exp(-p)` and `hN₃`.
    have hbound : (U.card : ℝ) * (1 - p) ^ m < 1 := by
      have hU_card : U.card ≤ (n + 1) ^ (kA * kB) * kA ^ n := by
        calc U.card
            ≤ (GoodB ×ˢ (Finset.univ : Finset (Fin n → Fin kA))).card := Finset.card_filter_le _ _
          _ = GoodB.card * (Finset.univ : Finset (Fin n → Fin kA)).card := Finset.card_product _ _
          _ ≤ (typesSet (Fin kA × Fin kB) hn_pos).card * kA ^ n := by
              have hGB : GoodB.card ≤ (typesSet (Fin kA × Fin kB) hn_pos).card :=
                le_trans (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
              have hA : (Finset.univ : Finset (Fin n → Fin kA)).card = kA ^ n := by simp
              rw [hA]
              exact Nat.mul_le_mul_right _ hGB
          _ ≤ (n + 1) ^ (kA * kB) * kA ^ n := by
              have hT := card_typesSet_le (Fin kA × Fin kB) hn_pos
              simp only [Fintype.card_prod, Fintype.card_fin] at hT
              exact Nat.mul_le_mul_right _ hT
      have h1mp : (1 - p) ^ m ≤ Real.exp (-(p * (m : ℝ))) := by
        have hstep : 1 - p ≤ Real.exp (-p) := by
          have := Real.add_one_le_exp (-p)
          linarith
        calc (1 - p) ^ m
            ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) hstep m
          _ = Real.exp ((m : ℝ) * (-p)) := (Real.exp_nat_mul (-p) m).symm
          _ = Real.exp (-(p * (m : ℝ))) := by congr 1; ring
      have hU_exp : (U.card : ℝ) ≤
          Real.exp (((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1) + (n : ℝ) * (kA : ℝ)) := by
        have h1 : ((n + 1 : ℝ) ^ (kA * kB)) ≤ Real.exp (((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1)) := by
          have hbase : (n + 1 : ℝ) ≤ Real.exp ((n : ℝ) + 1) := by
            have := Real.add_one_le_exp ((n : ℝ) + 1)
            linarith
          calc (n + 1 : ℝ) ^ (kA * kB)
              ≤ (Real.exp ((n : ℝ) + 1)) ^ (kA * kB) :=
                pow_le_pow_left₀ (by positivity) hbase (kA * kB)
            _ = Real.exp (((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1)) :=
                (Real.exp_nat_mul _ _).symm
        have h2 : ((kA : ℝ) ^ n) ≤ Real.exp ((n : ℝ) * (kA : ℝ)) := by
          have hbase : (kA : ℝ) ≤ Real.exp (kA : ℝ) := by
            have := Real.add_one_le_exp (kA : ℝ)
            linarith
          calc (kA : ℝ) ^ n
              ≤ (Real.exp (kA : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hbase n
            _ = Real.exp ((n : ℝ) * (kA : ℝ)) := (Real.exp_nat_mul _ _).symm
        calc (U.card : ℝ)
            ≤ ((n + 1 : ℝ) ^ (kA * kB)) * ((kA : ℝ) ^ n) := by exact_mod_cast hU_card
          _ ≤ Real.exp (((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.exp ((n : ℝ) * (kA : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = Real.exp (((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1) + (n : ℝ) * (kA : ℝ)) :=
              (Real.exp_add _ _).symm
      have hpm_ge : ((n + 1 : ℝ) ^ (kA * kB))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) ≤
          p * (m : ℝ) := by
        calc ((n + 1 : ℝ) ^ (kA * kB))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (δ / 4))
            = (((n + 1 : ℝ) ^ (kA * kB))⁻¹ * (2 : ℝ) ^ (-((n : ℝ) * R₁))) *
                (2 : ℝ) ^ ((n : ℝ) * R₂) := by
              rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 2; dsimp [R₁, R₂]; ring
          _ ≤ p * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge hp0
      have hexp_lt : ((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1) + (n : ℝ) * (kA : ℝ) <
          ((n + 1 : ℝ) ^ (kA * kB))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) := by
        have h3 := hN₃ n hn3
        have hpos_den : (0 : ℝ) < (n + 1 : ℝ) ^ (kA * kB) := by positivity
        rw [← div_eq_inv_mul, lt_div_iff₀ hpos_den]
        have hlin : (((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1) + (n : ℝ) * (kA : ℝ)) *
            ((n + 1 : ℝ) ^ (kA * kB)) ≤
            ((kA * kB + kA : ℕ) : ℝ) * ((n + 1 : ℝ) ^ (kA * kB + 1)) := by
          rw [pow_succ, Nat.cast_add]
          have h1 : (n : ℝ) * (kA : ℝ) ≤ (kA : ℝ) * ((n : ℝ) + 1) := by nlinarith
          nlinarith [hpos_den]
        exact lt_of_le_of_lt hlin h3
      have hneg_exp :
          (((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1) + (n : ℝ) * (kA : ℝ)) + -(p * (m : ℝ)) < 0 := by
        linarith
      calc (U.card : ℝ) * (1 - p) ^ m
          ≤ Real.exp (((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1) + (n : ℝ) * (kA : ℝ)) *
              Real.exp (-(p * (m : ℝ))) :=
            mul_le_mul hU_exp h1mp (pow_nonneg (by linarith) m) (by positivity)
        _ = Real.exp ((((kA * kB : ℕ) : ℝ) * ((n : ℝ) + 1) + (n : ℝ) * (kA : ℝ)) +
              -(p * (m : ℝ))) := (Real.exp_add _ _).symm
        _ < Real.exp 0 := Real.exp_lt_exp.mpr hneg_exp
        _ = 1 := Real.exp_zero
    obtain ⟨c, hcS, hcHit⟩ :=
      exists_covering_codebook (typeClass hn_pos tB) hS_pos U E hsub hp0 hp1 hcov m hbound
    refine ⟨c, hcS, fun t ht ht_snd a ha => ?_⟩
    have hu : (t, a) ∈ U := by
      simp only [U, GoodB, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨⟨ht, ht_snd⟩, ha⟩
    obtain ⟨j, hj⟩ := hcHit (t, a) hu
    simp only [E, condTypeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j, hj⟩
  -- Step 6: Assemble the global codebook `cw : Fin M → (Fin n → Fin kB)` and covering map.
  let cb : ∀ tB : {x // x ∈ TB}, Fin m → (Fin n → Fin kB) :=
    fun tB => Classical.choose (hcover_exists tB.1 tB.2)
  have hcb_spec : ∀ (tB : {x // x ∈ TB}) (t : ProbDist (Fin kA × Fin kB)),
      t ∈ Good → t.snd = tB.1 → ∀ a ∈ typeClass hn_pos t.fst,
        ∃ j : Fin m, empiricalType hn_pos (pairSeq a (cb tB j)) = t :=
    fun tB => (Classical.choose_spec (hcover_exists tB.1 tB.2)).2
  let eB : {x // x ∈ TB} ≃ Fin TB.card := Fintype.equivFinOfCardEq (Fintype.card_coe TB)
  let fallbackB : Fin n → Fin kB := fun _ => ⟨0, by omega⟩
  let cw : Fin M → (Fin n → Fin kB) := fun w =>
    if hw : w.1 < TB.card * m then
      let p := finProdFinEquiv.symm ⟨w.1, hw⟩
      cb (eB.symm p.1) p.2
    else
      fallbackB
  let msgOf : {x // x ∈ TB} → Fin m → Fin M := fun tB j =>
    Fin.castLE htotal_le_M (finProdFinEquiv (eB tB, j))
  have hcw_msgOf : ∀ (tB : {x // x ∈ TB}) (j : Fin m), cw (msgOf tB j) = cb tB j := by
    intro tB j
    have hw : (msgOf tB j).1 < TB.card * m := (finProdFinEquiv (eB tB, j)).2
    simp only [cw, hw, dite_true]
    have hfin : (⟨(msgOf tB j).1, hw⟩ : Fin (TB.card * m)) = finProdFinEquiv (eB tB, j) := by
      ext; rfl
    rw [hfin, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  -- For any `a` and `b'` whose joint type `t` is in `Good`, pick a message `w` with `type(a, cw w) = t`.
  have hhit_msg : ∀ (a : Fin n → Fin kA) (b' : Fin n → Fin kB),
      empiricalType hn_pos (pairSeq a b') ∈ Good →
      ∃ w : Fin M, empiricalType hn_pos (pairSeq a (cw w)) = empiricalType hn_pos (pairSeq a b') := by
    intro a b' hgood
    set t := empiricalType hn_pos (pairSeq a b')
    have ht_types : t ∈ typesSet (Fin kA × Fin kB) hn_pos := (Finset.mem_filter.mp hgood).1
    have htB : t.snd ∈ TB := snd_mem_typesSet hn_pos ht_types
    have ha_mem : a ∈ typeClass hn_pos t.fst := by
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (empiricalType_pairSeq_fst hn_pos a b').symm
    obtain ⟨j, hj⟩ := hcb_spec ⟨t.snd, htB⟩ t hgood rfl a ha_mem
    refine ⟨msgOf ⟨t.snd, htB⟩ j, ?_⟩
    rw [hcw_msgOf]
    exact hj
  -- Step 7: Define the stochastic encoder `enc` and deterministic decoder `dec`.
  let m0 : Fin M := ⟨0, hM_pos⟩
  let fEnc : (Fin n → Fin kA) → (Fin n → Fin kB) → Fin M := fun a b' =>
    if h : empiricalType hn_pos (pairSeq a b') ∈ Good then
      Classical.choose (hhit_msg a b' h)
    else
      m0
  have hfEnc_good : ∀ (a : Fin n → Fin kA) (b' : Fin n → Fin kB),
      empiricalType hn_pos (pairSeq a b') ∈ Good →
      empiricalType hn_pos (pairSeq a (cw (fEnc a b'))) =
        empiricalType hn_pos (pairSeq a b') := by
    intro a b' hgood
    simp only [fEnc, hgood, dite_true]
    exact Classical.choose_spec (hhit_msg a b' hgood)
  let enc : (Fin n → Fin kA) → ProbDist (Fin M) := fun a => (condProd hkB P a).map (fEnc a)
  let dec : Fin M → ProbDist (Fin n → Fin kB) := fun w => pointMass (cw w)
  -- Step 8: Show `simJoint` dominates `prodJoint` on every `t ∈ Good`.
  have hdom : ∀ t ∈ Good,
      ∑ ab ∈ jointTypeClass hn_pos t, (prodJoint P n).pmf ab ≤
        ∑ ab ∈ jointTypeClass hn_pos t, (simJoint P n M enc dec).pmf ab := by
    intro t ht
    -- Rewrite both sums over `a : Fin n → Fin kA` and `b : Fin n → Fin kB`.
    have hlhs : ∑ ab ∈ jointTypeClass hn_pos t, (prodJoint P n).pmf ab =
        ∑ a : Fin n → Fin kA, (∏ i : Fin n, P.fst.pmf (a i)) *
          ∑ b' : Fin n → Fin kB,
            if empiricalType hn_pos (pairSeq a b') = t then (condProd hkB P a).pmf b' else 0 := by
      simp only [jointTypeClass, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      split_ifs
      · exact (fst_mul_condProd hkB P a b').symm
      · simp
    have hrhs : ∑ ab ∈ jointTypeClass hn_pos t, (simJoint P n M enc dec).pmf ab =
        ∑ a : Fin n → Fin kA, (∏ i : Fin n, P.fst.pmf (a i)) *
          ∑ b' : Fin n → Fin kB,
            if empiricalType hn_pos (pairSeq a (cw (fEnc a b'))) = t then
              (condProd hkB P a).pmf b'
            else 0 := by
      simp only [jointTypeClass, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner :
          ∑ b : Fin n → Fin kB,
            (if empiricalType hn_pos (pairSeq a b) = t then
              (∏ i : Fin n, P.fst.pmf (a i)) *
                ∑ w : Fin M, (enc a).pmf w * (dec w).pmf b
            else 0) =
          (∏ i : Fin n, P.fst.pmf (a i)) *
            ∑ b' : Fin n → Fin kB,
              if empiricalType hn_pos (pairSeq a (cw (fEnc a b'))) = t then
                (condProd hkB P a).pmf b'
              else 0 := by
        have hstep1 :
            ∑ b : Fin n → Fin kB,
              (if empiricalType hn_pos (pairSeq a b) = t then
                (∏ i : Fin n, P.fst.pmf (a i)) *
                  ∑ w : Fin M, (enc a).pmf w * (dec w).pmf b
              else 0) =
            (∏ i : Fin n, P.fst.pmf (a i)) *
              ∑ b : Fin n → Fin kB,
                (if empiricalType hn_pos (pairSeq a b) = t then
                  ∑ w : Fin M, (enc a).pmf w * (dec w).pmf b
                else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
        rw [hstep1]
        congr 1
        have hstep2 :
            ∑ b : Fin n → Fin kB,
              (if empiricalType hn_pos (pairSeq a b) = t then
                ∑ w : Fin M, (enc a).pmf w * (dec w).pmf b
              else 0) =
            ∑ w : Fin M, (enc a).pmf w *
              if empiricalType hn_pos (pairSeq a (cw w)) = t then 1 else 0 := by
          trans (∑ b : Fin n → Fin kB, ∑ w : Fin M,
            if empiricalType hn_pos (pairSeq a b) = t then
              (enc a).pmf w * (dec w).pmf b
            else 0)
          · refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hdec : ∀ b : Fin n → Fin kB,
                (if empiricalType hn_pos (pairSeq a b) = t then
                  (enc a).pmf w * (dec w).pmf b
                else 0) =
                if b = cw w then
                  (if empiricalType hn_pos (pairSeq a (cw w)) = t then (enc a).pmf w else 0)
                else 0 := by
              intro b
              by_cases hb : b = cw w
              · subst hb; simp [dec, pointMass]
              · simp [dec, pointMass, hb]
            simp_rw [hdec, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            split_ifs <;> ring
        rw [hstep2]
        -- Expand `enc a = (condProd hkB P a).map (fEnc a)`.
        have hstep3 :
            ∑ w : Fin M, (enc a).pmf w *
              (if empiricalType hn_pos (pairSeq a (cw w)) = t then 1 else 0) =
            ∑ b' : Fin n → Fin kB,
              if empiricalType hn_pos (pairSeq a (cw (fEnc a b'))) = t then
                (condProd hkB P a).pmf b'
              else 0 := by
          simp only [enc, ProbDist.map]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => ?_
          trans (∑ w : Fin M,
            if w = fEnc a b' then
              (if empiricalType hn_pos (pairSeq a (cw (fEnc a b'))) = t then
                (condProd hkB P a).pmf b'
              else 0)
            else 0)
          · refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w = fEnc a b'
            · subst hw; simp
            · have hw' : fEnc a b' ≠ w := Ne.symm hw
              simp [hw, hw']
          · simp
        exact hstep3
      exact hinner
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun a _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => P.fst.nonneg _)
    refine Finset.sum_le_sum fun b' _ => ?_
    by_cases heq : empiricalType hn_pos (pairSeq a b') = t
    · have hgood_b' : empiricalType hn_pos (pairSeq a b') ∈ Good := heq ▸ ht
      have hhit := hfEnc_good a b' hgood_b'
      rw [heq] at hhit
      simp [heq, hhit]
    · simp only [heq, ite_false]
      split_ifs
      · exact (condProd hkB P a).nonneg b'
      · exact le_rfl
  -- Step 9: Conclude for every permutation-invariant event `F`.
  refine ⟨enc, dec, fun F hF => ?_⟩
  exact le_trans (permInv_abs_sum_le_of_type_ge hn_pos Good
    (simJoint P n M enc dec) (prodJoint P n) hdom F hF) hGood_tail

end InfoTheory.Solutions.ChannelSimulationPermutationInvariant
