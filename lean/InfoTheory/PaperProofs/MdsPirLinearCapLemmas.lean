import Mathlib
import InfoTheory.Problems.PirCodedCollusionCapacity

/-!
# Linear-algebra core of the `F_q`-linear `3/5` cap at `(N, K, T, M) = (4, 2, 2, 2)`

For subspaces `Y n ≤ F^L` (`n : Fin 4`) and code columns `g n ∈ F^2`, let
`J(Y) = ∑ₙ Y n ⊗ g n ≤ F^L ⊗ F^2 = (Fin L → Fin 2 → F)`, realised as the range of
`sumMap g Y : (∏ₙ Y n) → F^L ⊗ F^2`, `(yₙ) ↦ ∑ₙ yₙ ⊗ gₙ`. Write `aₙ = dim Y n`,
`A = ∑ aₙ` and `Pord = ∑ₙ ∑ₘ dim (Y n ⊓ Y m)` (ordered pairs, diagonal included; so
`Pord = A + 2P` with `P = ∑_{i<j} dim (Y i ⊓ Y j)`).

* `relation_bound` (inequality (R)): `dim J + ∑ₘ dim (Y n ⊓ Y m) ≤ A + 2 aₙ` for every `n`
  and every `g`;
* `triple_bound` (inequality (T)): for distinct `i, j, k` and pairwise independent columns,
  `dim J + dim (Y i ⊓ Y j ⊓ Y k) ≥ aᵢ + aⱼ + aₖ`;
* `R_summed`: `4 dim J + Pord ≤ 6 A`; `T_summed`: `12 dim J + Pord ≥ 10 A`;
* `combine`: if, over a finite family of seeds, the `X`-subspaces always span (`dim J(X) = 2L`)
  and the seed-sums of `A` and `Pord` agree for `U` and `X`, then
  `3 ∑ dim J(U) ≥ 4 L · #seeds`.
* `mds_det_ne_zero`: a `[4,2]` MDS generator in the catalog sense has pairwise independent
  columns.

These are the two scalar-action steps of the self-contained proof of the `F_q`-linear `3/5`
cap (attempt `2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md`, Claim 4)
and its final combination. The reduction from a linear scheme of the frozen model to these
subspace statistics is **not** formalized here.
-/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.MdsPirLinearCapLemmas

variable {F : Type*} [Field F] {L : ℕ}

/-- `y ↦ y ⊗ g`. -/
def lift (g : Fin 2 → F) : (Fin L → F) →ₗ[F] (Fin L → Fin 2 → F) where
  toFun y := fun ℓ r => y ℓ * g r
  map_add' x y := by funext ℓ r; simp [add_mul]
  map_smul' c y := by funext ℓ r; simp [mul_assoc]

/-- `(yₙ) ↦ ∑ₙ yₙ ⊗ gₙ` on `∏ₙ Y n`. -/
def sumMap (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F)) :
    (∀ n, ↥(Y n)) →ₗ[F] (Fin L → Fin 2 → F) :=
  ∑ n, (lift (g n)).comp ((Y n).subtype.comp (LinearMap.proj n))

/-- `J(Y) = ∑ₙ Y n ⊗ g n`. -/
def J (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F)) :
    Submodule F (Fin L → Fin 2 → F) :=
  LinearMap.range (sumMap g Y)

theorem sumMap_apply (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F))
    (y : ∀ n, ↥(Y n)) (ℓ : Fin L) (r : Fin 2) :
    sumMap g Y y ℓ r = ∑ n, (y n : Fin L → F) ℓ * g n r := by
  simp [sumMap, lift, LinearMap.sum_apply, Finset.sum_apply]

theorem finrank_J_add_ker (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F)) :
    finrank F (J g Y) + finrank F (LinearMap.ker (sumMap g Y)) = ∑ n, finrank F (Y n) := by
  rw [J, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype]

theorem finrank_J_le (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F)) :
    finrank F (J g Y) ≤ ∑ n, finrank F (Y n) := by
  have := finrank_J_add_ker g Y; omega

/-- Componentwise inclusion `∏ Y' n → ∏ Y n`. -/
def incl {Y' Y : Fin 4 → Submodule F (Fin L → F)} (h : ∀ n, Y' n ≤ Y n) :
    (∀ n, ↥(Y' n)) →ₗ[F] (∀ n, ↥(Y n)) :=
  LinearMap.pi fun n => (Submodule.inclusion (h n)).comp (LinearMap.proj n)

theorem incl_coe {Y' Y : Fin 4 → Submodule F (Fin L → F)} (h : ∀ n, Y' n ≤ Y n)
    (y : ∀ n, ↥(Y' n)) (n : Fin 4) : ((incl h y n : ↥(Y n)) : Fin L → F) = (y n : Fin L → F) :=
  rfl

theorem incl_injective {Y' Y : Fin 4 → Submodule F (Fin L → F)} (h : ∀ n, Y' n ≤ Y n) :
    Function.Injective (incl h) := by
  intro y y' hy
  funext n
  apply Subtype.ext
  have := congrArg (fun z : ∀ n, ↥(Y n) => ((z n : ↥(Y n)) : Fin L → F)) hy
  simpa [incl_coe] using this

theorem sumMap_incl (g : Fin 4 → Fin 2 → F) {Y' Y : Fin 4 → Submodule F (Fin L → F)}
    (h : ∀ n, Y' n ≤ Y n) (y : ∀ n, ↥(Y' n)) : sumMap g Y (incl h y) = sumMap g Y' y := by
  funext ℓ r
  simp only [sumMap_apply, incl_coe]

theorem J_mono (g : Fin 4 → Fin 2 → F) {Y' Y : Fin 4 → Submodule F (Fin L → F)}
    (h : ∀ n, Y' n ≤ Y n) : J g Y' ≤ J g Y := by
  rintro x ⟨y, rfl⟩
  exact ⟨incl h y, sumMap_incl g h y⟩

theorem finrank_ker_mono (g : Fin 4 → Fin 2 → F) {Y' Y : Fin 4 → Submodule F (Fin L → F)}
    (h : ∀ n, Y' n ≤ Y n) :
    finrank F (LinearMap.ker (sumMap g Y')) ≤ finrank F (LinearMap.ker (sumMap g Y)) := by
  have hmaps : ∀ x ∈ LinearMap.ker (sumMap g Y'), incl h x ∈ LinearMap.ker (sumMap g Y) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [sumMap_incl, hx]
  refine LinearMap.finrank_le_finrank_of_injective (f := (incl h).restrict hmaps) ?_
  intro a b hab
  apply Subtype.ext
  apply incl_injective h
  have := congrArg Subtype.val hab
  simpa [LinearMap.restrict_apply] using this

/-! ### Inequality (R) -/

/-- `(a, b) ↦ a ⊗ e₀ + b ⊗ e₁` on `Y × Y`. -/
def pairMap (Y : Submodule F (Fin L → F)) : (↥Y × ↥Y) →ₗ[F] (Fin L → Fin 2 → F) :=
  (lift ![1, 0]).comp (Y.subtype.comp (LinearMap.fst F ↥Y ↥Y)) +
    (lift ![0, 1]).comp (Y.subtype.comp (LinearMap.snd F ↥Y ↥Y))

/-- **(R)** For every `n` and every family of columns `g`:
`dim J(Y) + ∑ₘ dim (Y n ⊓ Y m) ≤ ∑ₘ dim Y m + 2 dim Y n`. -/
theorem relation_bound (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F))
    [FiniteDimensional F (Fin L → F)] (n : Fin 4) :
    finrank F (J g Y) + ∑ m, finrank F ↥(Y n ⊓ Y m) ≤
      ∑ m, finrank F (Y m) + 2 * finrank F (Y n) := by
  let Y' : Fin 4 → Submodule F (Fin L → F) := fun m => Y n ⊓ Y m
  have h : ∀ m, Y' m ≤ Y m := fun m => inf_le_right
  have e1 := finrank_J_add_ker g Y
  have e2 := finrank_J_add_ker g Y'
  have e3 := finrank_ker_mono g h
  -- `J(Y') ≤ range (pairMap (Y n))`
  have hJ : J g Y' ≤ LinearMap.range (pairMap (Y n)) := by
    rintro x ⟨y, rfl⟩
    refine ⟨(⟨∑ m, g m 0 • (y m : Fin L → F),
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.mem_inf.mp (y m).2).1⟩,
      ⟨∑ m, g m 1 • (y m : Fin L → F),
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.mem_inf.mp (y m).2).1⟩),
      ?_⟩
    funext ℓ r
    rw [sumMap_apply]
    match r with
    | 0 => simp [pairMap, lift, Finset.sum_apply, mul_comm]
    | 1 => simp [pairMap, lift, Finset.sum_apply, mul_comm]
  have e4 : finrank F (J g Y') ≤ 2 * finrank F (Y n) := by
    calc finrank F (J g Y') ≤ finrank F (LinearMap.range (pairMap (Y n))) :=
          Submodule.finrank_mono hJ
      _ ≤ finrank F (↥(Y n) × ↥(Y n)) := LinearMap.finrank_range_le _
      _ = 2 * finrank F (Y n) := by rw [Module.finrank_prod]; ring
  change finrank F (J g Y') + _ = ∑ m, finrank F ↥(Y n ⊓ Y m) at e2
  omega

/-! ### Inequality (T) -/

/-- `d(a, b) = det [g a | g b]`. -/
def d2 (g : Fin 4 → Fin 2 → F) (a b : Fin 4) : F := g a 0 * g b 1 - g a 1 * g b 0

theorem sum_four_distinct {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∑ m, f m = f i + f j + f k + f l := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
      Finset.card_insert_of_notMem (by simp [hjk, hjl]), Finset.card_pair hkl]
  rw [huniv, Finset.sum_insert (by simp [hij, hik, hil]), Finset.sum_insert (by simp [hjk, hjl]),
    Finset.sum_pair hkl]
  simp only [add_assoc]

/-- The relation space with the `l`-th component zero embeds into `Y i ⊓ Y j ⊓ Y k` via `y ↦ y k`. -/
theorem finrank_ker_le_triple (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F))
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (hl : Y l = ⊥)
    (dij : d2 g i j ≠ 0) (dkj : d2 g k j ≠ 0) (dji : d2 g j i ≠ 0) (dki : d2 g k i ≠ 0) :
    finrank F (LinearMap.ker (sumMap g Y)) ≤ finrank F ↥(Y i ⊓ Y j ⊓ Y k) := by
  -- the two scalar relations, coordinatewise
  have rel : ∀ y ∈ LinearMap.ker (sumMap g Y), ∀ ℓ,
      (y i : Fin L → F) ℓ * d2 g i j + (y k : Fin L → F) ℓ * d2 g k j = 0 ∧
      (y j : Fin L → F) ℓ * d2 g j i + (y k : Fin L → F) ℓ * d2 g k i = 0 := by
    intro y hy ℓ
    rw [LinearMap.mem_ker] at hy
    have hyl : (y l : Fin L → F) = 0 := (Submodule.eq_bot_iff _).mp hl _ (y l).2
    have E0 := congrFun (congrFun hy ℓ) 0
    have E1 := congrFun (congrFun hy ℓ) 1
    rw [sumMap_apply, sum_four_distinct _ hij hik hil hjk hjl hkl, hyl] at E0 E1
    simp only [Pi.zero_apply, zero_mul, add_zero] at E0 E1
    unfold d2
    constructor
    · linear_combination g j 1 * E0 - g j 0 * E1
    · linear_combination g i 1 * E0 - g i 0 * E1
  have hmem : ∀ y ∈ LinearMap.ker (sumMap g Y), (y k : Fin L → F) ∈ Y i ⊓ Y j ⊓ Y k := by
    intro y hy
    have hi : (y k : Fin L → F) = (-(d2 g i j) / d2 g k j) • (y i : Fin L → F) := by
      funext ℓ
      have := (rel y hy ℓ).1
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff dkj]
      linear_combination this
    have hj : (y k : Fin L → F) = (-(d2 g j i) / d2 g k i) • (y j : Fin L → F) := by
      funext ℓ
      have := (rel y hy ℓ).2
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff dki]
      linear_combination this
    refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩, (y k).2⟩
    · rw [hi]; exact Submodule.smul_mem _ _ (y i).2
    · rw [hj]; exact Submodule.smul_mem _ _ (y j).2
  let τ₀ : LinearMap.ker (sumMap g Y) →ₗ[F] (Fin L → F) :=
    { toFun := fun y => ((y.1 k : ↥(Y k)) : Fin L → F)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let τ : LinearMap.ker (sumMap g Y) →ₗ[F] ↥(Y i ⊓ Y j ⊓ Y k) :=
    LinearMap.codRestrict (Y i ⊓ Y j ⊓ Y k) τ₀ (fun y => hmem y.1 y.2)
  refine LinearMap.finrank_le_finrank_of_injective (f := τ) ?_
  intro a b hab
  have hk0 : ((a.1 k : ↥(Y k)) : Fin L → F) = ((b.1 k : ↥(Y k)) : Fin L → F) := by
    have h := congrArg Subtype.val hab
    exact h
  have hi0 : ((a.1 i : ↥(Y i)) : Fin L → F) = ((b.1 i : ↥(Y i)) : Fin L → F) := by
    funext ℓ
    have ha := (rel a.1 a.2 ℓ).1
    have hb := (rel b.1 b.2 ℓ).1
    have hkℓ := congrFun hk0 ℓ
    apply mul_right_cancel₀ dij
    linear_combination ha - hb - d2 g k j * hkℓ
  have hj0 : ((a.1 j : ↥(Y j)) : Fin L → F) = ((b.1 j : ↥(Y j)) : Fin L → F) := by
    funext ℓ
    have ha := (rel a.1 a.2 ℓ).2
    have hb := (rel b.1 b.2 ℓ).2
    have hkℓ := congrFun hk0 ℓ
    apply mul_right_cancel₀ dji
    linear_combination ha - hb - d2 g k i * hkℓ
  have hl0 : ((a.1 l : ↥(Y l)) : Fin L → F) = ((b.1 l : ↥(Y l)) : Fin L → F) := by
    rw [(Submodule.eq_bot_iff _).mp hl _ (a.1 l).2, (Submodule.eq_bot_iff _).mp hl _ (b.1 l).2]
  apply Subtype.ext
  funext m
  apply Subtype.ext
  have hcov : m = i ∨ m = j ∨ m = k ∨ m = l := by
    have := sum_four_distinct (fun x : Fin 4 => if x = m then 1 else (0 : ℕ)) hij hik hil hjk hjl hkl
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
    by_contra hne
    simp only [not_or] at hne
    simp [Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2.1, Ne.symm hne.2.2.2] at this
  rcases hcov with rfl | rfl | rfl | rfl
  · exact hi0
  · exact hj0
  · exact hk0
  · exact hl0

/-- **(T)** For distinct `i, j, k` (with `l` the fourth index) and pairwise independent columns:
`dim J(Y) + dim (Y i ⊓ Y j ⊓ Y k) ≥ dim Y i + dim Y j + dim Y k`. -/
theorem triple_bound (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F))
    [FiniteDimensional F (Fin L → F)]
    (hg : ∀ a b, a ≠ b → d2 g a b ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) :
    finrank F (Y i) + finrank F (Y j) + finrank F (Y k) ≤
      finrank F (J g Y) + finrank F ↥(Y i ⊓ Y j ⊓ Y k) := by
  classical
  obtain ⟨Y', hY'⟩ : ∃ Y' : Fin 4 → Submodule F (Fin L → F), Y' = Function.update Y l ⊥ :=
    ⟨_, rfl⟩
  have h : ∀ m, Y' m ≤ Y m := by
    intro m
    rw [hY']
    by_cases hm : m = l
    · rw [hm, Function.update_self]; exact bot_le
    · rw [Function.update_of_ne hm]
  have hi : Y' i = Y i := by rw [hY']; exact Function.update_of_ne hil _ _
  have hj : Y' j = Y j := by rw [hY']; exact Function.update_of_ne hjl _ _
  have hk : Y' k = Y k := by rw [hY']; exact Function.update_of_ne hkl _ _
  have hl : Y' l = ⊥ := by rw [hY']; exact Function.update_self _ _ _
  have e1 := finrank_J_add_ker g Y'
  rw [sum_four_distinct (fun m => finrank F (Y' m)) hij hik hil hjk hjl hkl] at e1
  rw [hi, hj, hk, hl, finrank_bot, add_zero] at e1
  have e2 := finrank_ker_le_triple g Y' hij hik hil hjk hjl hkl hl
    (hg _ _ hij) (hg _ _ hjk.symm) (hg _ _ hij.symm) (hg _ _ hik.symm)
  rw [hi, hj, hk] at e2
  have e3 := Submodule.finrank_mono (J_mono g h)
  omega

/-! ### Summed forms -/

/-- `Pord(Y) = ∑ₙ ∑ₘ dim (Y n ⊓ Y m)`. -/
noncomputable def Pord (Y : Fin 4 → Submodule F (Fin L → F)) : ℕ :=
  ∑ n, ∑ m, finrank F ↥(Y n ⊓ Y m)

/-- `A(Y) = ∑ₙ dim Y n`. -/
noncomputable def Asum (Y : Fin 4 → Submodule F (Fin L → F)) : ℕ := ∑ n, finrank F (Y n)

theorem R_summed (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F))
    [FiniteDimensional F (Fin L → F)] :
    4 * finrank F (J g Y) + Pord Y ≤ 6 * Asum Y := by
  have h0 := relation_bound g Y 0
  have h1 := relation_bound g Y 1
  have h2 := relation_bound g Y 2
  have h3 := relation_bound g Y 3
  unfold Pord Asum
  simp only [Fin.sum_univ_four] at *
  omega

theorem T_summed (g : Fin 4 → Fin 2 → F) (Y : Fin 4 → Submodule F (Fin L → F))
    [FiniteDimensional F (Fin L → F)] (hg : ∀ a b, a ≠ b → d2 g a b ≠ 0) :
    10 * Asum Y ≤ 12 * finrank F (J g Y) + Pord Y := by
  have t0 := triple_bound g Y hg (i := 0) (j := 1) (k := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t1 := triple_bound g Y hg (i := 0) (j := 1) (k := 3) (l := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t2 := triple_bound g Y hg (i := 0) (j := 2) (k := 3) (l := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t3 := triple_bound g Y hg (i := 1) (j := 2) (k := 3) (l := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- triple intersections are below each pairwise intersection
  have m : ∀ a b c : Fin 4, finrank F ↥(Y a ⊓ Y b ⊓ Y c) ≤ finrank F ↥(Y a ⊓ Y b) ∧
      finrank F ↥(Y a ⊓ Y b ⊓ Y c) ≤ finrank F ↥(Y a ⊓ Y c) ∧
      finrank F ↥(Y a ⊓ Y b ⊓ Y c) ≤ finrank F ↥(Y b ⊓ Y c) := by
    intro a b c
    refine ⟨Submodule.finrank_mono inf_le_left, Submodule.finrank_mono ?_,
      Submodule.finrank_mono ?_⟩
    · exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
    · exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have m0 := m 0 1 2
  have m1 := m 0 1 3
  have m2 := m 0 2 3
  have m3 := m 1 2 3
  have sym : ∀ a b : Fin 4, finrank F ↥(Y a ⊓ Y b) = finrank F ↥(Y b ⊓ Y a) := by
    intro a b; rw [inf_comm]
  have diag : ∀ a : Fin 4, finrank F ↥(Y a ⊓ Y a) = finrank F (Y a) := by
    intro a; rw [inf_idem]
  have s10 := sym 1 0
  have s20 := sym 2 0
  have s30 := sym 3 0
  have s21 := sym 2 1
  have s31 := sym 3 1
  have s32 := sym 3 2
  have d0 := diag 0
  have d1 := diag 1
  have d2' := diag 2
  have d3 := diag 3
  unfold Pord Asum
  simp only [Fin.sum_univ_four]
  omega

/-- **Combination.** Over a finite family of seeds, if every `X`-family spans
(`dim J(X) = 2L`) and the seed-sums of `A` and `Pord` agree for `U` and `X`, then
`3 ∑ dim J(U) ≥ 4 L · #seeds`. -/
theorem combine {ι : Type*} (s : Finset ι) (g : Fin 4 → Fin 2 → F)
    [FiniteDimensional F (Fin L → F)] (hg : ∀ a b, a ≠ b → d2 g a b ≠ 0)
    (U X : ι → Fin 4 → Submodule F (Fin L → F))
    (hX : ∀ u ∈ s, finrank F (J g (X u)) = 2 * L)
    (hA : ∑ u ∈ s, Asum (U u) = ∑ u ∈ s, Asum (X u))
    (hP : ∑ u ∈ s, Pord (U u) = ∑ u ∈ s, Pord (X u)) :
    4 * L * s.card ≤ 3 * ∑ u ∈ s, finrank F (J g (U u)) := by
  have hR : ∑ u ∈ s, (8 * L + Pord (X u)) ≤ ∑ u ∈ s, 6 * Asum (X u) :=
    Finset.sum_le_sum fun u hu => by
      have := R_summed g (X u); rw [hX u hu] at this; linarith
  have hT : ∑ u ∈ s, 10 * Asum (U u) ≤ ∑ u ∈ s, (12 * finrank F (J g (U u)) + Pord (U u)) :=
    Finset.sum_le_sum fun u _ => T_summed g (U u) hg
  have hAX : ∑ u ∈ s, 2 * L ≤ ∑ u ∈ s, Asum (X u) :=
    Finset.sum_le_sum fun u hu => by
      have := finrank_J_le g (X u); rw [hX u hu] at this; exact this
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hR hT hAX
  rw [hA, hP] at hT
  nlinarith

/-! ### Bridge to the catalog MDS predicate -/

/-- Columns of a catalog `[4,2]` MDS generator are pairwise independent. -/
theorem mds_det_ne_zero {F : Type} [Field F] [Fintype F] (G : Matrix (Fin 2) (Fin 4) F)
    (hG : InfoTheory.Problems.PirCodedCollusionCapacity.IsMDSGenerator F 4 2 G) :
    ∀ a b, a ≠ b → d2 (fun n r => G r n) a b ≠ 0 := by
  intro a b hab hdet
  unfold d2 at hdet
  -- a nonzero vector orthogonal to both columns
  have key : ∃ x : Fin 2 → F, x ≠ 0 ∧ (∑ r : Fin 2, x r * G r a = 0) ∧
      (∑ r : Fin 2, x r * G r b = 0) := by
    by_cases hb : G 0 b = 0 ∧ G 1 b = 0
    · by_cases ha : G 0 a = 0 ∧ G 1 a = 0
      · refine ⟨![1, 0], ?_, ?_, ?_⟩
        · intro h; have := congrFun h 0; simp at this
        · simp [Fin.sum_univ_two, ha.1, ha.2]
        · simp [Fin.sum_univ_two, hb.1, hb.2]
      · refine ⟨![G 1 a, -G 0 a], ?_, ?_, ?_⟩
        · intro h
          apply ha
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          simp at h0 h1
          exact ⟨h1, h0⟩
        · simp [Fin.sum_univ_two]; ring
        · simp [Fin.sum_univ_two, hb.1, hb.2]
    · refine ⟨![G 1 b, -G 0 b], ?_, ?_, ?_⟩
      · intro h
        apply hb
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        exact ⟨h1, h0⟩
      · simp [Fin.sum_univ_two]; linear_combination hdet
      · simp [Fin.sum_univ_two]; ring
  obtain ⟨x, hx0, hxa, hxb⟩ := key
  apply hx0
  refine hG {a, b} (Finset.card_pair hab) x 0 ?_
  intro j hj
  rw [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · simp [hxa]
  · simp [hxb]

end InfoTheory.PaperProofs.MdsPirLinearCapLemmas

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MdsPirLinearCapLemmas.relation_bound,
      ``InfoTheory.PaperProofs.MdsPirLinearCapLemmas.triple_bound,
      ``InfoTheory.PaperProofs.MdsPirLinearCapLemmas.R_summed,
      ``InfoTheory.PaperProofs.MdsPirLinearCapLemmas.T_summed,
      ``InfoTheory.PaperProofs.MdsPirLinearCapLemmas.combine,
      ``InfoTheory.PaperProofs.MdsPirLinearCapLemmas.mds_det_ne_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
