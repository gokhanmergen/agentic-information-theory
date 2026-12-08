import InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

/-!
# Normality of binary linear codes: coordinates repeated `t` times

Let `C ≤ 𝔽₂ⁿ` be a binary linear code with covering radius `R`, and let `T` be a set of
`t` coordinates on which every codeword agrees with its `i`-th entry (`c k = c i` for all
`k ∈ T`).  Typically `i ∈ T` and `T` is the set of coordinates whose generator-matrix column
equals that of `i`, so `t` is the multiplicity of coordinate `i`.  Let `w ∈ C` with
`w i = 1`.  Then for every word `x` there are codewords `c₀, c₁` with `c₀ i = 0`, `c₁ i = 1` and

* either `d(x, c₀) + d(x, c₁) ≤ 2R + 1`,
* or `t ≤ R` and `d(x, c₀) + d(x, c₁) + 2t ≤ 2R + wt(w)`.

Hence `N⁽ⁱ⁾ ≤ max(2R + 1, 2R + m_i - 2t)` where `m_i` is the least weight of a codeword with a
one at `i`, and the coordinate `i` is acceptable as soon as `m_i ≤ 2t + 1` or `t > R`.  For
`t = 1` this is the known local-weight bound (a coordinate on a codeword of weight `≤ 3` is
acceptable).

Proof idea: write `A`, `B` for the least distance from `x` to `C₀`, `C₁` measured outside `T`.
Rewriting `x` on `T` to have exactly `s` ones (`0 ≤ s ≤ t`) and covering it within `R` gives
`A + s ≤ R` or `B + t - s ≤ R` for every `s`, which forces `A + B + t ≤ 2R + 1` unless
`A + t ≤ R` or `B + t ≤ R`; in the latter cases adding `w` to the nearer codeword bounds the
other distance.
-/

namespace InfoTheory.PaperProofs.NormalityConstantBlock

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

variable {n : ℕ}

/-- Number of disagreements of `x` and `c` outside `T`. -/
def outDist (T : Finset (Fin n)) (x c : Fin n → ZMod 2) : ℕ :=
  (Tᶜ.filter fun k => x k ≠ c k).card

/-- Number of coordinates of `T` where `x` differs from the constant `a`. -/
def inDist (T : Finset (Fin n)) (x : Fin n → ZMod 2) (a : ZMod 2) : ℕ :=
  (T.filter fun k => x k ≠ a).card

theorem dist_split (T : Finset (Fin n)) (x c : Fin n → ZMod 2) (a : ZMod 2)
    (hc : ∀ k ∈ T, c k = a) : hammingDistVec x c = outDist T x c + inDist T x a := by
  unfold hammingDistVec outDist inDist
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_sum_compl T]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hc k hk]

theorem inDist_add (T : Finset (Fin n)) (x : Fin n → ZMod 2) :
    inDist T x 0 + inDist T x 1 = T.card := by
  unfold inDist
  have : (T.filter fun k => x k ≠ 1) = T.filter fun k => ¬ (x k ≠ 0) := by
    apply Finset.filter_congr
    intro k _
    generalize x k = b
    revert b; decide
  rw [this, Finset.card_filter_add_card_filter_not]

theorem outDist_add_le (T : Finset (Fin n)) (x c w : Fin n → ZMod 2) :
    outDist T x (c + w) ≤ outDist T x c + (Tᶜ.filter fun k => w k ≠ 0).card := by
  unfold outDist
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_union, Pi.add_apply] at hk ⊢
  by_cases h : x k = c k
  · right
    refine ⟨hk.1, fun hw => hk.2 ?_⟩
    rw [hw, add_zero, h]
  · left; exact ⟨hk.1, h⟩

theorem weight_split (T : Finset (Fin n)) (w : Fin n → ZMod 2) (hw : ∀ k ∈ T, w k = 1) :
    (Tᶜ.filter fun k => w k ≠ 0).card + T.card = weight w := by
  have h := dist_split T 0 w 1 hw
  rw [← weight_eq_dist_zero] at h
  rw [h]
  unfold outDist inDist
  have h1 : (Tᶜ.filter fun k => w k ≠ 0) = Tᶜ.filter fun k => (0 : Fin n → ZMod 2) k ≠ w k := by
    apply Finset.filter_congr; intro k _; simp [eq_comm]
  have h2 : (T.filter fun k => (0 : Fin n → ZMod 2) k ≠ 1) = T := by
    apply Finset.filter_true_of_mem; intro k _; simp
  rw [h1, h2]

/-- The word that agrees with `x` off `T` and, on `T`, is the indicator of `U`. -/
def rewrite (T U : Finset (Fin n)) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun k => if k ∈ U then 1 else if k ∈ T then 0 else x k

theorem outDist_rewrite (T U : Finset (Fin n)) (hU : U ⊆ T) (x c : Fin n → ZMod 2) :
    outDist T (rewrite T U x) c = outDist T x c := by
  unfold outDist
  congr 1
  apply Finset.filter_congr
  intro k hk
  have hkT : k ∉ T := Finset.mem_compl.1 hk
  have hkU : k ∉ U := fun h => hkT (hU h)
  simp [rewrite, hkT, hkU]

theorem inDist_rewrite_zero (T U : Finset (Fin n)) (hU : U ⊆ T) (x : Fin n → ZMod 2) :
    inDist T (rewrite T U x) 0 = U.card := by
  unfold inDist
  congr 1
  refine Finset.ext fun k => ?_
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hk, h⟩
    by_contra hkU
    simp [rewrite, hkU, hk] at h
  · intro hkU
    exact ⟨hU hkU, by simp [rewrite, hkU]⟩

theorem inDist_rewrite_one (T U : Finset (Fin n)) (hU : U ⊆ T) (x : Fin n → ZMod 2) :
    inDist T (rewrite T U x) 1 + U.card = T.card := by
  have h := inDist_add T (rewrite T U x)
  rw [inDist_rewrite_zero T U hU] at h
  omega

/-- **Main lemma.**  If every codeword equals its `i`-th entry on a block `T` of `t` coordinates and
    `w ∈ C` has `w i = 1`, then every word `x` has `c₀ ∈ C₀⁽ⁱ⁾`, `c₁ ∈ C₁⁽ⁱ⁾` with
    `d(x,c₀) + d(x,c₁) ≤ 2R + 1`, or with `t ≤ R` and `d(x,c₀) + d(x,c₁) + 2t ≤ 2R + wt(w)`. -/
theorem exists_pair_of_constant_block (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i = 1) (x : Fin n → ZMod 2) :
    ∃ c₀ ∈ C, c₀ i = 0 ∧ ∃ c₁ ∈ C, c₁ i = 1 ∧
      (hammingDistVec x c₀ + hammingDistVec x c₁ ≤ 2 * coveringRadius C + 1 ∨
        (T.card ≤ coveringRadius C ∧
          hammingDistVec x c₀ + hammingDistVec x c₁ + 2 * T.card ≤
            2 * coveringRadius C + weight w)) := by
  classical
  set R := coveringRadius C
  set t := T.card
  -- the two halves, as finsets
  set S₀ : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c => c ∈ C ∧ c i = 0
  set S₁ : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c => c ∈ C ∧ c i = 1
  have hS₀ : S₀.Nonempty := ⟨0, by simp [S₀, C.zero_mem]⟩
  have hS₁ : S₁.Nonempty := ⟨w, by simp [S₁, hwC, hw]⟩
  obtain ⟨c₀, hc₀S, hc₀min⟩ := Finset.exists_min_image S₀ (outDist T x) hS₀
  obtain ⟨c₁, hc₁S, hc₁min⟩ := Finset.exists_min_image S₁ (outDist T x) hS₁
  simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀S hc₁S hc₀min hc₁min
  set A := outDist T x c₀
  set B := outDist T x c₁
  have hblock : ∀ c ∈ C, ∀ a : ZMod 2, c i = a → ∀ k ∈ T, c k = a := fun c hc a ha k hk =>
    (hT c hc k hk).trans ha
  -- distances from `x` split as outside + inside
  have hd₀ := dist_split T x c₀ 0 (hblock c₀ hc₀S.1 0 hc₀S.2)
  have hd₁ := dist_split T x c₁ 1 (hblock c₁ hc₁S.1 1 hc₁S.2)
  have hsum : hammingDistVec x c₀ + hammingDistVec x c₁ = A + B + t := by
    rw [hd₀, hd₁]; have := inDist_add T x; omega
  -- `w` is one on `T`, and its weight outside `T` is `wt(w) - t`
  have hwT : ∀ k ∈ T, w k = 1 := hblock w hwC 1 hw
  have hwsplit := weight_split T w hwT
  set wo := (Tᶜ.filter fun k => w k ≠ 0).card
  -- `B ≤ A + wo` and `A ≤ B + wo`
  have hBA : B ≤ A + wo := by
    have hmem : c₀ + w ∈ C ∧ (c₀ + w) i = 1 := ⟨C.add_mem hc₀S.1 hwC, by
      simp [hc₀S.2, hw]⟩
    exact (hc₁min _ hmem).trans (outDist_add_le T x c₀ w)
  have hAB : A ≤ B + wo := by
    have hmem : c₁ + w ∈ C ∧ (c₁ + w) i = 0 := ⟨C.add_mem hc₁S.1 hwC, by
      rw [Pi.add_apply, hc₁S.2, hw]; decide⟩
    exact (hc₀min _ hmem).trans (outDist_add_le T x c₁ w)
  -- covering the rewritten words
  have hcov : ∀ s ≤ t, A + s ≤ R ∨ B + t ≤ R + s := by
    intro s hs
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hs
    obtain ⟨c, hcC, hc⟩ := coveringRadius_mem C (rewrite T U x)
    rcases zmod2_cases (c i) with hci | hci
    · left
      have := dist_split T (rewrite T U x) c 0 (hblock c hcC 0 hci)
      rw [outDist_rewrite T U hUT, inDist_rewrite_zero T U hUT, hUcard] at this
      have := hc₀min c ⟨hcC, hci⟩
      omega
    · right
      have := dist_split T (rewrite T U x) c 1 (hblock c hcC 1 hci)
      rw [outDist_rewrite T U hUT] at this
      have h1 := inDist_rewrite_one T U hUT x
      have := hc₁min c ⟨hcC, hci⟩
      omega
  refine ⟨c₀, hc₀S.1, hc₀S.2, c₁, hc₁S.1, hc₁S.2, ?_⟩
  rw [hsum]
  by_cases hA : A + t ≤ R
  · right; constructor <;> omega
  by_cases hB : B + t ≤ R
  · right; constructor <;> omega
  left
  by_cases hAR : A ≤ R
  · rcases hcov (R - A + 1) (by omega) with h | h <;> omega
  · rcases hcov 0 (by omega) with h | h <;> omega

/-- **Norm bound for a repeated coordinate.**  If `i` is repeated on a block `T` of `t`
    coordinates and `w ∈ C` has `w i = 1`, then `N⁽ⁱ⁾ ≤ 2R + 1` whenever `wt(w) ≤ 2t + 1` or
    `t > R`. -/
theorem normAt_le_of_constant_block (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i = 1)
    (h : weight w ≤ 2 * T.card + 1 ∨ coveringRadius C < T.card) :
    normAt C i ≤ 2 * (coveringRadius C : ℕ∞) + 1 := by
  have hcast : 2 * (coveringRadius C : ℕ∞) + 1 = ((2 * coveringRadius C + 1 : ℕ) : ℕ∞) := by
    push_cast; rfl
  rw [hcast, normAt_le_iff]
  intro x
  obtain ⟨c₀, hc₀, h₀, c₁, hc₁, h₁, hor⟩ :=
    exists_pair_of_constant_block C i T hT hwC hw x
  refine ⟨c₀, hc₀, h₀, c₁, hc₁, h₁, ?_⟩
  rcases hor with hle | ⟨ht, hle⟩
  · exact hle
  · omega

/-- **Normality from a repeated coordinate.** -/
theorem isNormal_of_constant_block (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i = 1)
    (h : weight w ≤ 2 * T.card + 1 ∨ coveringRadius C < T.card) : IsNormal C :=
  ⟨i, normAt_le_of_constant_block C i T hT hwC hw h⟩

/-- The general form: `N⁽ⁱ⁾ + 2t ≤ max(2R + 1 + 2t, 2R + wt(w))`. -/
theorem normAt_add_le_of_constant_block (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i)
    {w : Fin n → ZMod 2} (hwC : w ∈ C) (hw : w i = 1) :
    normAt C i ≤
      ((max (2 * coveringRadius C + 1) (2 * coveringRadius C + weight w - 2 * T.card) : ℕ) :
        ℕ∞) := by
  rw [normAt_le_iff]
  intro x
  obtain ⟨c₀, hc₀, h₀, c₁, hc₁, h₁, hor⟩ :=
    exists_pair_of_constant_block C i T hT hwC hw x
  refine ⟨c₀, hc₀, h₀, c₁, hc₁, h₁, ?_⟩
  rcases hor with hle | ⟨_, hle⟩ <;> omega

run_cmd do
  for result in #[``exists_pair_of_constant_block, ``normAt_le_of_constant_block,
      ``isNormal_of_constant_block, ``normAt_add_le_of_constant_block] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NormalityConstantBlock
