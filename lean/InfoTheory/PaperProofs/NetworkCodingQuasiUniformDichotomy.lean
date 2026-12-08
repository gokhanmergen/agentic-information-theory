import Mathlib

/-!
# Error dichotomy for quasi-uniform and group network codes

A sink sees `Y ω` and must estimate a demanded symbol `X ω`, where `ω` ranges uniformly over a
finite sample space `Ω` (the message tuples of a network code, or the elements of a group for
a group-characterizable code).

* `success_mul_le` : if every nonempty fiber of `Y` has size `a` and every nonempty fiber of
  `(X, Y)` has size `b` (quasi-uniformity of the pair), then every decoder `d` has
  `#{ω | d (Y ω) = X ω} * a ≤ |Ω| * b`.
* `two_mul_le_of_not_functional` : under the same hypothesis, either `X` is a function of `Y`
  or `2 * b ≤ a`.
* `quasiUniform_dichotomy` : either some decoder is always correct, or every decoder is correct
  on at most half of `Ω`.
* `coset_dichotomy` : for a finite group `G`, subgroups `H K`, and a decoder that depends on
  `g` only through its left `H`-coset, if `H ≤ K` fails then it is correct on at most half of
  `G`; if `H ≤ K` the coset `gK` is a function of `gH`.
* `subgroup_le_of_joint_error_lt_half` : in a group code with several demanded pairs, joint
  error probability below `1/2` forces every pair to be exactly decodable.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.NetworkCodingQuasiUniformDichotomy

section QuasiUniform

variable {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]

/-- Quasi-uniformity of the pair `(Y, (X,Y))`: all nonempty fibers of `Y` have size `a` and all
nonempty fibers of `(X, Y)` have size `b`. -/
def PairQuasiUniform (X : Ω → α) (Y : Ω → β) (a b : ℕ) : Prop :=
  (∀ ω, (Finset.univ.filter (fun ω' => Y ω' = Y ω)).card = a) ∧
  (∀ ω, (Finset.univ.filter (fun ω' => Y ω' = Y ω ∧ X ω' = X ω)).card = b)

/-- Counting bound: a decoder is correct on at most a `b / a` fraction of the sample space. -/
theorem success_mul_le (X : Ω → α) (Y : Ω → β) (a b : ℕ) (hq : PairQuasiUniform X Y a b)
    (d : β → α) :
    (Finset.univ.filter (fun ω => d (Y ω) = X ω)).card * a ≤ Fintype.card Ω * b := by
  classical
  set T : Finset β := Finset.univ.image Y with hT
  have hmaps : ∀ ω ∈ (Finset.univ : Finset Ω), Y ω ∈ T := fun ω _ =>
    Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  -- `|Ω| = |T| * a`
  have hΩ : Fintype.card Ω = T.card * a := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    rw [Finset.sum_const_nat (m := a)]
    intro y hy
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp hy
    simpa [eq_comm] using hq.1 ω
  -- the successful set, split by the value of `Y`
  set S := Finset.univ.filter (fun ω => d (Y ω) = X ω) with hS
  have hmapsS : ∀ ω ∈ S, Y ω ∈ T := fun ω _ => hmaps ω (Finset.mem_univ ω)
  have hSle : S.card ≤ T.card * b := by
    rw [Finset.card_eq_sum_card_fiberwise hmapsS]
    calc ∑ y ∈ T, (S.filter (fun ω => Y ω = y)).card ≤ ∑ _y ∈ T, b := by
          apply Finset.sum_le_sum
          intro y _
          by_cases hne : (S.filter (fun ω => Y ω = y)).Nonempty
          · obtain ⟨ω₀, hω₀⟩ := hne
            simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hω₀
            obtain ⟨hd, hy⟩ := hω₀
            have hsub : S.filter (fun ω => Y ω = y) ⊆
                Finset.univ.filter (fun ω' => Y ω' = Y ω₀ ∧ X ω' = X ω₀) := by
              intro ω hω
              simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
              obtain ⟨hdω, hyω⟩ := hω
              refine ⟨by rw [hyω, hy], ?_⟩
              rw [← hdω, ← hd, hyω, hy]
            calc (S.filter (fun ω => Y ω = y)).card
                ≤ (Finset.univ.filter (fun ω' => Y ω' = Y ω₀ ∧ X ω' = X ω₀)).card :=
                  Finset.card_le_card hsub
              _ = b := hq.2 ω₀
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
            simp
      _ = T.card * b := by simp
  calc S.card * a ≤ T.card * b * a := Nat.mul_le_mul_right a hSle
    _ = Fintype.card Ω * b := by rw [hΩ]; ring

/-- If `X` is not a function of `Y`, some `Y`-fiber contains two disjoint `(X,Y)`-fibers,
so `2 * b ≤ a`. -/
theorem two_mul_le_of_not_functional (X : Ω → α) (Y : Ω → β) (a b : ℕ)
    (hq : PairQuasiUniform X Y a b) {ω₁ ω₂ : Ω} (hY : Y ω₁ = Y ω₂) (hX : X ω₁ ≠ X ω₂) :
    2 * b ≤ a := by
  classical
  set A := Finset.univ.filter (fun ω' => Y ω' = Y ω₁ ∧ X ω' = X ω₁)
  set B := Finset.univ.filter (fun ω' => Y ω' = Y ω₂ ∧ X ω' = X ω₂)
  set F := Finset.univ.filter (fun ω' => Y ω' = Y ω₁)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ω hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact hX (hA.2.symm.trans hB.2)
  have hsub : A ∪ B ⊆ F := by
    intro ω hω
    rcases Finset.mem_union.mp hω with h | h
    · simp only [A, F, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact h.1
    · simp only [B, F, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rw [h.1, hY]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hA : A.card = b := hq.2 ω₁
  have hB : B.card = b := hq.2 ω₂
  have hF : F.card = a := hq.1 ω₁
  omega

/-- **Quasi-uniform dichotomy.** For a quasi-uniform pair, either `X` is exactly decodable from
`Y`, or every decoder is correct on at most half of the sample space (error at least `1/2`). -/
theorem quasiUniform_dichotomy [Nonempty Ω] (X : Ω → α) (Y : Ω → β) (a b : ℕ)
    (hq : PairQuasiUniform X Y a b) :
    (∃ d : β → α, ∀ ω, d (Y ω) = X ω) ∨
    (∀ d : β → α, 2 * (Finset.univ.filter (fun ω => d (Y ω) = X ω)).card ≤ Fintype.card Ω) := by
  classical
  by_cases hfun : ∀ ω₁ ω₂, Y ω₁ = Y ω₂ → X ω₁ = X ω₂
  · left
    let ω₀ : Ω := Classical.arbitrary Ω
    refine ⟨fun y => if h : ∃ ω, Y ω = y then X (Classical.choose h) else X ω₀, ?_⟩
    intro ω
    have h : ∃ ω', Y ω' = Y ω := ⟨ω, rfl⟩
    simp only [h, dite_true]
    exact hfun _ _ (Classical.choose_spec h)
  · right
    push Not at hfun
    obtain ⟨ω₁, ω₂, hY, hX⟩ := hfun
    have h2 := two_mul_le_of_not_functional X Y a b hq hY hX
    intro d
    have hmain := success_mul_le X Y a b hq d
    have hb : 0 < b := by
      have : ω₁ ∈ Finset.univ.filter (fun ω' => Y ω' = Y ω₁ ∧ X ω' = X ω₁) := by simp
      have hpos := Finset.card_pos.mpr ⟨ω₁, this⟩
      rw [hq.2 ω₁] at hpos
      exact hpos
    set s := (Finset.univ.filter (fun ω => d (Y ω) = X ω)).card
    -- `2 * s * b ≤ s * a ≤ |Ω| * b`
    have : 2 * s * b ≤ Fintype.card Ω * b := by
      calc 2 * s * b = s * (2 * b) := by ring
        _ ≤ s * a := Nat.mul_le_mul_left s h2
        _ ≤ Fintype.card Ω * b := hmain
    exact Nat.le_of_mul_le_mul_right this hb

end QuasiUniform

section Group

attribute [local instance] Classical.propDecidable

variable {G : Type*} [Group G] [Fintype G]

/-- **Coset dichotomy.** If the decoder depends on `g` only through its left `H`-coset and
`H ≤ K` fails, then it guesses the left `K`-coset of `g` correctly for at most half of `G`.
Witness: right multiplication by some `h ∈ H \ K` maps correct `g` to incorrect `g * h`. -/
theorem coset_dichotomy (H K : Subgroup G) (hHK : ¬ H ≤ K) (d : G → G ⧸ K)
    (hd : ∀ g, ∀ h ∈ H, d (g * h) = d g) :
    2 * (Finset.univ.filter (fun g : G => d g = (g : G ⧸ K))).card ≤ Fintype.card G := by
  classical
  obtain ⟨h, hH, hK⟩ := Set.not_subset.mp hHK
  set S := Finset.univ.filter (fun g : G => d g = (g : G ⧸ K)) with hS
  have hinj : Set.InjOn (fun g => g * h) S := fun x _ y _ hxy => mul_right_cancel hxy
  have hmaps : ∀ g ∈ S, g * h ∈ Sᶜ := by
    intro g hg
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [hS, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hgh
    rw [hd g h hH, hg] at hgh
    -- `(g : G ⧸ K) = (g * h : G ⧸ K)` gives `h ∈ K`
    have := QuotientGroup.eq.mp hgh
    simp only [inv_mul_cancel_left] at this
    exact hK this
  have hle : S.card ≤ Sᶜ.card := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_compl] at hle
  have : S.card ≤ Fintype.card G := Finset.card_le_univ S
  omega

omit [Fintype G] in
/-- If `H ≤ K`, the canonical decoder `g ↦ gK` is `H`-invariant, so `gK` is a function of `gH`
and the demanded symbol is decoded with zero error. -/
theorem coset_decodable (H K : Subgroup G) (hHK : H ≤ K) :
    ∀ g, ∀ h ∈ H, ((g * h : G) : G ⧸ K) = (g : G ⧸ K) := by
  intro g h hh
  apply QuotientGroup.eq.mpr
  simpa using K.inv_mem (hHK hh)

/-- **Group network codes: error below one half forces zero error.** Let a group code have
finitely many demanded pairs `p : ι`, the sink of pair `p` seeing the coset `g H p` and
demanding the coset `g K p`, with `H p`-invariant decoders `d p`. If the joint error count is
below `|G| / 2`, then `H p ≤ K p` for every pair, so every demanded symbol is a function of the
sink's view: the code can be decoded with zero error. -/
theorem subgroup_le_of_joint_error_lt_half {ι : Type*} (H K : ι → Subgroup G)
    (d : ∀ p, G → G ⧸ K p) (hd : ∀ p g, ∀ h ∈ H p, d p (g * h) = d p g)
    (herr : 2 * (Finset.univ.filter (fun g : G => ∃ p, d p g ≠ (g : G ⧸ K p))).card
      < Fintype.card G) :
    ∀ p, H p ≤ K p := by
  classical
  intro p
  by_contra hp
  have hhalf := coset_dichotomy (H p) (K p) hp (d p) (hd p)
  -- errors of pair `p` are among the joint errors
  have hsub : Finset.univ.filter (fun g : G => ¬ d p g = (g : G ⧸ K p)) ⊆
      Finset.univ.filter (fun g : G => ∃ p, d p g ≠ (g : G ⧸ K p)) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨p, hg⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (fun g : G => d p g = (g : G ⧸ K p))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ] at hsplit
  omega

end Group

run_cmd do
  for result in #[``success_mul_le, ``two_mul_le_of_not_functional, ``quasiUniform_dichotomy,
      ``coset_dichotomy, ``coset_decodable, ``subgroup_le_of_joint_error_lt_half] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NetworkCodingQuasiUniformDichotomy
