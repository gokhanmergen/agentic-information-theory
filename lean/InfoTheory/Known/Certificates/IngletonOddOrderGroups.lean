import InfoTheory.Problems.IngletonOddOrderGroups
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.IngletonOddOrderGroups`

The frozen statement asks whether every finite group of odd order satisfies the group Ingleton
inequality `|G₁₂| |G₁₃| |G₁₄| |G₂₃| |G₂₄| ≤ |G₁| |G₂| |G₃₄| |G₁₂₃| |G₁₂₄|` for all four subgroups
(Craven 2025, Question 1.5).

## Certified (about exactly these objects)
* `s5_not_satisfiesGroupIngleton`, `exists_finite_group_violation` — **the odd-order hypothesis
  cannot be dropped.**  In `S₅ = Equiv.Perm (Fin 5)` (order `120`, even: `card_perm_fin_five`)
  the subgroups
  - `S5.G₁` = the even permutations preserving `{0, 1}` = `⟨(2 3 4), (0 1)(3 4)⟩ ≅ S₃`, order 6;
  - `S5.G₂` = the affine maps `x ↦ a x + b` of `ZMod 5` = `⟨(0 1 2 3 4), (1 2 4 3)⟩ ≅ F₂₀`,
    order 20;
  - `S5.G₃` = the permutations fixing `4` and preserving `{{0, 3}, {1, 2}}`
    = `⟨(0 1 3 2), (0 3)⟩ ≅ D₈`, order 8;
  - `S5.G₄` = the permutations fixing `2` and preserving `{{0, 4}, {1, 3}}`
    = `⟨(0 1 4 3), (0 4)⟩ ≅ D₈`, order 8

  have `|G₁₂| = |G₁₃| = |G₁₄| = 2`, `|G₂₃| = |G₂₄| = 4` and `G₃₄ = G₁₂₃ = G₁₂₄ = 1`, so the
  group Ingleton inequality reads `128 ≤ 120` and fails (ratio `16/15`, the `S₅` offender of
  Mao–Hassibi 2009 and Craven 2025, Table 3).  All orders are computed by the kernel
  (`decide +kernel`) from explicit carriers.
* `card_mul_card_le_card_mul_card_inf` — Craven's Lemma 2.1: `|H| |K| ≤ |L| |H ⊓ K|` for
  subgroups `H, K ≤ L` of a finite group.
* `satisfiesGroupIngleton_of_card_sup` — **Ingleton holds whenever `G₁G₂` is a subgroup**
  (Craven 2025, Lemma 2.8(iii)), in the form `|G₁ ⊔ G₂| |G₁₂| ≤ |G₁| |G₂|`.  Corollaries:
  `satisfiesGroupIngleton_of_normal_left`, `satisfiesGroupIngleton_of_normal_right` (`G₁` or `G₂`
  normal), `satisfiesGroupIngleton_of_le` (`G₁ ≤ G₂`), `satisfiesGroupIngleton_self`
  (`G₁ = G₂ = G₃ = G₄`), and `satisfiesGroupIngleton_of_commGroup` / `statement_of_commGroup`:
  **every finite abelian group satisfies the group Ingleton inequality** (Chan 2007), so the
  statement holds for all abelian groups of odd order.
* `satisfiesGroupIngleton_of_inf_eq_bot` — Ingleton holds when `G₁ ∩ G₂ = 1` (Craven 2025,
  Lemma 2.8(i)).
* `satisfiesGroupIngleton_of_normal_or_prime`, `satisfiesGroupIngleton_of_divisors` — Ingleton
  holds in every finite group all of whose subgroups are normal or of prime order, e.g. when
  every divisor of `|G|` is `1`, a prime, or `|G|` (orders `1, p, p², pq`).
* `statement_of_card_lt_27` — **the statement holds for every group of odd order `< 27`**
  (orders `1, p, p², pq`; the first uncovered odd order is `27 = 3³`).  This includes the
  smallest non-abelian group of odd order, the Frobenius group `7 ⋊ 3` of order 21, so it goes
  beyond the abelian case (that this group exists is not itself formalized here).
* `odd_card_zmod_three`, `statement_hyp_zmod_three` — the hypotheses of `Statement` are
  satisfiable (the cyclic group of order 3), and the conclusion holds there.

## Not certified
* The statement for odd orders `≥ 27` beyond abelian groups: metacyclic groups (Craven 2025,
  Theorem 1.1), class-2 nilpotent groups of odd order (Paajanen 2014), and Craven's exhaustive
  search of all groups of odd order up to 2000 are not formalized.
* Nilpotent groups (the companion open question) are not addressed.
-/

namespace InfoTheory.Known.Certificates.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups

/-! ### Orders of intersections of subgroups -/

section General

variable {G : Type*} [Group G]

/-- **Craven (2025), Lemma 2.1.**  For subgroups `H, K ≤ L` of a finite group,
    `|H| |K| ≤ |L| |H ∩ K|` (the product set `HK` lies in `L` and has `|H| |K| / |H ∩ K|`
    elements). -/
theorem card_mul_card_le_card_mul_card_inf [Finite G] {H K L : Subgroup G} (hH : H ≤ L)
    (hK : K ≤ L) : Nat.card H * Nat.card K ≤ Nat.card L * Nat.card ↥(H ⊓ K) := by
  have h1 : K.relIndex H * Nat.card ↥(K ⊓ H) = Nat.card H := Subgroup.relIndex_mul_card K H
  have h2 : K.relIndex L * Nat.card ↥(K ⊓ L) = Nat.card L := Subgroup.relIndex_mul_card K L
  rw [inf_eq_left.mpr hK] at h2
  rw [inf_comm] at h1
  have hne : K.relIndex L ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact (Nat.card_pos (α := L)).ne' h2.symm
  have hle : K.relIndex H ≤ K.relIndex L := Subgroup.relIndex_le_of_le_right hH hne
  calc Nat.card H * Nat.card K = K.relIndex H * Nat.card ↥(H ⊓ K) * Nat.card K := by rw [h1]
    _ ≤ K.relIndex L * Nat.card ↥(H ⊓ K) * Nat.card K := by gcongr
    _ = Nat.card L * Nat.card ↥(H ⊓ K) := by rw [← h2]; ring

/-- Product formula when `K` is normal: `|H ⊔ K| |H ⊓ K| = |H| |K|` (then `H ⊔ K = HK`). -/
theorem card_sup_mul_card_inf_of_normal [Finite G] (H K : Subgroup G) [K.Normal] :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have h1 : K.relIndex (H ⊔ K) * Nat.card ↥(K ⊓ (H ⊔ K)) = Nat.card ↥(H ⊔ K) :=
    Subgroup.relIndex_mul_card K (H ⊔ K)
  have h2 : K.relIndex H * Nat.card ↥(K ⊓ H) = Nat.card H := Subgroup.relIndex_mul_card K H
  rw [Subgroup.relIndex_sup_right, inf_eq_left.mpr le_sup_right] at h1
  rw [← h1, ← h2, inf_comm]
  ring

/-- **Ingleton holds whenever `G₁G₂` is a subgroup** (Craven 2025, Lemma 2.8(iii)).  The
    hypothesis `|G₁ ⊔ G₂| |G₁ ⊓ G₂| ≤ |G₁| |G₂|` says that the subgroup generated by `G₁` and
    `G₂` is no larger than the product set `G₁G₂`, i.e. that `G₁G₂` is a subgroup.

    Proof: with `K = G₁ ⊔ G₂`, Lemma 2.1 gives `|G₁₃| |G₂₃| ≤ |K ⊓ G₃| |G₁₂₃|`,
    `|G₁₄| |G₂₄| ≤ |K ⊓ G₄| |G₁₂₄|` and `|K ⊓ G₃| |K ⊓ G₄| ≤ |K| |G₃₄|`. -/
theorem satisfiesGroupIngleton_of_card_sup [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G)
    (h : Nat.card ↥(G₁ ⊔ G₂) * Nat.card ↥(G₁ ⊓ G₂) ≤ Nat.card G₁ * Nat.card G₂) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  have step (G₅ : Subgroup G) : Nat.card ↥(G₁ ⊓ G₅) * Nat.card ↥(G₂ ⊓ G₅) ≤
      Nat.card ↥((G₁ ⊔ G₂) ⊓ G₅) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₅) := by
    have := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₅) (K := G₂ ⊓ G₅)
      (L := (G₁ ⊔ G₂) ⊓ G₅) (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
    rwa [inf_inf_inf_comm, inf_idem] at this
  have h3 := step G₃
  have h4 := step G₄
  have h34 : Nat.card ↥((G₁ ⊔ G₂) ⊓ G₃) * Nat.card ↥((G₁ ⊔ G₂) ⊓ G₄) ≤
      Nat.card ↥(G₁ ⊔ G₂) * Nat.card ↥(G₃ ⊓ G₄) := by
    have := card_mul_card_le_card_mul_card_inf (H := (G₁ ⊔ G₂) ⊓ G₃) (K := (G₁ ⊔ G₂) ⊓ G₄)
      (L := G₁ ⊔ G₂) inf_le_left inf_le_left
    have hle : Nat.card ↥((G₁ ⊔ G₂) ⊓ G₃ ⊓ ((G₁ ⊔ G₂) ⊓ G₄)) ≤ Nat.card ↥(G₃ ⊓ G₄) :=
      Subgroup.card_le_of_le (inf_le_inf inf_le_right inf_le_right)
    exact this.trans (Nat.mul_le_mul_left _ hle)
  unfold SatisfiesGroupIngleton
  calc Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
        Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)
      = Nat.card ↥(G₁ ⊓ G₂) * (Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₃)) *
          (Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₄)) := by ring
    _ ≤ Nat.card ↥(G₁ ⊓ G₂) *
          (Nat.card ↥((G₁ ⊔ G₂) ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃)) *
          (Nat.card ↥((G₁ ⊔ G₂) ⊓ G₄) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)) := by gcongr
    _ = (Nat.card ↥((G₁ ⊔ G₂) ⊓ G₃) * Nat.card ↥((G₁ ⊔ G₂) ⊓ G₄)) *
          Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by ring
    _ ≤ (Nat.card ↥(G₁ ⊔ G₂) * Nat.card ↥(G₃ ⊓ G₄)) *
          Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by
        gcongr
    _ = (Nat.card ↥(G₁ ⊔ G₂) * Nat.card ↥(G₁ ⊓ G₂)) * Nat.card ↥(G₃ ⊓ G₄) *
          Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by ring
    _ ≤ (Nat.card G₁ * Nat.card G₂) * Nat.card ↥(G₃ ⊓ G₄) *
          Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := by gcongr
    _ = _ := by ring

/-- Ingleton holds when `G₂` is normal. -/
theorem satisfiesGroupIngleton_of_normal_right [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G)
    [G₂.Normal] : SatisfiesGroupIngleton G₁ G₂ G₃ G₄ :=
  satisfiesGroupIngleton_of_card_sup G₁ G₂ G₃ G₄ (card_sup_mul_card_inf_of_normal G₁ G₂).le

/-- Ingleton holds when `G₁` is normal. -/
theorem satisfiesGroupIngleton_of_normal_left [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G)
    [G₁.Normal] : SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  refine satisfiesGroupIngleton_of_card_sup G₁ G₂ G₃ G₄ (le_of_eq ?_)
  rw [sup_comm, inf_comm, card_sup_mul_card_inf_of_normal G₂ G₁, mul_comm]

/-- Ingleton holds when `G₁ ≤ G₂` (then `G₁G₂ = G₂`). -/
theorem satisfiesGroupIngleton_of_le [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G) (h : G₁ ≤ G₂) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  refine satisfiesGroupIngleton_of_card_sup G₁ G₂ G₃ G₄ (le_of_eq ?_)
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h, mul_comm]

/-- Trivial instance: four equal subgroups satisfy the group Ingleton inequality (with
    equality). -/
theorem satisfiesGroupIngleton_self [Finite G] (H : Subgroup G) :
    SatisfiesGroupIngleton H H H H :=
  satisfiesGroupIngleton_of_le H H H H le_rfl

/-- Ingleton holds when `G₁ ∩ G₂ = 1` (Craven 2025, Lemma 2.8(i)): by Lemma 2.1,
    `|G₁₃| |G₁₄| ≤ |G₁| |G₁₃₄|`, `|G₂₃| |G₂₄| ≤ |G₂| |G₂₃₄|` and
    `|G₁₃₄| |G₂₃₄| ≤ |G₃₄| |G₁₂₃₄| = |G₃₄|`. -/
theorem satisfiesGroupIngleton_of_inf_eq_bot [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G)
    (h : G₁ ⊓ G₂ = ⊥) : SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  have h3 : G₁ ⊓ G₂ ⊓ G₃ = ⊥ := le_bot_iff.mp (h ▸ inf_le_left)
  have h4 : G₁ ⊓ G₂ ⊓ G₄ = ⊥ := le_bot_iff.mp (h ▸ inf_le_left)
  have ha := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₃) (K := G₁ ⊓ G₄) (L := G₁)
    inf_le_left inf_le_left
  have hb := card_mul_card_le_card_mul_card_inf (H := G₂ ⊓ G₃) (K := G₂ ⊓ G₄) (L := G₂)
    inf_le_left inf_le_left
  have hc := card_mul_card_le_card_mul_card_inf (H := G₁ ⊓ G₃ ⊓ (G₁ ⊓ G₄))
    (K := G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄)) (L := G₃ ⊓ G₄)
    (inf_le_inf (inf_le_right) (inf_le_right)) (inf_le_inf (inf_le_right) (inf_le_right))
  have hbot : G₁ ⊓ G₃ ⊓ (G₁ ⊓ G₄) ⊓ (G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄)) = ⊥ :=
    le_bot_iff.mp (h ▸ le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_right.trans (inf_le_left.trans inf_le_left)))
  rw [hbot, Subgroup.card_bot, mul_one] at hc
  unfold SatisfiesGroupIngleton
  rw [h3, h4, h, Subgroup.card_bot]
  calc 1 * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) * Nat.card ↥(G₂ ⊓ G₃) *
        Nat.card ↥(G₂ ⊓ G₄)
      = (Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄)) *
          (Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)) := by ring
    _ ≤ (Nat.card G₁ * Nat.card ↥(G₁ ⊓ G₃ ⊓ (G₁ ⊓ G₄))) *
          (Nat.card G₂ * Nat.card ↥(G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄))) := Nat.mul_le_mul ha hb
    _ = Nat.card G₁ * Nat.card G₂ *
          (Nat.card ↥(G₁ ⊓ G₃ ⊓ (G₁ ⊓ G₄)) * Nat.card ↥(G₂ ⊓ G₃ ⊓ (G₂ ⊓ G₄))) := by ring
    _ ≤ Nat.card G₁ * Nat.card G₂ * Nat.card ↥(G₃ ⊓ G₄) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- If every subgroup of `G` is normal or of prime order, then every quadruple of subgroups of
    `G` satisfies the group Ingleton inequality: either `G₁` or `G₂` is normal, or both have
    prime order and then `G₁ ≤ G₂` or `G₁ ∩ G₂ = 1`. -/
theorem satisfiesGroupIngleton_of_normal_or_prime [Finite G]
    (hG : ∀ H : Subgroup G, H.Normal ∨ (Nat.card H).Prime) (G₁ G₂ G₃ G₄ : Subgroup G) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  rcases hG G₁ with h1 | h1
  · exact satisfiesGroupIngleton_of_normal_left G₁ G₂ G₃ G₄
  rcases hG G₂ with h2 | _
  · exact satisfiesGroupIngleton_of_normal_right G₁ G₂ G₃ G₄
  rcases (Nat.dvd_prime h1).mp (Subgroup.card_dvd_of_le (inf_le_left : G₁ ⊓ G₂ ≤ G₁)) with h | h
  · exact satisfiesGroupIngleton_of_inf_eq_bot G₁ G₂ G₃ G₄ (Subgroup.card_eq_one.mp h)
  · exact satisfiesGroupIngleton_of_le G₁ G₂ G₃ G₄
      (inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left h.ge))

/-- If every divisor of `|G|` is `1`, a prime, or `|G|` (i.e. `|G| = 1, p, p²` or `pq`), then
    `G` satisfies the group Ingleton inequality for all quadruples of subgroups. -/
theorem satisfiesGroupIngleton_of_divisors [Finite G]
    (hG : ∀ d, d ∣ Nat.card G → d = 1 ∨ d.Prime ∨ d = Nat.card G)
    (G₁ G₂ G₃ G₄ : Subgroup G) : SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  refine satisfiesGroupIngleton_of_normal_or_prime (fun H => ?_) G₁ G₂ G₃ G₄
  rcases hG _ (Subgroup.card_subgroup_dvd_card H) with h | h | h
  · left; rw [Subgroup.card_eq_one.mp h]; infer_instance
  · exact Or.inr h
  · left; rw [(Subgroup.card_eq_iff_eq_top H).mp h]; infer_instance

/-- **Abelian groups satisfy the group Ingleton inequality** (Chan 2007): every subgroup of a
    commutative group is normal. -/
theorem satisfiesGroupIngleton_of_commGroup {A : Type*} [CommGroup A] [Finite A]
    (G₁ G₂ G₃ G₄ : Subgroup A) : SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  have : G₂.Normal := ⟨fun n hn g => by rwa [mul_inv_cancel_comm]⟩
  exact satisfiesGroupIngleton_of_normal_right G₁ G₂ G₃ G₄

end General

/-- **The statement holds for abelian groups** (of any order, in particular of odd order). -/
theorem statement_of_commGroup :
    ∀ (A : Type) [CommGroup A] [Finite A], Odd (Nat.card A) →
      ∀ G₁ G₂ G₃ G₄ : Subgroup A, SatisfiesGroupIngleton G₁ G₂ G₃ G₄ :=
  fun _ _ _ _ G₁ G₂ G₃ G₄ => satisfiesGroupIngleton_of_commGroup G₁ G₂ G₃ G₄

/-- Every odd `n < 27` is `1`, `p`, `p²` or `pq`: all its divisors are `1`, primes, or `n`. -/
theorem divisors_of_odd_lt_27 :
    ∀ n ∈ Finset.range 27, n % 2 = 1 → ∀ d ∈ n.divisors, d = 1 ∨ d.Prime ∨ d = n := by
  decide +kernel

/-- **The statement holds for all groups of odd order `< 27`.**  These orders are `1`, `p`, `p²`
    and `pq` (`9, 15, 21, 25`); the first order not covered is `27 = 3³`.  Order `21` includes
    the non-abelian Frobenius group `7 ⋊ 3`. -/
theorem statement_of_card_lt_27 :
    ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Nat.card G < 27 →
      ∀ G₁ G₂ G₃ G₄ : Subgroup G, SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  intro G _ _ hodd hlt G₁ G₂ G₃ G₄
  refine satisfiesGroupIngleton_of_divisors (fun d hd => ?_) G₁ G₂ G₃ G₄
  exact divisors_of_odd_lt_27 _ (Finset.mem_range.mpr hlt) (Nat.odd_iff.mp hodd) d
    (Nat.mem_divisors.mpr ⟨hd, Nat.card_pos.ne'⟩)

/-- The hypotheses of `Statement` are satisfiable: the cyclic group of order `3` has odd order. -/
theorem odd_card_zmod_three : Odd (Nat.card (Multiplicative (ZMod 3))) := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- ... and its conclusion holds there (the group is abelian). -/
theorem statement_hyp_zmod_three (G₁ G₂ G₃ G₄ : Subgroup (Multiplicative (ZMod 3))) :
    SatisfiesGroupIngleton G₁ G₂ G₃ G₄ :=
  satisfiesGroupIngleton_of_commGroup G₁ G₂ G₃ G₄

/-! ### The `S₅` offender: the odd-order hypothesis cannot be dropped -/

namespace S5

/-- A subgroup with an explicit finite carrier `s`, closed under the group operations. -/
def ofFinset {G : Type*} [Group G] [DecidableEq G] (s : Finset G) (h1 : (1 : G) ∈ s)
    (hmul : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) (hinv : ∀ a ∈ s, a⁻¹ ∈ s) : Subgroup G where
  carrier := ↑s
  mul_mem' ha hb := hmul _ ha _ hb
  one_mem' := h1
  inv_mem' ha := hinv _ ha

theorem card_of_coe_eq {G : Type*} [Group G] (H : Subgroup G) (s : Finset G)
    (h : (H : Set G) = ↑s) : Nat.card H = s.card := by
  rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- A permutation of `Fin n` from its table of values `f` and the table `g` of its inverse. -/
def mkPerm {n : ℕ} (f g : Fin n → Fin n) (hf : ∀ i, g (f i) = i := by decide)
    (hg : ∀ i, f (g i) = i := by decide) : Equiv.Perm (Fin n) :=
  ⟨f, g, hf, hg⟩

/-- Carrier of `G₁`: the even permutations preserving `{0, 1}`, `⟨(2 3 4), (0 1)(3 4)⟩ ≅ S₃`. -/
def s₁ : Finset (Equiv.Perm (Fin 5)) :=
  { mkPerm ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4],  -- id
    mkPerm ![0, 1, 3, 4, 2] ![0, 1, 4, 2, 3],  -- (2 3 4)
    mkPerm ![0, 1, 4, 2, 3] ![0, 1, 3, 4, 2],  -- (2 4 3)
    mkPerm ![1, 0, 2, 4, 3] ![1, 0, 2, 4, 3],  -- (0 1)(3 4)
    mkPerm ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4],  -- (0 1)(2 3)
    mkPerm ![1, 0, 4, 3, 2] ![1, 0, 4, 3, 2] } -- (0 1)(2 4)

/-- Carrier of `G₂`: the affine maps `x ↦ a x + b` of `ZMod 5`, the Frobenius group `F₂₀`. -/
def s₂ : Finset (Equiv.Perm (Fin 5)) :=
  { mkPerm ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4],  -- id
    mkPerm ![0, 2, 4, 1, 3] ![0, 3, 1, 4, 2],  -- (1 2 4 3)
    mkPerm ![0, 3, 1, 4, 2] ![0, 2, 4, 1, 3],  -- (1 3 4 2)
    mkPerm ![0, 4, 3, 2, 1] ![0, 4, 3, 2, 1],  -- (1 4)(2 3)
    mkPerm ![1, 0, 4, 3, 2] ![1, 0, 4, 3, 2],  -- (0 1)(2 4)
    mkPerm ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3],  -- (0 1 2 3 4)
    mkPerm ![1, 3, 0, 2, 4] ![2, 0, 3, 1, 4],  -- (0 1 3 2)
    mkPerm ![1, 4, 2, 0, 3] ![3, 0, 2, 4, 1],  -- (0 1 4 3)
    mkPerm ![2, 0, 3, 1, 4] ![1, 3, 0, 2, 4],  -- (0 2 3 1)
    mkPerm ![2, 1, 0, 4, 3] ![2, 1, 0, 4, 3],  -- (0 2)(3 4)
    mkPerm ![2, 3, 4, 0, 1] ![3, 4, 0, 1, 2],  -- (0 2 4 1 3)
    mkPerm ![2, 4, 1, 3, 0] ![4, 2, 0, 3, 1],  -- (0 2 1 4)
    mkPerm ![3, 0, 2, 4, 1] ![1, 4, 2, 0, 3],  -- (0 3 4 1)
    mkPerm ![3, 1, 4, 2, 0] ![4, 1, 3, 0, 2],  -- (0 3 2 4)
    mkPerm ![3, 2, 1, 0, 4] ![3, 2, 1, 0, 4],  -- (0 3)(1 2)
    mkPerm ![3, 4, 0, 1, 2] ![2, 3, 4, 0, 1],  -- (0 3 1 4 2)
    mkPerm ![4, 0, 1, 2, 3] ![1, 2, 3, 4, 0],  -- (0 4 3 2 1)
    mkPerm ![4, 1, 3, 0, 2] ![3, 1, 4, 2, 0],  -- (0 4 2 3)
    mkPerm ![4, 2, 0, 3, 1] ![2, 4, 1, 3, 0],  -- (0 4 1 2)
    mkPerm ![4, 3, 2, 1, 0] ![4, 3, 2, 1, 0] } -- (0 4)(1 3)

/-- Carrier of `G₃`: fix `4` and preserve `{{0, 3}, {1, 2}}`, `⟨(0 1 3 2), (0 3)⟩ ≅ D₈`. -/
def s₃ : Finset (Equiv.Perm (Fin 5)) :=
  { mkPerm ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4],  -- id
    mkPerm ![0, 2, 1, 3, 4] ![0, 2, 1, 3, 4],  -- (1 2)
    mkPerm ![1, 0, 3, 2, 4] ![1, 0, 3, 2, 4],  -- (0 1)(2 3)
    mkPerm ![1, 3, 0, 2, 4] ![2, 0, 3, 1, 4],  -- (0 1 3 2)
    mkPerm ![2, 0, 3, 1, 4] ![1, 3, 0, 2, 4],  -- (0 2 3 1)
    mkPerm ![2, 3, 0, 1, 4] ![2, 3, 0, 1, 4],  -- (0 2)(1 3)
    mkPerm ![3, 1, 2, 0, 4] ![3, 1, 2, 0, 4],  -- (0 3)
    mkPerm ![3, 2, 1, 0, 4] ![3, 2, 1, 0, 4] } -- (0 3)(1 2)

/-- Carrier of `G₄`: fix `2` and preserve `{{0, 4}, {1, 3}}`, `⟨(0 1 4 3), (0 4)⟩ ≅ D₈`. -/
def s₄ : Finset (Equiv.Perm (Fin 5)) :=
  { mkPerm ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4],  -- id
    mkPerm ![0, 3, 2, 1, 4] ![0, 3, 2, 1, 4],  -- (1 3)
    mkPerm ![1, 0, 2, 4, 3] ![1, 0, 2, 4, 3],  -- (0 1)(3 4)
    mkPerm ![1, 4, 2, 0, 3] ![3, 0, 2, 4, 1],  -- (0 1 4 3)
    mkPerm ![3, 0, 2, 4, 1] ![1, 4, 2, 0, 3],  -- (0 3 4 1)
    mkPerm ![3, 4, 2, 0, 1] ![3, 4, 2, 0, 1],  -- (0 3)(1 4)
    mkPerm ![4, 1, 2, 3, 0] ![4, 1, 2, 3, 0],  -- (0 4)
    mkPerm ![4, 3, 2, 1, 0] ![4, 3, 2, 1, 0] } -- (0 4)(1 3)

/-- `G₁ ≅ S₃`, order 6. -/
def G₁ : Subgroup (Equiv.Perm (Fin 5)) :=
  ofFinset s₁ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `G₂ ≅ F₂₀ = AGL(1, 5)`, order 20. -/
def G₂ : Subgroup (Equiv.Perm (Fin 5)) :=
  ofFinset s₂ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `G₃ ≅ D₈`, order 8. -/
def G₃ : Subgroup (Equiv.Perm (Fin 5)) :=
  ofFinset s₃ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `G₄ ≅ D₈`, order 8. -/
def G₄ : Subgroup (Equiv.Perm (Fin 5)) :=
  ofFinset s₄ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem card_G₁ : Nat.card G₁ = 6 := by
  rw [card_of_coe_eq G₁ s₁ rfl]; decide +kernel

theorem card_G₂ : Nat.card G₂ = 20 := by
  rw [card_of_coe_eq G₂ s₂ rfl]; decide +kernel

theorem card_G₃ : Nat.card G₃ = 8 := by
  rw [card_of_coe_eq G₃ s₃ rfl]; decide +kernel

theorem card_G₄ : Nat.card G₄ = 8 := by
  rw [card_of_coe_eq G₄ s₄ rfl]; decide +kernel

theorem card_G₁₂ : Nat.card ↥(G₁ ⊓ G₂) = 2 := by
  rw [card_of_coe_eq _ (s₁ ∩ s₂) (by simp [Subgroup.coe_inf, G₁, G₂, ofFinset])]; decide +kernel

theorem card_G₁₃ : Nat.card ↥(G₁ ⊓ G₃) = 2 := by
  rw [card_of_coe_eq _ (s₁ ∩ s₃) (by simp [Subgroup.coe_inf, G₁, G₃, ofFinset])]; decide +kernel

theorem card_G₁₄ : Nat.card ↥(G₁ ⊓ G₄) = 2 := by
  rw [card_of_coe_eq _ (s₁ ∩ s₄) (by simp [Subgroup.coe_inf, G₁, G₄, ofFinset])]; decide +kernel

theorem card_G₂₃ : Nat.card ↥(G₂ ⊓ G₃) = 4 := by
  rw [card_of_coe_eq _ (s₂ ∩ s₃) (by simp [Subgroup.coe_inf, G₂, G₃, ofFinset])]; decide +kernel

theorem card_G₂₄ : Nat.card ↥(G₂ ⊓ G₄) = 4 := by
  rw [card_of_coe_eq _ (s₂ ∩ s₄) (by simp [Subgroup.coe_inf, G₂, G₄, ofFinset])]; decide +kernel

theorem card_G₃₄ : Nat.card ↥(G₃ ⊓ G₄) = 1 := by
  rw [card_of_coe_eq _ (s₃ ∩ s₄) (by simp [Subgroup.coe_inf, G₃, G₄, ofFinset])]; decide +kernel

theorem card_G₁₂₃ : Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) = 1 := by
  rw [card_of_coe_eq _ (s₁ ∩ s₂ ∩ s₃)
    (by simp [Subgroup.coe_inf, G₁, G₂, G₃, ofFinset, Set.inter_assoc])]; decide +kernel

theorem card_G₁₂₄ : Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) = 1 := by
  rw [card_of_coe_eq _ (s₁ ∩ s₂ ∩ s₄)
    (by simp [Subgroup.coe_inf, G₁, G₂, G₄, ofFinset, Set.inter_assoc])]; decide +kernel

end S5

/-- **The `S₅` offender.**  `(G₁, G₂, G₃, G₄)` violates the group Ingleton inequality:
    `|G₁₂| |G₁₃| |G₁₄| |G₂₃| |G₂₄| = 2 · 2 · 2 · 4 · 4 = 128 > 120 = 6 · 20 · 1 · 1 · 1`. -/
theorem s5_not_satisfiesGroupIngleton :
    ¬ SatisfiesGroupIngleton S5.G₁ S5.G₂ S5.G₃ S5.G₄ := by
  unfold SatisfiesGroupIngleton
  rw [S5.card_G₁, S5.card_G₂, S5.card_G₁₂, S5.card_G₁₃, S5.card_G₁₄, S5.card_G₂₃, S5.card_G₂₄,
    S5.card_G₃₄, S5.card_G₁₂₃, S5.card_G₁₂₄]
  decide

/-- `S₅` has even order `120`. -/
theorem card_perm_fin_five : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- **The odd-order hypothesis cannot be dropped**: without it the statement is false. -/
theorem exists_finite_group_violation :
    ¬ ∀ (G : Type) [Group G] [Finite G],
      ∀ G₁ G₂ G₃ G₄ : Subgroup G, SatisfiesGroupIngleton G₁ G₂ G₃ G₄ :=
  fun h => s5_not_satisfiesGroupIngleton (h (Equiv.Perm (Fin 5)) S5.G₁ S5.G₂ S5.G₃ S5.G₄)


end InfoTheory.Known.Certificates.IngletonOddOrderGroups
