import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Codes

/-! A fixed binary code obstructing arbitrarily late layers at distance three. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

def blockIndex (z : Word Bool 3) : ℕ :=
  z.val.foldl (fun i b => 2 * i + (if b then 1 else 0)) 0

/-- The admissible pairs are the 36 pairs of blocks indexed 0 through 5, with
the first four diagonal pairs removed. -/
def allowedPair (x y : Word Bool 3) : Prop :=
  blockIndex x < 6 ∧ blockIndex y < 6 ∧ (x ≠ y ∨ 4 ≤ blockIndex x)

instance (x y : Word Bool 3) : Decidable (allowedPair x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ (_ ∨ _)))

def allowedSix : Finset (Word Bool 6) :=
  univ.filter fun w => allowedPair (front (by decide) w) (back (by decide) w)

noncomputable def initialGapThreeCode : List (List Bool) :=
  asList allowedSixᶜ

theorem card_allowedSix : allowedSix.card = 32 := by decide

theorem card_initialGapThree : allowedSixᶜ.card = 32 := by
  rw [card_compl, card_allowedSix, card_word]
  decide

theorem gapThreeCode_lengths : initialGapThreeCode.map List.length = List.replicate 32 6 := by
  rw [initialGapThreeCode, asList_lengths, card_initialGapThree]

theorem gapThreeCode_isBifix : IsBifix initialGapThreeCode :=
  isBifix_asList (allowedSixᶜ)

theorem gapThreeCode_kraft : kraft initialGapThreeCode = 1 / 2 := by
  change ((initialGapThreeCode.map
    ((fun l => ((Fintype.card Bool : ℚ) ^ l)⁻¹) ∘ List.length)).sum) = 1 / 2
  rw [← List.map_map]
  rw [gapThreeCode_lengths]
  norm_num [List.sum_replicate]

private theorem gapThree_compatible {n : ℕ} (hn : 6 ≤ n) (w : Word Bool n) :
    w ∈ endBlocks hn hn allowedSix allowedSix ↔
      ∀ c ∈ initialGapThreeCode, ¬ c <+: w.val ∧ ¬ c <:+ w.val := by
  constructor
  · intro h c hc
    obtain ⟨x, hx, rfl⟩ := mem_asList.mp hc
    have hh := (mem_endBlocks ..).mp h
    refine ⟨fun hp => ?_, fun hs => ?_⟩
    · have heq : x = front hn w := Subtype.ext (by
        simpa [List.prefix_iff_eq_take, x.property, front] using hp)
      exact (mem_compl.mp hx) (heq ▸ hh.1)
    · have heq : x = back hn w := Subtype.ext (by
        simpa [List.suffix_iff_eq_drop, x.property, w.property, back] using hs)
      exact (mem_compl.mp hx) (heq ▸ hh.2)
  · intro h
    apply (mem_endBlocks ..).mpr
    constructor
    · by_contra hm
      have hx : (front hn w).val ∈ initialGapThreeCode :=
        mem_asList.mpr ⟨front hn w, mem_compl.mpr hm, rfl⟩
      exact (h _ hx).1 (List.take_prefix _ _)
    · by_contra hm
      have hx : (back hn w).val ∈ initialGapThreeCode :=
        mem_asList.mpr ⟨back hn w, mem_compl.mpr hm, rfl⟩
      exact (h _ hx).2 (List.drop_suffix _ _)

private def outgoing (x : Word Bool 3) : Finset (Word Bool 3) :=
  univ.filter fun y => allowedPair x y

private def incoming (y : Word Bool 3) : Finset (Word Bool 3) :=
  univ.filter fun x => allowedPair x y

private theorem outgoing_ge_five :
    ∀ x : Word Bool 3, blockIndex x < 6 → 5 ≤ (outgoing x).card := by decide

private theorem incoming_ge_five :
    ∀ y : Word Bool 3, blockIndex y < 6 → 5 ≤ (incoming y).card := by decide

private theorem outgoing_eq_six :
    ∀ x : Word Bool 3, allowedPair x x → (outgoing x).card = 6 := by decide

private theorem incoming_eq_six :
    ∀ y : Word Bool 3, allowedPair y y → (incoming y).card = 6 := by decide

private theorem allowedSix_join (x y : Word Bool 3) :
    join (rfl : 3 + 3 = 6) x y ∈ allowedSix ↔ allowedPair x y := by
  simp [allowedSix]

private theorem back_six_join {k : ℕ} (hk : 3 ≤ k) (v : Word Bool k) (z : Word Bool 3) :
    back (by omega : 6 ≤ k + 3) (join rfl v z) =
      join (rfl : 3 + 3 = 6) (back hk v) z := by
  apply Subtype.ext
  change (v.val ++ z.val).drop (k + 3 - 6) = v.val.drop (k - 3) ++ z.val
  rw [show k + 3 - 6 = k - 3 by omega, List.drop_append_of_le_length (by simp [v.property])]

private theorem front_six_join {k : ℕ} (hk : 3 ≤ k) (z : Word Bool 3) (v : Word Bool k) :
    front (by omega : 6 ≤ k + 3) (join (Nat.add_comm 3 k) z v) =
      join (rfl : 3 + 3 = 6) z (front hk v) := by
  apply Subtype.ext
  change (z.val ++ v.val).take 6 = z.val ++ v.val.take 3
  rw [List.take_append, z.property]
  rw [List.take_of_length_le (by rw [z.property]; decide)]

private theorem periodic_ends {k : ℕ} (hk : 6 ≤ k) (v : Word Bool k)
    (hperiod : back (show k - 3 ≤ k by omega) v = front (show k - 3 ≤ k by omega) v) :
    front (by omega : 3 ≤ 6) (front hk v) = back (by omega : 3 ≤ 6) (front hk v) ∧
    front (by omega : 3 ≤ 6) (back hk v) = back (by omega : 3 ≤ 6) (back hk v) := by
  have h1 := congrArg (front (a := 3) (n := k - 3) (by omega)) hperiod
  have h2 := congrArg (back (a := 3) (n := k - 3) (by omega)) hperiod
  constructor
  · apply Subtype.ext
    change (v.val.take 6).take 3 = (v.val.take 6).drop (6 - 3)
    rw [List.take_take, List.drop_take]
    have h1' := congrArg Subtype.val h1
    change (v.val.drop (k - (k - 3))).take 3 = (v.val.take (k - 3)).take 3 at h1'
    rw [List.take_take, show min 3 (k - 3) = 3 by omega,
      show k - (k - 3) = 3 by omega] at h1'
    exact h1'.symm
  · apply Subtype.ext
    change (v.val.drop (k - 6)).take 3 = (v.val.drop (k - 6)).drop (6 - 3)
    rw [List.drop_drop, show k - 6 + (6 - 3) = k - 3 by omega]
    have h2' := congrArg Subtype.val h2
    change (v.val.drop (k - (k - 3))).drop (k - 3 - 3) =
      (v.val.take (k - 3)).drop (k - 3 - 3) at h2'
    rw [List.drop_drop, List.drop_take, show k - (k - 3) + (k - 3 - 3) = k - 3 by omega,
      show k - 3 - (k - 3 - 3) = 3 by omega, show k - 3 - 3 = k - 6 by omega] at h2'
    exact h2'.symm

private theorem shadow_card {k : ℕ} (hk : 12 ≤ k) (v : Word Bool k)
    (hv : v ∈ endBlocks (by omega : 6 ≤ k) (by omega : 6 ≤ k) allowedSix allowedSix) :
    10 ≤ ((endBlocks (by omega : k ≤ k + 3) (by omega : 6 ≤ k + 3)
      {v} allowedSix) ∪
      (endBlocks (by omega : 6 ≤ k + 3) (by omega : k ≤ k + 3)
        allowedSix {v})).card := by
  let P := endBlocks (by omega : k ≤ k + 3) (by omega : 6 ≤ k + 3) {v} allowedSix
  let S := endBlocks (by omega : 6 ≤ k + 3) (by omega : k ≤ k + 3) allowedSix {v}
  let x := front (by omega : 3 ≤ k) v
  let y := back (by omega : 3 ≤ k) v
  have hP : P.card = (outgoing y).card := by
    apply card_nbij' (back (by omega : 3 ≤ k + 3)) (join (rfl : k + 3 = k + 3) v)
    · intro w hw
      change w ∈ P at hw
      obtain ⟨hp, hs⟩ := (mem_endBlocks ..).mp hw
      rw [mem_singleton] at hp
      have hJ := join_eq (rfl : k + 3 = k + 3) w
      rw [hp] at hJ
      rw [← hJ, back_six_join (by omega)] at hs
      simpa [outgoing, ← allowedSix_join] using hs
    · intro z hz
      change z ∈ outgoing y at hz
      change join (rfl : k + 3 = k + 3) v z ∈ P
      simpa [P, back_six_join (show 3 ≤ k by omega), allowedSix_join, outgoing, y] using hz
    · intro w hw
      change w ∈ P at hw
      have hp := ((mem_endBlocks ..).mp hw).1
      rw [mem_singleton] at hp
      simp only [← hp]
      exact join_eq _ _
    · intro z _
      exact back_join _ _ _
  have hS : S.card = (incoming x).card := by
    apply card_nbij' (front (by omega : 3 ≤ k + 3))
      (fun z => join (Nat.add_comm 3 k) z v)
    · intro w hw
      change w ∈ S at hw
      obtain ⟨hp, hs⟩ := (mem_endBlocks ..).mp hw
      rw [mem_singleton] at hs
      have hJ := join_eq (Nat.add_comm 3 k) w
      rw [hs] at hJ
      rw [← hJ, front_six_join (by omega)] at hp
      simpa [incoming, ← allowedSix_join] using hp
    · intro z hz
      change z ∈ incoming x at hz
      change join (Nat.add_comm 3 k) z v ∈ S
      simpa [S, front_six_join (show 3 ≤ k by omega), allowedSix_join, incoming, x] using hz
    · intro w hw
      change w ∈ S at hw
      have hs := ((mem_endBlocks ..).mp hw).2
      rw [mem_singleton] at hs
      simp only [← hs]
      exact join_eq _ _
    · intro z _
      exact front_join _ _ _
  change 10 ≤ (P ∪ S).card
  have him : (P ∩ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw w' hw'
    obtain ⟨hp, hs⟩ := mem_inter.mp hw
    obtain ⟨hp', hs'⟩ := mem_inter.mp hw'
    have hw₁ := mem_singleton.mp ((mem_endBlocks ..).mp hp).1
    have hw₂ := mem_singleton.mp ((mem_endBlocks ..).mp hs).2
    have hw₁' := mem_singleton.mp ((mem_endBlocks ..).mp hp').1
    have hw₂' := mem_singleton.mp ((mem_endBlocks ..).mp hs').2
    rw [← glue_ends (b := k - 3) (k := k) (by omega) (by omega) (by omega) w,
      ← glue_ends (b := k - 3) (k := k) (by omega) (by omega) (by omega) w',
      hw₁, hw₂, hw₁', hw₂']
  have hun := card_union_add_card_inter P S
  rw [hP, hS] at hun
  obtain ⟨hl, hr⟩ := (mem_endBlocks ..).mp hv
  have hleft : allowedPair (front (by omega) (front (by omega : 6 ≤ k) v))
      (back (by omega) (front (by omega : 6 ≤ k) v)) := by simpa [allowedSix] using hl
  have hright : allowedPair (front (by omega) (back (by omega : 6 ≤ k) v))
      (back (by omega) (back (by omega : 6 ≤ k) v)) := by simpa [allowedSix] using hr
  by_cases he : (P ∩ S).Nonempty
  · obtain ⟨w, hw⟩ := he
    obtain ⟨hp, hs⟩ := mem_inter.mp hw
    have hw₁ := mem_singleton.mp ((mem_endBlocks ..).mp hp).1
    have hw₂ := mem_singleton.mp ((mem_endBlocks ..).mp hs).2
    have hp := overlap_eq (b := k - 3) (k := k) (by omega) (by omega) (by omega) w
    rw [hw₁, hw₂] at hp
    obtain ⟨hl', hr'⟩ := periodic_ends (by omega) v hp
    have hx : allowedPair x x := by
      dsimp [x]
      rw [← front_front (a := 3) (b := 6) (by omega) (by omega) v]
      rwa [← hl'] at hleft
    have hy : allowedPair y y := by
      dsimp [y]
      rw [← back_back (a := 3) (b := 6) (by omega) (by omega) v]
      rwa [hr'] at hright
    rw [outgoing_eq_six y hy, incoming_eq_six x hx] at hun
    omega
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty] at hun
    have hy := outgoing_ge_five y (by simpa [y, allowedPair] using hright.2.1)
    have hx := incoming_ge_five x (by simpa [x, allowedPair] using hleft.1)
    omega

/-- At every k ≥ 12 the fixed code obstructs one word at k and 2^(k+1)-9
words at k+3, with the first 32 words retained. -/
theorem gapThreeCode_noExtension {k : ℕ} (hk : 12 ≤ k) :
    ¬ ExtendsBy initialGapThreeCode k (k + 3) 1 (2 ^ (k + 1) - 9) := by
  rintro ⟨D, E, hC, hD, hE⟩
  obtain ⟨v, D', rfl, hv, hnil⟩ := List.map_eq_cons_iff.mp hD
  have hnil' : D' = [] := List.map_eq_nil_iff.mp hnil
  subst D'
  let v' : Word Bool k := ⟨v, hv⟩
  have hev (w : List Bool) (hw : w ∈ E) : w.length = k + 3 :=
    (List.eq_replicate_iff.mp hE).2 _ (List.mem_map_of_mem hw)
  have hbase (c : List Bool) (hc : c ∈ initialGapThreeCode) : c.length = 6 := by
    obtain ⟨u, _, rfl⟩ := mem_asList.mp hc
    exact u.property
  have hv' : v' ∈ endBlocks (by omega : 6 ≤ k) (by omega : 6 ≤ k) allowedSix allowedSix := by
    apply (gapThree_compatible (by omega) _).mpr
    intro c hc
    have hcl := hbase c hc
    exact hC.2 c (by simp [hc]) v (by simp) (fun h => by rw [h, hv] at hcl; omega)
  let P := endBlocks (by omega : k ≤ k + 3) (by omega : 6 ≤ k + 3) {v'} allowedSix
  let S := endBlocks (by omega : 6 ≤ k + 3) (by omega : k ≤ k + 3) allowedSix {v'}
  let U := endBlocks (by omega : 6 ≤ k + 3) (by omega : 6 ≤ k + 3) allowedSix allowedSix
  have hclosed : P ∪ S ⊆ U := by
    intro w hw
    have hends := (mem_endBlocks ..).mp hv'
    rcases mem_union.mp hw with hp | hs
    · obtain ⟨h1, h2⟩ := (mem_endBlocks ..).mp hp
      rw [mem_singleton] at h1
      apply (mem_endBlocks ..).mpr
      exact ⟨by simpa only [← front_front (a := 6) (b := k) (by omega) (by omega) w, h1]
        using hends.1, h2⟩
    · obtain ⟨h1, h2⟩ := (mem_endBlocks ..).mp hs
      rw [mem_singleton] at h2
      apply (mem_endBlocks ..).mpr
      exact ⟨h1, by simpa only [← back_back (a := 6) (b := k) (by omega) (by omega) w, h2]
        using hends.2⟩
  have hshadow := shadow_card hk v' hv'
  change 10 ≤ (P ∪ S).card at hshadow
  have hU : U.card = 2 ^ (k + 1) := by
    have hlen : 6 + (k - 9) + 6 = k + 3 := by omega
    change (univ.filter _ : Finset (Word Bool (k + 3))).card = _
    rw [card_joinEnds hlen, card_allowedSix, Fintype.card_bool]
    rw [show k + 1 = (k - 9) + 10 by omega, pow_add]
    ring
  let R := U \ (P ∪ S)
  have hEsub : E.toFinset ⊆ R.image Subtype.val := by
    intro w hw
    rw [List.mem_toFinset] at hw
    let w' : Word Bool (k + 3) := ⟨w, hev w hw⟩
    have hwu : w' ∈ U := by
      apply (gapThree_compatible (by omega) _).mpr
      intro c hc
      have hcl := hbase c hc
      have hwl := hev w hw
      exact hC.2 c (by simp [hc]) w (by simp [hw]) (fun h => by rw [h] at hcl; omega)
    have hne : v ≠ w := fun h => by have hwl := hev w hw; rw [h, hwl] at hv; omega
    obtain ⟨hp, hs⟩ := hC.2 v (by simp) w (by simp [hw]) hne
    apply mem_image.mpr
    refine ⟨w', mem_sdiff.mpr ⟨hwu, ?_⟩, rfl⟩
    intro hbad
    rcases mem_union.mp hbad with hh | hh
    · have he := mem_singleton.mp ((mem_endBlocks ..).mp hh).1
      exact hp (by rw [← show v'.val = v from rfl, ← he]; exact List.take_prefix _ _)
    · have he := mem_singleton.mp ((mem_endBlocks ..).mp hh).2
      exact hs (by rw [← show v'.val = v from rfl, ← he]; exact List.drop_suffix _ _)
  have hcard := card_le_card hEsub
  have hNodup : E.Nodup := (List.nodup_append.mp hC.1).2.1
  have hEl : E.length = 2 ^ (k + 1) - 9 := by
    simpa using congrArg List.length hE
  rw [List.toFinset_card_of_nodup hNodup, hEl,
    card_image_of_injective R Subtype.val_injective] at hcard
  have hcount : R.card + (P ∪ S).card = U.card := card_sdiff_add_card_eq_card hclosed
  omega

/-- The obstructed three-layer requests have Kraft sum 3/4 - 2^(-(k+3)). -/
theorem gapThreeCode_requestedKraft {k : ℕ} (hk : 12 ≤ k) :
    kraft initialGapThreeCode + (1 : ℚ) / 2 ^ k +
      ((2 ^ (k + 1) - 9 : ℕ) : ℚ) / 2 ^ (k + 3) =
      3 / 4 - (1 : ℚ) / 2 ^ (k + 3) := by
  have h : 9 ≤ (2 : ℕ) ^ (k + 1) :=
    (show 9 ≤ (2 : ℕ) ^ 4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [gapThreeCode_kraft, Nat.cast_sub h, Nat.cast_pow]
  push_cast
  rw [pow_add _ k 1, pow_add _ k 3]
  have hq : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp
  ring

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
