import InfoTheory.Problems.FixFreeCodesThreeQuarters
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.FixFreeCodesThreeQuarters`

The frozen statement asks whether every list of codeword lengths `ls` with Kraft sum
`kraftSum ls = ∑ₖ 2^{-lₖ} ≤ 3/4` is the length list of a binary fix-free code
(Ahlswede–Balkenhol–Khachatrian 1996).

## Certified (about exactly these objects)
* `kraftSum_le_one_of_isFixFree` — **necessity (Kraft).**  Every fix-free code has Kraft sum
  `≤ 1`: fix-free codes are prefix-free, and Mathlib's Kraft inequality applies.
* `kraftSum_sharpProfile`, `not_realizable_sharpProfile` — **sharpness of `3/4`.**  For `n ≥ 2`
  the profile `1 :: replicate (2^(n-2) + 1) n` has Kraft sum `3/4 + 2^{-n}` but no fix-free code:
  if `[b]` is a codeword, every codeword of length `n` starts and ends with `!b`, and there are only
  `2^(n-2)` such words.
* `three_quarters_sharp` — consequently, for every rational `c > 3/4` the statement with `3/4`
  replaced by `c` is false.  The constant in `Statement` is the largest one that can hold.
* `kraftSum_boundaryProfile`, `realizable_boundaryProfile` — **the threshold is attained.**  With
  one word of length `n` fewer, the profile `1 :: replicate (2^(n-2)) n` has Kraft sum exactly
  `3/4` and is realized by `{0} ∪ {1m1 : |m| = n - 2}`.  This instance lies outside both proved
  cases below.
* `exists_fixFree_of_forall_eq` — **one distinct length.**  If all lengths are equal and the
  Kraft sum is `≤ 1`, a fix-free code exists (any distinct words of a common length).
* `exists_fixFree_of_kraftSum_le_half` — **the `1/2` theorem** (Ahlswede–Balkenhol–Khachatrian
  1996; Yeung 2008, Ch. 4, Problem 8): Kraft sum `≤ 1/2` suffices.  Proof: assign codewords in
  order of increasing length; a word of length `L` is blocked by an earlier codeword `c` only if
  `c` is a prefix or a suffix of it, which excludes at most `2 · ∑_c 2^{L-|c|} < 2^L` words.
* `statement_of_forall_eq`, `statement_of_kraftSum_le_half` — the two cases above, restated as
  instances of `Statement`'s conclusion.

## Not certified
* Any constant strictly between `1/2` and `3/4`: Yekhanin's `5/8` theorem (2004), and the full
  conjecture.
* The special classes known to satisfy the conjecture: two distinct lengths (Harada–Kobayashi
  1999), three distinct lengths (Congero–Zeger 2023), the multiplicity conditions of
  Kukorelly–Zeger (2005), and the lengths in which each distinct length is at least double the
  previous one (Ahlswede–Balkenhol–Khachatrian 1996).
* The `q`-ary analogues (conjectured threshold `3/4` for every alphabet size).
-/

namespace InfoTheory.Known.Certificates.FixFreeCodesThreeQuarters

open InfoTheory.Problems.FixFreeCodesThreeQuarters

/-! ### Kraft sums -/

@[simp] theorem kraftSum_nil : kraftSum [] = 0 := rfl

@[simp] theorem kraftSum_cons (l : ℕ) (ls : List ℕ) :
    kraftSum (l :: ls) = (1 / 2 : ℚ) ^ l + kraftSum ls := by
  simp [kraftSum]

theorem kraftSum_replicate (k n : ℕ) : kraftSum (List.replicate k n) = k * (1 / 2 : ℚ) ^ n := by
  simp [kraftSum, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

theorem kraftSum_perm {ls ls' : List ℕ} (hp : ls.Perm ls') : kraftSum ls = kraftSum ls' :=
  (hp.map _).sum_eq

/-! ### Binary words of a given length -/

/-- All binary words of length `n`. -/
def words (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image (List.ofFn : (Fin n → Bool) → List Bool)

theorem mem_words {n : ℕ} {w : List Bool} : w ∈ words n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 h
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.2 ⟨fun i => w[i], Finset.mem_univ _, List.ofFn_getElem⟩

theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  rw [words, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

/-! ### Basic facts about fix-free codes -/

theorem isPrefixFree_of_isFixFree {C : List (List Bool)} (h : IsFixFree C) :
    InformationTheory.IsPrefixFree ((C.toFinset : Finset (List Bool)) : Set (List Bool)) := by
  intro x hx y hy hxy
  by_contra hne
  simp only [Finset.mem_coe, List.mem_toFinset] at hx hy
  exact (h.2 x hx y hy hne).1 hxy

/-- **Necessity (Kraft's inequality).**  The lengths of a binary fix-free code have Kraft sum
    at most `1`. -/
theorem kraftSum_le_one_of_isFixFree {C : List (List Bool)} (h : IsFixFree C) :
    kraftSum (C.map List.length) ≤ 1 := by
  have hK := (isPrefixFree_of_isFixFree h).finsetSum_one_div_card_pow_length_le_one
  rw [List.sum_toFinset _ h.1] at hK
  have hcast : ((kraftSum (C.map List.length) : ℚ) : ℝ) =
      (C.map fun w => (1 / (Fintype.card Bool : ℝ)) ^ w.length).sum := by
    simp [kraftSum, List.map_map, Function.comp_def]
  have : ((kraftSum (C.map List.length) : ℚ) : ℝ) ≤ 1 := hcast ▸ hK
  exact_mod_cast this

theorem isFixFree_of_perm {C C' : List (List Bool)} (h : IsFixFree C) (hp : C'.Perm C) :
    IsFixFree C' :=
  ⟨hp.nodup_iff.2 h.1, fun u hu v hv => h.2 u (hp.mem_iff.1 hu) v (hp.mem_iff.1 hv)⟩

/-- Distinct words of one common length form a fix-free code. -/
theorem isFixFree_of_length_eq {C : List (List Bool)} {n : ℕ} (hnd : C.Nodup)
    (hl : ∀ w ∈ C, w.length = n) : IsFixFree C :=
  ⟨hnd, fun u hu v hv hne =>
    ⟨fun hp => hne (hp.eq_of_length (by rw [hl u hu, hl v hv])),
     fun hs => hne (hs.eq_of_length (by rw [hl u hu, hl v hv]))⟩⟩

/-- A permutation of a list of images lifts to a permutation of the preimages. -/
theorem exists_perm_map_eq {α β : Type*} (f : α → β) {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    ∀ C : List α, C.map f = l₁ → ∃ C' : List α, C'.Perm C ∧ C'.map f = l₂ := by
  induction h with
  | nil => intro C hC; exact ⟨C, List.Perm.refl _, hC⟩
  | cons x _ ih =>
    intro C hC
    obtain ⟨c, D, rfl, rfl, hD⟩ := List.map_eq_cons_iff.1 hC
    obtain ⟨D', hD', hD'map⟩ := ih D hD
    exact ⟨c :: D', hD'.cons c, by simp [hD'map]⟩
  | swap x y l =>
    intro C hC
    obtain ⟨c, D, rfl, rfl, hD⟩ := List.map_eq_cons_iff.1 hC
    obtain ⟨d, E, rfl, rfl, hE⟩ := List.map_eq_cons_iff.1 hD
    exact ⟨d :: c :: E, List.Perm.swap _ _ _, by simp [hE]⟩
  | trans _ _ ih₁ ih₂ =>
    intro C hC
    obtain ⟨C₁, h₁, hm₁⟩ := ih₁ C hC
    obtain ⟨C₂, h₂, hm₂⟩ := ih₂ C₁ hm₁
    exact ⟨C₂, h₂.trans h₁, hm₂⟩

/-- Realizability by a fix-free code does not depend on the order of the lengths. -/
theorem realizable_of_perm {ls ls' : List ℕ} (hp : ls.Perm ls')
    (h : ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls' := by
  obtain ⟨C, hC, hmap⟩ := h
  obtain ⟨C', hC', hmap'⟩ := exists_perm_map_eq List.length hp C hmap
  exact ⟨C', isFixFree_of_perm hC hC', hmap'⟩

/-! ### Sharpness of `3/4` -/

/-- A word of length `≥ 2` that neither begins nor ends with the letter `b` begins and ends
    with `!b`. -/
theorem eq_cons_append_of_not_prefix_suffix {b : Bool} {w : List Bool} (hw : 2 ≤ w.length)
    (hp : ¬ [b] <+: w) (hs : ¬ [b] <:+ w) : w = (!b) :: (w.tail.dropLast ++ [!b]) := by
  rcases w with _ | ⟨a, t⟩
  · simp at hw
  rcases List.eq_nil_or_concat t with rfl | ⟨L, z, rfl⟩
  · simp at hw
  simp only [List.concat_eq_append] at hp hs ⊢
  have ha : a ≠ b := fun h => hp (by simp [h])
  have hz : z ≠ b := fun h => hs (by subst h; exact List.suffix_append (a :: L) [z])
  simp only [List.tail_cons, List.dropLast_concat]
  cases a <;> cases b <;> cases z <;> simp_all

/-- The length profile `1, n, …, n` with `2^(n-2) + 1` words of length `n`. -/
def sharpProfile (n : ℕ) : List ℕ := 1 :: List.replicate (2 ^ (n - 2) + 1) n

theorem kraftSum_sharpProfile {n : ℕ} (hn : 2 ≤ n) :
    kraftSum (sharpProfile n) = 3 / 4 + (1 / 2 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [sharpProfile, kraftSum_cons, kraftSum_replicate, Nat.add_sub_cancel]
  push_cast
  have h : (2 : ℚ) ^ m * (1 / 2) ^ (m + 2) = 1 / 4 := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  linear_combination h

/-- **No fix-free code for the sharp profile.** -/
theorem not_realizable_sharpProfile {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = sharpProfile n := by
  classical
  rintro ⟨C, hC, hmap⟩
  obtain ⟨c, rest, rfl, hc, hrest⟩ := List.map_eq_cons_iff.1 hmap
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hc
  have hlen : ∀ w ∈ rest, w.length = n :=
    fun w hw => (List.eq_replicate_iff.1 hrest).2 w.length (List.mem_map_of_mem hw)
  have hcard : rest.length = 2 ^ (n - 2) + 1 := by
    simpa using congrArg List.length hrest
  have hnd : rest.Nodup := (List.nodup_cons.1 hC.1).2
  have hsh : ∀ w ∈ rest, w = (!b) :: (w.tail.dropLast ++ [!b]) := by
    intro w hw
    have hne : [b] ≠ w := by
      intro h
      have := hlen w hw
      rw [← h] at this
      simp at this
      omega
    obtain ⟨h1, h2⟩ := hC.2 [b] List.mem_cons_self w (List.mem_cons_of_mem _ hw) hne
    exact eq_cons_append_of_not_prefix_suffix (by rw [hlen w hw]; exact hn) h1 h2
  have hinj : Set.InjOn (fun w : List Bool => w.tail.dropLast) (rest.toFinset : Set (List Bool)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, List.mem_toFinset] at hx hy
    rw [hsh x hx, hsh y hy]
    simp only at hxy
    rw [hxy]
  have hmaps : Set.MapsTo (fun w : List Bool => w.tail.dropLast) (rest.toFinset : Set (List Bool))
      (words (n - 2) : Set (List Bool)) := by
    intro w hw
    simp only [Finset.mem_coe, List.mem_toFinset] at hw
    rw [Finset.mem_coe, mem_words]
    simp [hlen w hw]
    omega
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [List.toFinset_card_of_nodup hnd, hcard, card_words] at this
  omega

/-- The profile `1, n, …, n` with `2^(n-2)` words of length `n`: one word fewer than
    `sharpProfile n`. -/
def boundaryProfile (n : ℕ) : List ℕ := 1 :: List.replicate (2 ^ (n - 2)) n

theorem kraftSum_boundaryProfile {n : ℕ} (hn : 2 ≤ n) :
    kraftSum (boundaryProfile n) = 3 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [boundaryProfile, kraftSum_cons, kraftSum_replicate, Nat.add_sub_cancel]
  push_cast
  have h : (2 : ℚ) ^ m * (1 / 2) ^ (m + 2) = 1 / 4 := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  linear_combination h

/-- **The threshold is attained.**  The profile `boundaryProfile n` (Kraft sum exactly `3/4`) is
    realized by the fix-free code `{0} ∪ {1 m 1 : |m| = n - 2}`. -/
theorem realizable_boundaryProfile {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = boundaryProfile n := by
  classical
  let g : List Bool → List Bool := fun m => true :: (m ++ [true])
  have hg : Function.Injective g := by
    intro m m' h
    simpa [g] using h
  let mid : List (List Bool) := (words (n - 2)).toList.map g
  have hmid : ∀ w ∈ mid, ∃ m : List Bool, m.length = n - 2 ∧ w = g m := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw
    exact ⟨m, mem_words.1 (Finset.mem_toList.1 hm), rfl⟩
  have hlen : ∀ w ∈ mid, w.length = n := by
    intro w hw
    obtain ⟨m, hm, rfl⟩ := hmid w hw
    simp [g, hm]
    omega
  have hnot : ∀ w ∈ mid, ¬ [false] <+: w ∧ ¬ [false] <:+ w := by
    intro w hw
    obtain ⟨m, -, rfl⟩ := hmid w hw
    refine ⟨by simp [g], fun h => ?_⟩
    rw [← List.reverse_prefix] at h
    simp [g] at h
  have hmidnd : mid.Nodup := (Finset.nodup_toList _).map hg
  refine ⟨[false] :: mid, ⟨List.nodup_cons.2 ⟨fun h => (hnot _ h).1 (List.prefix_refl _), hmidnd⟩,
    ?_⟩, ?_⟩
  · intro u hu₀ v hv₀ huv
    rcases List.mem_cons.1 hu₀ with hu | hu <;> rcases List.mem_cons.1 hv₀ with hv | hv
    · exact absurd (hu.trans hv.symm) huv
    · subst hu; exact hnot v hv
    · subst hv
      have h1 := hlen u hu
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := h.length_le; simp at this; omega
      · have := h.length_le; simp at this; omega
    · exact (isFixFree_of_length_eq hmidnd hlen).2 u hu v hv huv
  · simp only [boundaryProfile, List.map_cons, List.length_singleton, List.cons.injEq, true_and]
    rw [List.eq_replicate_iff]
    refine ⟨by simp [mid, card_words], fun l hl => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl
    exact hlen w hw

/-- **`3/4` cannot be raised.**  For every rational `c > 3/4`, the analogue of `Statement` with
    Kraft-sum threshold `c` is false. -/
theorem three_quarters_sharp {c : ℚ} (hc : 3 / 4 < c) :
    ¬ ∀ ls : List ℕ, kraftSum ls ≤ c →
      ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls := by
  intro h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hc) (by norm_num : (1 / 2 : ℚ) < 1)
  have hn2 : (1 / 2 : ℚ) ^ (n + 2) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  apply not_realizable_sharpProfile (n := n + 2) (by omega)
  apply h
  rw [kraftSum_sharpProfile (by omega)]
  linarith

/-! ### One distinct length -/

theorem exists_fixFree_replicate {k n : ℕ} (hk : k ≤ 2 ^ n) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = List.replicate k n := by
  classical
  have hmem : ∀ w ∈ (words n).toList.take k, w.length = n :=
    fun w hw => mem_words.1 (Finset.mem_toList.1 (List.mem_of_mem_take hw))
  refine ⟨(words n).toList.take k,
    isFixFree_of_length_eq ((Finset.nodup_toList _).sublist (List.take_sublist _ _)) hmem, ?_⟩
  rw [List.eq_replicate_iff]
  refine ⟨by simp [card_words, hk], ?_⟩
  intro l hl
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hl
  exact hmem w hw

/-- **One distinct length.**  If all prescribed lengths are equal and the Kraft sum is at most
    `1`, a binary fix-free code with these lengths exists. -/
theorem exists_fixFree_of_forall_eq {ls : List ℕ} {n : ℕ} (hall : ∀ l ∈ ls, l = n)
    (hK : kraftSum ls ≤ 1) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls := by
  have hls : ls = List.replicate ls.length n := List.eq_replicate_iff.2 ⟨rfl, hall⟩
  rw [hls] at hK ⊢
  apply exists_fixFree_replicate
  rw [kraftSum_replicate] at hK
  have h1 : (1 / 2 : ℚ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have : (ls.length : ℚ) ≤ 2 ^ n := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℚ) ≤ 2 ^ n)
    rwa [mul_assoc, h1, mul_one, one_mul] at this
  exact_mod_cast this

/-- `Statement` holds for length lists with a single distinct length. -/
theorem statement_of_forall_eq {ls : List ℕ} {n : ℕ} (hall : ∀ l ∈ ls, l = n)
    (hK : kraftSum ls ≤ 3 / 4) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls :=
  exists_fixFree_of_forall_eq hall (hK.trans (by norm_num))

/-! ### Kraft sum `≤ 1/2` suffices (Ahlswede–Balkenhol–Khachatrian; Yeung, Problem 4.8) -/

/-- **Greedy step.**  A fix-free code whose words have length `≤ L` and which blocks fewer than
    `2^L` words of length `L` extends by a word of length `L`. -/
theorem exists_extend {C : List (List Bool)} {L : ℕ} (hC : IsFixFree C)
    (hle : ∀ c ∈ C, c.length ≤ L)
    (hcount : 2 * (C.map fun c => 2 ^ (L - c.length)).sum < 2 ^ L) :
    ∃ w : List Bool, w.length = L ∧ IsFixFree (w :: C) := by
  classical
  let bad : Finset (List Bool) :=
    C.toFinset.biUnion (fun c => (words (L - c.length)).image (c ++ ·)) ∪
      C.toFinset.biUnion (fun c => (words (L - c.length)).image (· ++ c))
  have hbad : bad.card < (words L).card := by
    calc bad.card
        ≤ (C.toFinset.biUnion (fun c => (words (L - c.length)).image (c ++ ·))).card +
          (C.toFinset.biUnion (fun c => (words (L - c.length)).image (· ++ c))).card :=
          Finset.card_union_le _ _
      _ ≤ ∑ c ∈ C.toFinset, ((words (L - c.length)).image (c ++ ·)).card +
          ∑ c ∈ C.toFinset, ((words (L - c.length)).image (· ++ c)).card :=
          add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ ∑ c ∈ C.toFinset, 2 ^ (L - c.length) + ∑ c ∈ C.toFinset, 2 ^ (L - c.length) := by
          gcongr with c hc <;> exact Finset.card_image_le.trans (card_words _).le
      _ = 2 * (C.map fun c => 2 ^ (L - c.length)).sum := by
          rw [List.sum_toFinset _ hC.1]; ring
      _ < 2 ^ L := hcount
      _ = (words L).card := (card_words L).symm
  obtain ⟨w, hwL, hwbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have hwlen := mem_words.1 hwL
  have hnp : ∀ c ∈ C, ¬ c <+: w := by
    rintro c hc ⟨t, rfl⟩
    apply hwbad
    apply Finset.mem_union_left
    rw [Finset.mem_biUnion]
    refine ⟨c, List.mem_toFinset.2 hc, Finset.mem_image.2 ⟨t, mem_words.2 ?_, rfl⟩⟩
    simp only [List.length_append] at hwlen
    omega
  have hns : ∀ c ∈ C, ¬ c <:+ w := by
    rintro c hc ⟨t, rfl⟩
    apply hwbad
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨c, List.mem_toFinset.2 hc, Finset.mem_image.2 ⟨t, mem_words.2 ?_, rfl⟩⟩
    simp only [List.length_append] at hwlen
    omega
  refine ⟨w, hwlen, List.nodup_cons.2 ⟨fun hw => hnp w hw (List.prefix_refl w), hC.1⟩, ?_⟩
  intro u hu₀ v hv₀ huv
  rcases List.mem_cons.1 hu₀ with hu | hu <;> rcases List.mem_cons.1 hv₀ with hv | hv
  · exact absurd (hu.trans hv.symm) huv
  · subst hu
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h.eq_of_length (le_antisymm h.length_le (hwlen ▸ hle v hv))
      exact hnp v hv (this ▸ List.prefix_refl _)
    · have := h.eq_of_length (le_antisymm h.length_le (hwlen ▸ hle v hv))
      exact hnp v hv (this ▸ List.prefix_refl _)
  · subst hv
    exact ⟨hnp u hu, hns u hu⟩
  · exact hC.2 u hu v hv huv

/-- Kraft sum `≤ 1/2` with a longest length `L` in front bounds the number of blocked words. -/
theorem two_mul_sum_lt {L : ℕ} {rest : List ℕ} (hle : ∀ l ∈ rest, l ≤ L)
    (hK : kraftSum (L :: rest) ≤ 1 / 2) :
    2 * (rest.map fun l => 2 ^ (L - l)).sum < 2 ^ L := by
  have hS : (((rest.map fun l => 2 ^ (L - l)).sum : ℕ) : ℚ) = 2 ^ L * kraftSum rest := by
    rw [kraftSum, ← List.sum_map_mul_left]
    push_cast [List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hle l hl)
    simp only [Function.comp_apply, Nat.add_sub_cancel_left]
    rw [pow_add, mul_comm ((2 : ℚ) ^ l), mul_assoc, ← mul_pow]
    norm_num
  rw [kraftSum_cons] at hK
  have h1 : (2 : ℚ) ^ L * (1 / 2) ^ L = 1 := by rw [← mul_pow]; norm_num
  have h2 : (0 : ℚ) < 2 ^ L := by positivity
  suffices h : (2 * (rest.map fun l => 2 ^ (L - l)).sum : ℕ) < (2 ^ L : ℚ) by exact_mod_cast h
  rw [Nat.cast_mul, hS, Nat.cast_ofNat]
  calc 2 * (2 ^ L * kraftSum rest)
      ≤ 2 * (2 ^ L * (1 / 2 - (1 / 2) ^ L)) := by gcongr; linarith
    _ = 2 ^ L - 2 * (2 ^ L * (1 / 2) ^ L) := by ring
    _ < 2 ^ L := by rw [h1]; linarith

/-- The `1/2` theorem for length lists sorted in decreasing order (greedy construction). -/
theorem exists_fixFree_of_pairwise_ge : ∀ ls : List ℕ, ls.Pairwise (· ≥ ·) →
    kraftSum ls ≤ 1 / 2 → ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls
  | [], _, _ => ⟨[], ⟨List.nodup_nil, by simp⟩, rfl⟩
  | L :: rest, hp, hK => by
    obtain ⟨hge, hp'⟩ := List.pairwise_cons.1 hp
    have hKr : kraftSum rest ≤ 1 / 2 := by
      rw [kraftSum_cons] at hK
      have : (0 : ℚ) ≤ (1 / 2) ^ L := by positivity
      linarith
    obtain ⟨C, hC, hmap⟩ := exists_fixFree_of_pairwise_ge rest hp' hKr
    have hle : ∀ c ∈ C, c.length ≤ L :=
      fun c hc => hge _ (hmap ▸ List.mem_map_of_mem hc)
    have hcount : 2 * (C.map fun c => 2 ^ (L - c.length)).sum < 2 ^ L := by
      have : (C.map fun c => 2 ^ (L - c.length)) = (rest.map fun l => 2 ^ (L - l)) := by
        rw [← hmap, List.map_map]; rfl
      rw [this]
      exact two_mul_sum_lt hge hK
    obtain ⟨w, hw, hwC⟩ := exists_extend hC hle hcount
    exact ⟨w :: C, hwC, by simp [hw, hmap]⟩

/-- **Kraft sum `≤ 1/2` suffices** (Ahlswede–Balkenhol–Khachatrian 1996; Yeung 2008, Ch. 4,
    Problem 8).  Every list of lengths with Kraft sum at most `1/2` is the length list of a
    binary fix-free code. -/
theorem exists_fixFree_of_kraftSum_le_half {ls : List ℕ} (hK : kraftSum ls ≤ 1 / 2) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls := by
  have hperm : (ls.mergeSort fun a b => decide (b ≤ a)).Perm ls := List.mergeSort_perm _ _
  have hsorted : (ls.mergeSort fun a b => decide (b ≤ a)).Pairwise (· ≥ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
      (by intro a b c; simp only [decide_eq_true_eq]; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) ls
    exact this.imp (by simp)
  exact realizable_of_perm hperm
    (exists_fixFree_of_pairwise_ge _ hsorted (kraftSum_perm hperm ▸ hK))

/-- `Statement` holds for length lists with Kraft sum at most `1/2`. -/
theorem statement_of_kraftSum_le_half {ls : List ℕ} (hK : kraftSum ls ≤ 1 / 2) :
    ∃ C : List (List Bool), IsFixFree C ∧ C.map List.length = ls :=
  exists_fixFree_of_kraftSum_le_half hK

end InfoTheory.Known.Certificates.FixFreeCodesThreeQuarters
