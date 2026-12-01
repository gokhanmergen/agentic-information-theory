import InfoTheory.Problems.NormalityBinaryLinearCodes
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.NormalityBinaryLinearCodes`

The frozen statement asks whether every binary linear code `C ≤ 𝔽₂ⁿ` (`n > 0`) with no
identically-zero coordinate is *normal*: some coordinate `i` has
`N⁽ⁱ⁾ = max_x [d(x, C₀⁽ⁱ⁾) + d(x, C₁⁽ⁱ⁾)] ≤ 2R + 1`, where `R` is the covering radius
(Graham–Sloane 1985; Sloane 1987, Problem 4).

## Certified (about exactly these objects)
* **The definitions mean what they say.**
  - `distToSet_eq_top_iff`, `exists_distToSet_eq`: `d(x, S) = ⊤` exactly when `S = ∅`
    (the convention `d(x, ∅) = ∞`), and otherwise the infimum is attained by a word of `S`.
  - `coveringRadius_spec`, `coveringRadius_eq_iSup`: `R` covers every word and some word is at
    distance `≥ R` from all codewords, so `R = max_x d(x, C)` is a genuine max-min.
  - `isNormal_iff`: `IsNormal C` holds iff some coordinate `i` has, for every `x`, codewords
    `c₀, c₁ ∈ C` with `c₀ i = 0`, `c₁ i = 1` and `d(x, c₀) + d(x, c₁) ≤ 2R + 1`.
* **The threshold `2R + 1` is tight.**
  - `two_mul_coveringRadius_le_normAt`: `2R ≤ N⁽ⁱ⁾` at every coordinate of every code
    (Graham–Sloane 1985, Theorem 1).
  - `normAt_repetitionCode`, `coveringRadius_repetitionCode`: for the repetition code of
    length `n > 0`, `N⁽ⁱ⁾ = n` at every `i` and `R = ⌊n/2⌋`; for odd `n`, `N⁽ⁱ⁾ = 2R + 1`
    exactly (`normAt_repetitionCode_odd`).
* **Hypotheses and degenerate cases.**
  - `repetitionCode_hyp`, `isNormal_repetitionCode`: the hypotheses are satisfiable for every
    `n > 0` (repetition code), and the repetition code is normal with every coordinate
    acceptable.
  - `not_isNormal_bot`: the zero code `{0}` is not normal (`C₁⁽ⁱ⁾ = ∅` for every `i`), so the
    hypothesis excluding identically-zero coordinates cannot simply be dropped;
    `not_isNormal_of_length_zero`: nor can `0 < n`.
  - `isNormal_of_isNormal_puncture` (Graham–Sloane 1985, Theorem 5(i)): if coordinate `j` of
    `C` is identically zero and the code punctured at `j` is normal, then `C` is normal.
  - `statement_iff`: hence `Statement` is equivalent to "every nonzero binary linear code is
    normal"; the hypotheses exclude exactly the zero code (and length `0`), nothing more.
* **Proved special cases of `Statement`.**
  - `normAt_le_length` (Graham–Sloane 1985, Theorem 10): if no coordinate of `C` is
    identically zero then `N⁽ⁱ⁾ ≤ n` at every `i` (averaging over the codewords).
    Hence `two_mul_coveringRadius_le_length`: `2R ≤ n`.
  - `isNormal_of_length_le`: if moreover `n ≤ 2R + 1`, then `C` is normal (given their known
    covering radius, this covers the simplex codes: Graham–Sloane Theorem 13).
  - `isNormal_of_coveringRadius_le_one`: every such code with `R ≤ 1` is normal (a special case
    of the known results for `R ≤ 3`).
  - `isNormal_of_finrank_eq_one`: every such code of dimension `1` is normal (it is the
    repetition code).
  - `statement_of_length_le_five`: `Statement` holds for all lengths `n ≤ 5`.

## Not certified
* Normality for `R = 2` (Cohen–Lobstein–Sloane 1986, Theorem 22) or `R = 3` (Hou 1990), for
  `d ≥ 2R - 1` (Hou 1991), for dimension `2 ≤ k ≤ 5` (Graham–Sloane 1985; Kilby–Sloane 1987),
  and for lengths `6 ≤ n ≤ 18` or codimension `≤ 10` (Graham–Sloane 1985 up to `n = 8`,
  Kilby–Sloane 1987, Janwa–Mattson 1999, Baicheva 2011; partly computer-assisted).
* The amalgamated direct sum construction itself, and the existence of abnormal nonlinear codes
  (the definitions here are stated for linear codes only).
-/

namespace InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes

variable {n : ℕ}

/-! ### Hamming distance and weight on `𝔽₂ⁿ` -/

theorem hammingDistVec_eq_hammingDist (x y : Fin n → ZMod 2) :
    hammingDistVec x y = hammingDist x y := rfl

theorem dist_comm (x y : Fin n → ZMod 2) : hammingDistVec x y = hammingDistVec y x :=
  hammingDist_comm x y

theorem dist_triangle (x y z : Fin n → ZMod 2) :
    hammingDistVec x z ≤ hammingDistVec x y + hammingDistVec y z :=
  hammingDist_triangle x y z

theorem dist_self (x : Fin n → ZMod 2) : hammingDistVec x x = 0 := hammingDist_self x

theorem dist_le_length (x y : Fin n → ZMod 2) : hammingDistVec x y ≤ n := by
  rw [hammingDistVec_eq_hammingDist]
  exact hammingDist_le_card_fintype.trans (by simp)

/-- Hamming weight: the number of nonzero coordinates. -/
def weight (w : Fin n → ZMod 2) : ℕ := (Finset.univ.filter fun k => w k ≠ 0).card

theorem dist_self_add (x w : Fin n → ZMod 2) : hammingDistVec x (x + w) = weight w := by
  unfold hammingDistVec weight
  congr 1
  apply Finset.filter_congr
  intro k _
  simp

theorem weight_eq_dist_zero (w : Fin n → ZMod 2) : weight w = hammingDistVec 0 w := by
  rw [← dist_self_add 0 w, zero_add]

theorem weight_single (i : Fin n) : weight (Pi.single i (1 : ZMod 2)) = 1 := by
  unfold weight
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk, Pi.single_apply]

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a h; decide

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem add_add_cancel (c v : Fin n → ZMod 2) : c + v + v = c := by
  funext j
  simp only [Pi.add_apply]
  generalize c j = a
  generalize v j = b
  revert a b
  decide

/-- Two words at distance `≤ 1` that differ at `i` agree everywhere else. -/
theorem eq_of_dist_le_one_of_ne {u v : Fin n → ZMod 2} {i : Fin n}
    (h : hammingDistVec u v ≤ 1) (hi : u i ≠ v i) {k : Fin n} (hk : k ≠ i) : u k = v k := by
  by_contra hne
  have hsub : ({i, k} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j => u j ≠ v j) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [*]
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (Ne.symm hk)] at this
  unfold hammingDistVec at h
  omega

/-! ### `distToSet` -/

theorem distToSet_le {x : Fin n → ZMod 2} {S : Set (Fin n → ZMod 2)} {c : Fin n → ZMod 2}
    (hc : c ∈ S) : distToSet x S ≤ hammingDistVec x c :=
  iInf₂_le c hc

theorem le_distToSet_iff {x : Fin n → ZMod 2} {S : Set (Fin n → ZMod 2)} {m : ℕ∞} :
    m ≤ distToSet x S ↔ ∀ c ∈ S, m ≤ hammingDistVec x c :=
  le_iInf₂_iff

/-- The convention `d(x, ∅) = ∞`, and nothing else is infinite. -/
theorem distToSet_eq_top_iff {x : Fin n → ZMod 2} {S : Set (Fin n → ZMod 2)} :
    distToSet x S = ⊤ ↔ S = ∅ := by
  simp [distToSet, iInf_eq_top, Set.eq_empty_iff_forall_notMem]

theorem distToSet_empty (x : Fin n → ZMod 2) : distToSet x ∅ = ⊤ :=
  distToSet_eq_top_iff.2 rfl

/-- For a nonempty set the infimum is attained. -/
theorem exists_distToSet_eq {x : Fin n → ZMod 2} {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) :
    ∃ c ∈ S, distToSet x S = hammingDistVec x c := by
  have h := csInf_mem (s := (fun c => (hammingDistVec x c : ℕ∞)) '' S) (hS.image _)
  rw [sInf_image] at h
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.symm⟩

theorem sum_distToSet_le_iff {x : Fin n → ZMod 2} {S T : Set (Fin n → ZMod 2)} {m : ℕ} :
    distToSet x S + distToSet x T ≤ m ↔
      ∃ s ∈ S, ∃ t ∈ T, hammingDistVec x s + hammingDistVec x t ≤ m := by
  constructor
  · intro h
    have hS : S.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hS
      rw [hS, distToSet_empty, top_add] at h
      exact absurd h (by simp)
    have hT : T.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hT
      rw [hT, distToSet_empty, add_top] at h
      exact absurd h (by simp)
    obtain ⟨s, hs, hs'⟩ := exists_distToSet_eq (x := x) hS
    obtain ⟨t, ht, ht'⟩ := exists_distToSet_eq (x := x) hT
    refine ⟨s, hs, t, ht, ?_⟩
    rw [hs', ht'] at h
    exact_mod_cast h
  · rintro ⟨s, hs, t, ht, h⟩
    calc distToSet x S + distToSet x T
        ≤ (hammingDistVec x s : ℕ∞) + hammingDistVec x t :=
          add_le_add (distToSet_le hs) (distToSet_le ht)
      _ ≤ m := by exact_mod_cast h

/-! ### Covering radius -/

theorem coveringRadius_mem (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∀ x, ∃ c ∈ C, hammingDistVec x c ≤ coveringRadius C := by
  have h : ({r : ℕ | ∀ x : Fin n → ZMod 2, ∃ c ∈ C, hammingDistVec x c ≤ r}).Nonempty :=
    ⟨n, fun x => ⟨0, C.zero_mem, dist_le_length x 0⟩⟩
  exact Nat.sInf_mem h

theorem coveringRadius_le_of {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {r : ℕ}
    (h : ∀ x, ∃ c ∈ C, hammingDistVec x c ≤ r) : coveringRadius C ≤ r :=
  Nat.sInf_le h

theorem exists_far (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ∃ x, ∀ c ∈ C, coveringRadius C ≤ hammingDistVec x c := by
  by_cases h0 : coveringRadius C = 0
  · exact ⟨0, fun c _ => by simp [h0]⟩
  · by_contra hne
    push Not at hne
    have : coveringRadius C ≤ coveringRadius C - 1 :=
      coveringRadius_le_of fun x => by
        obtain ⟨c, hc, h⟩ := hne x
        exact ⟨c, hc, by omega⟩
    omega

/-- **`R` is a genuine max-min.**  Every word is within `R` of a codeword, and some word is at
    distance at least `R` from every codeword. -/
theorem coveringRadius_spec (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (∀ x, ∃ c ∈ C, hammingDistVec x c ≤ coveringRadius C) ∧
      ∃ x, ∀ c ∈ C, coveringRadius C ≤ hammingDistVec x c :=
  ⟨coveringRadius_mem C, exists_far C⟩

theorem coveringRadius_eq_of {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {r : ℕ}
    (h₁ : ∀ x, ∃ c ∈ C, hammingDistVec x c ≤ r)
    (h₂ : ∃ x, ∀ c ∈ C, r ≤ hammingDistVec x c) : coveringRadius C = r := by
  refine le_antisymm (coveringRadius_le_of h₁) ?_
  obtain ⟨x, hx⟩ := h₂
  obtain ⟨c, hc, h⟩ := coveringRadius_mem C x
  exact (hx c hc).trans h

/-- `R = max_x d(x, C)`. -/
theorem coveringRadius_eq_iSup (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (coveringRadius C : ℕ∞) = ⨆ x, distToSet x (C : Set (Fin n → ZMod 2)) := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_far C
    refine le_iSup_of_le x (le_distToSet_iff.2 fun c hc => ?_)
    exact_mod_cast hx c hc
  · refine iSup_le fun x => ?_
    obtain ⟨c, hc, h⟩ := coveringRadius_mem C x
    exact (distToSet_le (S := (C : Set (Fin n → ZMod 2))) hc).trans (by exact_mod_cast h)

/-! ### The norm and normality -/

theorem normAt_le_iff {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n} {m : ℕ} :
    normAt C i ≤ m ↔ ∀ x, ∃ c₀ ∈ C, c₀ i = 0 ∧ ∃ c₁ ∈ C, c₁ i = 1 ∧
      hammingDistVec x c₀ + hammingDistVec x c₁ ≤ m := by
  simp only [normAt, iSup_le_iff, sum_distToSet_le_iff, codewordsWith, Set.mem_ofPred_eq,
    and_assoc]

/-- **Normality, unfolded.** -/
theorem isNormal_iff {C : Submodule (ZMod 2) (Fin n → ZMod 2)} :
    IsNormal C ↔ ∃ i : Fin n, ∀ x, ∃ c₀ ∈ C, c₀ i = 0 ∧ ∃ c₁ ∈ C, c₁ i = 1 ∧
      hammingDistVec x c₀ + hammingDistVec x c₁ ≤ 2 * coveringRadius C + 1 := by
  have h : 2 * (coveringRadius C : ℕ∞) + 1 = ((2 * coveringRadius C + 1 : ℕ) : ℕ∞) := by
    push_cast; rfl
  simp only [IsNormal, h, normAt_le_iff]

/-- **`N⁽ⁱ⁾ ≥ 2R`** at every coordinate of every code (Graham–Sloane 1985, Theorem 1(ii)). -/
theorem two_mul_coveringRadius_le_normAt (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) :
    2 * (coveringRadius C : ℕ∞) ≤ normAt C i := by
  obtain ⟨x, hx⟩ := exists_far C
  refine le_iSup_of_le x ?_
  rw [two_mul]
  gcongr <;> exact le_distToSet_iff.2 fun c hc => by exact_mod_cast hx c hc.1

/-- Two codewords with different `i`-th entries give a pair `(c₀, c₁)` as in `isNormal_iff`. -/
theorem pair_of_ne {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n} {y y' : Fin n → ZMod 2}
    (hy : y ∈ C) (hy' : y' ∈ C) (h : y i ≠ y' i) (x : Fin n → ZMod 2) :
    ∃ c₀ ∈ C, c₀ i = 0 ∧ ∃ c₁ ∈ C, c₁ i = 1 ∧
      hammingDistVec x c₀ + hammingDistVec x c₁ = hammingDistVec x y + hammingDistVec x y' := by
  have key : ∀ a b : ZMod 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases key _ _ h with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact ⟨y, hy, h0, y', hy', h1, rfl⟩
  · exact ⟨y', hy', h0, y, hy, h1, add_comm _ _⟩

/-! ### Degenerate case: the zero code -/

theorem normAt_bot (i : Fin n) : normAt (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) i = ⊤ := by
  have hempty : codewordsWith (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) i 1 = ∅ := by
    ext c
    simp only [codewordsWith, Submodule.mem_bot, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl
    simp
  simp [normAt, hempty, distToSet_empty]

/-- **The zero code is not normal**: no `C₁⁽ⁱ⁾` is inhabited, so every `N⁽ⁱ⁾ = ∞`. -/
theorem not_isNormal_bot : ¬ IsNormal (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
  rintro ⟨i, h⟩
  rw [normAt_bot, top_le_iff] at h
  have h' : ((2 * coveringRadius (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) + 1 : ℕ) : ℕ∞) = ⊤ := by
    push_cast; exact h
  exact ENat.natCast_ne_top _ h'

/-- Length `0` is excluded because no code of length `0` has a coordinate at all. -/
theorem not_isNormal_of_length_zero (C : Submodule (ZMod 2) (Fin 0 → ZMod 2)) : ¬ IsNormal C :=
  fun ⟨i, _⟩ => i.elim0

/-! ### The repetition code -/

/-- The all-ones word. -/
def allOnes (n : ℕ) : Fin n → ZMod 2 := fun _ => 1

/-- The repetition code `{0ⁿ, 1ⁿ}`. -/
def repetitionCode (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {allOnes n}

theorem mem_repetitionCode {c : Fin n → ZMod 2} :
    c ∈ repetitionCode n ↔ c = 0 ∨ c = allOnes n := by
  rw [repetitionCode, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases zmod2_cases a with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- The repetition code satisfies the hypotheses of `Statement`. -/
theorem repetitionCode_hyp (n : ℕ) : ∀ i : Fin n, ∃ c ∈ repetitionCode n, c i ≠ 0 :=
  fun _ => ⟨allOnes n, mem_repetitionCode.2 (Or.inr rfl), by simp [allOnes]⟩

theorem dist_zero_add_dist_allOnes (x : Fin n → ZMod 2) :
    hammingDistVec x 0 + hammingDistVec x (allOnes n) = n := by
  unfold hammingDistVec
  have h : (Finset.univ.filter fun j => x j ≠ allOnes n j) =
      Finset.univ.filter fun j => ¬ (x j ≠ (0 : Fin n → ZMod 2) j) := by
    apply Finset.filter_congr
    intro j _
    simp only [allOnes, Pi.zero_apply, ne_eq, not_not]
    generalize x j = a
    revert a
    decide
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The word with ones exactly in the first `m` coordinates. -/
def lowVec (n m : ℕ) : Fin n → ZMod 2 := fun j => if j.val < m then 1 else 0

theorem dist_lowVec_zero (m : ℕ) : hammingDistVec (lowVec n m) 0 = min n m := by
  unfold hammingDistVec lowVec
  rw [← Fin.card_filter_val_lt]
  congr 1
  apply Finset.filter_congr
  intro j _
  split_ifs with h <;> simp [h]

theorem coveringRadius_repetitionCode (n : ℕ) : coveringRadius (repetitionCode n) = n / 2 := by
  apply coveringRadius_eq_of
  · intro x
    have h := dist_zero_add_dist_allOnes x
    by_cases h0 : hammingDistVec x 0 ≤ n / 2
    · exact ⟨0, mem_repetitionCode.2 (Or.inl rfl), h0⟩
    · exact ⟨allOnes n, mem_repetitionCode.2 (Or.inr rfl), by omega⟩
  · refine ⟨lowVec n (n / 2), fun c hc => ?_⟩
    have h0 := dist_lowVec_zero (n := n) (n / 2)
    have h := dist_zero_add_dist_allOnes (lowVec n (n / 2))
    rcases mem_repetitionCode.1 hc with rfl | rfl
    · omega
    · omega

/-- At every coordinate the repetition code has norm exactly `n`. -/
theorem normAt_repetitionCode (i : Fin n) : normAt (repetitionCode n) i = n := by
  apply le_antisymm
  · rw [normAt_le_iff]
    intro x
    exact ⟨0, mem_repetitionCode.2 (Or.inl rfl), rfl, allOnes n,
      mem_repetitionCode.2 (Or.inr rfl), rfl, (dist_zero_add_dist_allOnes x).le⟩
  · refine le_iSup_of_le 0 (le_add_left (le_distToSet_iff.2 fun c hc => ?_))
    obtain ⟨hc, hci⟩ := hc
    rcases mem_repetitionCode.1 hc with rfl | rfl
    · simp at hci
    · have h := dist_zero_add_dist_allOnes (0 : Fin n → ZMod 2)
      rw [dist_self, zero_add] at h
      rw [h]

/-- For odd `n` the repetition code has `N⁽ⁱ⁾ = 2R + 1` at every coordinate: normality can hold
    with equality. -/
theorem normAt_repetitionCode_odd (m : ℕ) (i : Fin (2 * m + 1)) :
    normAt (repetitionCode (2 * m + 1)) i =
      2 * (coveringRadius (repetitionCode (2 * m + 1)) : ℕ∞) + 1 := by
  rw [normAt_repetitionCode, coveringRadius_repetitionCode]
  have : (2 * m + 1) / 2 = m := by omega
  rw [this]
  push_cast
  rfl

/-- The repetition code is normal, and every coordinate is acceptable. -/
theorem isNormal_repetitionCode_at (i : Fin n) :
    normAt (repetitionCode n) i ≤ 2 * (coveringRadius (repetitionCode n) : ℕ∞) + 1 := by
  rw [normAt_repetitionCode, coveringRadius_repetitionCode]
  have : n ≤ 2 * (n / 2) + 1 := by omega
  exact_mod_cast this

theorem isNormal_repetitionCode (hn : 0 < n) : IsNormal (repetitionCode n) :=
  ⟨⟨0, hn⟩, isNormal_repetitionCode_at _⟩

/-! ### Graham–Sloane Theorem 10: `N⁽ⁱ⁾ ≤ n` -/

open Classical in
/-- If `w ∈ C` has `w j = 1`, then `c ↦ c + w` swaps the codewords with `c j = a` and those
    with `c j ≠ a`; so the two classes have equal size. -/
theorem card_filter_eq_card_filter_not {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {j : Fin n}
    {w : Fin n → ZMod 2} (hw : w ∈ C) (hwj : w j = 1) (a : ZMod 2) :
    ((Finset.univ.filter (· ∈ C)).filter fun c => c j = a).card =
      ((Finset.univ.filter (· ∈ C)).filter fun c => ¬ c j = a).card := by
  have h1 : ∀ b : ZMod 2, b = a → ¬ b + 1 = a := by revert a; decide
  have h2 : ∀ b : ZMod 2, ¬ b = a → b + 1 = a := by revert a; decide
  apply Finset.card_nbij' (· + w) (· + w)
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨C.add_mem hc.1 hw, by simpa [hwj] using h1 _ hc.2⟩
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨C.add_mem hc.1 hw, by simpa [hwj] using h2 _ hc.2⟩
  · intro c _
    exact add_add_cancel c w
  · intro c _
    exact add_add_cancel c w

open Classical in
/-- **Graham–Sloane 1985, Theorem 10.**  If no coordinate of `C` is identically zero, then
    `N⁽ⁱ⁾ ≤ n` at every coordinate `i`.  Proof: each coordinate disagrees with `x` on exactly
    half of the codewords, so `∑_{c ∈ C} d(x, c) = n |C| / 2`; pairing `c ∈ C₀⁽ⁱ⁾` with
    `c + w ∈ C₁⁽ⁱ⁾` (`w ∈ C`, `w i = 1`), some pair has `d(x, c) + d(x, c + w) ≤ n`. -/
theorem normAt_le_length {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0) (i : Fin n) : normAt C i ≤ n := by
  rw [normAt_le_iff]
  intro x
  set S : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ C) with hS
  have hhalf : ∀ (j : Fin n) (a : ZMod 2),
      2 * (S.filter fun c => ¬ c j = a).card = S.card := by
    intro j a
    obtain ⟨w, hw, hwj⟩ := hC j
    have h := card_filter_eq_card_filter_not hw (zmod2_eq_one_of_ne_zero hwj) a
    have h' := Finset.card_filter_add_card_filter_not (s := S) (fun c => c j = a)
    rw [hS] at h' ⊢
    omega
  -- `∑_{c ∈ S} d(x, c) = n · |S₀|`
  have hsum : 2 * ∑ c ∈ S, hammingDistVec x c = 2 * (n * (S.filter fun c => c i = 0).card) := by
    have hd : ∀ c, hammingDistVec x c = ∑ j : Fin n, if ¬ c j = x j then 1 else 0 := by
      intro c
      unfold hammingDistVec
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ => by simp [eq_comm]
    simp_rw [hd]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [← Finset.card_filter]
    simp_rw [hhalf]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← hhalf i 1]
    have : (S.filter fun c => ¬ c i = 1) = S.filter fun c => c i = 0 := by
      apply Finset.filter_congr
      intro c _
      generalize c i = b
      revert b
      decide
    rw [this]
    ring
  obtain ⟨w, hw, hwi⟩ := hC i
  have hwi1 := zmod2_eq_one_of_ne_zero hwi
  have hpair : ∑ c ∈ S.filter (fun c => c i = 0),
      (hammingDistVec x c + hammingDistVec x (c + w)) = ∑ c ∈ S, hammingDistVec x c := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not S (fun c => c i = 0)]
    congr 1
    apply Finset.sum_nbij' (· + w) (· + w)
    · intro c hc
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨C.add_mem hc.1 hw, ?_⟩
      simp [hc.2, hwi1]
    · intro c hc
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨C.add_mem hc.1 hw, ?_⟩
      have := hc.2
      simp only [Pi.add_apply, hwi1]
      generalize c i = b at this ⊢
      revert b
      decide
    · intro c _
      exact add_add_cancel c w
    · intro c _
      exact add_add_cancel c w
    · intro c _
      rfl
  have hne : (S.filter fun c => c i = 0).Nonempty :=
    ⟨0, by simp [hS, C.zero_mem]⟩
  have hle' : ∑ c ∈ S.filter (fun c => c i = 0),
      (hammingDistVec x c + hammingDistVec x (c + w)) ≤ ∑ _c ∈ S.filter (fun c => c i = 0), n := by
    rw [hpair, Finset.sum_const, smul_eq_mul]
    linarith
  obtain ⟨c, hc, hle⟩ := Finset.exists_le_of_sum_le hne hle'
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact ⟨c, hc.1, hc.2, c + w, C.add_mem hc.1 hw, by simp [hc.2, hwi1], hle⟩

/-- **`2R ≤ n`** for every code without an identically-zero coordinate. -/
theorem two_mul_coveringRadius_le_length {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hn : 0 < n) (hC : ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0) : 2 * coveringRadius C ≤ n := by
  have h := (two_mul_coveringRadius_le_normAt C ⟨0, hn⟩).trans (normAt_le_length hC ⟨0, hn⟩)
  exact_mod_cast h

/-- **Codes with `n ≤ 2R + 1` are normal** (every coordinate is acceptable). -/
theorem isNormal_of_length_le {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hn : 0 < n)
    (hC : ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0) (hR : n ≤ 2 * coveringRadius C + 1) : IsNormal C :=
  ⟨⟨0, hn⟩, (normAt_le_length hC _).trans (by exact_mod_cast hR)⟩

/-! ### Codes with covering radius at most one -/

/-- Covering radius `0`: `C = 𝔽₂ⁿ`, and every coordinate is acceptable (pair `x` with
    `x + eᵢ`). -/
theorem isNormal_of_coveringRadius_eq_zero {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hn : 0 < n) (hR : coveringRadius C = 0) : IsNormal C := by
  have hall : ∀ x, x ∈ C := by
    intro x
    obtain ⟨c, hc, h⟩ := coveringRadius_mem C x
    rw [hR, Nat.le_zero, hammingDistVec_eq_hammingDist, hammingDist_eq_zero] at h
    exact h ▸ hc
  refine isNormal_iff.2 ⟨⟨0, hn⟩, fun x => ?_⟩
  set i : Fin n := ⟨0, hn⟩
  obtain ⟨c₀, hc₀, h0, c₁, hc₁, h1, heq⟩ :=
    pair_of_ne (i := i) (hall x) (hall (x + Pi.single i 1)) (by simp) x
  refine ⟨c₀, hc₀, h0, c₁, hc₁, h1, ?_⟩
  rw [heq, dist_self, dist_self_add, weight_single, hR]

/-- A code with `R ≤ 1` and no identically-zero coordinate has a codeword `w` of weight at most
    `3` and a coordinate `i` with `w i = 1`. -/
theorem exists_low_weight {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hn : 0 < n)
    (hC : ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0) (hR : coveringRadius C ≤ 1) :
    ∃ i : Fin n, ∃ w ∈ C, w i = 1 ∧ weight w ≤ 3 := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨y, hy, hxy⟩ := coveringRadius_mem C (lowVec n 2)
    have h2 : hammingDistVec (lowVec n 2) 0 = 2 := by
      rw [dist_lowVec_zero]; omega
    have hy0 : y ≠ 0 := by
      rintro rfl
      omega
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
    refine ⟨i, y, hy, zmod2_eq_one_of_ne_zero hi, ?_⟩
    have ht := dist_triangle 0 (lowVec n 2) y
    rw [dist_comm 0 (lowVec n 2), h2] at ht
    rw [weight_eq_dist_zero]
    omega
  · obtain ⟨w, hw, hwi⟩ := hC ⟨0, hn⟩
    refine ⟨⟨0, hn⟩, w, hw, zmod2_eq_one_of_ne_zero hwi, ?_⟩
    rw [weight_eq_dist_zero]
    have := dist_le_length 0 w
    omega

/-- **Covering radius `≤ 1` implies normal.**  If `w ∈ C` has `w i = 1` and weight `≤ 3`, then
    `i` is acceptable: for `x`, take `y ∈ C` with `d(x, y) ≤ 1`; if `y` differs from `x` at `i`,
    pair `y` with `y + w`; otherwise cover `x + eᵢ` by `y'` and pair `y` with `y'`, unless
    `y' = x`, in which case pair `x` with `x + w`. -/
theorem isNormal_of_coveringRadius_le_one {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hn : 0 < n) (hC : ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0) (hR : coveringRadius C ≤ 1) :
    IsNormal C := by
  rcases Nat.eq_zero_or_pos (coveringRadius C) with h0 | hpos
  · exact isNormal_of_coveringRadius_eq_zero hn h0
  have hR1 : coveringRadius C = 1 := by omega
  obtain ⟨i, w, hw, hwi, hw3⟩ := exists_low_weight hn hC hR
  refine isNormal_iff.2 ⟨i, fun x => ?_⟩
  rw [hR1]
  obtain ⟨y, hy, hxy⟩ := coveringRadius_mem C x
  rw [hR1] at hxy
  by_cases hyi : x i = y i
  · -- cover `z = x + eᵢ`
    set z := x + Pi.single i (1 : ZMod 2) with hz
    obtain ⟨y', hy', hzy'⟩ := coveringRadius_mem C z
    rw [hR1] at hzy'
    have hxz : hammingDistVec x z = 1 := by rw [hz, dist_self_add, weight_single]
    by_cases hyy' : y i = y' i
    · -- then `y' = x`, so `x ∈ C`
      have hzi : z i ≠ y' i := by
        rw [← hyy', ← hyi, hz]
        simp
      have hy'x : y' = x := by
        funext k
        by_cases hk : k = i
        · subst hk; rw [← hyy', ← hyi]
        · rw [← eq_of_dist_le_one_of_ne hzy' hzi hk, hz]
          simp [hk]
      subst hy'x
      obtain ⟨c₀, hc₀, h0, c₁, hc₁, h1, heq⟩ :=
        pair_of_ne (i := i) hy' (C.add_mem hy' hw) (by simp [hwi]) y'
      refine ⟨c₀, hc₀, h0, c₁, hc₁, h1, ?_⟩
      rw [heq, dist_self, dist_self_add]
      omega
    · obtain ⟨c₀, hc₀, h0, c₁, hc₁, h1, heq⟩ := pair_of_ne hy hy' hyy' x
      refine ⟨c₀, hc₀, h0, c₁, hc₁, h1, ?_⟩
      have := dist_triangle x z y'
      omega
  · -- `y` differs from `x` exactly at `i`
    obtain ⟨c₀, hc₀, h0, c₁, hc₁, h1, heq⟩ :=
      pair_of_ne (i := i) hy (C.add_mem hy hw) (by simp [hwi]) x
    refine ⟨c₀, hc₀, h0, c₁, hc₁, h1, ?_⟩
    have hsub : (Finset.univ.filter fun k => x k ≠ (y + w) k) ⊆
        (Finset.univ.filter fun k => w k ≠ 0).erase i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
      by_cases hki : k = i
      · subst hki
        exfalso
        apply hk
        simp only [Pi.add_apply, hwi]
        generalize x k = a at hyi ⊢
        generalize y k = b at hyi ⊢
        revert a b
        decide
      · refine ⟨hki, fun hwk => hk ?_⟩
        simp [hwk, eq_of_dist_le_one_of_ne hxy hyi hki]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp [hwi])] at hcard
    have : hammingDistVec x (y + w) ≤ 2 := by
      unfold hammingDistVec
      unfold weight at hw3
      omega
    omega

/-! ### Dimension one -/

/-- A one-dimensional code with no identically-zero coordinate is the repetition code. -/
theorem eq_repetitionCode_of_finrank_eq_one {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0) (hk : Module.finrank (ZMod 2) C = 1) :
    C = repetitionCode n := by
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 hk
  have hmem : ∀ c ∈ C, ∃ a : ZMod 2, c = a • (v : Fin n → ZMod 2) := by
    intro c hc
    obtain ⟨a, ha⟩ := hv ⟨c, hc⟩
    exact ⟨a, by rw [← Submodule.coe_smul, ha]⟩
  have hv1 : (v : Fin n → ZMod 2) = allOnes n := by
    funext j
    obtain ⟨c, hc, hcj⟩ := hC j
    obtain ⟨a, rfl⟩ := hmem c hc
    apply zmod2_eq_one_of_ne_zero
    intro h
    apply hcj
    simp [h]
  ext c
  rw [mem_repetitionCode]
  constructor
  · intro hc
    obtain ⟨a, rfl⟩ := hmem c hc
    rw [hv1]
    rcases zmod2_cases a with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact C.zero_mem
    · rw [← hv1]; exact v.2

/-- **Dimension one** (Graham–Sloane 1985, Theorem 11): every one-dimensional code with no
    identically-zero coordinate is normal. -/
theorem isNormal_of_finrank_eq_one {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hn : 0 < n)
    (hC : ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0) (hk : Module.finrank (ZMod 2) C = 1) : IsNormal C := by
  rw [eq_repetitionCode_of_finrank_eq_one hC hk]
  exact isNormal_repetitionCode hn

/-! ### Identically-zero coordinates (Graham–Sloane 1985, Theorem 5) -/

/-- Puncturing coordinate `j`: delete the `j`-th entry. -/
def puncture {m : ℕ} (j : Fin (m + 1)) : (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun v := fun k => v (j.succAbove k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem puncture_apply {m : ℕ} (j : Fin (m + 1)) (v : Fin (m + 1) → ZMod 2) (k : Fin m) :
    puncture j v k = v (j.succAbove k) := rfl

theorem dist_eq_puncture {m : ℕ} (j : Fin (m + 1)) (x y : Fin (m + 1) → ZMod 2) :
    hammingDistVec x y =
      (if x j ≠ y j then 1 else 0) + hammingDistVec (puncture j x) (puncture j y) := by
  unfold hammingDistVec
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j]
  rfl

theorem le_coveringRadius_of {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {r : ℕ}
    {x : Fin n → ZMod 2} (hx : ∀ c ∈ C, r ≤ hammingDistVec x c) : r ≤ coveringRadius C := by
  obtain ⟨c, hc, h⟩ := coveringRadius_mem C x
  exact (hx c hc).trans h

/-- **Appending a zero coordinate preserves normality** (Graham–Sloane 1985, Theorem 5(i)).
    If coordinate `j` of `C` is identically zero and the punctured code is normal, so is `C`:
    puncturing lowers `R` by one and every `d(x, c)` by at most one. -/
theorem isNormal_of_isNormal_puncture {m : ℕ} {C : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2)}
    {j : Fin (m + 1)} (hj : ∀ c ∈ C, c j = 0) (h : IsNormal (C.map (puncture j))) :
    IsNormal C := by
  set C' := C.map (puncture j)
  -- `R(C) ≥ R(C') + 1`
  have hR : coveringRadius C' + 1 ≤ coveringRadius C := by
    obtain ⟨x', hx'⟩ := exists_far C'
    refine le_coveringRadius_of (x := Fin.insertNth j 1 x') fun c hc => ?_
    have hpc : puncture j c ∈ C' := Submodule.mem_map_of_mem hc
    have hpx : puncture j (Fin.insertNth j 1 x') = x' := by
      funext k; simp [puncture_apply]
    have h1 : (if (1 : ZMod 2) ≠ 0 then 1 else 0 : ℕ) = 1 := by decide
    rw [dist_eq_puncture j, hpx, Fin.insertNth_apply_same, hj c hc, h1]
    have := hx' _ hpc
    omega
  obtain ⟨i, hi⟩ := isNormal_iff.1 h
  refine isNormal_iff.2 ⟨j.succAbove i, fun x => ?_⟩
  obtain ⟨c₀', hc₀', h0, c₁', hc₁', h1, hsum⟩ := hi (puncture j x)
  obtain ⟨c₀, hc₀, rfl⟩ := Submodule.mem_map.1 hc₀'
  obtain ⟨c₁, hc₁, rfl⟩ := Submodule.mem_map.1 hc₁'
  refine ⟨c₀, hc₀, h0, c₁, hc₁, h1, ?_⟩
  rw [dist_eq_puncture j x c₀, dist_eq_puncture j x c₁]
  have e0 : (if x j ≠ c₀ j then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have e1 : (if x j ≠ c₁ j then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- **The hypothesis excludes exactly the zero code.**  `Statement` is equivalent to: every
    nonzero binary linear code is normal.  (A nonzero code has positive length; delete its
    identically-zero coordinates one at a time and use
    `isNormal_of_isNormal_puncture`.) -/
theorem statement_iff :
    Statement ↔ ∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)), C ≠ ⊥ → IsNormal C := by
  constructor
  · intro hS n
    induction n with
    | zero =>
      intro C hC
      exact absurd (Submodule.eq_bot_of_subsingleton) hC
    | succ m ih =>
      intro C hC
      by_cases hz : ∀ i : Fin (m + 1), ∃ c ∈ C, c i ≠ 0
      · exact hS (m + 1) C (Nat.succ_pos m) hz
      · push Not at hz
        obtain ⟨j, hj⟩ := hz
        apply isNormal_of_isNormal_puncture hj
        apply ih
        obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
        intro hbot
        apply hc0
        have hpc : puncture j c = 0 := by
          have : puncture j c ∈ C.map (puncture j) := Submodule.mem_map_of_mem hc
          rwa [hbot, Submodule.mem_bot] at this
        funext k
        by_cases hk : k = j
        · subst hk; exact hj c hc
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
          exact congrFun hpc l
  · intro h n C _ hC
    obtain ⟨c, hc, hc0⟩ := hC ⟨0, by omega⟩
    refine h n C fun hbot => hc0 ?_
    rw [hbot, Submodule.mem_bot] at hc
    simp [hc]

/-! ### All lengths up to five -/

/-- **`Statement` holds for every length `n ≤ 5`.**  Either `R ≤ 1`, or `R ≥ 2` and then
    `n ≤ 5 ≤ 2R + 1`. -/
theorem statement_of_length_le_five {n : ℕ} (hn5 : n ≤ 5)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hn : 0 < n)
    (hC : ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0) : IsNormal C := by
  by_cases hR : coveringRadius C ≤ 1
  · exact isNormal_of_coveringRadius_le_one hn hC hR
  · exact isNormal_of_length_le hn hC (by omega)

end InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
