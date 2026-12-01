import InfoTheory.Problems.OrbitalCodesCapacity
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.OrbitalCodesCapacity`

The frozen statement asks whether, on every binary symmetric channel `BSC(p)` with
`0 < p < 1/2`, every rate `R < 1 - h(p)` is achieved by *`1`-orbital* codes: codes of the form
`orbitCode v G = {v ∘ σ | σ ∈ G}`, the orbit of one word `v ∈ {0,1}ⁿ` under a group `G ≤ Sₙ`
of coordinate permutations (Ahlswede, Cover–Gopinath 1987, §3.11, question 1).

## Certified (about exactly these objects)
* `codeAvgError_nonneg`, `codeAvgError_le_one`, `codeMinError_nonneg`, `codeMinError_le_one`,
  `codeMinError_le`, `le_codeMinError`, `exists_decoder_eq_codeMinError` — **the error
  functional is not junk.**  Every decoder's average error lies in `[0, 1]`, and
  `codeMinError` is attained by some decoder, so it is a genuine minimum in `[0, 1]`.
* `mem_orbitCode`, `self_mem_orbitCode`, `comp_mem_orbitCode`, `orbitCode_nonempty`,
  `one_le_card_orbitCode` — orbit codes contain `v`, are closed under the action of `G`, and
  are never empty (so the factor `1 / |C|` in the error is never `1 / 0`).
* `orbitCode_bot`, `card_orbitCode_bot`, `codeMinError_singleton`, `codeMinError_orbitCode_bot` —
  the trivial group gives the one-word code `{v}`, with error `0`.
* `one_sub_binaryEntropy_pos` — the hypotheses are satisfiable: `1 - h(p) > 0` for
  `0 < p < 1/2`, so positive rates are in range.
* `statement_conclusion_of_nonpos` — the conclusion holds trivially for every rate `R ≤ 0`
  (one-word codes); the content of `Statement` lies in `0 < R < 1 - h(p)`.
* `trivial_without_length_bound` — without the clause `N ≤ n` the statement would be
  trivially true (take `n = 0`); this is why `Statement` quantifies over `N`.
* `weight_comp_perm`, `mem_orbitCode_top_iff`, `card_orbitCode_top` — **the full symmetric
  group** (`G = ⊤`) gives the constant-weight class: `w ∈ orbitCode v ⊤` iff `w` has the same
  Hamming weight as `v`, and `|orbitCode v ⊤| = (n choose weight v)` (Slepian's permutation
  modulation code).
* `hammingDist_comp_perm`, `distance_profile_eq` — **orbit codes are distance-invariant**:
  for every codeword `c` and every `k`, the number of codewords at Hamming distance `k` from
  `c` is the same as from `v`.
* `hammingDist_comp_swap`, `exists_pair_dist_two_top` — a transposition of two coordinates on
  which `v` differs moves `v` by Hamming distance exactly `2`; in particular the constant-weight
  class has minimum distance `2` when `0 < weight v < n`.
* `even_hammingDist_of_weight_eq`, `even_hammingDist_orbitCode` — all distances inside an
  orbit code are even (its words share one weight), so the minimum distance is `2` or `≥ 4`.
* `exists_swap_of_hammingDist_eq_two` — conversely, a permutation that moves `v` by distance `2`
  acts on `v` like such a transposition (permutations preserve the weight).
* `sum_eq_coord_eq`, `errAt_add_errAt_swap_ge` — two words that differ by swapping two
  unequal coordinates cannot both be decoded well: for every decoder the two error
  probabilities sum to at least `2p(1-p)`.
* `codeMinError_orbitCode_ge`, `codeMinError_ge_of_dist_two`, `codeMinError_ge_of_swap_mem`,
  `codeMinError_orbitCode_top_ge` — **orbit codes of minimum distance `2` are bad.**  If two
  codewords of `orbitCode v G` are at Hamming distance `2` (for instance if `G` contains a
  transposition of two coordinates on which `v` differs, e.g. `G = ⊤` with
  `0 < weight v < n`), then `codeMinError ≥ p(1-p)` at every length.  The proof averages the
  pair bound over the group and uses orbit–stabilizer counting.
* `not_witness_of_dist_two`, `not_witness_of_swap_mem` — consequently, for an error target
  `ε < p(1-p)`, every witness `(v, G)` of `Statement` has minimum distance at least `3` (hence
  `4`, since all codewords have the same weight).

## Not certified
* Any positive-rate `1`-orbital code with small error.  For example, doubling each bit of a
  binary linear code into the pair `(b, 1-b)` turns the code into the orbit of `(0,1,…,0,1)`
  under a group of commuting disjoint transpositions.  With Elias's theorem that linear codes
  achieve BSC capacity, this gives every rate below `(1 - h(p))/2` (problem page, `[proved]`
  given Elias's theorem).  Neither Elias's theorem nor the construction is formalized here.
* The page's `[sketch]` observations: abelian groups `G` cannot achieve capacity on any
  `BSC(p)`; coordinates lying in bounded-size orbits of `G` lose a fixed fraction of
  capacity; capacity-achieving orbit codes need minimum distance tending to infinity (only
  the distance-2 case is certified here).
* Ahlswede's unpublished claims that list codes with exponentially small list size and the
  rate–distortion function are achievable with `1`-orbital codes.
* The open problem itself, in either direction, and question 2 (`m`-orbital codes).
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.OrbitalCodesCapacity

open InfoTheory InfoTheory.Problems.OrbitalCodesCapacity

/-! ### The error functional -/

section Error

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}

/-- Error probability of the decoder `D` when the codeword `c` is sent over `BSC(p)ⁿ`. -/
noncomputable def errAt (D : (Fin n → Bool) → (Fin n → Bool)) (c : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, if D y ≠ c then ((bsc p hp0 hp1).power n).trans c y else 0

theorem codeAvgError_eq (C : Finset (Fin n → Bool)) (D : (Fin n → Bool) → (Fin n → Bool)) :
    codeAvgError p hp0 hp1 C D = (1 / (C.card : ℝ)) * ∑ c ∈ C, errAt p hp0 hp1 D c := rfl

theorem errAt_nonneg (D : (Fin n → Bool) → (Fin n → Bool)) (c : Fin n → Bool) :
    0 ≤ errAt p hp0 hp1 D c :=
  Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact ((bsc p hp0 hp1).power n).nonneg c y
    · exact le_rfl

theorem errAt_le_one (D : (Fin n → Bool) → (Fin n → Bool)) (c : Fin n → Bool) :
    errAt p hp0 hp1 D c ≤ 1 := by
  calc errAt p hp0 hp1 D c ≤ ∑ y : Fin n → Bool, ((bsc p hp0 hp1).power n).trans c y :=
        Finset.sum_le_sum fun y _ => by
          split_ifs
          · exact le_rfl
          · exact ((bsc p hp0 hp1).power n).nonneg c y
    _ = 1 := ((bsc p hp0 hp1).power n).sum_one c

theorem codeAvgError_nonneg (C : Finset (Fin n → Bool)) (D : (Fin n → Bool) → (Fin n → Bool)) :
    0 ≤ codeAvgError p hp0 hp1 C D := by
  rw [codeAvgError_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => errAt_nonneg p hp0 hp1 D c)

theorem codeAvgError_le_one (C : Finset (Fin n → Bool)) (D : (Fin n → Bool) → (Fin n → Bool)) :
    codeAvgError p hp0 hp1 C D ≤ 1 := by
  rw [codeAvgError_eq]
  rcases Nat.eq_zero_or_pos C.card with h | h
  · simp [h]
  · have hpos : (0 : ℝ) < C.card := by exact_mod_cast h
    have hsum : ∑ c ∈ C, errAt p hp0 hp1 D c ≤ C.card := by
      calc ∑ c ∈ C, errAt p hp0 hp1 D c ≤ ∑ _c ∈ C, (1 : ℝ) :=
            Finset.sum_le_sum fun c _ => errAt_le_one p hp0 hp1 D c
        _ = C.card := by simp
    rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
    exact hsum

theorem bddBelow_range_codeAvgError (C : Finset (Fin n → Bool)) :
    BddBelow (Set.range fun D => codeAvgError p hp0 hp1 C D) :=
  ⟨0, by rintro _ ⟨D, rfl⟩; exact codeAvgError_nonneg p hp0 hp1 C D⟩

/-- `codeMinError` is at most the error of any particular decoder. -/
theorem codeMinError_le (C : Finset (Fin n → Bool)) (D : (Fin n → Bool) → (Fin n → Bool)) :
    codeMinError p hp0 hp1 C ≤ codeAvgError p hp0 hp1 C D :=
  ciInf_le (bddBelow_range_codeAvgError p hp0 hp1 C) D

/-- A lower bound valid for every decoder is a lower bound for `codeMinError`. -/
theorem le_codeMinError (C : Finset (Fin n → Bool)) {a : ℝ}
    (h : ∀ D : (Fin n → Bool) → (Fin n → Bool), a ≤ codeAvgError p hp0 hp1 C D) :
    a ≤ codeMinError p hp0 hp1 C :=
  le_ciInf h

theorem codeMinError_nonneg (C : Finset (Fin n → Bool)) : 0 ≤ codeMinError p hp0 hp1 C :=
  le_codeMinError p hp0 hp1 C fun D => codeAvgError_nonneg p hp0 hp1 C D

theorem codeMinError_le_one (C : Finset (Fin n → Bool)) : codeMinError p hp0 hp1 C ≤ 1 :=
  (codeMinError_le p hp0 hp1 C id).trans (codeAvgError_le_one p hp0 hp1 C id)

/-- **`codeMinError` is a genuine minimum**: some decoder attains it. -/
theorem exists_decoder_eq_codeMinError (C : Finset (Fin n → Bool)) :
    ∃ D : (Fin n → Bool) → (Fin n → Bool), codeAvgError p hp0 hp1 C D = codeMinError p hp0 hp1 C := by
  obtain ⟨D₀, -, hD₀⟩ := Finset.exists_min_image Finset.univ
    (fun D => codeAvgError p hp0 hp1 C D) Finset.univ_nonempty
  exact ⟨D₀, le_antisymm (le_codeMinError p hp0 hp1 C fun D => hD₀ D (Finset.mem_univ D))
    (codeMinError_le p hp0 hp1 C D₀)⟩

/-- A one-word code has minimum error `0`. -/
theorem codeMinError_singleton (c : Fin n → Bool) : codeMinError p hp0 hp1 {c} = 0 := by
  refine le_antisymm ?_ (codeMinError_nonneg p hp0 hp1 _)
  refine (codeMinError_le p hp0 hp1 {c} fun _ => c).trans_eq ?_
  simp [codeAvgError_eq, errAt]

end Error

/-! ### Orbit codes -/

section Orbit

variable {n : ℕ}

theorem mem_orbitCode {v w : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))} :
    w ∈ orbitCode v G ↔ ∃ σ ∈ G, w = v ∘ σ := by
  simp [orbitCode]

theorem self_mem_orbitCode (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))) :
    v ∈ orbitCode v G :=
  mem_orbitCode.2 ⟨1, G.one_mem, by simp⟩

/-- Orbit codes are closed under the action of their group. -/
theorem comp_mem_orbitCode {v c : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    (hc : c ∈ orbitCode v G) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ G) : c ∘ σ ∈ orbitCode v G := by
  obtain ⟨τ, hτ, rfl⟩ := mem_orbitCode.1 hc
  exact mem_orbitCode.2 ⟨τ * σ, G.mul_mem hτ hσ, by rw [Equiv.Perm.coe_mul]; rfl⟩

theorem orbitCode_nonempty (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))) :
    (orbitCode v G).Nonempty :=
  ⟨v, self_mem_orbitCode v G⟩

theorem one_le_card_orbitCode (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))) :
    1 ≤ (orbitCode v G).card :=
  Finset.card_pos.2 (orbitCode_nonempty v G)

/-- The trivial group gives the one-word code `{v}`. -/
theorem orbitCode_bot (v : Fin n → Bool) : orbitCode v ⊥ = {v} := by
  ext w
  rw [mem_orbitCode, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [Subgroup.mem_bot.1 hσ]
    rfl
  · rintro rfl
    exact ⟨1, Subgroup.one_mem _, rfl⟩

theorem card_orbitCode_bot (v : Fin n → Bool) : (orbitCode v ⊥).card = 1 := by
  rw [orbitCode_bot, Finset.card_singleton]

theorem codeMinError_orbitCode_bot (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin n → Bool) :
    codeMinError p hp0 hp1 (orbitCode v ⊥) = 0 := by
  rw [orbitCode_bot, codeMinError_singleton]

end Orbit

/-! ### Satisfiable hypotheses, the trivial range `R ≤ 0`, and the role of `N ≤ n` -/

/-- Positive rates are in range: `1 - h(p) > 0` for `0 < p < 1/2`. -/
theorem one_sub_binaryEntropy_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < 1 - binaryEntropy p := by
  rw [binaryEntropy_eq_binEntropy_div hp0.le (by linarith)]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.binEntropy p < Real.log 2 :=
    Real.binEntropy_lt_log_two.2 (by intro h; norm_num at h; linarith)
  rw [sub_pos, div_lt_one hlog]
  exact hlt

/-- For rates `R ≤ 0` the conclusion of `Statement` holds at every length, with one-word codes. -/
theorem statement_conclusion_of_nonpos (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R ε : ℝ}
    (hR : R ≤ 0) (hε : 0 ≤ ε) (N : ℕ) :
    ∃ (n : ℕ) (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))), N ≤ n ∧
      (2 : ℝ) ^ ((n : ℝ) * R) ≤ ((orbitCode v G).card : ℝ) ∧
      codeMinError p hp0 hp1 (orbitCode v G) ≤ ε := by
  refine ⟨N, fun _ => false, ⊥, le_rfl, ?_, ?_⟩
  · rw [card_orbitCode_bot, Nat.cast_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hR)
  · rw [codeMinError_orbitCode_bot]
    exact hε

/-- **Why `Statement` quantifies over `N`.**  Without the length bound `N ≤ n`, the statement
    would be trivially true: at `n = 0` the one-word code satisfies `2^{0·R} = 1 ≤ 1` and has
    error `0`. -/
theorem trivial_without_length_bound :
    ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (R : ℝ), R < 1 - binaryEntropy p →
      ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n))),
          (2 : ℝ) ^ ((n : ℝ) * R) ≤ ((orbitCode v G).card : ℝ) ∧
          codeMinError p hp0.le (by linarith) (orbitCode v G) ≤ ε := by
  intro p hp0 hp1 R _ ε hε
  refine ⟨0, Fin.elim0, ⊥, ?_, ?_⟩
  · rw [card_orbitCode_bot]
    simp
  · rw [codeMinError_orbitCode_bot]
    exact hε.le

/-! ### The full symmetric group: the constant-weight class -/

section Top

variable {n : ℕ}

/-- Hamming weight of a binary word. -/
def weight (v : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => v i = true).card

theorem weight_comp_perm (v : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    weight (v ∘ σ) = weight v :=
  Finset.card_equiv σ (by simp)

/-- Two words of equal weight differ by a coordinate permutation. -/
theorem exists_perm_of_weight_eq {v w : Fin n → Bool} (h : weight w = weight v) :
    ∃ σ : Equiv.Perm (Fin n), w = v ∘ σ := by
  classical
  have h1 : Fintype.card {i // w i = true} = Fintype.card {i // v i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h
  have h2 : Fintype.card {i // ¬ w i = true} = Fintype.card {i // ¬ v i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  set e1 := Fintype.equivOfCardEq h1
  set e2 := Fintype.equivOfCardEq h2
  refine ⟨Equiv.subtypeCongr e1 e2, ?_⟩
  funext i
  by_cases hi : w i = true
  · have hσ : Equiv.subtypeCongr e1 e2 i = e1 ⟨i, hi⟩ := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_pos (p := fun x => w x = true) hi, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [Function.comp_apply, hσ, hi, (e1 ⟨i, hi⟩).2]
  · have hσ : Equiv.subtypeCongr e1 e2 i = e2 ⟨i, hi⟩ := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_neg (p := fun x => w x = true) hi, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.sumCompl_apply_inr]
    have h3 := (e2 ⟨i, hi⟩).2
    simp only [Bool.not_eq_true] at hi h3
    rw [Function.comp_apply, hσ, hi, h3]

/-- The orbit of `v` under the full symmetric group is the class of words of the same weight. -/
theorem mem_orbitCode_top_iff {v w : Fin n → Bool} :
    w ∈ orbitCode v ⊤ ↔ weight w = weight v := by
  rw [mem_orbitCode]
  constructor
  · rintro ⟨σ, -, rfl⟩
    exact weight_comp_perm v σ
  · intro h
    obtain ⟨σ, hσ⟩ := exists_perm_of_weight_eq h
    exact ⟨σ, Subgroup.mem_top σ, hσ⟩

/-- **The constant-weight class.**  `|orbitCode v ⊤| = (n choose weight v)`. -/
theorem card_orbitCode_top (v : Fin n → Bool) :
    (orbitCode v ⊤).card = n.choose (weight v) := by
  classical
  have hset : orbitCode v ⊤ = Finset.univ.filter fun w => weight w = weight v := by
    ext w
    simp [mem_orbitCode_top_iff]
  have hn : n.choose (weight v) =
      ((Finset.univ : Finset (Fin n)).powersetCard (weight v)).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hset, hn]
  refine Finset.card_nbij' (fun w => Finset.univ.filter fun i => w i = true)
    (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hw⟩
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [weight] using hs.2
  · intro w _
    funext i
    simp
  · intro s _
    ext i
    simp

end Top

/-! ### Distance invariance -/

section Distance

variable {n : ℕ}

theorem hammingDist_comp_perm (x y : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    hammingDist (x ∘ σ) (y ∘ σ) = hammingDist x y :=
  Finset.card_equiv σ (by simp)

/-- **Orbit codes are distance-invariant.**  Every codeword `c` sees the same distance profile
    as the generator `v`: for each `k`, the numbers of codewords at Hamming distance `k` from
    `c` and from `v` coincide. -/
theorem distance_profile_eq {v c : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    (hc : c ∈ orbitCode v G) (k : ℕ) :
    ((orbitCode v G).filter fun c' => hammingDist c c' = k).card =
      ((orbitCode v G).filter fun c' => hammingDist v c' = k).card := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitCode.1 hc
  refine (Finset.card_nbij' (fun c' => c' ∘ σ) (fun c' => c' ∘ ⇑σ⁻¹) ?_ ?_ ?_ ?_).symm
  · intro c' hc'
    simp only [Finset.mem_coe, Finset.mem_filter] at hc' ⊢
    exact ⟨comp_mem_orbitCode hc'.1 hσ, by rw [hammingDist_comp_perm]; exact hc'.2⟩
  · intro c' hc'
    simp only [Finset.mem_coe, Finset.mem_filter] at hc' ⊢
    refine ⟨comp_mem_orbitCode hc'.1 (G.inv_mem hσ), ?_⟩
    rw [← hc'.2, ← hammingDist_comp_perm v (c' ∘ ⇑σ⁻¹) σ]
    congr 1
    funext i
    simp
  · intro c' _
    funext i
    simp
  · intro c' _
    funext i
    simp

/-- Swapping two coordinates on which `v` differs moves `v` by Hamming distance exactly `2`. -/
theorem hammingDist_comp_swap {v : Fin n → Bool} {i j : Fin n} (h : v i ≠ v j) :
    hammingDist v (v ∘ Equiv.swap i j) = 2 := by
  have hij : i ≠ j := fun e => h (e ▸ rfl)
  have hset : (Finset.univ.filter fun k => v k ≠ (v ∘ Equiv.swap i j) k) = {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hne
      obtain ⟨h1, h2⟩ := not_or.1 hne
      exact hk (by rw [Equiv.swap_apply_of_ne_of_ne h1 h2])
    · rintro (rfl | rfl)
      · rw [Equiv.swap_apply_left]; exact h
      · rw [Equiv.swap_apply_right]; exact Ne.symm h
  unfold hammingDist
  rw [hset, Finset.card_pair hij]

/-- A word with `0 < weight v < n` has a `true` coordinate and a `false` coordinate. -/
theorem exists_true_false {v : Fin n → Bool} (h0 : 0 < weight v) (hn : weight v < n) :
    ∃ i j : Fin n, v i = true ∧ v j = false := by
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h0
  have : ∃ j, j ∉ Finset.univ.filter fun i => v i = true := by
    by_contra hall
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.filter fun i => v i = true :=
      fun j _ => not_not.1 (not_exists.1 hall j)
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact absurd hn (not_lt.2 this)
  obtain ⟨j, hj⟩ := this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hi hj
  exact ⟨i, j, hi, hj⟩

/-- **The constant-weight class has minimum distance `2`** when `0 < weight v < n`. -/
theorem exists_pair_dist_two_top {v : Fin n → Bool} (h0 : 0 < weight v) (hn : weight v < n) :
    ∃ c ∈ orbitCode v ⊤, c ≠ v ∧ hammingDist v c = 2 := by
  obtain ⟨i, j, hi, hj⟩ := exists_true_false h0 hn
  have hne : v i ≠ v j := by rw [hi, hj]; decide
  refine ⟨v ∘ Equiv.swap i j, mem_orbitCode.2 ⟨_, Subgroup.mem_top _, rfl⟩, ?_,
    hammingDist_comp_swap hne⟩
  intro e
  have := congrFun e i
  simp only [Function.comp_apply, Equiv.swap_apply_left] at this
  exact hne this.symm

/-- Two binary words of the same weight are at even Hamming distance. -/
theorem even_hammingDist_of_weight_eq {x y : Fin n → Bool} (h : weight x = weight y) :
    Even (hammingDist x y) := by
  classical
  have key : (hammingDist x y : ℤ) = ((weight x : ℤ) - weight y) +
      2 * ((Finset.univ.filter fun k => x k = false ∧ y k = true).card : ℤ) := by
    unfold hammingDist weight
    rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.natCast_card_filter,
      Finset.natCast_card_filter, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases x k <;> cases y k <;> simp
  rw [h, sub_self, zero_add] at key
  have key' : hammingDist x y =
      2 * (Finset.univ.filter fun k => x k = false ∧ y k = true).card := by
    exact_mod_cast key
  exact ⟨_, by rw [key', two_mul]⟩

/-- All Hamming distances inside an orbit code are even (its words share one weight). -/
theorem even_hammingDist_orbitCode {v c c' : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    (hc : c ∈ orbitCode v G) (hc' : c' ∈ orbitCode v G) : Even (hammingDist c c') := by
  obtain ⟨σ, -, rfl⟩ := mem_orbitCode.1 hc
  obtain ⟨τ, -, rfl⟩ := mem_orbitCode.1 hc'
  exact even_hammingDist_of_weight_eq (by rw [weight_comp_perm, weight_comp_perm])

/-- **Distance `2` means a transposition.**  If a coordinate permutation `g` moves `v` by
    Hamming distance `2`, then it acts on `v` like the transposition of two coordinates on which
    `v` differs (a permutation preserves the weight, so the two changed entries must be one `0`
    and one `1`). -/
theorem exists_swap_of_hammingDist_eq_two {v : Fin n → Bool} {g : Equiv.Perm (Fin n)}
    (h : hammingDist v (v ∘ g) = 2) :
    ∃ i j : Fin n, v i ≠ v j ∧ v ∘ g = v ∘ Equiv.swap i j := by
  classical
  unfold hammingDist at h
  obtain ⟨i, j, hij, hset⟩ := Finset.card_eq_two.1 h
  have hmem : ∀ k, v k ≠ v (g k) ↔ k = i ∨ k = j := by
    intro k
    have := congrArg (k ∈ ·) hset
    simpa using this
  have hout : ∀ k, k ≠ i → k ≠ j → v (g k) = v k := by
    intro k hki hkj
    by_contra hne
    rcases (hmem k).1 (Ne.symm hne) with h' | h'
    · exact hki h'
    · exact hkj h'
  have hi : v (g i) = !v i := by
    have := (hmem i).2 (Or.inl rfl)
    cases hvi : v i <;> cases hvg : v (g i) <;> simp_all
  have hj : v (g j) = !v j := by
    have := (hmem j).2 (Or.inr rfl)
    cases hvj : v j <;> cases hvg : v (g j) <;> simp_all
  have hvij : v i ≠ v j := by
    intro heq
    -- weights of `v ∘ g` and `v` agree, but the entries at `i` and `j` both flipped the same way
    have hw : (weight (v ∘ g) : ℤ) - weight v = 0 := by rw [weight_comp_perm, sub_self]
    have hsum : (weight (v ∘ g) : ℤ) - weight v = ∑ k : Fin n,
        ((if v (g k) = true then (1 : ℤ) else 0) - (if v k = true then 1 else 0)) := by
      rw [Finset.sum_sub_distrib, weight, weight, Finset.natCast_card_filter,
        Finset.natCast_card_filter]
      rfl
    rw [hsum, Finset.sum_eq_add i j hij (fun k _ hk => by rw [hout k hk.1 hk.2, sub_self])
      (fun h => absurd (Finset.mem_univ i) h) (fun h => absurd (Finset.mem_univ j) h),
      hi, hj, ← heq] at hw
    cases hvi : v i <;> simp [hvi] at hw
  refine ⟨i, j, hvij, ?_⟩
  funext k
  simp only [Function.comp_apply]
  by_cases hki : k = i
  · subst hki
    rw [Equiv.swap_apply_left, hi]
    cases hvk : v k <;> cases hvj : v j <;> simp_all
  · by_cases hkj : k = j
    · subst hkj
      rw [Equiv.swap_apply_right, hj]
      cases hvk : v k <;> cases hvi : v i <;> simp_all
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hout k hki hkj]

end Distance

/-! ### Distance-2 orbit codes have error at least `p(1-p)` -/

section LowerBound

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}

/-- Precomposition with a coordinate permutation, as an equivalence of `{0,1}ⁿ`. -/
def compPerm (σ : Equiv.Perm (Fin n)) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun y := y ∘ σ
  invFun y := y ∘ σ.symm
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

/-- The memoryless channel is invariant under permuting input and output coordinates jointly. -/
theorem power_trans_comp_perm (x y : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    ((bsc p hp0 hp1).power n).trans (x ∘ σ) (y ∘ σ) = ((bsc p hp0 hp1).power n).trans x y :=
  Equiv.prod_comp σ fun i => (bsc p hp0 hp1).trans (x i) (y i)

/-- If `c i ≠ c j`, the received symbols at `i` and `j` agree with probability `2p(1-p)`. -/
theorem sum_eq_coord_eq (c : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) (hc : c i ≠ c j) :
    ∑ y : Fin n → Bool, (if y i = y j then ((bsc p hp0 hp1).power n).trans c y else 0) =
      2 * (p * (1 - p)) := by
  classical
  set w := (bsc p hp0 hp1).trans with hw
  -- the factor of coordinate `k` once `y i = y j = b` is imposed
  let F : Bool → Fin n → Bool → ℝ := fun b k t =>
    w (c k) t * ((if k = i then (if t = b then 1 else 0) else 1) *
      (if k = j then (if t = b then 1 else 0) else 1))
  have hprod : ∀ (b : Bool) (y : Fin n → Bool), ∏ k, F b k (y k) =
      ((bsc p hp0 hp1).power n).trans c y *
        ((if y i = b then 1 else 0) * (if y j = b then 1 else 0)) := by
    intro b y
    simp only [F, Finset.prod_mul_distrib, DMC.power]
    rw [Fintype.prod_ite_eq' i, Fintype.prod_ite_eq' j]
  have hsumF : ∀ (b : Bool) (k : Fin n), ∑ t, F b k t =
      (if k = i then w (c i) b else 1) * (if k = j then w (c j) b else 1) := by
    intro b k
    by_cases hki : k = i
    · subst hki
      simp only [F, hij, ite_true, ite_false, mul_one, Fintype.sum_bool]
      cases b <;> simp
    · by_cases hkj : k = j
      · subst hkj
        simp only [F, hki, ite_true, ite_false, one_mul, Fintype.sum_bool]
        cases b <;> simp
      · simp only [F, hki, hkj, ite_false, mul_one]
        exact (bsc p hp0 hp1).sum_one (c k)
  have hpt : ∀ y : Fin n → Bool,
      (if y i = y j then ((bsc p hp0 hp1).power n).trans c y else 0) =
        ∑ b : Bool, ∏ k, F b k (y k) := by
    intro y
    simp only [hprod, Fintype.sum_bool]
    cases hyi : y i <;> cases hyj : y j <;> simp
  rw [Finset.sum_congr rfl fun y _ => hpt y, Finset.sum_comm]
  simp_rw [← Fintype.prod_sum, hsumF, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp only [Fintype.sum_bool, hw, bsc]
  cases hci : c i <;> cases hcj : c j <;> simp_all <;> ring

/-- **Pair bound.**  If `c a ≠ c b`, then for every decoder the error probabilities at `c` and
    at `c ∘ swap a b` (which is `c` with the entries `a`, `b` exchanged) sum to at least
    `2p(1-p)`: whenever the received symbols at `a` and `b` agree, the received word is equally
    likely under both codewords and cannot be decoded to both. -/
theorem errAt_add_errAt_swap_ge (D : (Fin n → Bool) → (Fin n → Bool)) (c : Fin n → Bool)
    {a b : Fin n} (hab : c a ≠ c b) :
    2 * (p * (1 - p)) ≤ errAt p hp0 hp1 D c + errAt p hp0 hp1 D (c ∘ Equiv.swap a b) := by
  have hne : a ≠ b := fun e => hab (e ▸ rfl)
  set s := Equiv.swap a b with hs
  have hcs : c ≠ c ∘ s := by
    intro e
    have := congrFun e a
    simp only [hs, Function.comp_apply, Equiv.swap_apply_left] at this
    exact hab this
  have h2 : errAt p hp0 hp1 D (c ∘ s) = ∑ y : Fin n → Bool,
      if D (y ∘ s) ≠ c ∘ s then ((bsc p hp0 hp1).power n).trans c y else 0 := by
    unfold errAt
    rw [← (compPerm s).sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [compPerm, Equiv.coe_fn_mk, power_trans_comp_perm]
  rw [h2, ← sum_eq_coord_eq p hp0 hp1 c hne hab, errAt, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hW := ((bsc p hp0 hp1).power n).nonneg c y
  by_cases hy : y a = y b
  · have hys : y ∘ s = y := by
      funext k
      simp only [hs, Function.comp_apply]
      by_cases hka : k = a
      · subst hka; rw [Equiv.swap_apply_left, hy]
      · by_cases hkb : k = b
        · subst hkb; rw [Equiv.swap_apply_right, hy]
        · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
    rw [hys]
    calc (if y a = y b then ((bsc p hp0 hp1).power n).trans c y else 0)
        ≤ ((bsc p hp0 hp1).power n).trans c y := by simp [hy]
      _ ≤ _ := by
        by_cases h1 : D y = c
        · simp [h1, hcs]
        · simp only [ne_eq, h1, not_false_eq_true, ite_true]
          split_ifs <;> linarith
  · rw [ite_eq_right_iff.2 fun h => absurd h hy]
    exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)

/-- **Distance-2 orbit codes are bad.**  If some `g ∈ G` acts on `v` like the transposition of
    two coordinates on which `v` differs (`v ∘ g = v ∘ swap i j`, `v i ≠ v j`), then the orbit
    code of `v` under `G` has minimum average error at least `p(1-p)` on `BSC(p)ⁿ`.  The pair
    bound is averaged over the group (pairing `v ∘ σ` with `v ∘ (g σ)`) and converted to the
    uniform average over distinct codewords by orbit–stabilizer counting. -/
theorem codeMinError_orbitCode_ge {v : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) {i j : Fin n} (hij : v i ≠ v j)
    (hvg : v ∘ g = v ∘ Equiv.swap i j) :
    p * (1 - p) ≤ codeMinError p hp0 hp1 (orbitCode v G) := by
  classical
  apply le_codeMinError
  intro D
  set C := orbitCode v G with hC
  set f : (Fin n → Bool) → ℝ := errAt p hp0 hp1 D with hf
  set T : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => σ ∈ G with hT
  have memT : ∀ σ, σ ∈ T ↔ σ ∈ G := fun σ => by simp [hT]
  set K := (T.filter fun σ : Equiv.Perm (Fin n) => v ∘ ⇑σ = v).card with hK
  -- the image of `T` is the code
  have himage : T.image (fun σ : Equiv.Perm (Fin n) => v ∘ ⇑σ) = C := by
    ext w
    simp only [Finset.mem_image, memT, hC, mem_orbitCode]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩; exact ⟨σ, hσ, rfl⟩
  -- every fibre has the size of the stabilizer
  have hfiber : ∀ c ∈ C, (T.filter fun σ : Equiv.Perm (Fin n) => v ∘ ⇑σ = c).card = K := by
    intro c hc
    obtain ⟨σ₀, hσ₀, rfl⟩ := mem_orbitCode.1 hc
    refine (Finset.card_nbij' (fun τ => τ * σ₀⁻¹) (fun τ => τ * σ₀) ?_ ?_ ?_ ?_)
    · intro τ hτ
      simp only [Finset.mem_coe, Finset.mem_filter, memT] at hτ ⊢
      refine ⟨G.mul_mem hτ.1 (G.inv_mem hσ₀), ?_⟩
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ.2]
      funext k; simp
    · intro τ hτ
      simp only [Finset.mem_coe, Finset.mem_filter, memT] at hτ ⊢
      refine ⟨G.mul_mem hτ.1 hσ₀, ?_⟩
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ.2]
    · intro τ _; simp
    · intro τ _; simp
  -- group sum = K × code sum, and |T| = K × |C|
  have hsumT : ∑ σ ∈ T, f (v ∘ σ) = K * ∑ c ∈ C, f c := by
    rw [Finset.sum_comp, himage, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hfiber c hc, nsmul_eq_mul]
  have hcardT : (T.card : ℝ) = K * C.card := by
    rw [Finset.card_eq_sum_card_image (fun σ : Equiv.Perm (Fin n) => v ∘ ⇑σ) T, himage,
      Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    push_cast
    ring
  have hKpos : (0 : ℝ) < K := by
    have : (1 : Equiv.Perm (Fin n)) ∈ T.filter fun σ : Equiv.Perm (Fin n) => v ∘ ⇑σ = v := by
      simp [memT, G.one_mem]
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have hCpos : (0 : ℝ) < C.card := by
    exact_mod_cast Finset.card_pos.2 (orbitCode_nonempty v G)
  -- left multiplication by `g` permutes `T`
  have hshift : ∑ σ ∈ T, f (v ∘ ⇑(g * σ)) = ∑ σ ∈ T, f (v ∘ σ) := by
    refine Finset.sum_nbij' (fun σ => g * σ) (fun σ => g⁻¹ * σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [memT] at hσ ⊢
      exact G.mul_mem hg hσ
    · intro σ hσ
      simp only [memT] at hσ ⊢
      exact G.mul_mem (G.inv_mem hg) hσ
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; rfl
  -- the pair bound at every group element
  have hpair : ∀ σ ∈ T, 2 * (p * (1 - p)) ≤ f (v ∘ σ) + f (v ∘ ⇑(g * σ)) := by
    intro σ _
    have hrel : v ∘ ⇑(g * σ) = (v ∘ σ) ∘ Equiv.swap (σ⁻¹ i) (σ⁻¹ j) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hvg]
      funext k
      have := congrArg (fun e : Equiv.Perm (Fin n) => e (σ k))
        (Equiv.swap_apply_apply σ (σ⁻¹ i) (σ⁻¹ j))
      simp only [Equiv.Perm.mul_apply] at this
      simp only [Function.comp_apply]
      congr 1
      simpa using this
    rw [hrel]
    apply errAt_add_errAt_swap_ge
    simpa using hij
  have hsum2 : (T.card : ℝ) * (2 * (p * (1 - p))) ≤ 2 * ∑ σ ∈ T, f (v ∘ σ) := by
    calc (T.card : ℝ) * (2 * (p * (1 - p))) = ∑ _σ ∈ T, 2 * (p * (1 - p)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ T, (f (v ∘ σ) + f (v ∘ ⇑(g * σ))) := Finset.sum_le_sum hpair
      _ = 2 * ∑ σ ∈ T, f (v ∘ σ) := by rw [Finset.sum_add_distrib, hshift]; ring
  rw [codeAvgError_eq]
  rw [hsumT, hcardT] at hsum2
  have hmain : (C.card : ℝ) * (p * (1 - p)) ≤ ∑ c ∈ C, f c := by
    have h' : K * ((C.card : ℝ) * (p * (1 - p))) ≤ K * ∑ c ∈ C, f c := by nlinarith
    exact le_of_mul_le_mul_left h' hKpos
  rw [one_div, le_inv_mul_iff₀ hCpos]
  exact hmain

/-- **Orbit codes of minimum distance `2` are bad at every length.**  If two codewords of a
    `1`-orbital code are at Hamming distance `2`, its minimum average error on `BSC(p)ⁿ` is at
    least `p(1-p)`. -/
theorem codeMinError_ge_of_dist_two {v c c' : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    (hc : c ∈ orbitCode v G) (hc' : c' ∈ orbitCode v G) (h2 : hammingDist c c' = 2) :
    p * (1 - p) ≤ codeMinError p hp0 hp1 (orbitCode v G) := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitCode.1 hc
  obtain ⟨τ, hτ, rfl⟩ := mem_orbitCode.1 hc'
  -- transport the pair back to `v` by `σ⁻¹`
  have hd : hammingDist v (v ∘ ⇑(τ * σ⁻¹)) = 2 := by
    rw [← h2, ← hammingDist_comp_perm v (v ∘ ⇑(τ * σ⁻¹)) σ]
    congr 1
    funext k
    simp
  obtain ⟨i, j, hij, hvg⟩ := exists_swap_of_hammingDist_eq_two hd
  exact codeMinError_orbitCode_ge p hp0 hp1 (G.mul_mem hτ (G.inv_mem hσ)) hij hvg

/-- If `G` contains a transposition of two coordinates on which `v` differs, the orbit code has
    minimum error at least `p(1-p)`. -/
theorem codeMinError_ge_of_swap_mem {v : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    {i j : Fin n} (hs : Equiv.swap i j ∈ G) (hij : v i ≠ v j) :
    p * (1 - p) ≤ codeMinError p hp0 hp1 (orbitCode v G) :=
  codeMinError_orbitCode_ge p hp0 hp1 hs hij rfl

/-- **The constant-weight class is a bad code at every length**: if `0 < weight v < n`, the
    orbit of `v` under the full symmetric group has minimum error at least `p(1-p)`. -/
theorem codeMinError_orbitCode_top_ge {v : Fin n → Bool} (h0 : 0 < weight v)
    (hn : weight v < n) : p * (1 - p) ≤ codeMinError p hp0 hp1 (orbitCode v ⊤) := by
  obtain ⟨i, j, hi, hj⟩ := exists_true_false h0 hn
  exact codeMinError_ge_of_swap_mem p hp0 hp1 (i := i) (j := j) (Subgroup.mem_top _)
    (by rw [hi, hj]; decide)

/-- No orbit code whose group contains a transposition moving `v` can witness `Statement` for
    an error target `ε < p(1-p)`. -/
theorem not_witness_of_swap_mem {v : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    {i j : Fin n} (hs : Equiv.swap i j ∈ G) (hij : v i ≠ v j) {ε : ℝ} (hε : ε < p * (1 - p)) :
    ¬ codeMinError p hp0 hp1 (orbitCode v G) ≤ ε :=
  fun h => absurd (h.trans_lt hε) (not_lt.2 (codeMinError_ge_of_swap_mem p hp0 hp1 hs hij))

/-- Consequently every witness `(v, G)` of `Statement` for an error target `ε < p(1-p)` has
    minimum distance at least `3` (hence at least `4`, distances in an orbit code being even). -/
theorem not_witness_of_dist_two {v c c' : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    (hc : c ∈ orbitCode v G) (hc' : c' ∈ orbitCode v G) (h2 : hammingDist c c' = 2) {ε : ℝ}
    (hε : ε < p * (1 - p)) : ¬ codeMinError p hp0 hp1 (orbitCode v G) ≤ ε :=
  fun h => absurd (h.trans_lt hε) (not_lt.2 (codeMinError_ge_of_dist_two p hp0 hp1 hc hc' h2))

end LowerBound

end InfoTheory.Known.Certificates.OrbitalCodesCapacity
