import InfoTheory.Known.Certificates.GraphEntropySubadditivity

/-!
# Operational Körner entropy and the one-sided bound of Corollary 1 (`H̄` half)

* `orPower G t`: the co-normal (OR) power `G^{∨t}`.
* `powBlock`, `powLimsup`, `powEntropy`: the typical-set colouring rate of an arbitrary power
  family `Γ t`, a verbatim generalisation of the frozen `coEntropyBlock`, `coEntropyLimsup`,
  `complementaryGraphEntropy` (`complementaryGraphEntropy_eq_powEntropy` is `rfl`).
* `kornerOpEntropy F P := powEntropy (orPower F) P`: Körner's 1973 operational definition of
  the graph entropy `H(F, P)` (typical-set colourings of OR powers).
* `coEntropy_union_le_kornerOp_add`: `H̄(F ∪ G, P) ≤ H(F, P) + H̄(G, P)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.GraphEntropySubadditivity
open InfoTheory.Known.Certificates.GraphEntropySubadditivity

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

/-! ## Generic `inf_N sup_{t ≥ N, t > 0}` (the frozen limsup encoding) -/

/-- Tail supremum `sup_{t ≥ N, t > 0} a t`. -/
noncomputable def tailSup (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ t : ℕ, N ≤ t ∧ 0 < t ∧ r = a t }

/-- `limsup_t a t` in the encoding `inf_N sup_{t ≥ N, t > 0}` used by `coEntropyLimsup`. -/
noncomputable def tailLimsup (a : ℕ → ℝ) : ℝ :=
  sInf { s : ℝ | ∃ N : ℕ, s = tailSup a N }

section Tail

variable {a b c : ℕ → ℝ} {B : ℝ}

lemma tail_nonempty (a : ℕ → ℝ) (N : ℕ) :
    { r : ℝ | ∃ t : ℕ, N ≤ t ∧ 0 < t ∧ r = a t }.Nonempty :=
  ⟨_, N + 1, Nat.le_succ N, Nat.succ_pos N, rfl⟩

lemma tail_bdd (hB : ∀ t, 0 < t → a t ≤ B) (N : ℕ) :
    BddAbove { r : ℝ | ∃ t : ℕ, N ≤ t ∧ 0 < t ∧ r = a t } :=
  ⟨B, by rintro r ⟨t, -, ht, rfl⟩; exact hB t ht⟩

lemma le_tailSup (hB : ∀ t, 0 < t → a t ≤ B) {N t : ℕ} (hN : N ≤ t) (ht : 0 < t) :
    a t ≤ tailSup a N :=
  le_csSup (tail_bdd hB N) ⟨t, hN, ht, rfl⟩

lemma tailSup_le (hB : ∀ t, 0 < t → a t ≤ B) (N : ℕ) : tailSup a N ≤ B :=
  csSup_le (tail_nonempty a N) (by rintro r ⟨t, -, ht, rfl⟩; exact hB t ht)

lemma tailSup_nonneg (h0 : ∀ t, 0 < t → 0 ≤ a t) (hB : ∀ t, 0 < t → a t ≤ B) (N : ℕ) :
    0 ≤ tailSup a N :=
  (h0 (N + 1) (Nat.succ_pos N)).trans (le_tailSup hB (Nat.le_succ N) (Nat.succ_pos N))

lemma tailSup_anti (hB : ∀ t, 0 < t → a t ≤ B) {N M : ℕ} (h : N ≤ M) :
    tailSup a M ≤ tailSup a N :=
  csSup_le (tail_nonempty a M) (by
    rintro r ⟨t, hMt, ht, rfl⟩; exact le_tailSup hB (h.trans hMt) ht)

lemma tailLimsup_set_bdd (h0 : ∀ t, 0 < t → 0 ≤ a t) (hB : ∀ t, 0 < t → a t ≤ B) :
    BddBelow { s : ℝ | ∃ N : ℕ, s = tailSup a N } :=
  ⟨0, by rintro s ⟨N, rfl⟩; exact tailSup_nonneg h0 hB N⟩

lemma tailLimsup_le_tailSup (h0 : ∀ t, 0 < t → 0 ≤ a t) (hB : ∀ t, 0 < t → a t ≤ B) (N : ℕ) :
    tailLimsup a ≤ tailSup a N :=
  csInf_le (tailLimsup_set_bdd h0 hB) ⟨N, rfl⟩

lemma tailLimsup_le (h0 : ∀ t, 0 < t → 0 ≤ a t) (hB : ∀ t, 0 < t → a t ≤ B) :
    tailLimsup a ≤ B :=
  (tailLimsup_le_tailSup h0 hB 0).trans (tailSup_le hB 0)

lemma tailLimsup_nonneg (h0 : ∀ t, 0 < t → 0 ≤ a t) (hB : ∀ t, 0 < t → a t ≤ B) :
    0 ≤ tailLimsup a :=
  le_csInf ⟨_, 0, rfl⟩ (by rintro s ⟨N, rfl⟩; exact tailSup_nonneg h0 hB N)

/-- **Limsup subadditivity** in the frozen encoding: if `a ≤ b + c` termwise (all three in
`[0, B]`), then `limsup a ≤ limsup b + limsup c`. -/
lemma tailLimsup_le_add (ha0 : ∀ t, 0 < t → 0 ≤ a t) (haB : ∀ t, 0 < t → a t ≤ B)
    (hbB : ∀ t, 0 < t → b t ≤ B) (hcB : ∀ t, 0 < t → c t ≤ B)
    (habc : ∀ t, 0 < t → a t ≤ b t + c t) :
    tailLimsup a ≤ tailLimsup b + tailLimsup c := by
  -- `limsup a ≤ sup_{≥N₁} b + sup_{≥N₂} c` for all `N₁, N₂`.
  have key : ∀ N₁ N₂ : ℕ, tailLimsup a ≤ tailSup b N₁ + tailSup c N₂ := by
    intro N₁ N₂
    refine (tailLimsup_le_tailSup ha0 haB (max N₁ N₂)).trans ?_
    refine csSup_le (tail_nonempty a _) ?_
    rintro r ⟨t, hNt, ht, rfl⟩
    refine (habc t ht).trans (add_le_add ?_ ?_)
    · exact le_tailSup hbB ((le_max_left _ _).trans hNt) ht
    · exact le_tailSup hcB ((le_max_right _ _).trans hNt) ht
  have step1 : ∀ N₂ : ℕ, tailLimsup a - tailSup c N₂ ≤ tailLimsup b := by
    intro N₂
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro s ⟨N₁, rfl⟩
    linarith [key N₁ N₂]
  have step2 : tailLimsup a - tailLimsup b ≤ tailLimsup c := by
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro s ⟨N₂, rfl⟩
    linarith [step1 N₂]
  linarith

/-- Monotonicity of the limsup encoding. -/
lemma tailLimsup_mono (ha0 : ∀ t, 0 < t → 0 ≤ a t) (haB : ∀ t, 0 < t → a t ≤ B)
    (hbB : ∀ t, 0 < t → b t ≤ B) (hab : ∀ t, 0 < t → a t ≤ b t) :
    tailLimsup a ≤ tailLimsup b := by
  refine le_csInf ⟨_, 0, rfl⟩ ?_
  rintro s ⟨N, rfl⟩
  refine (tailLimsup_le_tailSup ha0 haB N).trans (csSup_le (tail_nonempty a N) ?_)
  rintro r ⟨t, hNt, ht, rfl⟩
  exact (hab t ht).trans (le_tailSup hbB hNt ht)

end Tail

/-! ## Typical-set colouring rate of a general power family -/

section Pow

variable {V : Type*} [Fintype V]

/-- The co-normal (OR) power `G^{∨t}`: tuples are adjacent iff adjacent in some coordinate. -/
def orPower (G : SimpleGraph V) (t : ℕ) : SimpleGraph (Fin t → V) where
  Adj x y := ∃ i, G.Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => (G.ne_of_adj h) rfl⟩

/-- The block quantity `min_{U : P^t(U) > 1-ε} (1/t) log₂ χ(Γ_t[U])` for a power family `Γ`
(the frozen `coEntropyBlock` is the case `Γ = strongPower G`). -/
noncomputable def powBlock (Γ : ∀ t : ℕ, SimpleGraph (Fin t → V)) (P : ProbDist V) (ε : ℝ)
    (t : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (U : Finset (Fin t → V)) (m : ℕ) (c : (Fin t → V) → Fin m),
    1 - ε < iidProb P t U ∧ 0 < m ∧
    (∀ x ∈ U, ∀ y ∈ U, (Γ t).Adj x y → c x ≠ c y) ∧
    r = log2 (m : ℝ) / (t : ℝ) }

/-- `limsup_t powBlock` (the frozen `coEntropyLimsup` encoding). -/
noncomputable def powLimsup (Γ : ∀ t : ℕ, SimpleGraph (Fin t → V)) (P : ProbDist V)
    (ε : ℝ) : ℝ :=
  tailLimsup (powBlock Γ P ε)

/-- `sup_{ε ∈ (0,1)} powLimsup` (the frozen `complementaryGraphEntropy` encoding). -/
noncomputable def powEntropy (Γ : ∀ t : ℕ, SimpleGraph (Fin t → V)) (P : ProbDist V) : ℝ :=
  sSup { h : ℝ | ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ h = powLimsup Γ P ε }

/-- The frozen complementary graph entropy is `powEntropy` of the strong powers. -/
theorem complementaryGraphEntropy_eq_powEntropy (G : SimpleGraph V) (P : ProbDist V) :
    complementaryGraphEntropy G P = powEntropy (strongPower G) P := rfl

/-- **Körner's graph entropy, operational form** (Körner 1973): typical-set colourings of the
co-normal powers, `H(F, P) = lim_{ε→0} limsup_t min_{P^t(U)>1-ε} (1/t) log₂ χ(F^{∨t}[U])`. -/
noncomputable def kornerOpEntropy (F : SimpleGraph V) (P : ProbDist V) : ℝ :=
  powEntropy (orPower F) P

variable (Γ : ∀ t : ℕ, SimpleGraph (Fin t → V)) (P : ProbDist V)

lemma powBlock_rate_nonneg {m t : ℕ} (hm : 0 < m) : 0 ≤ log2 (m : ℝ) / (t : ℝ) :=
  div_nonneg (log2_nat_nonneg' hm) (Nat.cast_nonneg _)

lemma powBlock_set_bdd (ε : ℝ) (t : ℕ) :
    BddBelow { r : ℝ | ∃ (U : Finset (Fin t → V)) (m : ℕ) (c : (Fin t → V) → Fin m),
      1 - ε < iidProb P t U ∧ 0 < m ∧
      (∀ x ∈ U, ∀ y ∈ U, (Γ t).Adj x y → c x ≠ c y) ∧ r = log2 (m : ℝ) / (t : ℝ) } :=
  ⟨0, by rintro r ⟨U, m, c, -, hm, -, rfl⟩; exact powBlock_rate_nonneg hm⟩

lemma powBlock_le {ε : ℝ} {t : ℕ} (U : Finset (Fin t → V)) {m : ℕ} (c : (Fin t → V) → Fin m)
    (hU : 1 - ε < iidProb P t U) (hm : 0 < m)
    (hc : ∀ x ∈ U, ∀ y ∈ U, (Γ t).Adj x y → c x ≠ c y) :
    powBlock Γ P ε t ≤ log2 (m : ℝ) / (t : ℝ) :=
  csInf_le (powBlock_set_bdd Γ P ε t) ⟨U, m, c, hU, hm, hc, rfl⟩

lemma powBlock_nonneg (ε : ℝ) (t : ℕ) : 0 ≤ powBlock Γ P ε t :=
  Real.sInf_nonneg (by rintro r ⟨U, m, c, -, hm, -, rfl⟩; exact powBlock_rate_nonneg hm)

/-- If a colouring `c₀ : (Fin t → V) → Fin m` is proper on all of `Γ_t`, then the block is at
most `log₂ m / t`. -/
lemma powBlock_le_of_global {ε : ℝ} (hε : 0 < ε) {t m : ℕ} (hm : 0 < m)
    (c : (Fin t → V) → Fin m) (hc : ∀ x y, (Γ t).Adj x y → c x ≠ c y) :
    powBlock Γ P ε t ≤ log2 (m : ℝ) / (t : ℝ) :=
  powBlock_le Γ P Finset.univ c (by rw [iidProb_univ]; linarith) hm
    (fun x _ y _ h => hc x y h)

lemma powBlock_le_log2_card [Nonempty V] {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : 0 < t) :
    powBlock Γ P ε t ≤ log2 (Fintype.card V) := by
  refine (powBlock_le_of_global Γ P hε Fintype.card_pos (Fintype.equivFin (Fin t → V))
    fun x y h => (Fintype.equivFin _).injective.ne ((Γ t).ne_of_adj h)).trans_eq ?_
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  unfold log2
  rw [Real.log_pow]
  field_simp

/-- Points of the defining set of `powBlock` are bounded below by `powBlock` (for `ε > 0` the
set is non-empty). -/
lemma le_powBlock {ε : ℝ} (hε : 0 < ε) {t : ℕ} [Nonempty V] {B : ℝ}
    (h : ∀ (U : Finset (Fin t → V)) (m : ℕ) (c : (Fin t → V) → Fin m),
      1 - ε < iidProb P t U → 0 < m → (∀ x ∈ U, ∀ y ∈ U, (Γ t).Adj x y → c x ≠ c y) →
      B ≤ log2 (m : ℝ) / (t : ℝ)) :
    B ≤ powBlock Γ P ε t := by
  refine le_csInf ⟨_, Finset.univ, _, Fintype.equivFin (Fin t → V),
    (by rw [iidProb_univ]; linarith), Fintype.card_pos,
    (fun x _ y _ hxy => (Fintype.equivFin _).injective.ne ((Γ t).ne_of_adj hxy)), rfl⟩ ?_
  rintro r ⟨U, m, c, hU, hm, hc, rfl⟩
  exact h U m c hU hm hc

lemma powLimsup_le [Nonempty V] {ε : ℝ} (hε : 0 < ε) :
    powLimsup Γ P ε ≤ log2 (Fintype.card V) :=
  tailLimsup_le (fun t _ => powBlock_nonneg Γ P ε t) (fun _ ht => powBlock_le_log2_card Γ P hε ht)

lemma powLimsup_nonneg [Nonempty V] {ε : ℝ} (hε : 0 < ε) : 0 ≤ powLimsup Γ P ε :=
  tailLimsup_nonneg (fun t _ => powBlock_nonneg Γ P ε t)
    (fun _ ht => powBlock_le_log2_card Γ P hε ht)

lemma powEntropy_set_bdd [Nonempty V] :
    BddAbove { h : ℝ | ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ h = powLimsup Γ P ε } :=
  ⟨log2 (Fintype.card V), by rintro h ⟨ε, hε, -, rfl⟩; exact powLimsup_le Γ P hε⟩

lemma powLimsup_le_powEntropy [Nonempty V] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    powLimsup Γ P ε ≤ powEntropy Γ P :=
  le_csSup (powEntropy_set_bdd Γ P) ⟨ε, hε0, hε1, rfl⟩

lemma powEntropy_le_of_block_le [Nonempty V] {B : ℝ}
    (hB : ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 0 < t → powBlock Γ P ε t ≤ B) :
    powEntropy Γ P ≤ B := by
  refine csSup_le ⟨_, 1 / 2, by norm_num, by norm_num, rfl⟩ ?_
  rintro h ⟨ε, hε0, -, rfl⟩
  exact tailLimsup_le (fun t _ => powBlock_nonneg Γ P ε t) (hB ε hε0)

lemma powEntropy_nonneg [Nonempty V] : 0 ≤ powEntropy Γ P :=
  (powLimsup_nonneg Γ P (ε := 1 / 2) (by norm_num)).trans
    (powLimsup_le_powEntropy Γ P (by norm_num) (by norm_num))

/-- Monotonicity: a power family with fewer edges has smaller entropy. -/
theorem powEntropy_mono [Nonempty V] {Γ Γ' : ∀ t : ℕ, SimpleGraph (Fin t → V)}
    (h : ∀ t x y, (Γ t).Adj x y → (Γ' t).Adj x y) :
    powEntropy Γ P ≤ powEntropy Γ' P := by
  refine csSup_le ⟨_, 1 / 2, by norm_num, by norm_num, rfl⟩ ?_
  rintro r ⟨ε, hε0, hε1, rfl⟩
  refine le_trans ?_ (powLimsup_le_powEntropy Γ' P hε0 hε1)
  refine tailLimsup_mono (fun t _ => powBlock_nonneg Γ P ε t)
    (fun _ ht => powBlock_le_log2_card Γ P hε0 ht)
    (fun _ ht => powBlock_le_log2_card Γ' P hε0 ht) (fun t _ => ?_)
  refine le_powBlock Γ' P hε0 fun U m c hU hm hc => powBlock_le Γ P U c hU hm ?_
  exact fun x hx y hy hxy => hc x hx y hy (h t x y hxy)

end Pow

/-! ## The block product inequality (L2) and Corollary 1 -/

section Union

variable {V : Type*} [Fintype V]

lemma iidProb_nonneg_terms (P : ProbDist V) (t : ℕ) (x : Fin t → V) :
    0 ≤ ∏ i : Fin t, P.pmf (x i) :=
  Finset.prod_nonneg fun _ _ => P.nonneg _

lemma iidProb_le_one (P : ProbDist V) (t : ℕ) (U : Finset (Fin t → V)) : iidProb P t U ≤ 1 := by
  rw [← iidProb_univ P t]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    fun x _ _ => iidProb_nonneg_terms P t x

/-- Union bound: `P^t(U₁ ∩ U₂) ≥ P^t(U₁) + P^t(U₂) - 1`. -/
lemma iidProb_inter_ge [DecidableEq V] (P : ProbDist V) (t : ℕ) (U₁ U₂ : Finset (Fin t → V)) :
    iidProb P t U₁ + iidProb P t U₂ - 1 ≤ iidProb P t (U₁ ∩ U₂) := by
  have h := Finset.sum_union_inter (s₁ := U₁) (s₂ := U₂) (f := fun x => ∏ i : Fin t, P.pmf (x i))
  have h1 := iidProb_le_one P t (U₁ ∪ U₂)
  unfold iidProb at *
  linarith

omit [Fintype V] in
/-- (L0) An edge of `(F ∪ G)^{⊠t}` that is not an edge of `F^{∨t}` is an edge of `G^{⊠t}`. -/
lemma strongPower_union_adj {F G : SimpleGraph V} {t : ℕ} {x y : Fin t → V}
    (h : (strongPower (graphUnion F G) t).Adj x y) (hF : ¬ (orPower F t).Adj x y) :
    (strongPower G t).Adj x y := by
  refine ⟨h.1, fun i => ?_⟩
  rcases h.2 i with h' | h' | h'
  · exact Or.inl h'
  · exact absurd ⟨i, h'⟩ hF
  · exact Or.inr h'

omit [Fintype V] in
/-- `G^{⊠t} ⊆ G^{∨t}` (distinct tuples that are coordinatewise equal-or-adjacent differ, hence
are adjacent, in some coordinate). -/
lemma strongPower_adj_orPower {G : SimpleGraph V} {t : ℕ} {x y : Fin t → V}
    (h : (strongPower G t).Adj x y) : (orPower G t).Adj x y := by
  by_contra hno
  apply h.1
  funext i
  rcases h.2 i with h' | h'
  · exact h'
  · exact absurd ⟨i, h'⟩ hno

/-- (L2) **Block product inequality**: for `ε, ε' > 0`,
`β_t(F ∪ G; ε + ε') ≤ β^∨_t(F; ε) + β^⊠_t(G; ε')`, by the product colouring `(c_F, c_G)` on
`U₁ ∩ U₂` (the paper's direct proof of eq. (one-sided-hbar)). -/
theorem powBlock_union_le [Nonempty V] (F G : SimpleGraph V) (P : ProbDist V) {ε ε' : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (t : ℕ) :
    coEntropyBlock (graphUnion F G) P (ε + ε') t ≤
      powBlock (orPower F) P ε t + coEntropyBlock G P ε' t := by
  classical
  -- pointwise statement for two witnesses
  have key : ∀ (U₁ : Finset (Fin t → V)) (m₁ : ℕ) (c₁ : (Fin t → V) → Fin m₁),
      1 - ε < iidProb P t U₁ → 0 < m₁ →
      (∀ x ∈ U₁, ∀ y ∈ U₁, (orPower F t).Adj x y → c₁ x ≠ c₁ y) →
      ∀ (U₂ : Finset (Fin t → V)) (m₂ : ℕ) (c₂ : (Fin t → V) → Fin m₂),
      1 - ε' < iidProb P t U₂ → 0 < m₂ →
      (∀ x ∈ U₂, ∀ y ∈ U₂, (strongPower G t).Adj x y → c₂ x ≠ c₂ y) →
      coEntropyBlock (graphUnion F G) P (ε + ε') t ≤
        log2 (m₁ : ℝ) / (t : ℝ) + log2 (m₂ : ℝ) / (t : ℝ) := by
    intro U₁ m₁ c₁ hU₁ hm₁ hc₁ U₂ m₂ c₂ hU₂ hm₂ hc₂
    have hU : 1 - (ε + ε') < iidProb P t (U₁ ∩ U₂) := by
      have := iidProb_inter_ge P t U₁ U₂; linarith
    refine (powBlock_le (strongPower (graphUnion F G)) P (U₁ ∩ U₂)
      (fun x => finProdFinEquiv (c₁ x, c₂ x)) hU (Nat.mul_pos hm₁ hm₂) ?_).trans_eq ?_
    · intro x hx y hy hxy heq
      rw [Finset.mem_inter] at hx hy
      have h' := finProdFinEquiv.injective heq
      simp only [Prod.mk.injEq] at h'
      by_cases hF : (orPower F t).Adj x y
      · exact hc₁ x hx.1 y hy.1 hF h'.1
      · exact hc₂ x hx.2 y hy.2 (strongPower_union_adj hxy hF) h'.2
    · unfold log2
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm₁.ne') (by exact_mod_cast hm₂.ne')]
      ring
  -- pass to the infima, one side at a time
  have step1 : ∀ (U₂ : Finset (Fin t → V)) (m₂ : ℕ) (c₂ : (Fin t → V) → Fin m₂),
      1 - ε' < iidProb P t U₂ → 0 < m₂ →
      (∀ x ∈ U₂, ∀ y ∈ U₂, (strongPower G t).Adj x y → c₂ x ≠ c₂ y) →
      coEntropyBlock (graphUnion F G) P (ε + ε') t - log2 (m₂ : ℝ) / (t : ℝ) ≤
        powBlock (orPower F) P ε t := by
    intro U₂ m₂ c₂ hU₂ hm₂ hc₂
    refine le_powBlock (orPower F) P hε fun U₁ m₁ c₁ hU₁ hm₁ hc₁ => ?_
    linarith [key U₁ m₁ c₁ hU₁ hm₁ hc₁ U₂ m₂ c₂ hU₂ hm₂ hc₂]
  have step2 : coEntropyBlock (graphUnion F G) P (ε + ε') t - powBlock (orPower F) P ε t ≤
      coEntropyBlock G P ε' t := by
    refine le_powBlock (strongPower G) P hε' fun U₂ m₂ c₂ hU₂ hm₂ hc₂ => ?_
    linarith [step1 U₂ m₂ c₂ hU₂ hm₂ hc₂]
  linarith

/-- **Corollary 1, eq. (one-sided-hbar), first term** (operational form):
`H̄(F ∪ G, P) ≤ H(F, P) + H̄(G, P)`, with `H(F, P)` Körner's operational graph entropy
`kornerOpEntropy` and `H̄` the frozen `complementaryGraphEntropy`. -/
theorem coEntropy_union_le_kornerOp_add [Nonempty V] (F G : SimpleGraph V) (P : ProbDist V) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      kornerOpEntropy F P + complementaryGraphEntropy G P := by
  rw [complementaryGraphEntropy_eq_powEntropy, complementaryGraphEntropy_eq_powEntropy]
  unfold kornerOpEntropy
  refine csSup_le ⟨_, 1 / 2, by norm_num, by norm_num, rfl⟩ ?_
  rintro h ⟨ε, hε0, hε1, rfl⟩
  have hε2 : 0 < ε / 2 := by linarith
  have hε2' : ε / 2 < 1 := by linarith
  have hlim : powLimsup (strongPower (graphUnion F G)) P ε ≤
      powLimsup (orPower F) P (ε / 2) + powLimsup (strongPower G) P (ε / 2) := by
    refine tailLimsup_le_add (B := log2 (Fintype.card V))
      (fun t _ => powBlock_nonneg _ P ε t)
      (fun _ ht => powBlock_le_log2_card _ P hε0 ht)
      (fun _ ht => powBlock_le_log2_card _ P hε2 ht)
      (fun _ ht => powBlock_le_log2_card _ P hε2 ht) (fun t _ => ?_)
    have := powBlock_union_le F G P hε2 hε2 t
    rwa [add_halves] at this
  exact hlim.trans (add_le_add (powLimsup_le_powEntropy _ P hε2 hε2')
    (powLimsup_le_powEntropy _ P hε2 hε2'))

/-- `H̄(G, P) ≤ H(G, P)` (operational forms): strong powers are subgraphs of OR powers. -/
theorem coEntropy_le_kornerOp [Nonempty V] (G : SimpleGraph V) (P : ProbDist V) :
    complementaryGraphEntropy G P ≤ kornerOpEntropy G P :=
  powEntropy_mono P fun _ _ _ h => strongPower_adj_orPower h

/-- (L5) `H(F, P) ≤ log₂ m` for a proper `m`-colouring of `F` (product colouring of `F^{∨t}`). -/
theorem kornerOp_le_log2_coloring [Nonempty V] (F : SimpleGraph V) (P : ProbDist V) {m : ℕ}
    (hm : 0 < m) (c : V → Fin m) (hc : ∀ x y, F.Adj x y → c x ≠ c y) :
    kornerOpEntropy F P ≤ log2 (m : ℝ) := by
  refine powEntropy_le_of_block_le _ P fun ε hε t ht => ?_
  have hne : Nonempty (Fin t → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  refine (powBlock_le_of_global (orPower F) P hε (Fintype.card_pos (α := Fin t → Fin m))
    (fun x => Fintype.equivFin (Fin t → Fin m) (fun i => c (x i))) ?_).trans_eq ?_
  · rintro x y ⟨i, hi⟩ heq
    exact hc _ _ hi (congrFun ((Fintype.equivFin _).injective heq) i)
  · have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    unfold log2
    rw [Real.log_pow]
    field_simp

theorem kornerOp_nonneg [Nonempty V] (F : SimpleGraph V) (P : ProbDist V) :
    0 ≤ kornerOpEntropy F P :=
  powEntropy_nonneg _ P

/-- Corollary of `coEntropy_union_le_kornerOp_add`: `H̄(F ∪ G, P) ≤ log₂ m + H̄(G, P)` for any
proper `m`-colouring of `F`. -/
theorem coEntropy_union_le_log2_coloring_add [Nonempty V] (F G : SimpleGraph V)
    (P : ProbDist V) {m : ℕ} (hm : 0 < m) (c : V → Fin m) (hc : ∀ x y, F.Adj x y → c x ≠ c y) :
    complementaryGraphEntropy (graphUnion F G) P ≤ log2 m + complementaryGraphEntropy G P := by
  have := coEntropy_union_le_kornerOp_add F G P
  have := kornerOp_le_log2_coloring F P hm c hc
  linarith

/-- The symmetric half of eq. (one-sided-hbar): `H̄(F ∪ G, P) ≤ H̄(F, P) + H(G, P)`. -/
theorem coEntropy_union_le_add_kornerOp [Nonempty V] (F G : SimpleGraph V) (P : ProbDist V) :
    complementaryGraphEntropy (graphUnion F G) P ≤
      complementaryGraphEntropy F P + kornerOpEntropy G P := by
  rw [graphUnion_comm, add_comm]
  exact coEntropy_union_le_kornerOp_add G F P

end Union

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
