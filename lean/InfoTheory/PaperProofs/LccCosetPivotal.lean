import InfoTheory.Core

/-!
# Coset averaging behind the pivotal-survivor bound for binary LCC views

Formalizes the combinatorial core (Claim 1) of
`attempts/locally-correctable-codes-constant-rate/2026-12-08-claude-opus-5-5-pivotal-survivors.md`.

Let `D ≤ 𝔽₂^m` be a subspace and `s₀ ∈ 𝔽₂^m`. A coordinate `j` is *forced* if every element
of the coset `s₀ + D` has a `1` at `j`, i.e. `u j = 0` for all `u ∈ D` and `s₀ j ≠ 0`.
* `two_mul_card_filter_eq` — on a non-frozen coordinate exactly half of the coset has a `1`.
* `exists_coset_weight_le` — some coset element has `2 · wt ≤ m + #forced`.
* `two_mul_le_of_coset_weight_ge` — if every coset element has weight `≥ d`, then
  `2 d ≤ m + #forced`. Applied to the recoveries of a target inside a survivor set `S`
  (`m = |S|`, forced = pivotal survivors) this is the pointwise inequality `2d ≤ |S| + m₀(S)`.
* `exists_seed_recovers` — for a corrector in the exact form of `InfoTheory.IsBinaryLCC` with
  `ε > 0`, every target `i` and every erasure set `E` with `|E| ≤ δ n` admit a seed whose
  queries outside `E` recover `i` (Claim 4 of the attempt).
* `isBinaryLCC_weight_gt` — hence every nonzero codeword of an `IsBinaryLCC` code has weight
  `> δ n`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccCosetPivotal

variable {m : ℕ}

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

lemma zmod2_flip (a b : ZMod 2) (hb : b ≠ 0) : (a + b ≠ 0) ↔ a = 0 := by
  revert a b; decide

open Classical

/-- Hamming weight over `𝔽₂`. -/
noncomputable def wt (x : Fin m → ZMod 2) : ℕ := (Finset.univ.filter (fun j => x j ≠ 0)).card

/-- The subspace as a finset. -/
noncomputable def dset (D : Submodule (ZMod 2) (Fin m → ZMod 2)) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter (fun u => u ∈ D)

/-- Forced coordinates: in the support of every element of `s₀ + D`. -/
noncomputable def forced (D : Submodule (ZMod 2) (Fin m → ZMod 2)) (s₀ : Fin m → ZMod 2) :
    Finset (Fin m) :=
  Finset.univ.filter (fun j => (∀ u ∈ D, u j = 0) ∧ s₀ j ≠ 0)

/-- Pairing: if some `u⋆ ∈ D` has `u⋆ j ≠ 0`, exactly half of `s₀ + D` is `1` at `j`. -/
lemma two_mul_card_filter_eq (D : Submodule (ZMod 2) (Fin m → ZMod 2)) (s₀ : Fin m → ZMod 2)
    (j : Fin m) (ustar : Fin m → ZMod 2) (hu : ustar ∈ D) (hj : ustar j ≠ 0) :
    2 * ((dset D).filter (fun u => s₀ j + u j ≠ 0)).card = (dset D).card := by
  set A := (dset D).filter (fun u => s₀ j + u j ≠ 0)
  set B := (dset D).filter (fun u => ¬ (s₀ j + u j ≠ 0))
  have hsplit : A.card + B.card = (dset D).card :=
    Finset.card_filter_add_card_filter_not (s := dset D) _
  have hAB : A.card = B.card := by
    refine Finset.card_nbij' (fun u => u + ustar) (fun u => u + ustar) ?_ ?_ ?_ ?_
    · intro u hu'
      rw [Finset.mem_coe, Finset.mem_filter] at hu' ⊢
      have hD : u ∈ D := (Finset.mem_filter.1 hu'.1).2
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, D.add_mem hD hu⟩, ?_⟩
      have h1 : s₀ j + (u + ustar) j ≠ 0 ↔ s₀ j + u j = 0 := by
        rw [Pi.add_apply, ← add_assoc]; exact zmod2_flip _ _ hj
      intro h; exact hu'.2 (h1.1 h)
    · intro u hu'
      rw [Finset.mem_coe, Finset.mem_filter] at hu' ⊢
      have hD : u ∈ D := (Finset.mem_filter.1 hu'.1).2
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, D.add_mem hD hu⟩, ?_⟩
      have h1 : s₀ j + (u + ustar) j ≠ 0 ↔ s₀ j + u j = 0 := by
        rw [Pi.add_apply, ← add_assoc]; exact zmod2_flip _ _ hj
      exact h1.2 (not_not.1 hu'.2)
    · intro u _
      funext x; simp [add_assoc, zmod2_add_self]
    · intro u _
      funext x; simp [add_assoc, zmod2_add_self]
  omega

/-- Per-coordinate count: `2 · #{u ∈ D : (s₀+u)_j ≠ 0} ≤ |D| · (1 + [j forced])`. -/
lemma two_mul_card_coord_le (D : Submodule (ZMod 2) (Fin m → ZMod 2)) (s₀ : Fin m → ZMod 2)
    (j : Fin m) :
    2 * ((dset D).filter (fun u => s₀ j + u j ≠ 0)).card ≤
      (dset D).card * (1 + if j ∈ forced D s₀ then 1 else 0) := by
  by_cases hfroz : ∀ u ∈ D, u j = 0
  · by_cases hs : s₀ j ≠ 0
    · have hmem : j ∈ forced D s₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hfroz, hs⟩
      rw [if_pos hmem]
      have := Finset.card_filter_le (dset D) (fun u => s₀ j + u j ≠ 0)
      omega
    · have hempty : (dset D).filter (fun u => s₀ j + u j ≠ 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro u hu
        have hu' : u ∈ D := (Finset.mem_filter.1 hu).2
        rw [hfroz u hu', not_not.1 hs]; simp
      rw [hempty]; simp
  · push_neg at hfroz
    obtain ⟨ustar, hu, hj⟩ := hfroz
    rw [two_mul_card_filter_eq D s₀ j ustar hu hj]
    exact Nat.le_mul_of_pos_right _ (by split_ifs <;> omega)

/-- Double counting: `2 · Σ_{u ∈ D} wt(s₀+u) ≤ |D| · (m + #forced)`. -/
lemma two_mul_sum_wt_le (D : Submodule (ZMod 2) (Fin m → ZMod 2)) (s₀ : Fin m → ZMod 2) :
    2 * ∑ u ∈ dset D, wt (s₀ + u) ≤ (dset D).card * (m + (forced D s₀).card) := by
  have hswap : ∑ u ∈ dset D, wt (s₀ + u) =
      ∑ j : Fin m, ((dset D).filter (fun u => s₀ j + u j ≠ 0)).card := by
    simp only [wt, Finset.card_filter, Pi.add_apply]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  calc ∑ j : Fin m, 2 * ((dset D).filter (fun u => s₀ j + u j ≠ 0)).card
      ≤ ∑ j : Fin m, (dset D).card * (1 + if j ∈ forced D s₀ then 1 else 0) :=
        Finset.sum_le_sum (fun j _ => two_mul_card_coord_le D s₀ j)
    _ = (dset D).card * (m + (forced D s₀).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [Finset.sum_boole]

lemma zero_mem_dset (D : Submodule (ZMod 2) (Fin m → ZMod 2)) : (0 : Fin m → ZMod 2) ∈ dset D := by
  simp [dset, D.zero_mem]

/-- Some element of the coset `s₀ + D` has `2 · wt ≤ m + #forced`. -/
theorem exists_coset_weight_le (D : Submodule (ZMod 2) (Fin m → ZMod 2)) (s₀ : Fin m → ZMod 2) :
    ∃ u ∈ D, 2 * wt (s₀ + u) ≤ m + (forced D s₀).card := by
  have hne : (dset D).Nonempty := ⟨0, zero_mem_dset D⟩
  have hsum : ∑ u ∈ dset D, 2 * wt (s₀ + u) ≤ ∑ _u ∈ dset D, (m + (forced D s₀).card) := by
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
    exact two_mul_sum_wt_le D s₀
  obtain ⟨u, hu, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  exact ⟨u, (Finset.mem_filter.1 hu).2, hle⟩

/-- **Pivotal-survivor inequality.** If every element of the coset `s₀ + D` has weight at least
`d`, then `2 d ≤ m + #forced`. -/
theorem two_mul_le_of_coset_weight_ge (D : Submodule (ZMod 2) (Fin m → ZMod 2))
    (s₀ : Fin m → ZMod 2) (d : ℕ) (hd : ∀ u ∈ D, d ≤ wt (s₀ + u)) :
    2 * d ≤ m + (forced D s₀).card := by
  obtain ⟨u, hu, hle⟩ := exists_coset_weight_le D s₀
  have := hd u hu
  omega

/-! ### Erasure-robust recovery for the exact predicate `IsBinaryLCC`

If a (nonadaptive, deterministic-`eval`) corrector in the form used by `InfoTheory.IsBinaryLCC`
has advantage `ε > 0`, then for every target `i` and every set `E` with `|E| ≤ δ n` some seed `r`
reads a recovery set of `i` outside `E`: every codeword vanishing on the queried positions
outside `E` vanishes at `i`. -/

theorem exists_seed_recovers {n q numRand : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (δ ε : ℝ) (hε : 0 < ε) (hR : 0 < numRand)
    (queries : Fin n → Fin numRand → Fin q → Fin n)
    (eval : Fin n → Fin numRand → (Fin q → ZMod 2) → ZMod 2)
    (hLCC : ∀ (c : Fin n → ZMod 2), c ∈ C → ∀ y : Fin n → ZMod 2,
        (InfoTheory.hammingDistVec c y : ℝ) ≤ δ * (n : ℝ) →
        ∀ i : Fin n,
          (((Finset.univ.filter (fun r : Fin numRand =>
            eval i r (fun j => y (queries i r j)) = c i)).card : ℝ) / (numRand : ℝ)) ≥ 1 / 2 + ε)
    (i : Fin n) (E : Finset (Fin n)) (hE : (E.card : ℝ) ≤ δ * (n : ℝ)) :
    ∃ r : Fin numRand, ∀ c ∈ C,
      (∀ j : Fin q, queries i r j ∉ E → c (queries i r j) = 0) → c i = 0 := by
  by_contra hcon
  push_neg at hcon
  choose f hfC hfvan hfi using hcon
  let y : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun c j => if j ∈ E then 0 else c j
  let succ : Fin numRand → (Fin n → ZMod 2) → Prop :=
    fun r c => eval i r (fun j => y c (queries i r j)) = c i
  let Cs : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun c => c ∈ C)
  -- each seed succeeds on at most half of the code
  have hhalf : ∀ r, 2 * (Cs.filter (succ r)).card ≤ Cs.card := by
    intro r
    have hinj : (Cs.filter (succ r)).card ≤ (Cs.filter (fun c => ¬ succ r c)).card := by
      refine Finset.card_le_card_of_injOn (fun c => c + f r) ?_ ?_
      · intro c hc
        rw [Finset.mem_coe, Finset.mem_filter] at hc ⊢
        have hcC : c ∈ C := (Finset.mem_filter.1 hc.1).2
        refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, C.add_mem hcC (hfC r)⟩, ?_⟩
        have hy : (fun j => y (c + f r) (queries i r j)) = (fun j => y c (queries i r j)) := by
          funext j
          by_cases hj : queries i r j ∈ E
          · simp [y, hj]
          · simp [y, hj, hfvan r j hj]
        intro hs
        have hs' : eval i r (fun j => y c (queries i r j)) = c i + f r i := by
          have := hs; simp only [succ] at this; rw [hy] at this; simpa using this
        have hc2 : eval i r (fun j => y c (queries i r j)) = c i := hc.2
        rw [hc2] at hs'
        exact hfi r (by simpa using hs')
      · intro a _ b _ hab
        simpa using hab
    have hsplit := Finset.card_filter_add_card_filter_not (s := Cs) (succ r)
    omega
  -- double counting
  have hdist : ∀ c, (InfoTheory.hammingDistVec c (y c) : ℝ) ≤ δ * (n : ℝ) := by
    intro c
    refine le_trans ?_ hE
    have hsub : (Finset.univ.filter (fun j : Fin n => c j ≠ y c j)) ⊆ E := by
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hjE
      exact hj.2 (by simp [y, hjE])
    exact_mod_cast Finset.card_le_card hsub
  have hcount : ∀ c ∈ Cs, (1 / 2 + ε) * (numRand : ℝ) ≤
      ((Finset.univ.filter (fun r => succ r c)).card : ℝ) := by
    intro c hc
    have h := hLCC c (Finset.mem_filter.1 hc).2 (y c) (hdist c) i
    have hpos : (0 : ℝ) < numRand := by exact_mod_cast hR
    rw [ge_iff_le, le_div_iff₀ hpos] at h
    exact h
  have hswap : ∑ r : Fin numRand, (Cs.filter (succ r)).card =
      ∑ c ∈ Cs, (Finset.univ.filter (fun r => succ r c)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hupper : (2 : ℝ) * ∑ r : Fin numRand, ((Cs.filter (succ r)).card : ℝ) ≤
      (numRand : ℝ) * Cs.card := by
    rw [Finset.mul_sum]
    have : ∑ r : Fin numRand, (2 : ℝ) * ((Cs.filter (succ r)).card : ℝ) ≤
        ∑ _r : Fin numRand, (Cs.card : ℝ) :=
      Finset.sum_le_sum (fun r _ => by exact_mod_cast hhalf r)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hlower : (Cs.card : ℝ) * ((1 / 2 + ε) * (numRand : ℝ)) ≤
      ∑ r : Fin numRand, ((Cs.filter (succ r)).card : ℝ) := by
    have h2 : ∑ r : Fin numRand, ((Cs.filter (succ r)).card : ℝ) =
        ∑ c ∈ Cs, ((Finset.univ.filter (fun r => succ r c)).card : ℝ) := by
      exact_mod_cast hswap
    rw [h2]
    have := Finset.sum_le_sum hcount
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hCs : (1 : ℝ) ≤ Cs.card := by
    have : (0 : Fin n → ZMod 2) ∈ Cs := Finset.mem_filter.2 ⟨Finset.mem_univ _, C.zero_mem⟩
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hpos : (0 : ℝ) < numRand := by exact_mod_cast hR
  nlinarith [mul_pos hε hpos, mul_le_mul_of_nonneg_left hCs (le_of_lt (mul_pos hε hpos))]

/-- Corollary for the frozen predicate: an `IsBinaryLCC` code with `ε > 0` has every nonzero
codeword of weight `> δ n`. -/
theorem isBinaryLCC_weight_gt {n k q : ℕ} {δ ε : ℝ} (hε : 0 < ε)
    (h : InfoTheory.IsBinaryLCC n k q δ ε) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2), Module.finrank (ZMod 2) C = k ∧
      ∀ c ∈ C, c ≠ 0 → δ * (n : ℝ) < ((Finset.univ.filter (fun j => c j ≠ 0)).card : ℝ) := by
  obtain ⟨C, hk, numRand, hR, queries, eval, hLCC⟩ := h
  refine ⟨C, hk, fun c hc hne => ?_⟩
  by_contra hle
  push_neg at hle
  apply hne
  funext i
  obtain ⟨r, hr⟩ := exists_seed_recovers C δ ε hε hR queries eval hLCC i
    (Finset.univ.filter (fun j => c j ≠ 0)) hle
  refine hr c hc (fun j hj => ?_)
  by_contra hcj
  exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj⟩)

run_cmd do
  for result in #[``InfoTheory.PaperProofs.LccCosetPivotal.two_mul_card_filter_eq,
      ``InfoTheory.PaperProofs.LccCosetPivotal.two_mul_sum_wt_le,
      ``InfoTheory.PaperProofs.LccCosetPivotal.exists_coset_weight_le,
      ``InfoTheory.PaperProofs.LccCosetPivotal.two_mul_le_of_coset_weight_ge,
      ``InfoTheory.PaperProofs.LccCosetPivotal.exists_seed_recovers,
      ``InfoTheory.PaperProofs.LccCosetPivotal.isBinaryLCC_weight_gt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LccCosetPivotal
