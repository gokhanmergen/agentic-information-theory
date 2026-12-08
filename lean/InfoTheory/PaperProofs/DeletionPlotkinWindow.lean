import InfoTheory.Known.Certificates.EditDistanceCodeCapacity

/-!
# Binary deletion codes just below the trivial Plotkin end: `M_del(2m, m - 1) = 4`

All results concern the exact objects of `InfoTheory.Problems.EditDistanceCodeCapacity`
(`lcsLength`, `deletionDist`, `maxDeletionCodeSize`).

The certificate module proves `maxDeletionCodeSize n t ≤ 2` once `n ≤ 2t + 1`, with equality
for `t < n`. Here we formalize the next layer, `L₂(2t + 2, t) = 4`. This is a known result:
I. Landjev and K. Haralambiev, "On multiple deletion codes", Serdica J. Computing 1 (2007),
13–26, Theorem 3.2. The proof below is the same weight-and-first-symbol argument.

* `lcsLength_le_count_left`, `lcsLength_le_count_right`: if one argument is constant `a`, the
  LCS is at most the number of `a`'s in the other argument.
* `lcsLength_sorted_le`: `LCS(0^i 1^j, 1^k 0^l) ≤ max (min i l) (min j k)`.
* `maxDeletionCodeSize_even_le_four`: for `m ≥ 1`, a code of length `2m` correcting `m - 1`
  deletions (pairwise `LCS ≤ m`) has at most four words. Proof: at most one word has more than
  `m` zeros, at most one has more than `m` ones; any other word is balanced, and two balanced
  words starting with the same symbol `b` have `LCS ≥ 1 + m` (prepend `b` to the `m` copies of
  the opposite symbol).
* `maxDeletionCodeSize_even_eq_four`: equality, attained by `{0^{2m}, 1^{2m}, 0^m 1^m, 1^m 0^m}`.
-/

namespace InfoTheory.PaperProofs.DeletionPlotkinWindow

open InfoTheory InfoTheory.Known.Certificates.EditDistanceCodeCapacity

/-- If every symbol of `xs` is `a`, then `LCS(xs, ys) ≤ #a(ys)`. -/
theorem lcsLength_le_count_left (a : Bool) (xs ys : List Bool) (h : ∀ x ∈ xs, x = a) :
    lcsLength xs ys ≤ ys.count a := by
  induction xs, ys using lcsLength.induct with
  | case1 x => simp [lcsLength]
  | case2 x hx => cases x <;> simp_all [lcsLength]
  | case3 xs b ys ih =>
    have hb : b = a := h b (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    subst hb
    simp [lcsLength]
    omega
  | case4 c xs b ys hcb ih1 ih2 =>
    have hc : c = a := h c (by simp)
    have hba : b ≠ a := fun hb => hcb (hc.trans hb.symm)
    have h1 := ih1 (fun y hy => h y (by simp [hy]))
    have h2 := ih2 h
    simp only [lcsLength, hcb, ite_false]
    simp only [List.count_cons, beq_iff_eq, hba, ite_false, Nat.add_zero] at h1 ⊢
    omega

/-- If every symbol of `ys` is `a`, then `LCS(xs, ys) ≤ #a(xs)`. -/
theorem lcsLength_le_count_right (a : Bool) (xs ys : List Bool) (h : ∀ y ∈ ys, y = a) :
    lcsLength xs ys ≤ xs.count a := by
  induction xs, ys using lcsLength.induct with
  | case1 x => simp [lcsLength]
  | case2 x hx => cases x <;> simp_all [lcsLength]
  | case3 xs b ys ih =>
    have hb : b = a := h b (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    subst hb
    simp [lcsLength]
    omega
  | case4 c xs b ys hcb ih1 ih2 =>
    have hb : b = a := h b (by simp)
    have hca : c ≠ a := fun hc => hcb (hc.trans hb.symm)
    have h1 := ih1 h
    have h2 := ih2 (fun y hy => h y (by simp [hy]))
    simp only [lcsLength, hcb, ite_false]
    simp only [List.count_cons, beq_iff_eq, hca, ite_false, Nat.add_zero] at h2 ⊢
    omega

/-- `LCS(0^i 1^j, 1^k 0^l) ≤ max (min i l) (min j k)`: every common subsequence is constant. -/
theorem lcsLength_sorted_le (j l : ℕ) : ∀ i k : ℕ,
    lcsLength (List.replicate i false ++ List.replicate j true)
      (List.replicate k true ++ List.replicate l false) ≤ max (min i l) (min j k) := by
  intro i
  induction i with
  | zero =>
    intro k
    have h1 := lcsLength_le_count_left true (List.replicate j true)
      (List.replicate k true ++ List.replicate l false) (fun x hx => (List.eq_of_mem_replicate hx))
    have h2 := lcsLength_le_left (List.replicate j true)
      (List.replicate k true ++ List.replicate l false)
    simp only [List.replicate_zero, List.nil_append, List.count_append, List.count_replicate,
      beq_iff_eq, ite_true, List.length_replicate] at h1 h2 ⊢
    simp at h1
    omega
  | succ i ihi =>
    intro k
    induction k with
    | zero =>
      have h1 := lcsLength_le_count_right false
        (List.replicate (i + 1) false ++ List.replicate j true) (List.replicate l false)
        (fun x hx => (List.eq_of_mem_replicate hx))
      have h2 := lcsLength_le_right (List.replicate (i + 1) false ++ List.replicate j true)
        (List.replicate l false)
      simp only [List.replicate_zero, List.nil_append, List.count_append, List.count_replicate,
        List.length_replicate] at h1 h2 ⊢
      simp at h1
      omega
    | succ k ihk =>
      have e : lcsLength (List.replicate (i + 1) false ++ List.replicate j true)
          (List.replicate (k + 1) true ++ List.replicate l false) =
          max (lcsLength (List.replicate i false ++ List.replicate j true)
                (List.replicate (k + 1) true ++ List.replicate l false))
              (lcsLength (List.replicate (i + 1) false ++ List.replicate j true)
                (List.replicate k true ++ List.replicate l false)) := by
        rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
          lcsLength, if_neg (by decide), ← List.cons_append, ← List.cons_append,
          ← List.replicate_succ, ← List.replicate_succ]
      rw [e]
      have a1 := ihi (k + 1)
      omega

/-- `LCS(l, l) = |l|`. -/
theorem lcsLength_self : ∀ l : List Bool, lcsLength l l = l.length
  | [] => by simp [lcsLength]
  | a :: l => by simp [lcsLength, lcsLength_self l]; omega

/-! ### Upper bound -/

/-- Symbols-count identity for a word given as a function. -/
theorem count_ofFn_add {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true + (List.ofFn x).count false = n := by
  simpa using count_true_add_count_false (List.ofFn x)

/-- Two balanced words of length `2m` with the same first symbol have `LCS ≥ m + 1`. -/
theorem lcs_ge_of_same_head (m : ℕ) (b : Bool) (xs ys : List Bool)
    (hx : xs.count (!b) = m) (hy : ys.count (!b) = m) :
    m + 1 ≤ lcsLength (b :: xs) (b :: ys) := by
  have := min_count_le_lcsLength (!b) xs ys
  simp only [lcsLength, ite_true]
  omega

/-- The label of a word of length `2m`: `(false,false)` if it has more than `m` zeros,
`(true,true)` if more than `m` ones, else `(h, !h)` for its first symbol `h`. -/
def label (m : ℕ) {n : ℕ} (x : Fin n → Bool) : Bool × Bool :=
  if m < (List.ofFn x).count false then (false, false)
  else if m < (List.ofFn x).count true then (true, true)
  else ((List.ofFn x).headD false, !(List.ofFn x).headD false)

/-- **At most four words.** For `m ≥ 1`, a binary code of length `2m` correcting `m - 1`
adversarial deletions has at most four codewords. -/
theorem maxDeletionCodeSize_even_le_four {m : ℕ} (hm : 1 ≤ m) :
    maxDeletionCodeSize (2 * m) (m - 1) ≤ 4 := by
  obtain ⟨C, hC, hc⟩ := exists_delCode_card_eq (2 * m) (m - 1)
  rw [← hc]
  -- pairwise LCS ≤ m
  have hlcs : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lcsLength (List.ofFn x) (List.ofFn y) ≤ m := by
    intro x hx y hy hxy
    have := hC x hx y hy hxy
    unfold deletionDist at this
    omega
  have hinj : Set.InjOn (label m) (C : Set (Fin (2 * m) → Bool)) := by
    intro x hx y hy hxy
    by_contra hne
    have hL := hlcs x hx y hy hne
    have cx := count_ofFn_add x
    have cy := count_ofFn_add y
    have mF := min_count_le_lcsLength false (List.ofFn x) (List.ofFn y)
    have mT := min_count_le_lcsLength true (List.ofFn x) (List.ofFn y)
    unfold label at hxy
    split_ifs at hxy with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp at hxy <;> try omega
    -- remaining: both balanced with equal heads
    have hxF : (List.ofFn x).count false = m := by omega
    have hyF : (List.ofFn y).count false = m := by omega
    have hxT : (List.ofFn x).count true = m := by omega
    have hyT : (List.ofFn y).count true = m := by omega
    cases hxl : List.ofFn x with
    | nil =>
      rw [hxl] at cx; simp at cx; omega
    | cons a xs =>
      cases hyl : List.ofFn y with
      | nil => rw [hyl] at cy; simp at cy; omega
      | cons b ys =>
        rw [hxl, hyl] at hxy hL
        simp at hxy
        subst hxy
        rw [hxl] at hxF hxT
        rw [hyl] at hyF hyT
        have key := lcs_ge_of_same_head m a xs ys
          (by cases a <;> simp_all)
          (by cases a <;> simp_all)
        omega
  have := Finset.card_le_card_of_injOn (label m) (s := C) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  simpa using this

/-! ### Lower bound -/

/-- The word of length `n` read off a list (padded with `false`). -/
def ofList (n : ℕ) (L : List Bool) : Fin n → Bool := fun i => L.getD i false

theorem ofFn_ofList {n : ℕ} {L : List Bool} (h : L.length = n) :
    List.ofFn (ofList n L) = L := by
  apply List.ext_getElem
  · simp [h]
  · intro k h1 h2
    simp [ofList, List.getElem?_eq_getElem h2]

/-- **Exact value.** For `m ≥ 1`, `maxDeletionCodeSize (2m) (m - 1) = 4`, attained by
`{0^{2m}, 1^{2m}, 0^m 1^m, 1^m 0^m}`. -/
theorem maxDeletionCodeSize_even_eq_four {m : ℕ} (hm : 1 ≤ m) :
    maxDeletionCodeSize (2 * m) (m - 1) = 4 := by
  refine le_antisymm (maxDeletionCodeSize_even_le_four hm) ?_
  set L0 := List.replicate (2 * m) false
  set L1 := List.replicate (2 * m) true
  set L2 := List.replicate m false ++ List.replicate m true
  set L3 := List.replicate m true ++ List.replicate m false
  have l0 : L0.length = 2 * m := by simp [L0]
  have l1 : L1.length = 2 * m := by simp [L1]
  have l2 : L2.length = 2 * m := by simp [L2]; omega
  have l3 : L3.length = 2 * m := by simp [L3]; omega
  -- pairwise LCS bounds
  have p01 : lcsLength L0 L1 ≤ m := by
    have := lcsLength_le_count_left false L0 L1 (fun x hx => List.eq_of_mem_replicate hx)
    have hc : L1.count false = 0 := by simp [L1, List.count_replicate]
    omega
  have p02 : lcsLength L0 L2 ≤ m := by
    have := lcsLength_le_count_left false L0 L2 (fun x hx => List.eq_of_mem_replicate hx)
    simpa [L2, List.count_replicate] using this
  have p03 : lcsLength L0 L3 ≤ m := by
    have := lcsLength_le_count_left false L0 L3 (fun x hx => List.eq_of_mem_replicate hx)
    simpa [L3, List.count_replicate] using this
  have p12 : lcsLength L1 L2 ≤ m := by
    have := lcsLength_le_count_left true L1 L2 (fun x hx => List.eq_of_mem_replicate hx)
    simpa [L2, List.count_replicate] using this
  have p13 : lcsLength L1 L3 ≤ m := by
    have := lcsLength_le_count_left true L1 L3 (fun x hx => List.eq_of_mem_replicate hx)
    simpa [L3, List.count_replicate] using this
  have p23 : lcsLength L2 L3 ≤ m := by
    have := lcsLength_sorted_le m m m m
    simpa [L2, L3] using this
  -- symmetric versions via the left/right bounds
  have p10 : lcsLength L1 L0 ≤ m := by
    have := lcsLength_le_count_right false L1 L0 (fun x hx => List.eq_of_mem_replicate hx)
    have hc : L1.count false = 0 := by simp [L1, List.count_replicate]
    omega
  have p20 : lcsLength L2 L0 ≤ m := by
    have := lcsLength_le_count_right false L2 L0 (fun x hx => List.eq_of_mem_replicate hx)
    simpa [L2, List.count_replicate] using this
  have p30 : lcsLength L3 L0 ≤ m := by
    have := lcsLength_le_count_right false L3 L0 (fun x hx => List.eq_of_mem_replicate hx)
    simpa [L3, List.count_replicate] using this
  have p21 : lcsLength L2 L1 ≤ m := by
    have := lcsLength_le_count_right true L2 L1 (fun x hx => List.eq_of_mem_replicate hx)
    simpa [L2, List.count_replicate] using this
  have p31 : lcsLength L3 L1 ≤ m := by
    have := lcsLength_le_count_right true L3 L1 (fun x hx => List.eq_of_mem_replicate hx)
    simpa [L3, List.count_replicate] using this
  have p32 : lcsLength L3 L2 ≤ m := by
    -- LCS(1^m 0^m, 0^m 1^m): use the sorted bound with roles of the symbols swapped
    have hs : ∀ i j k l : ℕ, lcsLength (List.replicate i true ++ List.replicate j false)
        (List.replicate k false ++ List.replicate l true) ≤ max (min i l) (min j k) := by
      intro i j k l
      have e : ∀ xs ys : List Bool,
          lcsLength (xs.map (!·)) (ys.map (!·)) = lcsLength xs ys := by
        intro xs ys
        induction xs, ys using lcsLength.induct with
        | case1 x => simp [lcsLength]
        | case2 x hx => cases x <;> simp_all [lcsLength]
        | case3 xs b ys ih => simp [lcsLength, ih]
        | case4 a xs b ys hab ih1 ih2 =>
          have : (!a) ≠ (!b) := by cases a <;> cases b <;> simp_all
          simp only [List.map_cons] at ih1 ih2 ⊢
          rw [lcsLength, if_neg this, lcsLength, if_neg hab, ih1, ih2]
      have := lcsLength_sorted_le j l i k
      rw [← e] at this
      simpa [List.map_append, List.map_replicate] using this
    simpa [L2, L3] using hs m m m m
  -- distinctness of the four words via their lists
  let w : Fin 4 → (Fin (2 * m) → Bool) := ![ofList _ L0, ofList _ L1, ofList _ L2, ofList _ L3]
  have hw : ∀ i, List.ofFn (w i) = ![L0, L1, L2, L3] i := by
    intro i; fin_cases i
    · exact ofFn_ofList l0
    · exact ofFn_ofList l1
    · exact ofFn_ofList l2
    · exact ofFn_ofList l3
  have pair : ∀ i j : Fin 4, i ≠ j →
      lcsLength (![L0, L1, L2, L3] i) (![L0, L1, L2, L3] j) ≤ m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hlen : ∀ i, (![L0, L1, L2, L3] i).length = 2 * m := by
    intro i; fin_cases i <;> simp_all
  have winj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have h1 := pair i j hne
    have h2 : List.ofFn (w i) = List.ofFn (w j) := by rw [hij]
    rw [hw, hw] at h2
    have h3 := lcsLength_le_left (![L0, L1, L2, L3] i) (![L0, L1, L2, L3] i)
    have h4 : lcsLength (![L0, L1, L2, L3] i) (![L0, L1, L2, L3] i) =
        (![L0, L1, L2, L3] i).length := by
      exact lcsLength_self _
    rw [h2] at h1
    rw [← h2] at h1
    have := hlen i
    omega
  have hcard := card_le_maxDeletionCodeSize (n := 2 * m) (t := m - 1)
    (C := Finset.univ.image w) (by
      intro x hx y hy hxy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      have hij : i ≠ j := fun h => hxy (by rw [h])
      unfold deletionDist
      rw [hw, hw]
      have := pair i j hij
      omega)
  rwa [Finset.card_image_of_injective _ winj, Finset.card_univ, Fintype.card_fin] at hcard

run_cmd do
  for result in #[``lcsLength_le_count_left, ``lcsLength_le_count_right, ``lcsLength_sorted_le,
      ``maxDeletionCodeSize_even_le_four, ``maxDeletionCodeSize_even_eq_four] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionPlotkinWindow
