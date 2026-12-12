import InfoTheory.Problems.NetworkCodingCapacityDecidability

/-!
# Well-posedness of the frozen asymptotic network-coding capacity

`dagAsympCapacity net` is defined as `sSup {R | IsAsympAchievable net R}`. In Lean, `sSup` of a
set of reals that is empty or unbounded above is the junk value `0`. The frozen `Statement`
therefore only speaks about the intended capacity if, on every network in its scope (at least
one non-local demand), the achievable set is nonempty and bounded above. This file proves that,
for *every* such `MultiSourceDAG`, with the explicit cut bound `R ≤ V`:

* `zero_achievable` : rate `0` is achievable on every network (trivial one-message code).
* `achievable_le_card` : if `net.dem v i = true` and `net.src i ≠ v`, every achievable rate `R`
  satisfies `R ≤ V`. A sink sees at most `(2^t)^V` incoming edge words; for each fixed value of
  the other messages it can decode at most that many values of message `i` correctly.
* `bddAbove_achievable`, `capacity_nonneg`, `capacity_le_card`, `achievable_le_capacity` :
  hence `dagAsympCapacity net` is the genuine supremum and lies in `[0, V]`.

This generalises the single-edge regression `dagAsympCapacity_edgeNet` of the certificate file to
all networks in the scope of the frozen `Statement`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed

open InfoTheory.Problems.NetworkCodingCapacityDecidability

private lemma msgSize_zero (t : ℕ) : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * 0))) = 1 := by
  simp

/-- Rate `0` is achievable on every network: with one message per source there is nothing to
decode. -/
theorem zero_achievable {V K : ℕ} (net : MultiSourceDAG V K) : IsAsympAchievable net 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨1, one_pos, fun t _ => ?_⟩⟩
  have hM := msgSize_zero t
  dsimp only
  refine ⟨fun _ _ _ => ⟨0, Nat.two_pow_pos t⟩,
    fun _ _ _ _ => ⟨0, by rw [hM]; exact one_pos⟩, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _; rfl
  · intro _ _ _ _ _ _; rfl
  · intro _ _ _ _ _ _; rfl
  · rw [Finset.filter_false_of_mem]
    · simp only [Finset.card_empty, Nat.cast_zero, zero_div]
      exact hε.le
    · rintro msg - ⟨v, i, -, hne⟩
      apply hne
      apply Fin.ext
      have h1 : (msg i).1 < 1 := lt_of_lt_of_eq (msg i).2 hM
      show 0 = (msg i).1
      omega

/-- **Cut bound.** On a network with a non-local demand `(v, i)`, every achievable rate is at
most the number of vertices `V`. -/
theorem achievable_le_card {V K : ℕ} (net : MultiSourceDAG V K) {v : Fin V} {i : Fin K}
    (hdem : net.dem v i = true) (hsrc : net.src i ≠ v) {R : ℝ}
    (hR : IsAsympAchievable net R) : R ≤ V := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨-, hach⟩ := hR
  obtain ⟨N, -, hN⟩ := hach (1 / 2) (by norm_num)
  set T : ℕ := Nat.ceil (2 / (R - V)) with hT
  set t : ℕ := max N T with ht
  have hRt : 2 ≤ (t : ℝ) * (R - V) := by
    have h1 : 2 / (R - V) ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N T)
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < R - V)).1 h1
    linarith
  set P : ℕ := (2 ^ t) ^ V with hP
  have hPpos : 1 ≤ P := Nat.one_le_pow _ _ (Nat.two_pow_pos t)
  set M : ℕ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R))) with hMdef
  have code := hN t (le_max_left N T)
  dsimp only at code
  obtain ⟨edgeVal, dec, -, -, h3, herr⟩ := code
  -- `M ≥ 4 P`
  have hMbig : 4 * P ≤ M := by
    have hpow : (2 : ℝ) ^ ((t : ℝ) * R) =
        (2 : ℝ) ^ ((t : ℝ) * V) * (2 : ℝ) ^ ((t : ℝ) * (R - V)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) * (R - V)) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hRt
    have hPr : (2 : ℝ) ^ ((t : ℝ) * V) = (P : ℝ) := by
      rw [hP]
      push_cast
      rw [← pow_mul, ← Real.rpow_natCast]
      push_cast
      rfl
    have hPnn : (0 : ℝ) ≤ P := by positivity
    have hfl : 4 * P ≤ Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)) := by
      apply Nat.le_floor
      rw [hpow, hPr]
      push_cast
      nlinarith
    exact hfl.trans (Nat.le_max_right _ _)
  have hMpos : 0 < M := by omega
  -- messages on which the demand `(v,i)` is decoded correctly
  let ok : Finset (Fin K → Fin M) := Finset.univ.filter fun msg =>
    dec v i (fun w => edgeVal msg w v) msg = msg i
  -- `|ok| * M ≤ P * M^K`, by an injection `ok × Fin M → (Fin V → Fin (2^t)) × (Fin K → Fin M)`
  have hok : ok.card * M ≤ P * M ^ K := by
    have hinj := Finset.card_le_card_of_injOn
      (fun p : (Fin K → Fin M) × Fin M =>
        ((fun w => edgeVal p.1 w v), Function.update p.1 i p.2))
      (s := ok ×ˢ (Finset.univ : Finset (Fin M)))
      (t := (Finset.univ : Finset ((Fin V → Fin (2 ^ t)) × (Fin K → Fin M))))
      (fun _ _ => Finset.mem_univ _) ?_
    · simpa [Finset.card_product, Fintype.card_fun, Fintype.card_prod, hP] using hinj
    rintro ⟨m₁, a₁⟩ hm₁ ⟨m₂, a₂⟩ hm₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Finset.coe_univ, Set.mem_univ, and_true, ok] at hm₁ hm₂
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hinc, hupd⟩ := heq
    have hoff : ∀ j, j ≠ i → m₁ j = m₂ j := by
      intro j hj
      have := congrFun hupd j
      simpa [Function.update_of_ne hj] using this
    have ha : a₁ = a₂ := by
      have := congrFun hupd i
      simpa using this
    have hdec := h3 v i (fun w => edgeVal m₂ w v) m₁ m₂ (fun j hj => by
      apply hoff j
      rintro rfl
      exact hsrc hj)
    have hi : m₁ i = m₂ i := by
      rw [← hm₁, ← hm₂, hinc, hdec]
    have hm : m₁ = m₂ := by
      funext j
      by_cases hj : j = i
      · subst hj; exact hi
      · exact hoff j hj
    rw [hm, ha]
  -- every error-free message is in `ok`
  set errSet := (Finset.univ.filter fun msg : Fin K → Fin M => ∃ (v : Fin V) (i : Fin K),
      net.dem v i = true ∧ dec v i (fun w => edgeVal msg w v) msg ≠ msg i) with herrSet
  set goodSet := (Finset.univ.filter fun msg : Fin K → Fin M => ¬ ∃ (v : Fin V) (i : Fin K),
      net.dem v i = true ∧ dec v i (fun w => edgeVal msg w v) msg ≠ msg i) with hgoodSet
  have hsub : goodSet ⊆ ok := by
    intro msg hmsg
    simp only [hgoodSet, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      not_not] at hmsg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ok]
    exact hmsg v i hdem
  have hcard : errSet.card + goodSet.card = M ^ K := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun msg : Fin K → Fin M => ∃ (v : Fin V) (i : Fin K),
        net.dem v i = true ∧ dec v i (fun w => edgeVal msg w v) msg ≠ msg i)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  have hMK : (0 : ℝ) < ((M ^ K : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hMpos
  rw [div_le_iff₀ hMK] at herr
  -- `M^K ≤ 2 * |good|`
  have h2 : M ^ K ≤ 2 * goodSet.card := by
    have herr' : (2 * errSet.card : ℝ) ≤ ((M ^ K : ℕ) : ℝ) := by linarith
    have : 2 * errSet.card ≤ M ^ K := by exact_mod_cast herr'
    omega
  have hgood : goodSet.card * M ≤ P * M ^ K :=
    (Nat.mul_le_mul_right M (Finset.card_le_card hsub)).trans hok
  -- `M^K * M ≤ 2 P M^K`, so `M ≤ 2 P`, contradicting `M ≥ 4 P`.
  have h5 : M ^ K * M ≤ 2 * P * M ^ K := by
    calc M ^ K * M ≤ 2 * goodSet.card * M := Nat.mul_le_mul_right M h2
      _ = 2 * (goodSet.card * M) := by ring
      _ ≤ 2 * (P * M ^ K) := Nat.mul_le_mul_left 2 hgood
      _ = 2 * P * M ^ K := by ring
  have hMKpos : 0 < M ^ K := Nat.pow_pos hMpos
  have h6 : M ≤ 2 * P := by
    have : M ^ K * M ≤ M ^ K * (2 * P) := by rw [mul_comm (M ^ K) (2 * P)]; exact h5
    exact Nat.le_of_mul_le_mul_left this hMKpos
  omega

/-- The achievable set of a network with a non-local demand is bounded above by `V`. -/
theorem bddAbove_achievable {V K : ℕ} (net : MultiSourceDAG V K)
    (h : ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧ net.src i ≠ v) :
    BddAbove {R : ℝ | IsAsympAchievable net R} := by
  obtain ⟨v, i, hdem, hsrc⟩ := h
  exact ⟨V, fun R hR => achievable_le_card net hdem hsrc hR⟩

/-- `dagAsympCapacity net ≥ 0` (always; nonnegativity also holds for the junk value). -/
theorem capacity_nonneg {V K : ℕ} (net : MultiSourceDAG V K)
    (h : ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧ net.src i ≠ v) :
    0 ≤ dagAsympCapacity net :=
  le_csSup (bddAbove_achievable net h) (zero_achievable net)

/-- `dagAsympCapacity net ≤ V` on every network in the scope of the frozen `Statement`. -/
theorem capacity_le_card {V K : ℕ} (net : MultiSourceDAG V K)
    (h : ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧ net.src i ≠ v) :
    dagAsympCapacity net ≤ V := by
  obtain ⟨v, i, hdem, hsrc⟩ := h
  exact csSup_le ⟨0, zero_achievable net⟩ fun R hR => achievable_le_card net hdem hsrc hR

/-- Every achievable rate is at most `dagAsympCapacity net`: the `sSup` is the genuine
supremum, not Lean's junk value. -/
theorem achievable_le_capacity {V K : ℕ} (net : MultiSourceDAG V K)
    (h : ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧ net.src i ≠ v) {R : ℝ}
    (hR : IsAsympAchievable net R) : R ≤ dagAsympCapacity net :=
  le_csSup (bddAbove_achievable net h) hR

run_cmd do
  for result in #[``zero_achievable, ``achievable_le_card, ``bddAbove_achievable,
      ``capacity_nonneg, ``capacity_le_card, ``achievable_le_capacity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
