import InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError`

The frozen statement asks whether, on every finite acyclic multi-source network `net`, the
zero-error symmetric capacity `dagZeroErrorCapacity net` equals the vanishing-error symmetric
capacity `dagAsympCapacity net` (Langberg–Effros 2011; equivalent to the edge-removal problem).

## Certified (about exactly these objects)
* `isZeroErrorAchievable_zero`, `isAsympAchievable_zero`: rate `0` is achievable in both senses
  on every network (one message per source), so neither capacity is the junk `sSup ∅ = 0`.
* `isAsympAchievable_of_isZeroErrorAchievable`: every zero-error achievable rate is
  vanishing-error achievable (the codes are the same, with error count `0`).
* `card_correct_le` (the counting core): if sink `v` demands a source `i` located elsewhere,
  the messages decoded correctly at `(v, i)` inject into (messages of the other sources) ×
  (values on the active in-edges of `v`).
* `isAsympAchievable_le_inDeg`, `isZeroErrorAchievable_le_inDeg`: **cut bound.** If
  `net.dem v i = true` and `net.src i ≠ v`, every achievable rate (either sense) is at most the
  number of active in-edges of `v`. Hence `bddAbove_asymp`, `bddAbove_zeroError`: both sets are
  bounded, and `dagAsympCapacity_le_inDeg`, `dagZeroErrorCapacity_le_inDeg`,
  `dagAsympCapacity_nonneg`, `dagZeroErrorCapacity_nonneg` hold. The `sSup`s are genuine.
* `isZeroErrorAchievable_of_local`, `capacities_of_local`: **the degenerate case.** If no sink
  demands a non-local source, every `R ≥ 0` is zero-error achievable, both sets are `[0, ∞)`,
  and both capacities are the junk value `0`. They agree, so the statement holds there (the true
  answer `∞ = ∞` agrees too).
* `dagZeroErrorCapacity_le_dagAsympCapacity`: the easy half `C_0 ≤ C_asymp`, on every network.
* `statement_iff`: the statement is equivalent to `C_asymp ≤ C_0` on networks with a non-local
  demand. This is the open direction.
* **Regression (single unit edge).** On `edgeNet` (one edge `0 → 1`, one source at `0`
  demanded at `1`), uncoded forwarding is a zero-error code at rate `1` for every blocklength
  (`edgeNet_zeroError_one`), and the cut bound gives `≤ 1`. So
  `dagZeroErrorCapacity_edgeNet : C_0 = 1`, `dagAsympCapacity_edgeNet : C_asymp = 1`, and the
  statement holds on this instance (`edgeNet_capacities_eq`).

## Not certified
* `C_asymp ≤ C_0` on any network with a non-local demand other than `edgeNet`. In the literature
  it is known for single-source multicast (max-flow, Ahlswede–Cai–Li–Yeung 2000), co-located
  sources (Chan–Grant 2010; Langberg–Effros 2011), index coding (Langberg–Effros 2011) and
  undirected networks (Langberg–Effros 2021, a different network model); none of this is
  formalized here.
* Any network where coding is needed (for example the butterfly network).
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.NetworkCodingZeroErrorVsVanishingError

open InfoTheory InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError

variable {V K : ℕ}

/-- The active in-neighbours of `v`: vertices `w` with an edge `w → v`. -/
def inNbrs (net : MultiSourceDAG V K) (v : Fin V) : Finset (Fin V) :=
  Finset.univ.filter fun w => w.1 < v.1 ∧ net.adj w v = true

/-- Some sink demands a source that is not located at it. -/
def HasNonlocalDemand (net : MultiSourceDAG V K) : Prop :=
  ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧ net.src i ≠ v

/-- The body of `IsZeroErrorAchievable` at blocklength `t` with `M` messages per source. -/
def ZeroErrCode (net : MultiSourceDAG V K) (t M : ℕ) : Prop :=
  ∃ (edgeVal : (Fin K → Fin M) → Fin V → Fin V → Fin (2 ^ t))
    (dec : Fin V → Fin K → (Fin V → Fin (2 ^ t)) → (Fin K → Fin M) → Fin M),
    (∀ msg u v, ¬ (u.1 < v.1 ∧ net.adj u v = true) → (edgeVal msg u v).1 = 0) ∧
    (∀ msg₁ msg₂ u,
      (∀ w : Fin V, edgeVal msg₁ w u = edgeVal msg₂ w u) →
      (∀ i : Fin K, net.src i = u → msg₁ i = msg₂ i) →
      ∀ v : Fin V, edgeVal msg₁ u v = edgeVal msg₂ u v) ∧
    (∀ v i inc msg₁ msg₂,
      (∀ j : Fin K, net.src j = v → msg₁ j = msg₂ j) →
      dec v i inc msg₁ = dec v i inc msg₂) ∧
    ∀ (msg : Fin K → Fin M) (v : Fin V) (i : Fin K), net.dem v i = true →
      dec v i (fun w : Fin V => edgeVal msg w v) msg = msg i

theorem isZeroErrorAchievable_iff (net : MultiSourceDAG V K) (R : ℝ) :
    IsZeroErrorAchievable net R ↔ 0 ≤ R ∧ ∃ N : ℕ, 0 < N ∧ ∀ t : ℕ, N ≤ t →
      ZeroErrCode net t (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)))) :=
  Iff.rfl

/-- The all-zero code whose decoders copy local sources: error-free at every demand that is
    local, and at every demand when there is only one message. -/
theorem zeroErrCode_trivial (net : MultiSourceDAG V K) (t M : ℕ) (hM : 0 < M)
    (h : ∀ v i, net.dem v i = true → net.src i = v ∨ M = 1) : ZeroErrCode net t M := by
  refine ⟨fun _ _ _ => ⟨0, Nat.two_pow_pos t⟩,
    fun v i _ msg => if net.src i = v then msg i else ⟨0, hM⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro v i inc msg₁ msg₂ hloc
    by_cases hs : net.src i = v
    · simp only [ite_eq_left hs]
      exact hloc i hs
    · simp only [ite_eq_right hs]
  · intro msg v i hdem
    rcases h v i hdem with hs | hM1
    · simp only [ite_eq_left hs]
    · subst hM1
      exact Subsingleton.elim _ _

/-! ### Both sets contain `0`; zero-error implies vanishing-error -/

private lemma msgSize_zero (t : ℕ) : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * 0))) = 1 := by
  simp

/-- Rate `0` is zero-error achievable on every network. -/
theorem isZeroErrorAchievable_zero (net : MultiSourceDAG V K) : IsZeroErrorAchievable net 0 := by
  refine ⟨le_rfl, 1, one_pos, fun t _ => ?_⟩
  have h := zeroErrCode_trivial net t (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * 0))))
    (by rw [msgSize_zero]; exact one_pos) (fun _ _ _ => Or.inr (msgSize_zero t))
  exact h

/-- Every zero-error achievable rate is vanishing-error achievable. -/
theorem isAsympAchievable_of_isZeroErrorAchievable {net : MultiSourceDAG V K} {R : ℝ}
    (h : IsZeroErrorAchievable net R) : IsAsympAchievable net R := by
  obtain ⟨hR, N, hN, hcode⟩ := h
  refine ⟨hR, fun ε hε => ⟨N, hN, fun t ht => ?_⟩⟩
  have hc := hcode t ht
  dsimp only at hc ⊢
  obtain ⟨edgeVal, dec, h1, h2, h3, h4⟩ := hc
  refine ⟨edgeVal, dec, h1, h2, h3, ?_⟩
  rw [Finset.filter_false_of_mem]
  · simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    exact hε.le
  · rintro msg - ⟨v, i, hdem, hne⟩
    exact hne (h4 msg v i hdem)

/-- Rate `0` is vanishing-error achievable on every network. -/
theorem isAsympAchievable_zero (net : MultiSourceDAG V K) : IsAsympAchievable net 0 :=
  isAsympAchievable_of_isZeroErrorAchievable (isZeroErrorAchievable_zero net)

/-! ### The cut bound at a sink with a non-local demand -/

/-- **Counting core.** If `src i ≠ v`, a message tuple decoded correctly at `(v, i)` is
    determined by the other sources' messages and by the values on the active in-edges of
    `v`. -/
theorem card_correct_le (net : MultiSourceDAG V K) {M T : ℕ}
    (edgeVal : (Fin K → Fin M) → Fin V → Fin V → Fin T)
    (dec : Fin V → Fin K → (Fin V → Fin T) → (Fin K → Fin M) → Fin M)
    (h1 : ∀ msg u v, ¬ (u.1 < v.1 ∧ net.adj u v = true) → (edgeVal msg u v).1 = 0)
    (h3 : ∀ v i inc msg₁ msg₂, (∀ j : Fin K, net.src j = v → msg₁ j = msg₂ j) →
      dec v i inc msg₁ = dec v i inc msg₂)
    {v : Fin V} {i : Fin K} (hs : net.src i ≠ v) :
    (Finset.univ.filter fun msg : Fin K → Fin M =>
        dec v i (fun w => edgeVal msg w v) msg = msg i).card ≤
      Fintype.card ({j // j ≠ i} → Fin M) * T ^ (inNbrs net v).card := by
  classical
  let f : (Fin K → Fin M) → ({j // j ≠ i} → Fin M) × (↥(inNbrs net v) → Fin T) :=
    fun msg => (fun j => msg j.1, fun w => edgeVal msg w.1 v)
  have hinj : Set.InjOn f ↑(Finset.univ.filter fun msg : Fin K → Fin M =>
      dec v i (fun w => edgeVal msg w v) msg = msg i) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm₁ hm₂
    have hoff : ∀ j, j ≠ i → m₁ j = m₂ j := fun j hj =>
      congrFun (congrArg Prod.fst heq) ⟨j, hj⟩
    have hinc : (fun w => edgeVal m₁ w v) = (fun w => edgeVal m₂ w v) := by
      funext w
      by_cases hw : w.1 < v.1 ∧ net.adj w v = true
      · have hmem : w ∈ inNbrs net v := Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩
        exact congrFun (congrArg Prod.snd heq) ⟨w, hmem⟩
      · exact Fin.ext ((h1 m₁ w v hw).trans (h1 m₂ w v hw).symm)
    have hi : m₁ i = m₂ i := by
      rw [← hm₁, ← hm₂, hinc]
      exact h3 v i _ m₁ m₂ fun j hj => hoff j fun hji => hs (hji ▸ hj)
    funext j
    by_cases hj : j = i
    · subst hj
      exact hi
    · exact hoff j hj
  have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  have hT : Fintype.card (↥(inNbrs net v) → Fin T) = T ^ (inNbrs net v).card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [Finset.card_univ, Fintype.card_prod, hT] at hcard
  exact hcard

/-- Splitting off one source: `M ^ K = M · #(messages of the other sources)`. -/
theorem card_msg_split {M : ℕ} (i : Fin K) :
    Fintype.card (Fin K → Fin M) = M * Fintype.card ({j // j ≠ i} → Fin M) := by
  rw [Fintype.card_congr (Equiv.piSplitAt i (fun _ => Fin M)), Fintype.card_prod,
    Fintype.card_fin]

/-- A code with average block error at most `1/2` and a non-local demand at `v` has at most
    `2 · T ^ (in-degree of v)` messages per source. -/
theorem msg_le_of_err_le_half (net : MultiSourceDAG V K) {M T : ℕ} (hM : 0 < M)
    (edgeVal : (Fin K → Fin M) → Fin V → Fin V → Fin T)
    (dec : Fin V → Fin K → (Fin V → Fin T) → (Fin K → Fin M) → Fin M)
    (h1 : ∀ msg u v, ¬ (u.1 < v.1 ∧ net.adj u v = true) → (edgeVal msg u v).1 = 0)
    (h3 : ∀ v i inc msg₁ msg₂, (∀ j : Fin K, net.src j = v → msg₁ j = msg₂ j) →
      dec v i inc msg₁ = dec v i inc msg₂)
    {v : Fin V} {i : Fin K} (hdem : net.dem v i = true) (hs : net.src i ≠ v)
    (herr : ((Finset.univ.filter (fun msg : Fin K → Fin M =>
        ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧
          dec v i (fun w : Fin V => edgeVal msg w v) msg ≠ msg i)).card : ℝ) /
        ((M ^ K : ℕ) : ℝ) ≤ 1 / 2) :
    M ≤ 2 * T ^ (inNbrs net v).card := by
  classical
  have hMK : M ^ K = M * Fintype.card ({j // j ≠ i} → Fin M) := by
    rw [← card_msg_split i, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  set P := Fintype.card ({j // j ≠ i} → Fin M) with hP
  have hPpos : 0 < P := Fintype.card_pos_iff.2 ⟨fun _ => ⟨0, hM⟩⟩
  set E := (Finset.univ.filter (fun msg : Fin K → Fin M =>
        ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧
          dec v i (fun w : Fin V => edgeVal msg w v) msg ≠ msg i)) with hE
  set G := (Finset.univ.filter (fun msg : Fin K → Fin M =>
        ¬ ∃ (v : Fin V) (i : Fin K), net.dem v i = true ∧
          dec v i (fun w : Fin V => edgeVal msg w v) msg ≠ msg i)) with hG
  have hsum : E.card + G.card = M ^ K := by
    rw [hE, hG, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hsub : G ⊆ Finset.univ.filter fun msg : Fin K → Fin M =>
      dec v i (fun w => edgeVal msg w v) msg = msg i := by
    intro msg hmsg
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
      not_not] at hmsg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmsg v i hdem
  have hGle : G.card ≤ P * T ^ (inNbrs net v).card :=
    (Finset.card_le_card hsub).trans (card_correct_le net edgeVal dec h1 h3 hs)
  have hMKpos : (0 : ℝ) < ((M ^ K : ℕ) : ℝ) := by
    have : 0 < M ^ K := pow_pos hM K
    exact_mod_cast this
  rw [div_le_iff₀ hMKpos] at herr
  have hE2 : 2 * E.card ≤ M ^ K := by
    have : (2 * E.card : ℝ) ≤ ((M ^ K : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hkey : M * P ≤ 2 * T ^ (inNbrs net v).card * P := by
    rw [← hMK]
    calc M ^ K ≤ 2 * G.card := by omega
      _ ≤ 2 * (P * T ^ (inNbrs net v).card) := Nat.mul_le_mul_left 2 hGle
      _ = 2 * T ^ (inNbrs net v).card * P := by ring
  exact Nat.le_of_mul_le_mul_right hkey hPpos

/-- If for all large `t` the message count `⌊2^{tR}⌋` is at most `2 · (2^t)^d`, then `R ≤ d`. -/
theorem rate_le_of_msg_bound {R : ℝ} {d N : ℕ}
    (h : ∀ t : ℕ, N ≤ t → Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)) ≤ 2 * (2 ^ t) ^ d) :
    R ≤ d := by
  by_contra hlt
  push Not at hlt
  set t : ℕ := max N (Nat.ceil (2 / (R - d))) with ht
  have hRt : 2 ≤ (t : ℝ) * (R - d) := by
    have h1 : 2 / (R - d) ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N _)
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < R - d)).1 h1
    linarith
  have hfl := h t (le_max_left _ _)
  have hlt1 : (2 : ℝ) ^ ((t : ℝ) * R) < (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcast : ((Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (t * d) := by
    have : ((Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R)) : ℕ) : ℝ) ≤ ((2 * (2 ^ t) ^ d : ℕ) : ℝ) := by
      exact_mod_cast hfl
    simpa [pow_mul] using this
  have hpow : (2 : ℝ) ^ ((t : ℝ) * R) = (2 : ℝ) ^ (t * d) * (2 : ℝ) ^ ((t : ℝ) * (R - d)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) * (R - d)) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hRt
  have hA : (1 : ℝ) ≤ (2 : ℝ) ^ (t * d) := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (t * d))]

/-- **Cut bound (vanishing error).** If sink `v` demands a source `i` located elsewhere, every
    vanishing-error achievable rate is at most the in-degree of `v`. -/
theorem isAsympAchievable_le_inDeg {net : MultiSourceDAG V K} {v : Fin V} {i : Fin K}
    (hdem : net.dem v i = true) (hs : net.src i ≠ v) {R : ℝ}
    (hR : IsAsympAchievable net R) : R ≤ (inNbrs net v).card := by
  obtain ⟨-, hach⟩ := hR
  obtain ⟨N, -, hN⟩ := hach (1 / 2) (by norm_num)
  apply rate_le_of_msg_bound (N := N)
  intro t ht
  have code := hN t ht
  dsimp only at code
  obtain ⟨edgeVal, dec, h1, -, h3, herr⟩ := code
  exact (Nat.le_max_right _ _).trans
    (msg_le_of_err_le_half net (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _))
      edgeVal dec h1 h3 hdem hs herr)

/-- **Cut bound (zero error).** -/
theorem isZeroErrorAchievable_le_inDeg {net : MultiSourceDAG V K} {v : Fin V} {i : Fin K}
    (hdem : net.dem v i = true) (hs : net.src i ≠ v) {R : ℝ}
    (hR : IsZeroErrorAchievable net R) : R ≤ (inNbrs net v).card :=
  isAsympAchievable_le_inDeg hdem hs (isAsympAchievable_of_isZeroErrorAchievable hR)

theorem bddAbove_asymp {net : MultiSourceDAG V K} (h : HasNonlocalDemand net) :
    BddAbove {R : ℝ | IsAsympAchievable net R} := by
  obtain ⟨v, i, hdem, hs⟩ := h
  exact ⟨_, fun R hR => isAsympAchievable_le_inDeg hdem hs hR⟩

theorem bddAbove_zeroError {net : MultiSourceDAG V K} (h : HasNonlocalDemand net) :
    BddAbove {R : ℝ | IsZeroErrorAchievable net R} := by
  obtain ⟨v, i, hdem, hs⟩ := h
  exact ⟨_, fun R hR => isZeroErrorAchievable_le_inDeg hdem hs hR⟩

theorem dagAsympCapacity_le_inDeg {net : MultiSourceDAG V K} {v : Fin V} {i : Fin K}
    (hdem : net.dem v i = true) (hs : net.src i ≠ v) :
    dagAsympCapacity net ≤ (inNbrs net v).card :=
  csSup_le ⟨0, isAsympAchievable_zero net⟩ fun _ hR => isAsympAchievable_le_inDeg hdem hs hR

theorem dagZeroErrorCapacity_le_inDeg {net : MultiSourceDAG V K} {v : Fin V} {i : Fin K}
    (hdem : net.dem v i = true) (hs : net.src i ≠ v) :
    dagZeroErrorCapacity net ≤ (inNbrs net v).card :=
  csSup_le ⟨0, isZeroErrorAchievable_zero net⟩ fun _ hR =>
    isZeroErrorAchievable_le_inDeg hdem hs hR

theorem dagAsympCapacity_nonneg {net : MultiSourceDAG V K} (h : HasNonlocalDemand net) :
    0 ≤ dagAsympCapacity net :=
  le_csSup (bddAbove_asymp h) (isAsympAchievable_zero net)

theorem dagZeroErrorCapacity_nonneg {net : MultiSourceDAG V K} (h : HasNonlocalDemand net) :
    0 ≤ dagZeroErrorCapacity net :=
  le_csSup (bddAbove_zeroError h) (isZeroErrorAchievable_zero net)

/-! ### The degenerate case: no non-local demand -/

/-- Without a non-local demand, every `R ≥ 0` is zero-error achievable. -/
theorem isZeroErrorAchievable_of_local {net : MultiSourceDAG V K} (h : ¬ HasNonlocalDemand net)
    {R : ℝ} (hR : 0 ≤ R) : IsZeroErrorAchievable net R := by
  refine ⟨hR, 1, one_pos, fun t _ => ?_⟩
  have hc := zeroErrCode_trivial net t (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * R))))
    (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _))
    (fun v i hd => Or.inl (by by_contra hne; exact h ⟨v, i, hd, hne⟩))
  exact hc

/-- Without a non-local demand, both capacities are the junk value `0` (both sets are
    `[0, ∞)`), so they agree. -/
theorem capacities_of_local {net : MultiSourceDAG V K} (h : ¬ HasNonlocalDemand net) :
    dagZeroErrorCapacity net = 0 ∧ dagAsympCapacity net = 0 := by
  have hz : ¬ BddAbove {R : ℝ | IsZeroErrorAchievable net R} := by
    rintro ⟨B, hB⟩
    have := hB (isZeroErrorAchievable_of_local h (by positivity : (0 : ℝ) ≤ |B| + 1))
    have := le_abs_self B
    linarith
  have ha : ¬ BddAbove {R : ℝ | IsAsympAchievable net R} := by
    rintro ⟨B, hB⟩
    have := hB (isAsympAchievable_of_isZeroErrorAchievable
      (isZeroErrorAchievable_of_local h (by positivity : (0 : ℝ) ≤ |B| + 1)))
    have := le_abs_self B
    linarith
  exact ⟨Real.sSup_of_not_bddAbove hz, Real.sSup_of_not_bddAbove ha⟩

/-! ### The easy half and the reduction to the open direction -/

/-- **`C_0 ≤ C_asymp` on every network.** -/
theorem dagZeroErrorCapacity_le_dagAsympCapacity (net : MultiSourceDAG V K) :
    dagZeroErrorCapacity net ≤ dagAsympCapacity net := by
  by_cases h : HasNonlocalDemand net
  · exact csSup_le_csSup (bddAbove_asymp h) ⟨0, isZeroErrorAchievable_zero net⟩
      fun _ hR => isAsympAchievable_of_isZeroErrorAchievable hR
  · rw [(capacities_of_local h).1, (capacities_of_local h).2]

/-- The statement is equivalent to its open direction `C_asymp ≤ C_0`, on networks with a
    non-local demand. -/
theorem statement_iff : Statement ↔
    ∀ (V K : ℕ) (net : MultiSourceDAG V K), HasNonlocalDemand net →
      dagAsympCapacity net ≤ dagZeroErrorCapacity net := by
  constructor
  · intro hS V K net _
    exact (hS V K net).ge
  · intro h V K net
    by_cases hn : HasNonlocalDemand net
    · exact le_antisymm (dagZeroErrorCapacity_le_dagAsympCapacity net) (h V K net hn)
    · rw [(capacities_of_local hn).1, (capacities_of_local hn).2]

/-! ### Regression: a single unit edge -/

/-- Two vertices, one edge `0 → 1`, one source at `0` demanded at `1`. -/
def edgeNet : MultiSourceDAG 2 1 where
  adj := fun u v => decide (u.1 = 0 ∧ v.1 = 1)
  src := fun _ => 0
  dem := fun v _ => decide (v.1 = 1)

theorem edgeNet_nonlocal : HasNonlocalDemand edgeNet :=
  ⟨1, 0, rfl, by decide⟩

theorem edgeNet_inDeg : (inNbrs edgeNet 1).card = 1 := by
  decide

private lemma msgSize_one (t : ℕ) : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((t : ℝ) * 1))) = 2 ^ t := by
  rw [mul_one, Real.rpow_natCast, show ((2 : ℝ) ^ t) = ((2 ^ t : ℕ) : ℝ) by push_cast; rfl,
    Nat.floor_natCast]
  exact Nat.max_eq_right Nat.one_le_two_pow

/-- **Uncoded forwarding is a zero-error code at rate `1`**, at every blocklength. -/
theorem edgeNet_zeroError_one : IsZeroErrorAchievable edgeNet 1 := by
  refine ⟨zero_le_one, 1, one_pos, fun t _ => ?_⟩
  have hM := msgSize_one t
  dsimp only
  refine ⟨fun msg u v => if u.1 = 0 ∧ v.1 = 1 then ⟨(msg 0).1, by rw [← hM]; exact (msg 0).2⟩
      else ⟨0, Nat.two_pow_pos t⟩,
    fun v i inc msg => ⟨(inc 0).1, by rw [hM]; exact (inc 0).2⟩, ?_, ?_, ?_, ?_⟩
  · intro msg u v huv
    dsimp only
    rw [ite_eq_right]
    rintro ⟨h0, h1⟩
    exact huv ⟨by omega, decide_eq_true ⟨h0, h1⟩⟩
  · intro msg₁ msg₂ u _ hsrc v
    dsimp only
    by_cases h : u.1 = 0 ∧ v.1 = 1
    · rw [ite_eq_left h, ite_eq_left h]
      have : msg₁ 0 = msg₂ 0 := hsrc 0 (Fin.ext (by simp [edgeNet, h.1]))
      rw [this]
    · rw [ite_eq_right h, ite_eq_right h]
  · intro v i inc msg₁ msg₂ _
    rfl
  · intro msg v i hdem
    have hv : v.1 = 1 := by simpa [edgeNet] using hdem
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    apply Fin.ext
    simp [hv]

/-- **`C_0(edgeNet) = 1`.** -/
theorem dagZeroErrorCapacity_edgeNet : dagZeroErrorCapacity edgeNet = 1 := by
  apply le_antisymm
  · have := dagZeroErrorCapacity_le_inDeg (net := edgeNet) (v := 1) (i := 0) rfl (by decide)
    rwa [edgeNet_inDeg, Nat.cast_one] at this
  · exact le_csSup (bddAbove_zeroError edgeNet_nonlocal) edgeNet_zeroError_one

/-- **`C_asymp(edgeNet) = 1`.** -/
theorem dagAsympCapacity_edgeNet : dagAsympCapacity edgeNet = 1 := by
  apply le_antisymm
  · have := dagAsympCapacity_le_inDeg (net := edgeNet) (v := 1) (i := 0) rfl (by decide)
    rwa [edgeNet_inDeg, Nat.cast_one] at this
  · exact le_csSup (bddAbove_asymp edgeNet_nonlocal)
      (isAsympAchievable_of_isZeroErrorAchievable edgeNet_zeroError_one)

/-- The statement holds on the single-edge network. -/
theorem edgeNet_capacities_eq : dagZeroErrorCapacity edgeNet = dagAsympCapacity edgeNet := by
  rw [dagZeroErrorCapacity_edgeNet, dagAsympCapacity_edgeNet]

end InfoTheory.Known.Certificates.NetworkCodingZeroErrorVsVanishingError
