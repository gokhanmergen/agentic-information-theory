import InfoTheory.Known.ZeroError
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Crown reduction for the Shannon capacity

A **crown** of a graph `G` is a pair of disjoint vertex sets `(C, H)` such that `C` is a
nonempty independent set, every neighbour of `C` lies in `H`, and `H` has a matching into `C`
(an injection `m : H → C` with `h ~ m h`). Crowns are the basic reduction rule of vertex-cover
kernelization (Chor–Fellows–Juedes 2004; Abu-Khzam et al. 2007).

This file proves that removing a crown is exact for the Shannon capacity:

* `capacity_crown` — `Θ(G) = |C| + Θ(G − C − H)`.

The proof has two parts.

* `capacity_crown_eq_union` — `G` and `K̄_C + (G − C − H)` are cohomomorphically equivalent
  (maps in both directions preserving distinct non-adjacent pairs), so they have the same
  Shannon capacity. One direction is the induced inclusion; the other sends each `h ∈ H` to the
  copy of its partner `m h`.
* `capacity_union_bot` — `Θ(K̄_A + R) = |A| + Θ(R)`. The upper bound `union_bot_power_le`
  groups the codewords of `(K̄_A + R)^{⊠k}` by which coordinates lie in `R` and which letter of
  `A` sits in the others; each group is an independent set of `R^{⊠j}`. The lower bound is the
  tag-and-payload construction.

The elementary lemmas `indep_power_le_capacity_pow`, `capacity_le_of_power_bound`,
`capacity_mono_nonadj`, `sum_capacity_pattern_weights`, `union_power_lower_sum`,
`repeated_power_le` and `union_capacity_ge_indep_add` are copied (with their proofs) from
`PaperProofs/ShannonUnionProductAntiflagSupport/{Capacity,UnionSingleton}.lean`, so that this
module imports only `InfoTheory.Known.ZeroError`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityCrownReduction

open InfoTheory.Known

variable {V W : Type*} [Fintype V] [Fintype W]

/-! ## Elementary capacity lemmas (copied from the antiflag support files) -/

theorem indep_power_le_capacity_pow (G : SimpleGraph V) (k : ℕ) :
    (indepNumber (strongPower G k) : ℝ) ≤ shannonCapacity G ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [indepNumber_strongPower_zero]
  have h := pow_le_pow_left₀ (by positivity)
    (indepNumber_strongPower_rpow_le_shannonCapacity G hk) k
  rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne'] at h
  exact h

theorem capacity_le_of_power_bound (G : SimpleGraph V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k : ℕ, 0 < k → (indepNumber (strongPower G k) : ℝ) ≤ b ^ k) :
    shannonCapacity G ≤ b := by
  apply (shannonCapacity_le_iff G).2
  intro k hk
  rw [one_div]
  exact (Real.rpow_le_rpow (by positivity) (h k hk) (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast hb hk.ne')

/-- A map preserving distinct nonadjacent pairs (a homomorphism of the complements, i.e. a
cohomomorphism) is monotone for Shannon capacity. -/
theorem capacity_mono_nonadj {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ v w, v ≠ w → ¬ G.Adj v w → f v ≠ f w ∧ ¬ H.Adj (f v) (f w)) :
    shannonCapacity G ≤ shannonCapacity H := by
  classical
  apply (shannonCapacity_le_iff G).2
  intro k hk
  refine le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) (by positivity))
    (indepNumber_strongPower_rpow_le_shannonCapacity H hk)
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber (strongPower G k)
  let F (x : Fin k → V) : Fin k → W := fun i => f (x i)
  have sep {x y : Fin k → V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
      ∃ i, f (x i) ≠ f (y i) ∧ ¬ H.Adj (f (x i)) (f (y i)) := by
    by_contra! h
    refine hS x hx y hy ⟨hne, fun i => ?_⟩
    by_contra! hc
    exact (hf _ _ hc.1 hc.2).2 (h i (hf _ _ hc.1 hc.2).1)
  have hinj : Set.InjOn F (S : Set (Fin k → V)) := by
    intro x hx y hy he
    by_contra hne
    obtain ⟨i, hi, _⟩ := sep hx hy hne
    exact hi (congrFun he i)
  have hI : IsIndepSet (strongPower H k) (S.image F) := by
    intro x hx y hy ha
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi, hij⟩ := sep hx' hy' (fun he => ha.1 (congrArg F he))
    exact (ha.2 i).elim hi hij
  rw [← hSc, ← Finset.card_image_of_injOn hinj]
  exact card_le_indepNumber hI

private theorem sum_capacity_pattern_weights {A : Type*} [Fintype A] [DecidableEq A] (b : ℝ)
    (k : ℕ) :
    (∑ a : Fin k → A ⊕ Unit, b ^ Fintype.card {i : Fin k // a i = Sum.inr ()}) =
      ((Fintype.card A : ℝ) + b) ^ k := by
  classical
  let weight : A ⊕ Unit → ℝ := Sum.elim (fun _ => 1) (fun _ => b)
  have hEach (a : Fin k → A ⊕ Unit) :
      b ^ Fintype.card {i : Fin k // a i = Sum.inr ()} = ∏ i, weight (a i) := by
    rw [Fintype.card_subtype, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    cases a i <;> simp [weight]
  simp_rw [hEach]
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (A ⊕ Unit)))
    (fun _ a => weight a)
  rw [Fintype.piFinset_univ] at h
  simpa [Fintype.sum_sum_type, weight] using h.symm

private theorem union_power_lower_sum (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [DecidableEq V]
    (S : Finset V) (hS : IsIndepSet G S) (k : ℕ) :
    (∑ a : Fin k → S ⊕ Unit,
      indepNumber (strongPower H (Fintype.card {i : Fin k // a i = Sum.inr ()}))) ≤
      indepNumber (strongPower (disjointUnionGraph G H) k) := by
  classical
  let Tags := Fin k → S ⊕ Unit
  let J (a : Tags) := {i : Fin k // a i = Sum.inr ()}
  let slots (a : Tags) : J a ≃ Fin (Fintype.card (J a)) := Fintype.equivFin (J a)
  let Payload (a : Tags) := Fin (Fintype.card (J a)) → W
  let left (a : Tags) (i : Fin k) : V :=
    Sum.elim Subtype.val (fun _ => Classical.choice ‹Nonempty V›) (a i)
  let word (a : Tags) (w : Payload a) (i : Fin k) : V ⊕ W :=
    if hi : a i = Sum.inr () then Sum.inr (w (slots a ⟨i, hi⟩))
    else Sum.inl (left a i)
  have hLeft (a : Tags) (w : Payload a) (i : Fin k) (v : S) (hi : a i = Sum.inl v) :
      word a w i = Sum.inl v.val := by simp [word, left, hi]
  have hRight (a : Tags) (w : Payload a) (i : Fin k) (hi : a i = Sum.inr ()) :
      word a w i = Sum.inr (w (slots a ⟨i, hi⟩)) := by simp [word, hi]
  have hAtSlot (a : Tags) (w : Payload a) (j : Fin (Fintype.card (J a))) :
      word a w ((slots a).symm j).val = Sum.inr (w j) := by
    simpa only [Subtype.coe_eta, Equiv.apply_symm_apply] using
      hRight a w ((slots a).symm j).val ((slots a).symm j).property
  have hSameTag (a b : Tags) (x : Payload a) (y : Payload b)
      (h : ∀ i, word a x i = word b y i ∨
        (disjointUnionGraph G H).Adj (word a x i) (word b y i)) :
      a = b := by
    funext i
    have hi := h i
    cases ha : a i with
    | inl u =>
      rw [hLeft a x i u ha] at hi
      cases hb : b i with
      | inl v =>
        rw [hLeft b y i v hb] at hi
        rcases hi with he | had
        · simpa using Subtype.ext (Sum.inl.inj he)
        · exact (hS _ u.property _ v.property had).elim
      | inr v =>
        cases v
        rw [hRight b y i hb] at hi
        simp [disjointUnionGraph] at hi
    | inr u =>
      cases u
      rw [hRight a x i ha] at hi
      cases hb : b i with
      | inl v =>
        rw [hLeft b y i v hb] at hi
        simp [disjointUnionGraph] at hi
      | inr v =>
        cases v
        rfl
  have hWitness (a : Tags) := exists_indepSet_card_eq_indepNumber
    (strongPower H (Fintype.card (J a)))
  choose code hCode hSize using hWitness
  let combined := (Finset.univ : Finset Tags).sigma code
  let build (p : Sigma Payload) : Fin k → V ⊕ W := word p.1 p.2
  have hBuild : Function.Injective build := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have ht := hSameTag a b x y (fun i => Or.inl (congrFun he i))
    subst b
    have hp : x = y := by
      funext j
      have hp := congrFun he ((slots a).symm j).val
      change word a x ((slots a).symm j).val = word a y ((slots a).symm j).val at hp
      rw [hAtSlot, hAtSlot] at hp
      exact Sum.inr.inj hp
    subst y
    rfl
  have hCard : combined.card =
      ∑ a : Tags, indepNumber (strongPower H (Fintype.card (J a))) := by
    simp [combined, Finset.card_sigma, hSize]
  change (∑ a : Tags, indepNumber (strongPower H (Fintype.card (J a)))) ≤ _
  rw [← hCard, ← Finset.card_image_of_injective _ hBuild]
  apply card_le_indepNumber
  intro u hu v hv hadj
  obtain ⟨⟨a,x⟩, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨b,y⟩, hy, rfl⟩ := Finset.mem_image.mp hv
  have ht := hSameTag a b x y hadj.2
  subst b
  have hxy : x ≠ y := fun he => hadj.1 (congrArg (word a) he)
  apply hCode a _ (Finset.mem_sigma.mp hx).2 _ (Finset.mem_sigma.mp hy).2
  refine ⟨hxy, fun j => ?_⟩
  have hi := hadj.2 ((slots a).symm j).val
  change word a x ((slots a).symm j).val = word a y ((slots a).symm j).val ∨
    (disjointUnionGraph G H).Adj (word a x ((slots a).symm j).val)
      (word a y ((slots a).symm j).val) at hi
  rw [hAtSlot, hAtSlot] at hi
  simpa [disjointUnionGraph] using hi

private theorem repeated_power_le (H : SimpleGraph W) [Nonempty W] (m j : ℕ) :
    indepNumber (strongPower H m) ^ (j / m) ≤ indepNumber (strongPower H j) := by
  have hRepeat (t : ℕ) :
      indepNumber (strongPower H m) ^ t ≤ indepNumber (strongPower H (m * t)) := by
    induction t with
    | zero => simp [indepNumber_strongPower_zero]
    | succ t ht =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_le_mul_right _ ht).trans (indepNumber_strongPower_add_ge H _ _)
  have hRest : 1 ≤ indepNumber (strongPower H (j % m)) := one_le_indepNumber _
  calc
    _ ≤ indepNumber (strongPower H (m * (j / m))) := hRepeat _
    _ ≤ indepNumber (strongPower H (m * (j / m))) * indepNumber (strongPower H (j % m)) := by
      simpa using Nat.mul_le_mul_left (indepNumber (strongPower H (m * (j / m)))) hRest
    _ ≤ indepNumber (strongPower H (m * (j / m) + j % m)) :=
      indepNumber_strongPower_add_ge H _ _
    _ = _ := by rw [Nat.add_comm, Nat.mod_add_div]

/-- `α(G) + Θ(H) ≤ Θ(G + H)` (Shannon 1956, with an independent alphabet for `G`). -/
theorem union_capacity_ge_indep_add (G : SimpleGraph V) (H : SimpleGraph W)
    [Nonempty V] [Nonempty W] :
    (indepNumber G : ℝ) + shannonCapacity H ≤ shannonCapacity (disjointUnionGraph G H) := by
  classical
  let B := shannonCapacity (disjointUnionGraph G H)
  have hB : 0 < B := zero_lt_one.trans_le (one_le_shannonCapacity _)
  suffices h : shannonCapacity H ≤ B - indepNumber G by linarith
  refine (shannonCapacity_le_iff H).2 fun m hm => ?_
  let c : ℝ := indepNumber (strongPower H m)
  let r : ℝ := c ^ ((1 : ℝ) / m)
  have hc : 1 ≤ c := by
    dsimp [c]
    exact_mod_cast one_le_indepNumber (strongPower H m)
  have hr : 1 ≤ r := by
    have hPow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hc
      (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    simpa [r] using hPow
  have hrPow : r ^ m = c := by
    change (c ^ ((1 : ℝ) / m)) ^ m = c
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (by linarith) hm.ne'
  have hRate (j : ℕ) : r ^ j ≤ c * (indepNumber (strongPower H j) : ℝ) := by
    have hd := Nat.mod_add_div j m
    have hl := Nat.mod_lt j hm
    have hLength : j ≤ m * (j / m + 1) := by rw [Nat.mul_succ]; omega
    calc
      _ ≤ r ^ (m * (j / m + 1)) := pow_le_pow_right₀ hr hLength
      _ = c * c ^ (j / m) := by rw [pow_mul, hrPow, pow_succ, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        dsimp [c]
        exact_mod_cast repeated_power_le H m j
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber G
  have hPower (k : ℕ) : ((indepNumber G : ℝ) + r) ^ k ≤ c * B ^ k := by
    calc
      _ = ∑ a : Fin k → S ⊕ Unit, r ^ Fintype.card {i : Fin k // a i = Sum.inr ()} := by
        symm
        simpa [hSc] using sum_capacity_pattern_weights (A := S) r k
      _ ≤ ∑ a : Fin k → S ⊕ Unit,
          c * (indepNumber (strongPower H (Fintype.card {i : Fin k // a i = Sum.inr ()})) : ℝ) :=
        Finset.sum_le_sum (fun _ _ => hRate _)
      _ ≤ c * (indepNumber (strongPower (disjointUnionGraph G H) k) : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast union_power_lower_sum G H S hS k)
          (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (indep_power_le_capacity_pow _ _) (by linarith)
  change r ≤ B - indepNumber G
  by_contra! hTooLarge
  have hRatio : 1 < ((indepNumber G : ℝ) + r) / B := (lt_div_iff₀ hB).2 (by linarith)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c hRatio
  rw [div_pow] at hk
  exact (not_lt_of_ge ((div_le_iff₀ (pow_pos hB k)).2 (hPower k))) hk

/-! ## Additivity against an edgeless graph -/

/-- `α(K̄_A) = |A|`. -/
theorem indepNumber_bot (A : Type*) [Fintype A] :
    indepNumber (⊥ : SimpleGraph A) = Fintype.card A := by
  classical
  refine le_antisymm (indepNumber_le_card _) ?_
  have h : IsIndepSet (⊥ : SimpleGraph A) Finset.univ := fun _ _ _ _ h => by simp at h
  simpa using card_le_indepNumber h

/-- **Pattern bound.** `α((K̄_A + R)^{⊠k}) ≤ (|A| + Θ(R))^k`. Codewords with the same
pattern (which coordinates lie in `R`, and which letter of `A` occupies each other
coordinate) differ only on the `R`-coordinates, where they form an independent set of a strong
power of `R`. -/
theorem union_bot_power_le (A : Type*) [Fintype A] [DecidableEq A] (R : SimpleGraph W)
    [Nonempty W] (k : ℕ) :
    (indepNumber (strongPower (disjointUnionGraph (⊥ : SimpleGraph A) R) k) : ℝ) ≤
      ((Fintype.card A : ℝ) + shannonCapacity R) ^ k := by
  classical
  set U := disjointUnionGraph (⊥ : SimpleGraph A) R with hU
  obtain ⟨S, hS, hSc⟩ := exists_indepSet_card_eq_indepNumber (strongPower U k)
  let key : (Fin k → A ⊕ W) → (Fin k → A ⊕ Unit) := fun x i => Sum.map id (fun _ => ()) (x i)
  let J (a : Fin k → A ⊕ Unit) := {i : Fin k // a i = Sum.inr ()}
  let slots (a : Fin k → A ⊕ Unit) : J a ≃ Fin (Fintype.card (J a)) := Fintype.equivFin (J a)
  let w0 : W := Classical.choice ‹Nonempty W›
  let getR : A ⊕ W → W := Sum.elim (fun _ => w0) id
  let φ (a : Fin k → A ⊕ Unit) (x : Fin k → A ⊕ W) : Fin (Fintype.card (J a)) → W :=
    fun j => getR (x ((slots a).symm j).val)
  have sep : ∀ (a : Fin k → A ⊕ Unit) (x y : Fin k → A ⊕ W), x ∈ S → y ∈ S →
      key x = a → key y = a → x ≠ y →
      ∃ j, φ a x j ≠ φ a y j ∧ ¬ R.Adj (φ a x j) (φ a y j) := by
    intro a x y hx hy hxa hya hne
    have hnadj := hS x hx y hy
    have hex : ∃ i, x i ≠ y i ∧ ¬ U.Adj (x i) (y i) := by
      by_contra! h
      exact hnadj ⟨hne, fun i => by
        by_cases he : x i = y i
        · exact Or.inl he
        · exact Or.inr (h i he)⟩
    obtain ⟨i, hi1, hi2⟩ := hex
    have hk : key x i = key y i := by rw [hxa, hya]
    have hax : key x i = a i := by rw [hxa]
    simp only [key] at hk hax
    generalize hxi : x i = p at hi1 hi2 hk hax
    generalize hyi : y i = q at hi1 hi2 hk
    rcases p with c | r <;> rcases q with c' | r'
    · simp at hk
      exact absurd (congrArg Sum.inl hk) hi1
    · simp at hk
    · simp at hk
    · have hai : a i = Sum.inr () := by simpa using hax.symm
      refine ⟨slots a ⟨i, hai⟩, ?_, ?_⟩
      · simp only [φ, Equiv.symm_apply_apply, hxi, hyi, getR, Sum.elim_inr, id]
        exact fun h => hi1 (by rw [h])
      · simp only [φ, Equiv.symm_apply_apply, hxi, hyi, getR, Sum.elim_inr, id]
        simpa [hU, disjointUnionGraph] using hi2
  have hfib : ∀ a : Fin k → A ⊕ Unit,
      ((S.filter (fun x => key x = a)).card : ℝ) ≤ shannonCapacity R ^ Fintype.card (J a) := by
    intro a
    have hinj : Set.InjOn (φ a) (S.filter (fun x => key x = a) : Set (Fin k → A ⊕ W)) := by
      intro x hx y hy he
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      by_contra hne
      obtain ⟨j, hj, -⟩ := sep a x y hx.1 hy.1 hx.2 hy.2 hne
      exact hj (congrFun he j)
    have hI : IsIndepSet (strongPower R (Fintype.card (J a)))
        ((S.filter (fun x => key x = a)).image (φ a)) := by
      intro u hu v hv hadj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_filter] at hx hy
      have hne : x ≠ y := fun he => hadj.1 (by rw [he])
      obtain ⟨j, hj1, hj2⟩ := sep a x y hx.1 hy.1 hx.2 hy.2 hne
      rcases hadj.2 j with h | h
      · exact hj1 h
      · exact hj2 h
    calc ((S.filter (fun x => key x = a)).card : ℝ)
        = (((S.filter (fun x => key x = a)).image (φ a)).card : ℝ) := by
          rw [Finset.card_image_of_injOn hinj]
      _ ≤ (indepNumber (strongPower R (Fintype.card (J a))) : ℝ) := by
          exact_mod_cast card_le_indepNumber hI
      _ ≤ _ := indep_power_le_capacity_pow R _
  calc (indepNumber (strongPower U k) : ℝ) = (S.card : ℝ) := by rw [hSc]
    _ = ∑ a : Fin k → A ⊕ Unit, ((S.filter (fun x => key x = a)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := key) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
        push_cast
        rfl
    _ ≤ ∑ a : Fin k → A ⊕ Unit, shannonCapacity R ^ Fintype.card (J a) :=
        Finset.sum_le_sum fun a _ => hfib a
    _ = _ := sum_capacity_pattern_weights (shannonCapacity R) k

/-- **Additivity against an edgeless graph:** `Θ(K̄_A + R) = |A| + Θ(R)`. -/
theorem capacity_union_bot (A : Type*) [Fintype A] [Nonempty A] (R : SimpleGraph W)
    [Nonempty W] :
    shannonCapacity (disjointUnionGraph (⊥ : SimpleGraph A) R) =
      Fintype.card A + shannonCapacity R := by
  classical
  apply le_antisymm
  · exact capacity_le_of_power_bound _
      (add_nonneg (Nat.cast_nonneg _) (shannonCapacity_nonneg R))
      fun k _ => union_bot_power_le A R k
  · simpa [indepNumber_bot] using union_capacity_ge_indep_add (⊥ : SimpleGraph A) R

/-! ## The crown reduction -/

/-- `(C, H, m)` is a **crown** of `G`: `C` and `H` are disjoint, `C` is independent, every
neighbour of a vertex of `C` lies in `H`, and `m` matches `H` injectively into `C` along edges. -/
structure IsCrown (G : SimpleGraph V) (C H : Finset V) (m : V → V) : Prop where
  disj : Disjoint C H
  indep : ∀ c ∈ C, ∀ c' ∈ C, ¬ G.Adj c c'
  nbhd : ∀ c ∈ C, ∀ v, G.Adj c v → v ∈ H
  match_mem : ∀ h ∈ H, m h ∈ C
  match_adj : ∀ h ∈ H, G.Adj h (m h)
  match_inj : ∀ h ∈ H, ∀ h' ∈ H, m h = m h' → h = h'

/-- The graph left after deleting a crown `(C, H)`. -/
def rest (G : SimpleGraph V) (C H : Finset V) : SimpleGraph {v : V // v ∉ C ∧ v ∉ H} :=
  G.comap Subtype.val

/-- **Cohomomorphic equivalence.** `Θ(G) = Θ(K̄_C + (G − C − H))` for every crown. -/
theorem capacity_crown_eq_union [DecidableEq V] (G : SimpleGraph V) (C H : Finset V)
    (m : V → V) (hc : IsCrown G C H m) :
    shannonCapacity G =
      shannonCapacity (disjointUnionGraph (⊥ : SimpleGraph C) (rest G C H)) := by
  classical
  apply le_antisymm
  · -- `G → K̄_C + R`: `C` to itself, `h ∈ H` to its partner `m h`, the rest to itself.
    let g : V → C ⊕ {v : V // v ∉ C ∧ v ∉ H} := fun v =>
      if hv : v ∈ C then Sum.inl ⟨v, hv⟩
      else if hh : v ∈ H then Sum.inl ⟨m v, hc.match_mem v hh⟩
      else Sum.inr ⟨v, hv, hh⟩
    refine capacity_mono_nonadj g fun v w hne hnadj => ?_
    by_cases hvC : v ∈ C <;> by_cases hwC : w ∈ C
    · simp only [g, hvC, hwC, dite_true]
      refine ⟨fun h => hne (by simpa using h), ?_⟩
      simp [disjointUnionGraph]
    · by_cases hwH : w ∈ H
      · simp only [g, hvC, hwC, hwH, dite_true, dite_false]
        refine ⟨fun h => ?_, by simp [disjointUnionGraph]⟩
        have h' : v = m w := by simpa using h
        exact hnadj (h' ▸ (hc.match_adj w hwH).symm)
      · simp only [g, hvC, hwC, hwH, dite_true, dite_false]
        exact ⟨by simp, by simp [disjointUnionGraph]⟩
    · by_cases hvH : v ∈ H
      · simp only [g, hvC, hwC, hvH, dite_true, dite_false]
        refine ⟨fun h => ?_, by simp [disjointUnionGraph]⟩
        have h' : m v = w := by simpa using h
        exact hnadj (h' ▸ hc.match_adj v hvH)
      · simp only [g, hvC, hwC, hvH, dite_true, dite_false]
        exact ⟨by simp, by simp [disjointUnionGraph]⟩
    · by_cases hvH : v ∈ H <;> by_cases hwH : w ∈ H
      · simp only [g, hvC, hwC, hvH, hwH, dite_false, dite_true]
        refine ⟨fun h => hne ?_, by simp [disjointUnionGraph]⟩
        exact hc.match_inj v hvH w hwH (by simpa using h)
      · simp only [g, hvC, hwC, hvH, hwH, dite_false, dite_true]
        exact ⟨by simp, by simp [disjointUnionGraph]⟩
      · simp only [g, hvC, hwC, hvH, hwH, dite_false, dite_true]
        exact ⟨by simp, by simp [disjointUnionGraph]⟩
      · simp only [g, hvC, hwC, hvH, hwH, dite_false]
        refine ⟨fun h => hne (by simpa using h), ?_⟩
        simpa [disjointUnionGraph, rest] using hnadj
  · -- `K̄_C + R → G`: the induced inclusion.
    let e : C ⊕ {v : V // v ∉ C ∧ v ∉ H} → V := Sum.elim Subtype.val Subtype.val
    refine capacity_mono_nonadj e fun p q hne hnadj => ?_
    rcases p with c | r <;> rcases q with c' | r'
    · refine ⟨fun h => hne (congrArg Sum.inl (Subtype.ext h)), ?_⟩
      exact hc.indep c c.2 c' c'.2
    · refine ⟨fun h => r'.2.1 ?_, fun h => r'.2.2 (hc.nbhd c c.2 r' h)⟩
      have h' : (c : V) = r' := h
      rw [← h']
      exact c.2
    · refine ⟨fun h => r.2.1 ?_, fun h => r.2.2 (hc.nbhd c' c'.2 r h.symm)⟩
      have h' : (r : V) = c' := h
      rw [h']
      exact c'.2
    · refine ⟨fun h => hne (congrArg Sum.inr (Subtype.ext h)), ?_⟩
      have h' : ¬ G.Adj (r : V) r' := by simpa [disjointUnionGraph, rest] using hnadj
      exact h'

/-- **Crown reduction for the Shannon capacity.** If `(C, H, m)` is a crown of `G` with `C`
nonempty and some vertex outside `C ∪ H`, then `Θ(G) = |C| + Θ(G − C − H)`. -/
theorem capacity_crown [DecidableEq V] (G : SimpleGraph V) (C H : Finset V) (m : V → V)
    (hc : IsCrown G C H m) (hC : C.Nonempty) [Nonempty {v : V // v ∉ C ∧ v ∉ H}] :
    shannonCapacity G = C.card + shannonCapacity (rest G C H) := by
  have : Nonempty C := hC.coe_sort
  rw [capacity_crown_eq_union G C H m hc, capacity_union_bot, Fintype.card_coe]

run_cmd do
  for result in #[``capacity_mono_nonadj, ``union_capacity_ge_indep_add, ``indepNumber_bot,
      ``union_bot_power_le, ``capacity_union_bot, ``capacity_crown_eq_union,
      ``capacity_crown] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShannonCapacityCrownReduction
