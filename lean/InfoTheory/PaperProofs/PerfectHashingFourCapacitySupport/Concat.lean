import InfoTheory.PaperProofs.PerfectHashingFourCapacitySupport.Thm1B4

/-!
# Lemma 6: concatenated random coding with expurgation

For a probability distribution `P` on `[4]^ℓ`, let `π(P)` be the probability that four i.i.d.
draws from `P` are separated in some coordinate.  Then `π(P) < 1` and
`R₄ ≥ (1/(3ℓ)) log₂ (1/(1 - π(P)))`.

Proof (as in the paper, with ordered index 4-tuples): concatenate `N` i.i.d. blocks into each of
`L` strings; an ordered injective index tuple is "bad" (unseparated) with probability
`(1 - π)^N`; pick a realization with at most `L⁴ (1-π)^N` bad tuples and delete the first index
of each.  With `L = ⌊2^{aN/3 - 1}⌋`, `a = log₂(1/(1-π))`, at least `7L/8` strings survive and
form a 4-hash code of length `Nℓ`.
-/

open scoped BigOperators
open Finset
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingFourCapacity

/-- Four words of `[4]^ℓ` are *separated* if some coordinate shows four distinct symbols. -/
def Sep4 {ℓ : ℕ} (x : Fin 4 → (Fin ℓ → Fin 4)) : Prop :=
  ∃ t : Fin ℓ, Function.Injective (fun r => x r t)

instance {ℓ : ℕ} (x : Fin 4 → (Fin ℓ → Fin 4)) : Decidable (Sep4 x) := by
  unfold Sep4; infer_instance

/-- `π(P) = Pr[four i.i.d. draws from P are separated]`. -/
noncomputable def piSep {ℓ : ℕ} (P : (Fin ℓ → Fin 4) → ℝ) : ℝ :=
  ∑ x : Fin 4 → (Fin ℓ → Fin 4), (∏ r, P (x r)) * (if Sep4 x then 1 else 0)

/-! ### Product-measure bookkeeping -/

lemma sum_prod_eq_one {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] (P : X → ℝ)
    (hP1 : ∑ v, P v = 1) : ∑ g : ι → X, ∏ i, P (g i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) v => P v)]
  simp [hP1]

/-- Marginalization onto the coordinates `e(κ) ⊆ ι` of a product distribution. -/
lemma sum_marginal {ι κ X : Type*} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq X] (e : κ ↪ ι) (P : X → ℝ) (hP1 : ∑ v, P v = 1)
    (f : (κ → X) → ℝ) :
    ∑ g : ι → X, (∏ i, P (g i)) * f (fun k => g (e k)) = ∑ x : κ → X, (∏ k, P (x k)) * f x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun g : ι → X => fun k => g (e k)) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ g ∈ univ.filter (fun g : ι → X => (fun k => g (e k)) = x),
      (∏ i, P (g i)) * f (fun k => g (e k)) = (∏ i, P (g i)) * f x := by
    intro g hg; rw [(mem_filter.1 hg).2]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
  congr 1
  set T : ι → Finset X := fun i => univ.filter (fun v => ∀ k, e k = i → v = x k) with hTdef
  have hfib : univ.filter (fun g : ι → X => (fun k => g (e k)) = x) = Fintype.piFinset T := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · rintro rfl i k rfl; rfl
    · intro h; funext k; exact h (e k) k rfl
  rw [hfib, (Finset.prod_univ_sum (t := T) (f := fun _ v => P v)).symm]
  have hT_e : ∀ k, T (e k) = {x k} := by
    intro k; ext v
    simp only [T, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; exact h k rfl
    · rintro rfl k' hk'; rw [e.injective hk']
  have hT_out : ∀ i ∈ (univ : Finset ι), i ∉ univ.map e → ∑ v ∈ T i, P v = 1 := by
    intro i _ hi
    have : T i = univ := by
      ext v
      simp only [T, mem_filter, mem_univ, true_and, iff_true]
      intro k hk; exact absurd (mem_map.2 ⟨k, mem_univ _, hk⟩) hi
    rw [this, hP1]
  rw [← Finset.prod_subset (subset_univ (univ.map e)) hT_out, Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hT_e k, sum_singleton]

lemma piSep_le_one {ℓ : ℕ} (P : (Fin ℓ → Fin 4) → ℝ) (_hP0 : ∀ v, 0 ≤ P v)
    (hP1 : ∑ v, P v = 1) :
    1 - piSep P = ∑ x : Fin 4 → (Fin ℓ → Fin 4), (∏ r, P (x r)) * (if Sep4 x then 0 else 1) := by
  have h := sum_prod_eq_one (ι := Fin 4) P hP1
  unfold piSep
  have e : ∀ x : Fin 4 → (Fin ℓ → Fin 4), (∏ r, P (x r)) * (if Sep4 x then 0 else 1) =
      ∏ r, P (x r) - (∏ r, P (x r)) * (if Sep4 x then 1 else 0) := by
    intro x; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_sub_distrib, h]

/-- `π(P) < 1`: constant 4-tuples are never separated. -/
lemma piSep_lt_one {ℓ : ℕ} (P : (Fin ℓ → Fin 4) → ℝ) (hP0 : ∀ v, 0 ≤ P v)
    (hP1 : ∑ v, P v = 1) : piSep P < 1 := by
  classical
  have h := piSep_le_one P hP0 hP1
  have hconst : ∀ v : Fin ℓ → Fin 4, ¬ Sep4 (fun _ : Fin 4 => v) := by
    rintro v ⟨t, ht⟩
    exact absurd (ht (a₁ := 0) (a₂ := 1) rfl) (by decide)
  let emb : (Fin ℓ → Fin 4) ↪ (Fin 4 → (Fin ℓ → Fin 4)) :=
    ⟨fun v _ => v, fun v w h => congrFun h 0⟩
  have hsub : ∑ x ∈ univ.map emb, (∏ r, P (x r)) * (if Sep4 x then 0 else 1) ≤
      ∑ x : Fin 4 → (Fin ℓ → Fin 4), (∏ r, P (x r)) * (if Sep4 x then 0 else 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      mul_nonneg (prod_nonneg fun r _ => hP0 _) (by split_ifs <;> norm_num)
  rw [Finset.sum_map] at hsub
  have hpos : 0 < ∑ v : Fin ℓ → Fin 4, (∏ r, P (emb v r)) *
      (if Sep4 (emb v) then (0 : ℝ) else 1) := by
    have : ∀ v, (∏ r, P (emb v r)) * (if Sep4 (emb v) then (0 : ℝ) else 1) = P v ^ 4 := by
      intro v
      have hv : ¬ Sep4 (emb v) := hconst v
      rw [if_neg hv, mul_one]
      show (∏ _r : Fin 4, P v) = P v ^ 4
      rw [prod_const, card_univ, Fintype.card_fin]
    simp_rw [this]
    obtain ⟨v, hv⟩ : ∃ v, 0 < P v := by
      by_contra hc
      push Not at hc
      have : ∑ v, P v ≤ 0 := Finset.sum_nonpos fun v _ => hc v
      linarith
    exact lt_of_lt_of_le (by positivity)
      (Finset.single_le_sum (fun w _ => by positivity) (mem_univ v))
  linarith

/-! ### Expected number of bad index tuples -/

/-- An ordered injective index 4-tuple is *bad* for a block family `F` if no block separates it. -/
def BadAt {ℓ N L : ℕ} (F : Fin L → (Fin N → (Fin ℓ → Fin 4))) (idx : Fin 4 ↪ Fin L) : Prop :=
  ∀ j : Fin N, ¬ Sep4 (fun r => F (idx r) j)

instance {ℓ N L : ℕ} (F : Fin L → (Fin N → (Fin ℓ → Fin 4))) (idx : Fin 4 ↪ Fin L) :
    Decidable (BadAt F idx) := by unfold BadAt; infer_instance

/-- Weight of a block family under i.i.d. `P` blocks. -/
noncomputable def famWeight {ℓ N L : ℕ} (P : (Fin ℓ → Fin 4) → ℝ)
    (F : Fin L → (Fin N → (Fin ℓ → Fin 4))) : ℝ := ∏ l, ∏ j, P (F l j)

lemma expect_bad {ℓ N L : ℕ} (P : (Fin ℓ → Fin 4) → ℝ) (hP0 : ∀ v, 0 ≤ P v)
    (hP1 : ∑ v, P v = 1) (idx : Fin 4 ↪ Fin L) :
    ∑ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), famWeight P F * (if BadAt F idx then 1 else 0) =
      (1 - piSep P) ^ N := by
  classical
  let P' : (Fin N → (Fin ℓ → Fin 4)) → ℝ := fun y => ∏ j, P (y j)
  have hP'1 : ∑ y, P' y = 1 := sum_prod_eq_one P hP1
  let f : (Fin 4 → (Fin N → (Fin ℓ → Fin 4))) → ℝ :=
    fun z => if ∀ j : Fin N, ¬ Sep4 (fun r => z r j) then 1 else 0
  have h1 := sum_marginal idx P' hP'1 f
  have hL : ∑ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), famWeight P F *
      (if BadAt F idx then 1 else 0) =
      ∑ g : Fin L → (Fin N → (Fin ℓ → Fin 4)), (∏ i, P' (g i)) * f (fun k => g (idx k)) := by
    rfl
  rw [hL, h1]
  -- swap to block-major order
  let G : (Fin 4 → (Fin ℓ → Fin 4)) → ℝ := fun w => (∏ r, P (w r)) * (if Sep4 w then 0 else 1)
  have h2 : ∑ x : Fin 4 → (Fin N → (Fin ℓ → Fin 4)), (∏ k, P' (x k)) * f x =
      ∑ y : Fin N → (Fin 4 → (Fin ℓ → Fin 4)), ∏ j, G (y j) := by
    refine Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 4) (_ : Fin N) => (Fin ℓ → Fin 4)) _ _ ?_
    intro x
    simp only [Equiv.piComm_apply, G, P', f]
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    congr 1
    by_cases hall : ∀ j : Fin N, ¬ Sep4 (fun r => x r j)
    · rw [if_pos hall]
      symm
      refine Finset.prod_eq_one fun j _ => ?_
      have : ¬ Sep4 ((Equiv.piComm fun (_ : Fin 4) (_ : Fin N) => (Fin ℓ → Fin 4)) x j) := hall j
      rw [if_neg this]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      symm
      refine Finset.prod_eq_zero (mem_univ j) ?_
      have : Sep4 ((Equiv.piComm fun (_ : Fin 4) (_ : Fin N) => (Fin ℓ → Fin 4)) x j) := hj
      rw [if_pos this]
  rw [h2, ← Fintype.prod_sum (fun (_ : Fin N) w => G w), Finset.prod_const, card_univ,
    Fintype.card_fin, piSep_le_one P hP0 hP1]

lemma famWeight_nonneg {ℓ N L : ℕ} (P : (Fin ℓ → Fin 4) → ℝ) (hP0 : ∀ v, 0 ≤ P v)
    (F : Fin L → (Fin N → (Fin ℓ → Fin 4))) : 0 ≤ famWeight P F :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => hP0 _

lemma famWeight_sum {ℓ N L : ℕ} (P : (Fin ℓ → Fin 4) → ℝ) (hP1 : ∑ v, P v = 1) :
    ∑ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), famWeight P F = 1 :=
  sum_prod_eq_one (fun y : Fin N → (Fin ℓ → Fin 4) => ∏ j, P (y j)) (sum_prod_eq_one P hP1)

/-- Some realization has at most `L⁴ (1 - π)^N` bad ordered index tuples. -/
lemma exists_good_family {ℓ N L : ℕ} (P : (Fin ℓ → Fin 4) → ℝ) (hP0 : ∀ v, 0 ≤ P v)
    (hP1 : ∑ v, P v = 1) :
    ∃ F : Fin L → (Fin N → (Fin ℓ → Fin 4)),
      (((univ : Finset (Fin 4 ↪ Fin L)).filter (fun idx => BadAt F idx)).card : ℝ) ≤
        (L : ℝ) ^ 4 * (1 - piSep P) ^ N := by
  classical
  set c := (L : ℝ) ^ 4 * (1 - piSep P) ^ N with hc
  have hq0 : 0 ≤ 1 - piSep P := by linarith [piSep_lt_one P hP0 hP1]
  have hexp : ∑ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), famWeight P F *
      (((univ : Finset (Fin 4 ↪ Fin L)).filter (fun idx => BadAt F idx)).card : ℝ) ≤ c := by
    have : ∀ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), famWeight P F *
        (((univ : Finset (Fin 4 ↪ Fin L)).filter (fun idx => BadAt F idx)).card : ℝ) =
        ∑ idx : Fin 4 ↪ Fin L, famWeight P F * (if BadAt F idx then 1 else 0) := by
      intro F
      rw [← Finset.mul_sum, Finset.sum_boole]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [expect_bad P hP0 hP1]
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, hc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
    exact_mod_cast Nat.descFactorial_le_pow L 4
  by_contra hcon
  push Not at hcon
  have hW := famWeight_sum (N := N) (L := L) P hP1
  obtain ⟨F0, hF0⟩ : ∃ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), 0 < famWeight P F := by
    by_contra h
    push Not at h
    have : ∑ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), famWeight P F ≤ 0 :=
      Finset.sum_nonpos fun F _ => h F
    linarith
  have hlt : ∑ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), famWeight P F * c <
      ∑ F : Fin L → (Fin N → (Fin ℓ → Fin 4)), famWeight P F *
        (((univ : Finset (Fin 4 ↪ Fin L)).filter (fun idx => BadAt F idx)).card : ℝ) :=
    Finset.sum_lt_sum (fun F _ => mul_le_mul_of_nonneg_left (hcon F).le
      (famWeight_nonneg P hP0 F)) ⟨F0, mem_univ _, mul_lt_mul_of_pos_left (hcon F0) hF0⟩
  rw [← Finset.sum_mul, hW, one_mul] at hlt
  linarith

/-! ### From a good family to a 4-hash code -/

lemma injective_vec4 {α : Type*} {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The embedding `Fin 4 ↪ α` listing four distinct elements. -/
def emb4 {α : Type*} (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ α :=
  ⟨![a, b, c, d], injective_vec4 hab hac had hbc hbd hcd⟩

/-- Concatenation of the `N` blocks of `F l` into a word of `[4]^{Nℓ}`. -/
def concatWord {ℓ N L : ℕ} (F : Fin L → (Fin N → (Fin ℓ → Fin 4))) (l : Fin L) :
    Fin (N * ℓ) → Fin 4 :=
  fun c => F l (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

lemma concatWord_apply {ℓ N L : ℕ} (F : Fin L → (Fin N → (Fin ℓ → Fin 4))) (l : Fin L)
    (j : Fin N) (t : Fin ℓ) : concatWord F l (finProdFinEquiv (j, t)) = F l j t := by
  simp [concatWord]

/-- Expurgation: deleting the first index of every bad tuple leaves a 4-hash code of size
`≥ L - #bad` (when at least 4 indices survive). -/
lemma code_of_family {ℓ N L : ℕ} (F : Fin L → (Fin N → (Fin ℓ → Fin 4)))
    (h4 : 4 + ((univ : Finset (Fin 4 ↪ Fin L)).filter (fun idx => BadAt F idx)).card ≤ L) :
    ∃ C : Finset (Fin (N * ℓ) → Fin 4), IsFourHashCode (N * ℓ) C ∧
      L - ((univ : Finset (Fin 4 ↪ Fin L)).filter (fun idx => BadAt F idx)).card ≤ C.card := by
  classical
  set B := (univ : Finset (Fin 4 ↪ Fin L)).filter (fun idx => BadAt F idx) with hB
  set D := B.image (fun idx => idx 0) with hD
  set T := (univ : Finset (Fin L)) \ D with hT
  have hTcard : L - B.card ≤ T.card := by
    have h1 : T.card = L - D.card := by
      rw [hT, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h2 : D.card ≤ B.card := card_image_le
    omega
  have hnotD : ∀ idx : Fin 4 ↪ Fin L, idx 0 ∈ T → ¬ BadAt F idx := by
    intro idx hT0 hbad
    have : idx 0 ∈ D := mem_image.2 ⟨idx, mem_filter.2 ⟨mem_univ _, hbad⟩, rfl⟩
    exact (mem_sdiff.1 hT0).2 this
  have hinj : Set.InjOn (concatWord F) T := by
    intro l hl l' hl' heq
    by_contra hne
    have hT2 : 1 < ((T.erase l).erase l').card := by
      have := card_erase_of_mem hl
      have := card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, hl'⟩)
      omega
    obtain ⟨l2, hl2, l3, hl3, h23⟩ := one_lt_card.1 hT2
    simp only [mem_erase] at hl2 hl3
    let idx := emb4 l l' l2 l3 hne (Ne.symm hl2.2.1) (Ne.symm hl3.2.1) (Ne.symm hl2.1)
      (Ne.symm hl3.1) h23
    refine hnotD idx (by simpa [idx, emb4] using hl) ?_
    intro j ⟨t, ht⟩
    have h01 : (fun r => F (idx r) j t) 0 = (fun r => F (idx r) j t) 1 := by
      have := congrFun heq (finProdFinEquiv (j, t))
      simpa [idx, emb4, concatWord_apply] using this
    exact absurd (ht h01) (by decide)
  refine ⟨T.image (concatWord F), ?_, ?_⟩
  · intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
    obtain ⟨lx, hlx, rfl⟩ := mem_image.1 hx
    obtain ⟨ly, hly, rfl⟩ := mem_image.1 hy
    obtain ⟨lz, hlz, rfl⟩ := mem_image.1 hz
    obtain ⟨lw, hlw, rfl⟩ := mem_image.1 hw
    have ne : ∀ {u v : Fin L}, concatWord F u ≠ concatWord F v → u ≠ v :=
      fun h e => h (e ▸ rfl)
    let idx := emb4 lx ly lz lw (ne hxy) (ne hxz) (ne hxw) (ne hyz) (ne hyw) (ne hzw)
    have hgood := hnotD idx (by simpa [idx, emb4] using hlx)
    simp only [BadAt, not_forall, not_not] at hgood
    obtain ⟨j, t, ht⟩ := hgood
    refine ⟨finProdFinEquiv (j, t), ?_⟩
    simp only [concatWord_apply]
    have hne : ∀ r s : Fin 4, r ≠ s → F (idx r) j t ≠ F (idx s) j t :=
      fun r s hrs h => hrs (ht h)
    refine ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 1 2 (by decide),
      hne 1 3 (by decide), hne 2 3 (by decide)⟩
  · rw [card_image_of_injOn hinj]; exact hTcard

/-! ### Asymptotics -/

lemma log2_eq_logb (x : ℝ) : log2 x = Real.logb 2 x := rfl

set_option maxHeartbeats 800000 in
/-- **Lemma 6 (concatenated random coding with expurgation).** For every probability
distribution `P` on `[4]^ℓ` (`ℓ ≥ 1`): `π(P) < 1` and `R₄ ≥ (1/(3ℓ)) log₂ (1/(1 - π(P)))`. -/
theorem lemma6 {ℓ : ℕ} (hℓ : 0 < ℓ) (P : (Fin ℓ → Fin 4) → ℝ) (hP0 : ∀ v, 0 ≤ P v)
    (hP1 : ∑ v, P v = 1) :
    piSep P < 1 ∧ 1 / (3 * ℓ) * log2 (1 / (1 - piSep P)) ≤ fourHashRate := by
  classical
  have hlt := piSep_lt_one P hP0 hP1
  refine ⟨hlt, ?_⟩
  set q := 1 - piSep P with hq
  have hq0 : 0 < q := by linarith
  have hπ0 : 0 ≤ piSep P := by
    unfold piSep
    exact Finset.sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun r _ => hP0 _)
      (by split_ifs <;> norm_num)
  have hq1 : q ≤ 1 := by linarith
  set a := log2 (1 / q) with ha
  have hlR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  refine le_csInf InfoTheory.Known.Certificates.PerfectHashingFourCapacity.capSet_nonempty ?_
  rintro b ⟨N0, _, hb⟩
  by_contra hbr
  push Not at hbr
  have hb0 : 0 ≤ b := InfoTheory.Known.Certificates.PerfectHashingFourCapacity.nonneg_of_mem_capSet
    ⟨N0, by omega, hb⟩
  have ha0 : 0 < a := by
    have : 0 < 1 / (3 * (ℓ : ℝ)) * a := lt_of_le_of_lt hb0 hbr
    have h3 : 0 < 1 / (3 * (ℓ : ℝ)) := by positivity
    exact pos_of_mul_pos_right this h3.le
  set r := 1 / (3 * (ℓ : ℝ)) * a with hr
  -- choose the number of blocks
  set N : ℕ := N0 + ⌈15 / a⌉₊ + ⌈3 / (r - b)⌉₊ + 1 with hN
  have hNR : (0 : ℝ) < N := by positivity
  have hN15 : 15 / a ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (15 / a)
    have h2 : ((⌈15 / a⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈15 / a⌉₊ ≤ N)
    linarith
  have hN3 : 3 / (r - b) < (N : ℝ) := by
    have h1 := Nat.le_ceil (3 / (r - b))
    have h2 : ((⌈3 / (r - b)⌉₊ : ℕ) : ℝ) + 1 ≤ N := by
      exact_mod_cast (by omega : ⌈3 / (r - b)⌉₊ + 1 ≤ N)
    linarith
  set X : ℝ := (2 : ℝ) ^ (a * N / 3 - 1) with hX
  have haN : 5 ≤ a * N / 3 := by
    have := (div_le_iff₀ ha0).1 hN15
    linarith
  have hX16 : 16 ≤ X := by
    have : (2 : ℝ) ^ (4 : ℝ) ≤ X := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this; linarith
  set L : ℕ := ⌊X⌋₊ with hL
  have hL_le : (L : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hL_gt : X - 1 < (L : ℝ) := by have := Nat.lt_floor_add_one X; linarith
  have hL8 : (8 : ℝ) ≤ L := by linarith
  -- `q^N = 2^{-aN}` and `L³ q^N ≤ 1/8`
  have h2a : (2 : ℝ) ^ a = 1 / q := by
    rw [ha, log2_eq_logb, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hqN : q ^ N = (2 : ℝ) ^ (-(a * N)) := by
    have : q = ((2 : ℝ) ^ a)⁻¹ := by rw [h2a]; field_simp
    rw [this, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hL3 : (L : ℝ) ^ 3 * q ^ N ≤ 1 / 8 := by
    have h1 : (L : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 3
    have h2 : X ^ 3 * q ^ N = 1 / 8 := by
      rw [hX, hqN, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add
        (by norm_num)]
      have : (a * N / 3 - 1) * ((3 : ℕ) : ℝ) + -(a * N) = -3 := by push_cast; ring
      rw [this]; norm_num
    have hqN0 : 0 ≤ q ^ N := pow_nonneg hq0.le _
    nlinarith
  -- a good family and its code
  obtain ⟨F, hF⟩ := exists_good_family (N := N) (L := L) P hP0 hP1
  set Bc := ((univ : Finset (Fin 4 ↪ Fin L)).filter (fun idx => BadAt F idx)).card with hBc
  have hBcL : (Bc : ℝ) ≤ L / 8 := by
    have : (L : ℝ) ^ 4 * (1 - piSep P) ^ N = L * ((L : ℝ) ^ 3 * q ^ N) := by rw [← hq]; ring
    rw [this] at hF
    have := mul_le_mul_of_nonneg_left hL3 (Nat.cast_nonneg (L : ℕ))
    linarith
  have h4 : 4 + Bc ≤ L := by
    have : (4 : ℝ) + Bc ≤ L := by linarith
    exact_mod_cast this
  obtain ⟨C, hC, hCcard⟩ := code_of_family F h4
  have hCR : (7 : ℝ) / 8 * L ≤ C.card := by
    have h1 : ((L - Bc : ℕ) : ℝ) ≤ C.card := by exact_mod_cast hCcard
    rw [Nat.cast_sub (by omega)] at h1
    linarith
  have hCX : X / 4 ≤ (C.card : ℝ) := by linarith
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < C.card := by linarith
    exact_mod_cast this
  have hlogC : a * N / 3 - 3 ≤ log2 (C.card : ℝ) := by
    have h1 : log2 (X / 4) ≤ log2 (C.card : ℝ) := by
      unfold log2
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hCX)
        (Real.log_pos one_lt_two).le
    have h2 : log2 (X / 4) = a * N / 3 - 3 := by
      have e1 : (2 : ℝ) ^ (a * N / 3 - 3) = (2 : ℝ) ^ (a * N / 3 - 1) * (2 : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]; ring_nf
      have e2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      have : X / 4 = (2 : ℝ) ^ (a * N / 3 - 3) := by
        rw [e1, e2, hX]; ring
      rw [this, log2_eq_logb, Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  have hnN0 : N0 ≤ N * ℓ := by
    have : N ≤ N * ℓ := Nat.le_mul_of_pos_right N hℓ
    omega
  have hrate := hb (N * ℓ) hnN0 C hCne hC
  have hnl : (0 : ℝ) < ((N * ℓ : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hnl] at hrate
  push_cast at hrate
  -- `log₂|C| ≥ aN/3 - 3 = (r - 3/(Nℓ)) Nℓ` and `3/(Nℓ) < r - b`
  have hrb : 3 < (r - b) * N := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < r - b)).1 hN3
    linarith
  have hkey : a * N / 3 = r * (N * ℓ) := by rw [hr]; field_simp
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have : 3 ≤ (r - b) * N * ℓ := by nlinarith
  nlinarith

end InfoTheory.PaperProofs.PerfectHashingFourCapacity
