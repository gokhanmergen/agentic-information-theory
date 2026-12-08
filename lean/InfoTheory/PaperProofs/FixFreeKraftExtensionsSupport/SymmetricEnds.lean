import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.Extensions
import Mathlib.Algebra.Order.Chebyshev

/-! Exactly sized balanced selections in a square of allowed end blocks. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

private theorem exists_invariant_subset {X : Type*} [DecidableEq X] (f : X → X)
    (hf : Function.Involutive f) (S : Finset X) (hS : ∀ x ∈ S, f x ∈ S)
    (x : X) (hx : x ∈ S) (hfx : f x = x) (r : ℕ) (hr : r ≤ S.card) :
    ∃ D ⊆ S, D.card = r ∧ ∀ v ∈ D, f v ∈ D := by
  classical
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    by_cases heq : r = S.card
    · exact ⟨S, Subset.rfl, heq.symm, hS⟩
    by_cases heq' : r + 1 = S.card
    · refine ⟨S.erase x, erase_subset _ _, by rw [card_erase_of_mem hx]; omega, ?_⟩
      intro v hv
      obtain ⟨hvx, hv⟩ := mem_erase.mp hv
      refine mem_erase.mpr ⟨?_, hS v hv⟩
      intro he
      exact hvx (hf.injective (he.trans hfx.symm))
    by_cases hfix : ∀ v ∈ S, f v = v
    · obtain ⟨D, hD, hc⟩ := exists_subset_card_eq hr
      exact ⟨D, hD, hc, fun v hv => (hfix v (hD hv)).symm ▸ hv⟩
    push_neg at hfix
    obtain ⟨v, hv, hfv⟩ := hfix
    let T := (S.erase v).erase (f v)
    have hv' : f v ∈ S.erase v := mem_erase.mpr ⟨hfv, hS v hv⟩
    have hcard : T.card = S.card - 2 := by
      rw [show T = (S.erase v).erase (f v) by rfl, card_erase_of_mem hv',
        card_erase_of_mem hv]
      omega
    have hTx : x ∈ T := by
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hx⟩⟩
      · intro he
        have h' : x = v := hfx.symm.trans ((congrArg f he).trans (hf v))
        exact hfv (he.symm.trans h')
      · rintro rfl
        exact hfv hfx
    have hT : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hmap : ∀ y ∈ T, f y ∈ T := by
      intro y hy
      obtain ⟨hy₁, hy⟩ := mem_erase.mp hy
      obtain ⟨hy₂, hy⟩ := mem_erase.mp hy
      refine mem_erase.mpr ⟨fun he => hy₂ (hf.injective he), mem_erase.mpr ⟨?_, hS y hy⟩⟩
      intro he
      exact hy₁ (hf.injective (he.trans (hf v).symm))
    obtain ⟨D, hD, hDcard, hDmap⟩ :=
      ih T.card (by omega) T hmap hTx (by omega) rfl
    exact ⟨D, hD.trans hT, hDcard, hDmap⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

private def endsAndMiddle {b k : ℕ} (hk : 2 * b ≤ k) :
    Word α k ≃ (Word α b × Word α (k - 2 * b)) × Word α b :=
  (splitEquiv (show (b + (k - 2 * b)) + b = k by omega)).trans
    (Equiv.prodCongr (splitEquiv rfl) (Equiv.refl _))

private theorem endsAndMiddle_left {b k : ℕ} (hk : 2 * b ≤ k) (w : Word α k) :
    ((endsAndMiddle hk w).1).1 = front (by omega : b ≤ k) w := by
  simp [endsAndMiddle, splitEquiv]

private theorem endsAndMiddle_right {b k : ℕ} (hk : 2 * b ≤ k) (w : Word α k) :
    (endsAndMiddle hk w).2 = back (by omega : b ≤ k) w := rfl

private def swapTuple {X M : Type*} : (X × M) × X → (X × M) × X :=
  fun ((x, m), y) => ((y, m), x)

private def swapEnds {b k : ℕ} (hk : 2 * b ≤ k) (w : Word α k) : Word α k :=
  (endsAndMiddle hk).symm (swapTuple (endsAndMiddle hk w))

private theorem swapEnds_involutive {b k : ℕ} (hk : 2 * b ≤ k) :
    Function.Involutive (swapEnds (α := α) hk) := by
  intro w
  unfold swapEnds
  rw [(endsAndMiddle hk).apply_symm_apply]
  change (endsAndMiddle hk).symm (endsAndMiddle hk w) = w
  exact (endsAndMiddle hk).symm_apply_apply w

private theorem front_swap {b k : ℕ} (hk : 2 * b ≤ k) (w : Word α k) :
    front (by omega : b ≤ k) (swapEnds hk w) = back (by omega : b ≤ k) w := by
  rw [← endsAndMiddle_left hk, ← endsAndMiddle_right hk, swapEnds,
    (endsAndMiddle hk).apply_symm_apply]
  rfl

private theorem back_swap {b k : ℕ} (hk : 2 * b ≤ k) (w : Word α k) :
    back (by omega : b ≤ k) (swapEnds hk w) = front (by omega : b ≤ k) w := by
  rw [← endsAndMiddle_right hk, ← endsAndMiddle_left hk, swapEnds,
    (endsAndMiddle hk).apply_symm_apply]
  rfl

/-- Every integer request in a square of end blocks can be filled with exactly
equal row and column counts. -/
theorem exists_balanced_endBlocks [Nonempty α] {b k r : ℕ} (hk : 2 * b ≤ k)
    (A : Finset (Word α b)) (hr : r ≤ (endBlocks (by omega : b ≤ k) (by omega : b ≤ k) A A).card) :
    ∃ D ⊆ endBlocks (by omega : b ≤ k) (by omega : b ≤ k) A A,
      D.card = r ∧ ∀ z, (row (by omega : b ≤ k) D z).card =
        (column (by omega : b ≤ k) D z).card := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    let e := endsAndMiddle (α := α) hk
    let mid : Word α (k - 2 * b) := (wordEquiv α _) (fun _ => Classical.choice ‹Nonempty α›)
    let w := e.symm ((a, mid), a)
    have he : e w = ((a, mid), a) := e.apply_symm_apply _
    have hwfront : front (by omega : b ≤ k) w = a :=
      (endsAndMiddle_left hk _).symm.trans (congrArg (fun p => p.1.1) he)
    have hwback : back (by omega : b ≤ k) w = a :=
      (endsAndMiddle_right hk _).symm.trans (congrArg Prod.snd he)
    have hw := (mem_endBlocks ..).2 ⟨hwfront ▸ ha, hwback ▸ ha⟩
    have hfw : swapEnds hk w = w := by
      change e.symm (swapTuple (e w)) = w
      rw [he]
      rfl
    have hmap (v : Word α k) (hv : v ∈ endBlocks (by omega : b ≤ k) (by omega : b ≤ k) A A) :
        swapEnds hk v ∈ endBlocks (by omega : b ≤ k) (by omega : b ≤ k) A A := by
      simpa [front_swap hk, back_swap hk, and_comm] using hv
    obtain ⟨D, hD, hcard, hDf⟩ :=
      exists_invariant_subset (swapEnds hk) (swapEnds_involutive hk) _ hmap w hw hfw r hr
    refine ⟨D, hD, hcard, fun z => ?_⟩
    apply card_nbij' (swapEnds hk) (swapEnds hk)
    · intro v hv
      change v ∈ row _ D z at hv
      change swapEnds hk v ∈ column _ D z
      simp only [row, column, mem_filter, back_swap hk] at hv ⊢
      exact ⟨hDf v hv.1, hv.2⟩
    · intro v hv
      change v ∈ column _ D z at hv
      change swapEnds hk v ∈ row _ D z
      simp only [row, column, mem_filter, front_swap hk] at hv ⊢
      exact ⟨hDf v hv.1, hv.2⟩
    · exact fun v _ => swapEnds_involutive hk v
    · exact fun v _ => swapEnds_involutive hk v
  · have h0 : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    have hU : endBlocks (by omega : b ≤ k) (by omega : b ≤ k) A A = ∅ := by
      ext v
      simp [h0]
    rw [hU] at hr ⊢
    exact ⟨∅, empty_subset _, by simpa [eq_comm] using hr, fun _ => by simp [row, column]⟩

/-- Every balanced row/column selection has overlap density at least the square
of its own density. -/
theorem density_sq_le_balanced_overlap [Nonempty α] {b k L : ℕ}
    (hb : b ≤ k) (hk : k ≤ L) (hL : L + b = 2 * k)
    (D : Finset (Word α k))
    (hbal : ∀ z, (row hb D z).card = (column hb D z).card) :
    density D ^ 2 ≤ density (overlap hk D) := by
  have hcard := card_eq_sum_card_fiberwise (f := front hb) (s := D)
    (t := (univ : Finset (Word α b))) (fun _ _ => mem_univ _)
  change D.card = ∑ z : Word α b, (row hb D z).card at hcard
  have hcauchy := sq_sum_le_card_mul_sum_sq
    (s := (univ : Finset (Word α b))) (f := fun z => ((row hb D z).card : ℚ))
  rw [← Nat.cast_sum, ← hcard, card_univ, card_word] at hcauchy
  push_cast at hcauchy
  have hcols : ∀ z, (column hb D z).card = (row hb D z).card := fun z => (hbal z).symm
  rw [density_overlap hb hk hL]
  simp only [hcols, ← pow_two]
  unfold density
  rw [div_pow, ← pow_mul, show k * 2 = L + b by omega, pow_add, mul_comm (_⁻¹),
    ← div_eq_mul_inv]
  have hq : 0 < (Fintype.card α : ℚ) := by positivity
  apply (div_le_div_iff₀ (mul_pos (pow_pos hq _) (pow_pos hq _)) (pow_pos hq _)).2
  have hc := mul_le_mul_of_nonneg_right hcauchy (show 0 ≤ ((Fintype.card α : ℚ) ^ L) by positivity)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hc


/-- A square of allowed end blocks realizes every exact request in the shared-block range. -/
theorem extendsBy_sharedBlocks_of_symmetric [Nonempty α]
    {C : List (List α)} {b k L r s : ℕ} (hC : IsBifix C)
    (hCb : ∀ c ∈ C, c.length ≤ b) (hb : 1 ≤ b) (hk : 2 * b ≤ k) (hL : L + b = 2 * k)
    (hsymm : allowedLeft C b = allowedRight C b)
    (hK : kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
      (s : ℚ) / (Fintype.card α : ℚ) ^ L ≤ 3 / 4) :
    ExtendsBy C k L r s := by
  obtain ⟨D₀, hD₀, hc⟩ := exists_firstLayer (m := b) (r := r) hC hCb hk (by
    have hs : 0 ≤ (s : ℚ) / (Fintype.card α : ℚ) ^ L := by positivity
    linarith)
  have hr := card_le_card hD₀
  rw [hc, ← hsymm] at hr
  obtain ⟨D, hD, hDr, hbalance⟩ := exists_balanced_endBlocks hk (allowedLeft C b) hr
  have hsq := density_sq_le_balanced_overlap (by omega : b ≤ k) (by omega : k ≤ L) hL D hbalance
  rw [hsymm] at hD
  apply extendsBy_of_overlap hC hCb (by omega) (by omega) (by omega)
    (density_allowedLeft hC hCb) (density_allowedRight hC hCb) D ?_ hDr ?_ hK
  · simpa only [hsymm] using hD
  · nlinarith only [hsq, sq_nonneg (density D - ((1 / 2 : ℚ) - kraft C))]

/-- A code with zero Kraft sum has no words and has symmetric endpoint tests. -/
theorem allowed_symm_of_zero_kraft [Nonempty α] {C : List (List α)} (b : ℕ)
    (hK : kraft C = 0) : allowedLeft C b = allowedRight C b := by
  cases C with
  | nil =>
    ext w
    simp
  | cons c C =>
    unfold kraft at hK
    simp only [List.map_cons, List.sum_cons] at hK
    have ht : 0 ≤ (List.map (fun w : List α => ((Fintype.card α : ℚ) ^ w.length)⁻¹) C).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      positivity
    have hpos : 0 < ((Fintype.card α : ℚ) ^ c.length)⁻¹ := by positivity
    linarith

/-- For a code of maximum length one, a one-letter prefix test and a one-letter
suffix test exclude the same letters. -/
theorem allowed_symm_of_length_one {C : List (List α)}
    (hC : ∀ c ∈ C, c.length ≤ 1) : allowedLeft C 1 = allowedRight C 1 := by
  ext w
  rw [mem_allowedLeft, mem_allowedRight]
  have he (c : List α) (hc : c ∈ C) : c <+: w.val ↔ c <:+ w.val := by
    cases c with
    | nil => simp
    | cons a cs =>
      have hlen := hC _ hc
      have hlen' : (a :: cs).length = w.val.length := by
        rw [w.property, List.length_cons]
        simp only [List.length_cons] at hlen
        omega
      constructor
      · intro hp
        rw [hp.eq_of_length hlen']
      · intro hp
        rw [hp.eq_of_length hlen']
  exact ⟨fun h c hc hp => h c hc ((he c hc).2 hp),
    fun h c hc hp => h c hc ((he c hc).1 hp)⟩

end InfoTheory.PaperProofs.FixFreeKraftExtensions

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.FixFreeKraftExtensions.exists_balanced_endBlocks,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.density_sq_le_balanced_overlap,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.extendsBy_sharedBlocks_of_symmetric,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.allowed_symm_of_zero_kraft,
      ``InfoTheory.PaperProofs.FixFreeKraftExtensions.allowed_symm_of_length_one] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
