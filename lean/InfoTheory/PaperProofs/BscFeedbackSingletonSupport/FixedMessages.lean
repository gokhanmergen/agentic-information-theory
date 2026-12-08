import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Rewards
import InfoTheory.PaperProofs.BscFeedbackSingletonSupport.Lanes

namespace InfoTheory.PaperProofs.BscFeedbackSingleton

open Finset

/-- All current mismatch counts except one are at the secondary count or one above it. -/
private def shape {k : ℕ} (d : Fin (k+2) → ℕ) (i : Fin (k+2))
    (H : Finset (Fin (k+2))) (l x : ℕ) : Prop :=
  i ∉ H ∧ ∀ j, d j = if j = i then l else l + x + (if j ∈ H then 1 else 0)

private theorem shape_min {k : ℕ} {d : Fin (k+2) → ℕ} {i H l x}
    (h : shape d i H l x) : minimum d = l := by
  rw [minimum_eq (i := i) (fun j => by rw [h.2 i, h.2 j]; split_ifs <;> omega)]
  simp [h.2 i]

private theorem shape_total {k : ℕ} {d : Fin (k+2) → ℕ} {i H l x}
    (h : shape d i H l x) :
    ∑ j, d j = (k+2)*l + (k+1)*x + H.card := by
  have heq (j : Fin (k+2)) : d j = l + (if j = i then 0 else x) + (if j ∈ H then 1 else 0) := by
    by_cases hj : j = i
    · simp [hj, h.2 i, h.1]
    · simp only [h.2 j, if_neg hj]
  have hx : ∑ j : Fin (k+2), (if j = i then 0 else x) = (k+1)*x := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true, add_zero]
    rw [sum_congr rfl (fun j hj => if_neg (ne_of_mem_erase hj))]
    simp
  simp only [heq, sum_add_distrib, hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_filter]
  simp

private theorem shape_up {k : ℕ} {d : Fin (k+2) → ℕ} {i H l x}
    (h : shape d i H l x) : shape (update d (some i) true) i H l (x+1) := by
  refine ⟨h.1, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    simp [update, mismatch, h.2 i]
  · simp [update, mismatch, h.2 j, hj, Ne.symm hj]
    omega

private theorem shape_down_pos {k : ℕ} {d : Fin (k+2) → ℕ} {i H l x}
    (h : shape d i H l (x+1)) : shape (update d (some i) false) i H (l+1) x := by
  refine ⟨h.1, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    simp [update, mismatch, h.2 i]
  · simp [update, mismatch, h.2 j, hj, Ne.symm hj]
    omega

private theorem shape_other {k : ℕ} {H : Finset (Fin (k+2))} {i : Fin (k+2)}
    (hi : i ∉ H) (hH : H.card ≤ k) :
    ∃ j, j ≠ i ∧ j ∉ H := by
  have hc : (insert i H).card < (univ : Finset (Fin (k+2))).card := by
    rw [card_insert_of_notMem hi, card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨j, fun he => hj (he ▸ mem_insert_self _ _), fun he => hj (mem_insert_of_mem he)⟩

private theorem shape_down_zero {k : ℕ} {d : Fin (k+2) → ℕ} {i H l}
    (h : shape d i H l 0) {j : Fin (k+2)} (hji : j ≠ i) (hj : j ∉ H) :
    shape (update d (some i) false) j (insert i H) l 0 := by
  refine ⟨by simp [hji, hj], fun a => ?_⟩
  by_cases hai : a = i
  · subst a
    simp [update, mismatch, h.2 i, Ne.symm hji]
  by_cases haj : a = j
  · subst a
    simp [update, mismatch, h.2 j, hji, Ne.symm hji, hj]
  · simp [update, mismatch, h.2 a, hai, Ne.symm hai, haj]

private theorem shape_down_last {k : ℕ} {d : Fin (k+2) → ℕ} {i H l}
    (h : shape d i H l 0) {j : Fin (k+2)} (hji : j ≠ i) (hj : j ∉ H) (hcard : H.card = k) :
    shape (update d (some i) false) j ∅ l 1 := by
  have ht := shape_down_zero h hji hj
  have heq : insert j (insert i H) = (univ : Finset (Fin (k+2))) := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_insert_of_notMem ht.1, card_insert_of_notMem h.1, hcard, card_univ, Fintype.card_fin]
  refine ⟨notMem_empty _, fun a => ?_⟩
  by_cases haj : a = j
  · subst a
    rw [ht.2 j]
    simp
  · have ha : a ∈ insert i H := by
      have : a ∈ insert j (insert i H) := heq ▸ mem_univ a
      simpa [haj] using this
    simp only [ht.2 a, if_neg haj, ha, ite_true, notMem_empty, ite_false, add_zero]

/-- The terminal reward in tilted likelihood coordinates. -/
noncomputable def laneReward {k : ℕ} (a : ℝ) (s : Lane k) : ℝ :=
  a ^ s.2 / a ^ s.1.val * ((k+1 : ℕ) - (s.1.val : ℝ) + s.1.val * a ^ (k+2))

noncomputable def leafLoss {k : ℕ} (a : ℝ) (d : Fin (k+2) → ℕ) : ℝ :=
  (∑ j, a ^ ((k+2)*d j)) - a ^ ((k+2)*minimum d)

private theorem leafLoss_eq {k : ℕ} {a : ℝ} (ha : 0 < a)
    {d : Fin (k+2) → ℕ} {i H l x} (h : shape d i H l x) (hH : H.card ≤ k) :
    leafLoss a d = a ^ (∑ j, d j) * laneReward a ((⟨H.card, by omega⟩, x) : Lane k) := by
  have hsplit : (∑ j, a ^ ((k+2)*d j)) =
      (∑ j ∈ univ.erase i, a ^ ((k+2)*d j)) + a ^ ((k+2)*l) := by
    have hi : d i = l := by simpa using h.2 i
    rw [← hi, sum_erase_add _ _ (mem_univ i)]
  rw [leafLoss, hsplit, shape_min h, add_sub_cancel_right]
  have hx : ∑ j ∈ univ.erase i, a ^ ((k+2)*d j) =
      a ^ ((k+2)*(l+x)) * ((k+1 : ℕ) - (H.card : ℝ) + H.card * a^(k+2)) := by
    have hsub : H ⊆ univ.erase i := fun j hj => mem_erase.mpr ⟨
      fun hji => h.1 (hji ▸ hj), mem_univ _⟩
    rw [← sum_sdiff hsub]
    have hh (j) (hj : j ∈ H) : a ^ ((k+2)*d j) = a ^ ((k+2)*(l+x)) * a^(k+2) := by
      have hji : j ≠ i := (mem_erase.mp (hsub hj)).1
      simp [h.2 j, hji, hj, Nat.mul_add, pow_add]
    have hl (j) (hj : j ∈ univ.erase i \ H) :
        a ^ ((k+2)*d j) = a ^ ((k+2)*(l+x)) := by
      obtain ⟨hji, hjH⟩ := mem_sdiff.mp hj
      simp [h.2 j, (mem_erase.mp hji).1, hjH]
    rw [sum_congr rfl hl, sum_congr rfl hh, sum_const, sum_const, card_sdiff_of_subset hsub,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    simp only [show k+2-1 = k+1 by omega, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : H.card ≤ k+1)]
    ring
  rw [hx, shape_total h]
  simp only [laneReward]
  have he : (k+2)*(l+x) + H.card = (k+2)*l + (k+1)*x + H.card + x := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  rw [← mul_assoc, ← mul_div_assoc, ← pow_add, ← he, pow_add a ((k+2)*(l+x)) H.card]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne')]

private theorem sum_update {k : ℕ} (d : Fin (k+2) → ℕ) (i : Fin (k+2)) (y : Bool) :
    ∑ j, update d (some i) y j = (∑ j, d j) + (if y then k+1 else 1) := by
  simp only [update, Nat.cast_id, sum_add_distrib]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ i)]
  cases y <;> simp only [mismatch, Option.some.injEq, decide_true, Bool.true_eq_false, ite_false, ite_true]
  · rw [sum_congr rfl (g := fun _ => 0) (fun j hj => by simp [Ne.symm (ne_of_mem_erase hj)])]
    simp
  · rw [sum_congr rfl (g := fun _ => 1) (fun j hj => by simp [Ne.symm (ne_of_mem_erase hj)])]
    simp

/-- Sum of the unnormalized MAP error masses over output words, with
`q^n/(k+2)` factored out. Here `a^(k+2) = p/(1-p)`. -/
noncomputable def singletonLoss {k : ℕ} (a : ℝ) :
    {n : ℕ} → SingletonTree (Fin (k+2)) n → (Fin (k+2) → ℕ) → ℝ
  | _, .leaf, d => leafLoss a d
  | _, .ask q next, d =>
    singletonLoss a (next false) (update d q false) + singletonLoss a (next true) (update d q true)

private theorem fixedMessage_identity_aux {k n : ℕ} {a : ℝ} (ha : 0 < a)
    (T : SingletonTree (Fin (k+2)) n) (d : Fin (k+2) → ℕ) (i : Fin (k+2))
    (H : Finset (Fin (k+2))) (l x : ℕ) (h : shape d i H l x) (hH : H.card ≤ k)
    (hG : T.greedy d) :
    singletonLoss a T d =
      a ^ (∑ j, d j) * (a + a^(k+1))^n *
        walk (a / (a + a^(k+1))) laneDown laneUp (laneReward a) n
          ((⟨H.card, by omega⟩, x) : Lane k) := by
  induction T generalizing d i H l x with
  | leaf => simpa [singletonLoss, walk] using leafLoss_eq ha h hH
  | @ask n q next ih =>
    obtain ⟨⟨j, rfl, hj⟩, hG⟩ := hG
    have hdj : d j = l := hj.trans (shape_min h)
    have hjH : j ∉ H := by
      by_cases hji : j = i
      · simpa [hji] using h.1
      · by_contra hjH
        simp [h.2 j, hji, hjH] at hdj
        omega
    have hshape : shape d j H l x := by
      refine ⟨hjH, fun z => ?_⟩
      by_cases hji : j = i
      · simpa [hji] using h.2 z
      · have hx : x = 0 := by
          rw [h.2 j, if_neg hji, if_neg hjH] at hdj
          omega
        subst x
        by_cases hzj : z = j
        · simp [hzj, hdj]
        by_cases hzi : z = i
        · simp [hzi, Ne.symm hji, h.2 i, h.1]
        · simp [h.2 z, hzi, hzj]
    have hUp := ih true _ j H l (x+1) (shape_up hshape) hH (hG true)
    let s : Lane k := (⟨H.card, by omega⟩, x)
    have hDown : singletonLoss a (next false) (update d (some j) false) =
        a ^ (∑ z, update d (some j) false z) * (a+a^(k+1))^n *
          walk (a/(a+a^(k+1))) laneDown laneUp (laneReward a) n (laneDown s) := by
      cases x with
      | succ x =>
        simpa [s, laneDown] using
          ih false _ j H (l+1) x (shape_down_pos hshape) hH (hG false)
      | zero =>
        obtain ⟨j', hj', hj'H⟩ := shape_other hjH hH
        by_cases hlt : H.card < k
        · have hc := card_insert_of_notMem hjH
          have hiH : (insert j H).card ≤ k := by omega
          simpa [s, laneDown, hlt, hc] using ih false _ j' (insert j H) l 0
            (shape_down_zero hshape hj' hj'H) hiH (hG false)
        · have he : H.card = k := by omega
          simpa [s, laneDown, hlt] using ih false _ j' ∅ l 1
            (shape_down_last hshape hj' hj'H he) (by simp) (hG false)
    simp only [singletonLoss, hDown, hUp, sum_update, Bool.false_eq_true, ite_true, ite_false, pow_add, walk,
      walkStep, laneUp, s]
    rw [pow_succ]
    have hne : a + a^(k+1) ≠ 0 := by positivity
    field_simp
    <;> ring

/-- Exact finite-blocklength formula for each greedy tie-breaking rule, from all-zero
initial mismatch counts. The prefactor is the expectation of `laneReward` divided
by the number of messages, and the BSC exponential factor is
`((1-p)*(a+a^(k+1)))^n`. -/
theorem fixedMessage_identity {k n : ℕ} {a : ℝ} (ha : 0 < a)
    (T : SingletonTree (Fin (k+2)) n) (hG : T.greedy (fun _ => (0 : ℕ))) :
    singletonLoss a T (fun _ => 0) = (a+a^(k+1))^n *
      walk (a/(a+a^(k+1))) laneDown laneUp (laneReward a) n ((0,0) : Lane k) := by
  have hs : shape (fun _ => 0) (0 : Fin (k+2)) ∅ 0 0 :=
    ⟨by simp, fun j => by by_cases hj : j = 0 <;> simp [hj]⟩
  simpa using fixedMessage_identity_aux ha T _ _ _ _ _ hs (by simp) hG

end InfoTheory.PaperProofs.BscFeedbackSingleton
