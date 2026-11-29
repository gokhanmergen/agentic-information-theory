import HLL40.Soundness

/-!
# Soundness of the certificate checker (`checkCert`)

`tighten` never removes a point of the simplex slice, the midpoint split covers the box, and
`checkCert_sound` follows by induction on the certificate.
-/

namespace InfoTheory.HLL40

open Real

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

theorem foldl_add_eq_sum (l : List Int) : l.foldl (· + ·) 0 = l.sum := by
  rw [List.sum_eq_foldl]

theorem inBox_sum : ∀ (lo hi : List Int) (p : List ℝ), InBox lo hi p →
    (lo.sum : ℝ) ≤ p.sum * 2 ^ 64 ∧ p.sum * 2 ^ 64 ≤ hi.sum
  | [], [], [], _ => by simp
  | l :: ls, h :: hs, x :: xs, hb => by
    obtain ⟨⟨h1, h2⟩, hb⟩ := hb
    obtain ⟨ih1, ih2⟩ := inBox_sum ls hs xs hb
    simp only [List.sum_cons, Int.cast_add]
    constructor <;> linarith
  | [], [], _ :: _, hb => by simp [InBox] at hb
  | [], _ :: _, _, hb => by cases ‹List ℝ› <;> simp [InBox] at hb
  | _ :: _, [], _, hb => by cases ‹List ℝ› <;> simp [InBox] at hb
  | _ :: _, _ :: _, [], hb => by simp [InBox] at hb

/-- The tightened box still contains `p` (with the rest of the vector summarised by
    `Pout`, `Hout`, `Lout`). -/
theorem inBox_tighten (slo shi : Int) : ∀ (lo hi : List Int) (p : List ℝ), InBox lo hi p →
    ∀ (Pout Hout Lout : ℝ), Pout ≤ Hout → Lout ≤ Pout → Pout + p.sum * 2 ^ 64 = 2 ^ 64 →
      Hout + hi.sum = shi → Lout + lo.sum = slo →
      InBox (List.zipWith (fun l h => max l (ONE - (shi - h))) lo hi)
        (List.zipWith (fun l h => min h (ONE - (slo - l))) lo hi) p
  | [], [], [], _, _, _, _, _, _, _, _, _ => by simp [InBox]
  | l :: ls, h :: hs, x :: xs, hb, Pout, Hout, Lout, hPH, hLP, hP, hH, hL => by
    obtain ⟨⟨h1, h2⟩, hb⟩ := hb
    obtain ⟨s1, s2⟩ := inBox_sum ls hs xs hb
    simp only [List.sum_cons] at hP hH hL
    simp only [Int.cast_add] at hH hL
    simp only [List.zipWith_cons_cons, InBox]
    refine ⟨⟨?_, ?_⟩, inBox_tighten slo shi ls hs xs hb (Pout + x * 2 ^ 64) (Hout + h) (Lout + l)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · push_cast; rw [ONE_eq]
      exact max_le h1 (by linarith)
    · push_cast; rw [ONE_eq]
      exact le_min h2 (by linarith)
  | [], [], _ :: _, hb, _, _, _, _, _, _, _, _ => by simp [InBox] at hb
  | [], _ :: _, _, hb, _, _, _, _, _, _, _, _ => by cases ‹List ℝ› <;> simp [InBox] at hb
  | _ :: _, [], _, hb, _, _, _, _, _, _, _, _ => by cases ‹List ℝ› <;> simp [InBox] at hb
  | _ :: _, _ :: _, [], hb, _, _, _, _, _, _, _, _ => by simp [InBox] at hb

theorem inBox_noCross : ∀ (lo hi : List Int) (p : List ℝ), InBox lo hi p →
    (List.zipWith (fun a b => decide (b < a)) lo hi).any id = false
  | [], [], [], _ => rfl
  | l :: ls, h :: hs, x :: xs, hb => by
    obtain ⟨⟨h1, h2⟩, hb⟩ := hb
    have : ¬ h < l := by
      intro hlt
      have : (h : ℝ) < l := by exact_mod_cast hlt
      linarith
    simp [this, inBox_noCross ls hs xs hb]
  | [], [], _ :: _, hb => by simp [InBox] at hb
  | [], _ :: _, _, hb => by cases ‹List ℝ› <;> simp [InBox] at hb
  | _ :: _, [], _, hb => by cases ‹List ℝ› <;> simp [InBox] at hb
  | _ :: _, _ :: _, [], hb => by simp [InBox] at hb

/-- `tighten` keeps every point of the slice. -/
theorem tighten_sound {lo hi : List Int} {p : List ℝ} (hp : Dom lo hi p) :
    ∃ nlo nhi, tighten lo hi = some (nlo, nhi) ∧ Dom nlo nhi p := by
  obtain ⟨hb, hs, hnn⟩ := hp
  obtain ⟨s1, s2⟩ := inBox_sum lo hi p hb
  rw [hs, one_mul] at s1 s2
  have hT := inBox_tighten (lo.foldl (· + ·) 0) (hi.foldl (· + ·) 0) lo hi p hb 0 0 0 le_rfl le_rfl
    (by rw [hs]; ring) (by rw [foldl_add_eq_sum]; ring) (by rw [foldl_add_eq_sum]; ring)
  have h1 : ¬ ONE < lo.foldl (· + ·) 0 := by
    rw [foldl_add_eq_sum]; intro h
    have : (2 : ℝ) ^ 64 < lo.sum := by rw [← ONE_eq]; exact_mod_cast h
    linarith
  have h2 : ¬ hi.foldl (· + ·) 0 < ONE := by
    rw [foldl_add_eq_sum]; intro h
    have : (hi.sum : ℝ) < 2 ^ 64 := by rw [← ONE_eq]; exact_mod_cast h
    linarith
  refine ⟨_, _, ?_, hT, hs, hnn⟩
  unfold tighten
  simp only [h1, h2, or_self, if_false, inBox_noCross _ _ _ hT, Bool.false_eq_true]

/-- Midpoint split along any axis covers the box. -/
theorem inBox_split : ∀ (lo hi : List Int) (p : List ℝ) (ax : Nat) (mid : Int), InBox lo hi p →
    InBox lo (hi.set ax mid) p ∨ InBox (lo.set ax mid) hi p
  | [], [], [], _, _, hb => Or.inl hb
  | l :: ls, h :: hs, x :: xs, 0, mid, hb => by
    obtain ⟨⟨h1, h2⟩, hb⟩ := hb
    rcases le_total (x * 2 ^ 64) (mid : ℝ) with hm | hm
    · exact Or.inl ⟨⟨h1, hm⟩, hb⟩
    · exact Or.inr ⟨⟨hm, h2⟩, hb⟩
  | l :: ls, h :: hs, x :: xs, ax + 1, mid, hb => by
    obtain ⟨hx, hb⟩ := hb
    rcases inBox_split ls hs xs ax mid hb with h' | h'
    · exact Or.inl ⟨hx, h'⟩
    · exact Or.inr ⟨hx, h'⟩
  | [], [], _ :: _, _, _, hb => by simp [InBox] at hb
  | [], _ :: _, _, _, _, hb => by cases ‹List ℝ› <;> simp [InBox] at hb
  | _ :: _, [], _, _, _, hb => by cases ‹List ℝ› <;> simp [InBox] at hb
  | _ :: _, _ :: _, [], _, _, hb => by simp [InBox] at hb

/-- **Soundness of the certificate checker.** -/
theorem checkCert_sound (hT : TableOK) {M : Model} {Tn Td : Int} (hTd : 0 < Td) {p : List ℝ}
    (hM : M.WF p.length) : ∀ (c : Cert) (lo hi : List Int), checkCert M Tn Td c lo hi = true →
    Dom lo hi p → Gval M p < (Tn : ℝ) / Td
  | .leaf, lo, hi, h, hp => checkBox_sound hT hTd h hM hp
  | .aleaf u, lo, hi, h, hp => checkBox_sound hT hTd h hM hp
  | .split l r, lo, hi, h, hp => by
    simp only [checkCert, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    rcases inBox_split lo hi p (longest lo hi) ((lo.getD (longest lo hi) 0 + hi.getD (longest lo hi) 0) / 2)
      hp.1 with hs | hs
    · obtain ⟨nlo, nhi, ht, hd⟩ := tighten_sound (p := p) ⟨hs, hp.2⟩
      rw [ht] at hl
      exact checkCert_sound hT hTd hM l nlo nhi hl hd
    · obtain ⟨nlo, nhi, ht, hd⟩ := tighten_sound (p := p) ⟨hs, hp.2⟩
      rw [ht] at hr
      exact checkCert_sound hT hTd hM r nlo nhi hr hd

/-- A job certificate covers the whole simplex. -/
theorem checkCert_root (hT : TableOK) {M : Model} {Tn Td : Int} (hTd : 0 < Td) {c : Cert}
    {p : List ℝ} (hM : M.WF p.length) (hs : p.sum = 1) (hnn : ∀ x ∈ p, 0 ≤ x)
    (h : checkCert M Tn Td c (rootBox p.length).1 (rootBox p.length).2 = true) :
    Gval M p < (Tn : ℝ) / Td := by
  have hb : InBox (List.replicate p.length 0) (List.replicate p.length ONE) p := by
    have key : ∀ q : List ℝ, (∀ x ∈ q, 0 ≤ x ∧ x ≤ 1) →
        InBox (List.replicate q.length 0) (List.replicate q.length ONE) q := by
      intro q
      induction q with
      | nil => intro _; simp [InBox]
      | cons x xs ih =>
        intro hq
        simp only [List.length_cons, List.replicate_succ, InBox]
        obtain ⟨h0, h1⟩ := hq x (by simp)
        refine ⟨⟨by simp only [Int.cast_zero]; exact mul_nonneg h0 (by positivity),
          by rw [ONE_eq]; exact mul_le_of_le_one_left (by positivity) h1⟩,
          ih fun y hy => hq y (by simp [hy])⟩
    refine key p fun x hx => ⟨hnn x hx, ?_⟩
    have := List.single_le_sum (fun y hy => hnn y hy) x hx
    linarith
  obtain ⟨nlo, nhi, ht, hd⟩ := tighten_sound (p := p) ⟨hb, hs, hnn⟩
  have : rootBox p.length = (nlo, nhi) := by
    unfold rootBox; rw [ht]; rfl
  rw [this] at h
  exact checkCert_sound hT hTd hM c nlo nhi h hd

end InfoTheory.HLL40

#print axioms InfoTheory.HLL40.checkCert_root
