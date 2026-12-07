import InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrtSupport.Codes

/-! # Achievability: `E_u(W,R) ≥ F_W/ln 2 − O(√R)` for strictly positive DMCs

A weighted Gilbert–Varshamov argument under the i.i.d. law `P^n` produces `M` codewords whose
ordered pairwise divergence costs all exceed `n(F_P − t)`.  The decoder accepts `j` when every
log-likelihood ratio against a competitor `i` is within `ηn` of the cost `μ_{ji}`. -/

namespace InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

open scoped BigOperators
open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The i.i.d. input law. -/
def inLaw (P : X → ℝ) (n : ℕ) : Fin n → X → ℝ := fun _ => P

theorem inLaw_isLaw {P : X → ℝ} (hP : IsProb P) (n : ℕ) : IsLaw (inLaw P n) :=
  ⟨fun _ x => hP.1 x, fun _ => hP.2⟩

theorem pprob_or_le {n : ℕ} {q : Fin n → Y → ℝ} (hq : IsLaw q) (A B : (Fin n → Y) → Prop) :
    pprob q (fun y => A y ∨ B y) ≤ pprob q A + pprob q B := by
  classical
  unfold pprob
  rw [← pmean_add]
  apply pmean_mono hq
  intro y
  by_cases ha : A y <;> by_cases hb : B y <;> simp [ha, hb]

theorem pprob_true {n : ℕ} {q : Fin n → Y → ℝ} (hq : IsLaw q) :
    pprob q (fun _ => True) = 1 := by
  classical
  unfold pprob
  simpa using pmean_const hq (1 : ℝ)

/-- Chernoff bound in the normalization used for the code construction. -/
theorem chernoff_dev {n : ℕ} {q : Fin n → Y → ℝ} (hq : IsLaw q) (Z : Fin n → Y → ℝ)
    (hn : 0 < n) {B t : ℝ} (hB : 0 < B) (hZ : ∀ k y, |Z k y| ≤ 2 * B)
    (hc : ∀ k, ∑ y, q k y * Z k y = 0) (ht : 0 ≤ t) (ht8 : t ≤ 8 * B) :
    pprob q (fun y => (n : ℝ) * t / 2 ≤ ∑ k, Z k (y k)) ≤
      Real.exp (-((n : ℝ) * t ^ 2 / (64 * B ^ 2))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine (pprob_sum_ge_le_exp hq Z hn (by positivity : 0 < 2 * B) hZ hc (by positivity)
    (by nlinarith)).trans_eq ?_
  congr 1
  field_simp
  ring

theorem quadForm_abs_le (W : DMC X Y) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B)
    {P : X → ℝ} (hP : IsProb P) : |quadForm W P| ≤ B := by
  unfold quadForm
  calc
    _ ≤ ∑ x, |∑ x', P x * P x' * rowDiv W x x'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ x', |P x * P x' * rowDiv W x x'| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ x', P x * P x' * B := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hP.1 x) (hP.1 x'))]
        exact mul_le_mul_of_nonneg_left (rowDiv_abs_le W hB x x')
          (mul_nonneg (hP.1 x) (hP.1 x'))
    _ = B := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hP.2]; ring

/-- Mean outgoing cost of input `a` against a `P`-random input. -/
noncomputable def fOut (W : DMC X Y) (P : X → ℝ) (a : X) : ℝ := ∑ x, P x * rowDiv W a x

/-- Mean incoming cost of input `a` from a `P`-random input. -/
noncomputable def fIn (W : DMC X Y) (P : X → ℝ) (a : X) : ℝ := ∑ x, P x * rowDiv W x a

theorem f_abs_le (W : DMC X Y) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B)
    {P : X → ℝ} (hP : IsProb P) (D : X → ℝ) (hD : ∀ x, |D x| ≤ B) :
    |∑ x, P x * D x| ≤ B := by
  calc
    _ ≤ ∑ x, |P x * D x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, P x * B := Finset.sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (hP.1 x)]
        exact mul_le_mul_of_nonneg_left (hD x) (hP.1 x)
    _ = B := by rw [← Finset.sum_mul, hP.2, one_mul]

theorem sum_fOut (W : DMC X Y) (P : X → ℝ) : ∑ a, P a * fOut W P a = quadForm W P := by
  unfold fOut quadForm
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; ring

theorem sum_fIn (W : DMC X Y) (P : X → ℝ) : ∑ a, P a * fIn W P a = quadForm W P := by
  unfold fIn quadForm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro x _; ring

/-- **Weighted Gilbert–Varshamov codebook.** -/
theorem exists_codebook (W : DMC X Y) (hW : W.IsPositive) {B : ℝ}
    (hB : ∀ s t y, |llr W s t y| ≤ B) (hB1 : 1 ≤ B) {P : X → ℝ} (hP : IsProb P)
    {n M : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 8 * B) (htF : t < quadForm W P)
    (hcount : 2 * ((M : ℝ) + 1) * Real.exp (-((n : ℝ) * t ^ 2 / (64 * B ^ 2))) < 1) :
    ∃ enc : Fin M → Fin n → X, ∀ i j, i ≠ j →
      (n : ℝ) * (quadForm W P - t) ≤ wordDiv W (enc i) (enc j) := by
  classical
  set Fq := quadForm W P with hFq
  set ε := Real.exp (-((n : ℝ) * t ^ 2 / (64 * B ^ 2))) with hε
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 < B := by linarith
  have hq := inLaw_isLaw hP n
  have hFabs : |Fq| ≤ B := quadForm_abs_le W hB hP
  have hDabs := rowDiv_abs_le W hB
  let Typ (c : Fin n → X) : Prop := (n : ℝ) * (Fq - t / 2) ≤ ∑ k, fOut W P (c k) ∧
    (n : ℝ) * (Fq - t / 2) ≤ ∑ k, fIn W P (c k)
  let Good (c w : Fin n → X) : Prop := (n : ℝ) * (Fq - t) ≤ wordDiv W c w ∧
    (n : ℝ) * (Fq - t) ≤ wordDiv W w c
  have hGood_symm : ∀ c w, Good c w → Good w c := fun c w h => ⟨h.2, h.1⟩
  have hGood_self : ∀ c, ¬ Good c c := by
    intro c h
    have := h.1
    rw [wordDiv_self W hW] at this
    nlinarith
  -- the atypical mass
  have hTyp : pprob (inLaw P n) (fun c => ¬ Typ c) ≤ 2 * ε := by
    have h1 : pprob (inLaw P n) (fun c => ¬ ((n : ℝ) * (Fq - t / 2) ≤ ∑ k, fOut W P (c k))) ≤ ε := by
      refine le_trans (pprob_mono hq fun c hc => ?_) (chernoff_dev hq (fun _ b => Fq - fOut W P b)
        hn hB0 (fun _ b => ?_) (fun _ => ?_) ht.le ht8)
      · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        linarith [lt_of_not_ge hc]
      · have := f_abs_le W hB hP (fun x => rowDiv W b x) (fun x => hDabs b x)
        calc |Fq - fOut W P b| ≤ |Fq| + |fOut W P b| := abs_sub _ _
          _ ≤ 2 * B := by unfold fOut; linarith
      · change ∑ y, P y * (Fq - fOut W P y) = 0
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2, one_mul, sum_fOut]
        ring
    have h2 : pprob (inLaw P n) (fun c => ¬ ((n : ℝ) * (Fq - t / 2) ≤ ∑ k, fIn W P (c k))) ≤ ε := by
      refine le_trans (pprob_mono hq fun c hc => ?_) (chernoff_dev hq (fun _ b => Fq - fIn W P b)
        hn hB0 (fun _ b => ?_) (fun _ => ?_) ht.le ht8)
      · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        linarith [lt_of_not_ge hc]
      · have := f_abs_le W hB hP (fun x => rowDiv W x b) (fun x => hDabs x b)
        calc |Fq - fIn W P b| ≤ |Fq| + |fIn W P b| := abs_sub _ _
          _ ≤ 2 * B := by unfold fIn; linarith
      · change ∑ y, P y * (Fq - fIn W P y) = 0
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2, one_mul, sum_fIn]
        ring
    refine le_trans (pprob_mono hq fun c hc => ?_) ((pprob_or_le hq
      (fun c => ¬ ((n : ℝ) * (Fq - t / 2) ≤ ∑ k, fOut W P (c k)))
      (fun c => ¬ ((n : ℝ) * (Fq - t / 2) ≤ ∑ k, fIn W P (c k)))).trans
      (by linarith [h1, h2]))
    by_contra h
    push Not at h
    exact hc ⟨h.1, h.2⟩
  -- the bad mass around a typical word
  have hBad : ∀ c, Typ c → pprob (inLaw P n) (fun w => ¬ Good c w) ≤ 2 * ε := by
    intro c hc
    have h1 : pprob (inLaw P n) (fun w => ¬ ((n : ℝ) * (Fq - t) ≤ wordDiv W c w)) ≤ ε := by
      refine le_trans (pprob_mono hq fun w hw => ?_)
        (chernoff_dev hq (fun k b => fOut W P (c k) - rowDiv W (c k) b)
        hn hB0 (fun k b => ?_) (fun k => ?_) ht.le ht8)
      · simp only [Finset.sum_sub_distrib]
        unfold wordDiv at hw
        nlinarith [lt_of_not_ge hw, hc.1]
      · have := f_abs_le W hB hP (fun x => rowDiv W (c k) x) (fun x => hDabs (c k) x)
        calc |fOut W P (c k) - rowDiv W (c k) b| ≤ |fOut W P (c k)| + |rowDiv W (c k) b| :=
              abs_sub _ _
          _ ≤ 2 * B := by unfold fOut; linarith [hDabs (c k) b]
      · change ∑ y, P y * (fOut W P (c k) - rowDiv W (c k) y) = 0
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2, one_mul]
        unfold fOut; ring
    have h2 : pprob (inLaw P n) (fun w => ¬ ((n : ℝ) * (Fq - t) ≤ wordDiv W w c)) ≤ ε := by
      refine le_trans (pprob_mono hq fun w hw => ?_)
        (chernoff_dev hq (fun k b => fIn W P (c k) - rowDiv W b (c k))
        hn hB0 (fun k b => ?_) (fun k => ?_) ht.le ht8)
      · simp only [Finset.sum_sub_distrib]
        unfold wordDiv at hw
        nlinarith [lt_of_not_ge hw, hc.2]
      · have := f_abs_le W hB hP (fun x => rowDiv W x (c k)) (fun x => hDabs x (c k))
        calc |fIn W P (c k) - rowDiv W b (c k)| ≤ |fIn W P (c k)| + |rowDiv W b (c k)| :=
              abs_sub _ _
          _ ≤ 2 * B := by unfold fIn; linarith [hDabs b (c k)]
      · change ∑ y, P y * (fIn W P (c k) - rowDiv W y (c k)) = 0
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2, one_mul]
        unfold fIn; ring
    refine le_trans (pprob_mono hq fun w hw => ?_) ((pprob_or_le hq
      (fun w => ¬ ((n : ℝ) * (Fq - t) ≤ wordDiv W c w))
      (fun w => ¬ ((n : ℝ) * (Fq - t) ≤ wordDiv W w c))).trans
      (by linarith [h1, h2]))
    by_contra h
    push Not at h
    exact hw ⟨h.1, h.2⟩
  -- greedy extension
  have hgrow : ∀ k ≤ M, ∃ S : Finset (Fin n → X), S.card = k ∧ (∀ c ∈ S, Typ c) ∧
      ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → Good c c' := by
    intro k
    induction k with
    | zero => intro _; exact ⟨∅, rfl, by simp, by simp⟩
    | succ k IH =>
      intro hk
      obtain ⟨S, hS, hST, hSG⟩ := IH (Nat.le_of_succ_le hk)
      let E (w : Fin n → X) : Prop := ¬ Typ w ∨ ∃ c ∈ S, ¬ Good c w
      have hE : pprob (inLaw P n) E < 1 := by
        have hU := pprob_union_le hq S (fun c w => ¬ Good c w)
        have hsum : ∑ c ∈ S, pprob (inLaw P n) (fun w => ¬ Good c w) ≤ S.card * (2 * ε) := by
          calc
            _ ≤ ∑ _c ∈ S, 2 * ε := Finset.sum_le_sum fun c hc => hBad c (hST c hc)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hkM : (S.card : ℝ) ≤ M := by
          rw [hS]; exact_mod_cast (Nat.le_of_succ_le hk)
        have hε0 : 0 ≤ ε := (Real.exp_pos _).le
        calc
          _ ≤ pprob (inLaw P n) (fun c => ¬ Typ c) +
              pprob (inLaw P n) (fun w => ∃ c ∈ S, ¬ Good c w) := pprob_or_le hq _ _
          _ ≤ 2 * ε + S.card * (2 * ε) := by linarith
          _ ≤ 2 * ((M : ℝ) + 1) * ε := by nlinarith
          _ < 1 := hcount
      obtain ⟨w, hw⟩ : ∃ w, ¬ E w := by
        by_contra h
        push Not at h
        have := pprob_mono hq (A := fun _ => True) (B := E) (fun w _ => h w)
        rw [pprob_true hq] at this
        linarith
      have hwT : Typ w := by
        by_contra h; exact hw (Or.inl h)
      have hwG : ∀ c ∈ S, Good c w := by
        intro c hc
        by_contra h; exact hw (Or.inr ⟨c, hc, h⟩)
      have hwS : w ∉ S := fun h => hGood_self w (hwG w h)
      refine ⟨insert w S, by rw [Finset.card_insert_of_notMem hwS, hS], ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact hwT
        · exact hST c hc
      · intro c hc c' hc' hne
        rcases Finset.mem_insert.mp hc with h1 | h1 <;>
          rcases Finset.mem_insert.mp hc' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; exact hGood_symm _ _ (hwG c' h2)
        · subst h2; exact hwG c h1
        · exact hSG c h1 c' h2 hne
  obtain ⟨S, hS, -, hSG⟩ := hgrow M le_rfl
  let e : Fin M ≃ S := (Fin.castOrderIso hS.symm).toEquiv.trans S.equivFin.symm
  refine ⟨fun m => (e m).1, fun i j hij => ?_⟩
  have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
  exact (hSG _ (e i).2 _ (e j).2 hne).1

/-- **Pairwise-threshold decoder.** -/
theorem exists_decoder (W : DMC X Y) (hW : W.IsPositive) {B : ℝ}
    (hB : ∀ s t y, |llr W s t y| ≤ B) (hB1 : 1 ≤ B) {n M : ℕ} (hn : 0 < n)
    (enc : Fin M → Fin n → X) {G η : ℝ} (hη : 0 < η) (hη4 : η ≤ 4 * B) (hGη : η < G)
    (hgood : ∀ i j, i ≠ j → (n : ℝ) * G ≤ wordDiv W (enc i) (enc j)) :
    ∃ dec : (Fin n → Y) → Option (Fin M),
      totalMaxError W n M enc dec ≤ M * Real.exp (-((n : ℝ) * η ^ 2 / (16 * B ^ 2))) ∧
      undetectedMaxError W n M enc dec ≤ M * Real.exp (-((n : ℝ) * (G - η))) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 < B := by linarith
  let Acc (y : Fin n → Y) (j : Fin M) : Prop := ∀ i, i ≠ j →
    wordDiv W (enc j) (enc i) - η * n ≤ wordLlr W (enc j) (enc i) y
  have huniq : ∀ y i j, Acc y i → Acc y j → i = j := by
    intro y i j hi hj
    by_contra hij
    have h1 := hi j (Ne.symm hij)
    have h2 := hj i hij
    rw [wordLlr_swap W hW] at h2
    have g1 := hgood i j hij
    have g2 := hgood j i (Ne.symm hij)
    nlinarith
  let dec (y : Fin n → Y) : Option (Fin M) :=
    if h : ∃ j, Acc y j then some (Classical.choose h) else none
  have hdec : ∀ y j, dec y = some j ↔ Acc y j := by
    intro y j
    unfold dec
    split_ifs with h
    · constructor
      · intro he
        rw [← Option.some.inj he]
        exact Classical.choose_spec h
      · intro hj
        congr 1
        exact huniq y _ j (Classical.choose_spec h) hj
    · simpa using (show ¬ Acc y j from fun hj => h ⟨j, hj⟩)
  have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  refine ⟨dec, totalMax_le_of W enc dec (by positivity) fun j => ?_,
    undetMax_le_of W enc dec (by positivity) fun i => ?_⟩
  · have hq := outLaw_isLaw W (enc j)
    have hcover : ∀ y, dec y ≠ some j → ∃ i ∈ Finset.univ.erase j,
        (n : ℝ) * (2 * η) / 2 ≤ ∑ k, (fun k (b : Y) => rowDiv W (enc j k) (enc i k) -
          llr W (enc j k) (enc i k) b) k (y k) := by
      intro y hy
      rw [Ne, hdec] at hy
      obtain ⟨i, hij, hlt⟩ : ∃ i, i ≠ j ∧
          wordLlr W (enc j) (enc i) y < wordDiv W (enc j) (enc i) - η * n := by
        by_contra hcon
        push Not at hcon
        exact hy hcon
      refine ⟨i, by simp [hij], ?_⟩
      simp only [Finset.sum_sub_distrib]
      unfold wordDiv wordLlr at hlt
      linarith
    refine (pprob_mono hq hcover).trans ((pprob_union_le hq _ _).trans ?_)
    calc
      _ ≤ ∑ _i ∈ Finset.univ.erase j, Real.exp (-((n : ℝ) * η ^ 2 / (16 * B ^ 2))) := by
        apply Finset.sum_le_sum
        intro i _
        refine (chernoff_dev hq _ hn hB0 (fun k b => ?_) (fun k => centred_llr W _ _)
          (by positivity) (by linarith)).trans_eq ?_
        · have := abs_sub (rowDiv W (enc j k) (enc i k)) (llr W (enc j k) (enc i k) b)
          linarith [rowDiv_abs_le W hB (enc j k) (enc i k), hB (enc j k) (enc i k) b]
        · congr 1; field_simp; ring
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact_mod_cast (Finset.card_erase_le).trans (by simp)
  · have hq := outLaw_isLaw W (enc i)
    have hcover : ∀ y, (∃ j, dec y = some j ∧ j ≠ i) → ∃ j ∈ Finset.univ.erase i,
        wordDiv W (enc j) (enc i) - η * n ≤ wordLlr W (enc j) (enc i) y := by
      rintro y ⟨j, hj, hji⟩
      exact ⟨j, by simp [hji], (hdec y j).mp hj i (Ne.symm hji)⟩
    refine (pprob_mono hq hcover).trans ((pprob_union_le hq _ _).trans ?_)
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, Real.exp (-((n : ℝ) * (G - η))) := by
        apply Finset.sum_le_sum
        intro j hj
        refine (pprob_llr_ge_le W hW (enc j) (enc i) _).trans (Real.exp_le_exp.mpr ?_)
        have := hgood j i (Finset.ne_of_mem_erase hj)
        nlinarith
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact_mod_cast (Finset.card_erase_le).trans (by simp)

/-- **Achievability.** For `0 < R` with `R ln 2 ≤ 1/4`,
`ln 2 · E_u(W,R) ≥ F_W − (1 + 24B)√(R ln 2) − R ln 2`. -/
theorem achievability [Nonempty X] [Nonempty Y] [DecidableEq Y] (W : DMC X Y)
    (hW : W.IsPositive) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B) (hB1 : 1 ≤ B)
    {R : ℝ} (hR : 0 < R) (hρ : R * Real.log 2 ≤ 1 / 4) :
    zeroRateValue W - (1 + 24 * B) * Real.sqrt (R * Real.log 2) - R * Real.log 2 ≤
      Real.log 2 * undetectedErrorExponent W R := by
  set ρ := R * Real.log 2 with hρdef
  have hln : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < ρ := mul_pos hR hln
  set s := Real.sqrt ρ with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hρ0
  have hs2 : s ^ 2 = ρ := Real.sq_sqrt hρ0.le
  have hs12 : s ≤ 1 / 2 := by
    rw [hsdef, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hρ
  have hB0 : 0 < B := by linarith
  obtain ⟨P, hP, hPF⟩ := exists_quadForm_gt W hs0
  set Fq := quadForm W P with hFq
  set t := 16 * B * s with htdef
  set η := 8 * B * s with hηdef
  set E := (Fq - t - η - ρ) / Real.log 2 with hEdef
  suffices hE : E ≤ undetectedErrorExponent W R by
    have := (div_le_iff₀ hln).mp hE
    nlinarith
  by_cases hEpos : E ≤ 0
  · exact hEpos.trans
      (Known.Certificates.UndetectedErrorExponentDmc.undetectedErrorExponent_nonneg W R)
  push Not at hEpos
  have hEln : E * Real.log 2 = Fq - t - η - ρ := by rw [hEdef, div_mul_cancel₀ _ hln.ne']
  have hgap : 0 < Fq - t - η - ρ := by rw [← hEln]; positivity
  apply le_csSup (undetected_bdd W hW hR)
  refine ⟨hEpos.le, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := eventually_ge_mul (by positivity : 0 < 3 * ρ) (Real.log 6 + 1)
  obtain ⟨N₂, hN₂⟩ := eventually_ge_mul (by positivity : 0 < 3 * ρ) (Real.log (2 / ε))
  obtain ⟨N₃, hN₃⟩ := eventually_ge_mul hε 1
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun n hn => ?_⟩
  have hn₀ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hN := (le_max_right 1 _).trans hn
  have h1 := hN₁ n ((le_max_left _ _).trans hN)
  have h2 := hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have h3 := hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  dsimp only
  set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) with hMdef
  obtain ⟨hMlo, hMhi⟩ := msgCount_bounds hR.le n
  rw [← hρdef] at hMlo hMhi
  have hexp4 : Real.exp (-((n : ℝ) * t ^ 2 / (64 * B ^ 2))) = Real.exp (-(4 * (n * ρ))) := by
    congr 1; rw [htdef, ← hs2]; field_simp; ring
  have hexp4' : Real.exp (-((n : ℝ) * η ^ 2 / (16 * B ^ 2))) = Real.exp (-(4 * (n * ρ))) := by
    congr 1; rw [hηdef, ← hs2]; field_simp; ring
  have h6 : 6 * Real.exp (-(3 * (n * ρ))) < 1 := by
    have : Real.log 6 < n * (3 * ρ) := by linarith
    have he := Real.exp_lt_exp.mpr this
    rw [Real.exp_log (by norm_num)] at he
    rw [show -(3 * (n * ρ)) = -(n * (3 * ρ)) by ring, Real.exp_neg]
    rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hMexp : (M : ℝ) * Real.exp (-(4 * (n * ρ))) ≤ 2 * Real.exp (-(3 * (n * ρ))) := by
    have : Real.exp (-(4 * (n * ρ))) = (Real.exp (n * ρ))⁻¹ * Real.exp (-(3 * (n * ρ))) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [this]
    have hpos := Real.exp_pos (n * ρ)
    calc
      (M : ℝ) * ((Real.exp (n * ρ))⁻¹ * Real.exp (-(3 * (n * ρ)))) =
          ((M : ℝ) * (Real.exp (n * ρ))⁻¹) * Real.exp (-(3 * (n * ρ))) := by ring
      _ ≤ 2 * Real.exp (-(3 * (n * ρ))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]; exact hMhi
  have hMexp1 : Real.exp (-(4 * (n * ρ))) ≤ Real.exp (-(3 * (n * ρ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcount : 2 * ((M : ℝ) + 1) * Real.exp (-((n : ℝ) * t ^ 2 / (64 * B ^ 2))) < 1 := by
    rw [hexp4]
    have e2 : 2 * ((M : ℝ) + 1) * Real.exp (-(4 * (n * ρ))) =
        2 * ((M : ℝ) * Real.exp (-(4 * (n * ρ)))) + 2 * Real.exp (-(4 * (n * ρ))) := by ring
    rw [e2]
    linarith
  have ht8 : t ≤ 8 * B := by rw [htdef]; nlinarith
  have hη4 : η ≤ 4 * B := by rw [hηdef]; nlinarith
  have hη0 : 0 < η := by positivity
  obtain ⟨enc, henc⟩ := exists_codebook W hW hB hB1 hP hn₀ (by positivity) ht8
    (by linarith) hcount
  obtain ⟨dec, htot, hund⟩ := exists_decoder W hW hB hB1 hn₀ enc (G := Fq - t)
    (by positivity) hη4 (by linarith) henc
  refine ⟨enc, dec, htot.trans ?_, hund.trans ?_⟩
  · rw [hexp4']
    refine hMexp.trans ?_
    have : Real.log (2 / ε) ≤ n * (3 * ρ) := h2
    have he := Real.exp_le_exp.mpr this
    rw [Real.exp_log (by positivity)] at he
    rw [show -(3 * (n * ρ)) = -(n * (3 * ρ)) by ring, Real.exp_neg]
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε] at he
    linarith
  · have hG : (n : ℝ) * (Fq - t - η) = n * (E * Real.log 2) + n * ρ := by rw [hEln]; ring
    rw [show Fq - t - η = Fq - t - η from rfl, hG, Real.rpow_def_of_pos (by norm_num)]
    have hsplit : Real.exp (-((n : ℝ) * (E * Real.log 2) + n * ρ)) =
        (Real.exp (n * ρ))⁻¹ * Real.exp (-((n : ℝ) * (E * Real.log 2))) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hpos := Real.exp_pos (n * ρ)
    calc
      (M : ℝ) * ((Real.exp (n * ρ))⁻¹ * Real.exp (-((n : ℝ) * (E * Real.log 2)))) =
          ((M : ℝ) * (Real.exp (n * ρ))⁻¹) * Real.exp (-((n : ℝ) * (E * Real.log 2))) := by ring
      _ ≤ 2 * Real.exp (-((n : ℝ) * (E * Real.log 2))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]; exact hMhi
      _ = Real.exp (Real.log 2 + -((n : ℝ) * (E * Real.log 2))) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        have : (1 : ℝ) ≤ n * ε := h3
        have h := mul_le_mul_of_nonneg_right this hln.le
        have e1 : Real.log 2 * (-(n : ℝ) * (E - ε)) =
            -((n : ℝ) * (E * Real.log 2)) + n * ε * Real.log 2 := by ring
        rw [e1]
        linarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."

end InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
