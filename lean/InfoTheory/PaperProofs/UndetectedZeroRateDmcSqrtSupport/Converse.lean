import InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrtSupport.Achievability
import InfoTheory.PaperProofs.UndetectedZeroRateDmc

/-! # Converse: `F_W − ln 2 · E_u(W,R) ≥ c √(R ln 2)` for strictly positive DMCs

Case split on the subcode `G₀` of messages all of whose competitors have divergence cost
above `n(F − κ)`.  Outside `G₀` a single close competitor suffices (Chernoff).  Inside `G₀` the
quadratic-form Plotkin bound gives rows with many near competitors, whose noise scores are
pairwise separated; the exponential-weights minoration then lowers the closest competitor's
log-likelihood ratio by order `n √ρ`. -/

namespace InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt

open scoped BigOperators
open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Centred noise score of competitor `b` under the true word `a`. -/
noncomputable def cscore (W : DMC X Y) {n : ℕ} (a b : Fin n → X) (k : Fin n) (y : Y) : ℝ :=
  rowDiv W (a k) (b k) - llr W (a k) (b k) y

theorem sum_cscore (W : DMC X Y) {n : ℕ} (a b : Fin n → X) (y : Fin n → Y) :
    ∑ k, cscore W a b k (y k) = wordDiv W a b - wordLlr W a b y := by
  simp [cscore, wordDiv, wordLlr, Finset.sum_sub_distrib]

theorem cscore_abs (W : DMC X Y) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B) {n : ℕ}
    (a b : Fin n → X) (k : Fin n) (y : Y) : |cscore W a b k y| ≤ 2 * B := by
  unfold cscore
  have := abs_sub (rowDiv W (a k) (b k)) (llr W (a k) (b k) y)
  linarith [rowDiv_abs_le W hB (a k) (b k), hB (a k) (b k) y]

/-- Reverse Markov inequality for bounded functions. -/
theorem pprob_ge_of_pmean {n : ℕ} {q : Fin n → Y → ℝ} (hq : IsLaw q) {f : (Fin n → Y) → ℝ}
    {L K : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (hf : ∀ y, f y ≤ K) (hm : L ≤ pmean q f) :
    L / (2 * K) ≤ pprob q (fun y => L / 2 ≤ f y) := by
  classical
  have hpt : ∀ y, f y ≤ L / 2 + K * (if L / 2 ≤ f y then 1 else 0) := by
    intro y
    split_ifs with h
    · linarith [hf y]
    · linarith [lt_of_not_ge h]
  have h := pmean_mono hq hpt
  rw [pmean_add, pmean_const hq, pmean_smul] at h
  rw [div_le_iff₀ (by positivity)]
  unfold pprob
  nlinarith

/-- **Rows with a close competitor.** -/
theorem row_close (W : DMC X Y) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B) (hB1 : 1 ≤ B)
    {n M : ℕ} (hn : 0 < n) (enc : Fin M → Fin n → X) (j i : Fin M) (hij : i ≠ j)
    {F κ : ℝ} (hκ : 0 < κ) (hκ8 : κ ≤ 8 * B)
    (hμ : wordDiv W (enc j) (enc i) ≤ (n : ℝ) * (F - κ)) :
    1 - Real.exp (-((n : ℝ) * κ ^ 2 / (64 * B ^ 2))) ≤
      pprob (outLaw W (enc j)) (fun y => ∃ i, i ≠ j ∧
        wordLlr W (enc j) (enc i) y ≤ (n : ℝ) * (F - κ / 2)) := by
  have hq := outLaw_isLaw W (enc j)
  have hB0 : 0 < B := by linarith
  have hbad : pprob (outLaw W (enc j)) (fun y => ¬ ∃ i, i ≠ j ∧
      wordLlr W (enc j) (enc i) y ≤ (n : ℝ) * (F - κ / 2)) ≤
      Real.exp (-((n : ℝ) * κ ^ 2 / (64 * B ^ 2))) := by
    refine le_trans (pprob_mono hq fun y hy => ?_) (chernoff_dev hq
      (fun k b => -cscore W (enc j) (enc i) k b) hn hB0
      (fun k b => by rw [abs_neg]; exact cscore_abs W hB _ _ k b)
      (fun k => ?_) hκ.le hκ8)
    · push Not at hy
      have h := hy i hij
      simp only [Finset.sum_neg_distrib]
      rw [sum_cscore]
      linarith
    · simp only [mul_neg, Finset.sum_neg_distrib, cscore, outLaw]
      rw [centred_llr, neg_zero]
  rw [pprob_compl hq] at hbad
  linarith

/-- **Rows with many separated near competitors.** -/
theorem row_far (W : DMC X Y) (hW : W.IsPositive) {B : ℝ} (hB : ∀ s t y, |llr W s t y| ≤ B)
    (hB1 : 1 ≤ B) {v : ℝ} (hv : 0 < v)
    (hvar : ∀ a s s' : X, ∀ c : ℝ, v * rowDiv W s s' ≤ ∑ y, W.trans a y * (c - llr W s s' y) ^ 2)
    {n M : ℕ} (hn : 0 < n) (enc : Fin M → Fin n → X) (j : Fin M) (N : Finset (Fin M))
    (hNj : j ∉ N) {F κ l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ) (hF : 0 < F) (hκF : κ ≤ F / 2)
    (hsepN : ∀ i ∈ N, ∀ i' ∈ N, i ≠ i' → (n : ℝ) * (F - κ) ≤ wordDiv W (enc i) (enc i'))
    (hnear : ∀ i ∈ N, wordDiv W (enc j) (enc i) < (n : ℝ) * (F + 3 * κ))
    (hcard : 2 * Real.exp (l * (θ * n)) ≤ (N.card : ℝ))
    (hκc : 7 * κ ≤ min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * F / 2) / 8)) :
    min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * F / 2) / 8) / (4 * B) ≤
      pprob (outLaw W (enc j)) (fun y => ∃ i, i ≠ j ∧
        wordLlr W (enc j) (enc i) y ≤ (n : ℝ) * (F - κ / 2)) := by
  classical
  set c₁ := min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * F / 2) / 8) with hc₁
  have hq := outLaw_isLaw W (enc j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 < B := by linarith
  have hc₁pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hNpos : 0 < N.card := by
    have : (0 : ℝ) < N.card := lt_of_lt_of_le (by positivity) hcard
    exact_mod_cast this
  haveI : Nonempty N := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hNpos
    exact ⟨⟨i, hi⟩⟩
  let g : N → Fin n → Y → ℝ := fun i k y => cscore W (enc j) (enc i.1) k y
  have hsep : ∀ i i' : N, i ≠ i' → (v * F / 2) * n ≤
      ∑ k, ∑ y, outLaw W (enc j) k y * (g i k y - g i' k y) ^ 2 := by
    intro i i' hii
    have hne : i.1 ≠ i'.1 := fun h => hii (Subtype.ext h)
    have hd := hsepN i.1 i.2 i'.1 i'.2 hne
    have hk : ∀ k, v * rowDiv W (enc i.1 k) (enc i'.1 k) ≤
        ∑ y, outLaw W (enc j) k y * (g i k y - g i' k y) ^ 2 := by
      intro k
      refine (hvar (enc j k) (enc i.1 k) (enc i'.1 k)
        (rowDiv W (enc j k) (enc i'.1 k) - rowDiv W (enc j k) (enc i.1 k))).trans_eq ?_
      apply Finset.sum_congr rfl
      intro y _
      have hs := llr_sub W hW (enc j k) (enc i.1 k) (enc i'.1 k) y
      simp only [g, cscore, outLaw]
      congr 1
      rw [← hs]
      ring
    calc
      (v * F / 2) * n ≤ v * ((n : ℝ) * (F - κ)) := by
        nlinarith [mul_nonneg (mul_nonneg hv.le hnR.le) (by linarith : (0 : ℝ) ≤ F / 2 - κ)]
      _ ≤ v * wordDiv W (enc i.1) (enc i'.1) := mul_le_mul_of_nonneg_left hd hv.le
      _ = ∑ k, v * rowDiv W (enc i.1 k) (enc i'.1 k) := by rw [wordDiv, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun k _ => hk k
  have hmin := label_minoration hq g (A := 2 * B) (l := l) (t := θ * n) (δ := v * F / 2)
    (fun i k y => cscore_abs W hB _ _ k y) (fun i k => centred_llr W _ _) hl (by positivity)
    (by positivity) hsep (by simpa using hcard)
  have hmean : c₁ * n ≤ pmean (outLaw W (enc j)) (lmax g) := by
    refine le_trans (le_of_eq ?_) hmin
    rw [hc₁, min_mul_of_nonneg _ _ hnR.le]
    congr 1 <;> ring
  have hK : ∀ y, lmax g y ≤ 2 * B * n := by
    intro y
    obtain ⟨i, hi⟩ := exists_lscore_eq_lmax g y
    rw [← hi]
    unfold lscore
    calc
      _ ≤ ∑ _k : Fin n, 2 * B := Finset.sum_le_sum fun k _ =>
          (le_abs_self _).trans (cscore_abs W hB _ _ k _)
      _ = _ := by simp; ring
  have hrm := pprob_ge_of_pmean hq (by positivity : 0 < 2 * B * n) (by positivity) hK hmean
  have he : c₁ * n / (2 * (2 * B * n)) = c₁ / (4 * B) := by field_simp; ring
  rw [he] at hrm
  refine hrm.trans (pprob_mono hq fun y hy => ?_)
  obtain ⟨i, hi⟩ := exists_lscore_eq_lmax g y
  refine ⟨i.1, fun h => hNj (h ▸ i.2), ?_⟩
  have hs : lscore g i y = wordDiv W (enc j) (enc i.1) - wordLlr W (enc j) (enc i.1) y :=
    sum_cscore W _ _ y
  have hn' := hnear i.1 i.2
  nlinarith

/-- **Assembly over good rows.** -/
theorem undet_ge_of_rows (W : DMC X Y) (hW : W.IsPositive) {n M : ℕ} (hM : 0 < M)
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M)) {p₀ T : ℝ}
    (htot : totalMaxError W n M enc dec ≤ p₀ / 2) (good : Finset (Fin M))
    (hgood : (M : ℝ) / 4 ≤ good.card)
    (hrows : ∀ j ∈ good, p₀ ≤ pprob (outLaw W (enc j)) (fun y => ∃ i, i ≠ j ∧
      wordLlr W (enc j) (enc i) y ≤ T)) :
    p₀ / 8 * Real.exp (-T) ≤ undetectedMaxError W n M enc dec := by
  classical
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hrow : ∀ j ∈ good, Real.exp (-T) * (p₀ / 2) ≤
      ∑ i ∈ Finset.univ.erase j, decodeProb W (enc i) dec j := by
    intro j hj
    have hq := outLaw_isLaw W (enc j)
    have h1 := pprob_inter_ge hq (fun y => ∃ i, i ≠ j ∧ wordLlr W (enc j) (enc i) y ≤ T)
      (fun y => dec y = some j)
    have h2 := (msgTotal_le W enc dec j).trans htot
    have h3 : p₀ / 2 ≤ pprob (outLaw W (enc j)) (fun y => dec y = some j ∧
        ∃ i, i ≠ j ∧ wordLlr W (enc j) (enc i) y ≤ T) := by
      refine le_trans ?_ (le_trans h1 (pprob_mono hq fun y h => ⟨h.2, h.1⟩))
      linarith [hrows j hj]
    exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans
      (wrong_into_ge W hW enc dec j T)
  have hsum := sum_wrong_le W enc dec
  have hgsum : (good.card : ℝ) * (Real.exp (-T) * (p₀ / 2)) ≤
      ∑ j, ∑ i ∈ Finset.univ.erase j, decodeProb W (enc i) dec j := by
    calc
      _ = ∑ _j ∈ good, Real.exp (-T) * (p₀ / 2) := by simp
      _ ≤ ∑ j ∈ good, ∑ i ∈ Finset.univ.erase j, decodeProb W (enc i) dec j :=
        Finset.sum_le_sum hrow
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        Finset.sum_nonneg fun i _ => pprob_nonneg (outLaw_isLaw W (enc i)) _
  have hp : 0 ≤ p₀ := by
    obtain ⟨j, hj⟩ : good.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < good.card := lt_of_lt_of_le (by positivity) hgood
      exact_mod_cast this
    have := (hrows j hj).trans (pprob_le_one (outLaw_isLaw W (enc j)) _)
    have h0 := (pprob_nonneg (outLaw_isLaw W (enc j)) (fun y => dec y ≠ some j)).trans
      ((msgTotal_le W enc dec j).trans htot)
    linarith
  have hx : 0 ≤ Real.exp (-T) * (p₀ / 2) := by positivity
  have h4 := mul_le_mul_of_nonneg_right hgood hx
  apply le_of_mul_le_mul_left _ hMR
  nlinarith

/-- **Finite-blocklength converse.** -/
theorem finite_converse [DecidableEq Y] (W : DMC X Y) (hW : W.IsPositive) {B : ℝ}
    (hB : ∀ s t y, |llr W s t y| ≤ B) (hB1 : 1 ≤ B) {v : ℝ} (hv : 0 < v)
    (hvar : ∀ a s s' : X, ∀ c : ℝ, v * rowDiv W s s' ≤ ∑ y, W.trans a y * (c - llr W s s' y) ^ 2)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {κ l θ : ℝ}
    (hF : 0 < zeroRateValue W) (hκ : 0 < κ) (hκF : κ ≤ zeroRateValue W / 2)
    (hl : 0 < l) (hθ : 0 < θ)
    (hκc : 7 * κ ≤ min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * zeroRateValue W / 2) / 8))
    (hp₀ : min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * zeroRateValue W / 2) / 8) /
      (4 * B) ≤ 1 / 2)
    (hcard : 2 * Real.exp (l * (θ * n)) ≤ (M : ℝ) / 4 - 1 - zeroRateValue W / (2 * κ))
    (hexp : Real.exp (-((n : ℝ) * κ ^ 2 / (64 * B ^ 2))) ≤ 1 / 2)
    (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Option (Fin M))
    (htot : totalMaxError W n M enc dec ≤
      min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * zeroRateValue W / 2) / 8) /
        (4 * B) / 2) :
    min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * zeroRateValue W / 2) / 8) /
        (4 * B) / 8 * Real.exp (-((n : ℝ) * (zeroRateValue W - κ / 2))) ≤
      undetectedMaxError W n M enc dec := by
  classical
  set F := zeroRateValue W with hFdef
  set p₀ := min (θ / 2) (l * Real.exp (-(6 * l * (2 * B))) * (v * F / 2) / 8) / (4 * B)
    with hp₀def
  have hB0 : 0 < B := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hFle : F ≤ B := by
    obtain ⟨a⟩ : Nonempty X := by
      by_contra h
      have : F = 0 := by
        rw [hFdef, zeroRateValue]
        have he : {F : ℝ | ∃ P : X → ℝ, IsProb P ∧ F = quadForm W P} = ∅ := by
          ext F'
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro P hP
          have := hP.2
          simp [not_nonempty_iff.mp h] at this
        rw [he, Real.sSup_empty]
      linarith
    rw [hFdef, zeroRateValue]
    refine csSup_le ⟨_, ⟨_, isProb_point (X := X) a, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact quadForm_le_bound W hB hP
  have hκ8 : κ ≤ 8 * B := by linarith
  let G0 := Finset.univ.filter (fun j : Fin M => ∀ i, i ≠ j →
    (n : ℝ) * (F - κ) < wordDiv W (enc j) (enc i))
  suffices hex : ∃ good : Finset (Fin M), (M : ℝ) / 4 ≤ good.card ∧ ∀ j ∈ good,
      p₀ ≤ pprob (outLaw W (enc j)) (fun y => ∃ i, i ≠ j ∧
        wordLlr W (enc j) (enc i) y ≤ (n : ℝ) * (F - κ / 2)) by
    obtain ⟨good, hg, hr⟩ := hex
    exact undet_ge_of_rows W hW hM enc dec htot good hg hr
  by_cases hG : (M : ℝ) / 2 ≤ G0.card
  · have hqf : ∀ P : X → ℝ, (∀ x, 0 ≤ P x) → ∑ x, P x = 1 →
        ∑ x, ∑ x', P x * P x' * rowDiv W x x' ≤ F :=
      fun P h1 h2 => quadForm_le_zeroRateValue W hW ⟨h1, h2⟩
    obtain ⟨good, hsub, hcardg, hgood⟩ := UndetectedZeroRateDmc.dmc_near_competitors hn
      (rowDiv W) (rowDiv_self W hW) hF.le hκ hqf G0 enc (fun i hi j hj hij =>
        ((Finset.mem_filter.mp hi).2 j (Ne.symm hij)).le)
    refine ⟨good, by linarith, fun j hj => ?_⟩
    let N := (G0.erase j).filter fun i =>
      ∑ k, rowDiv W (enc j k) (enc i k) < (n : ℝ) * (F + 3 * κ)
    apply row_far W hW hB hB1 hv hvar hn enc j N (by simp [N]) hl hθ hF hκF
    · intro i hi i' hi' hii
      have hiG : i ∈ G0 := Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1
      exact ((Finset.mem_filter.mp hiG).2 i' (Ne.symm hii)).le
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · have := hgood j hj
      linarith
    · exact hκc
  · refine ⟨Finset.univ \ G0, ?_, fun j hj => ?_⟩
    · have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G0)
      have h' : ((Finset.univ \ G0).card : ℝ) + G0.card = M := by
        exact_mod_cast (by simpa using h)
      linarith [lt_of_not_ge hG]
    · have hjG : j ∉ G0 := (Finset.mem_sdiff.mp hj).2
      simp only [G0, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hjG
      obtain ⟨i, hij, hμ⟩ := hjG
      have h := row_close W hB hB1 hn enc j i hij hκ hκ8 hμ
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
