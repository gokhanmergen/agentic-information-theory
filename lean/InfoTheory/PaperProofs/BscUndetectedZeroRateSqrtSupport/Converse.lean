import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Packing
import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Sudakov

/-! The noise-side converse for maximal total and maximal undetected error. -/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc

noncomputable def converseGain (p l : ℝ) : ℝ := p * (1 - p) * l / 128

noncomputable def converseThreshold (p l : ℝ) : ℝ :=
  logOdds p * ((1 - 2 * p) / 2 - converseGain p l / 6)

private theorem noiseProb_inter_le_loss {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (A B : Word n → Prop) :
    noiseProb p A - noiseProb p (fun z => ¬ B z) ≤ noiseProb p (fun z => A z ∧ B z) := by
  unfold noiseProb
  rw [← noiseMean_sub]
  exact noiseMean_mono hp hp₁ fun z => by
    by_cases ha : A z <;> by_cases hb : B z <;> simp [ha, hb]

private theorem average_bad_le {n M : ℕ} (W : DMC Bool Bool) (enc : Fin M → Word n)
    (dec : Word n → Option (Fin M)) :
    (∑ j, ∑ i ∈ Finset.univ.erase j, outputProb W (enc i) (fun y => dec y = some j)) ≤
      (M : ℝ) * undetectedMaxError W n M enc dec := by
  have hsum (i : Fin M) :
      (∑ j ∈ Finset.univ.erase i, outputProb W (enc i) (fun y => dec y = some j)) =
        outputProb W (enc i) (fun y => ∃ j, dec y = some j ∧ j ≠ i) := by
    unfold outputProb
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    cases hdy : dec y with
    | none => simp [hdy]
    | some j =>
      by_cases hji : j = i
      · subst j
        have hne (k : Fin M) (hk : k ∈ Finset.univ.erase i) : i ≠ k :=
          (Finset.ne_of_mem_erase hk).symm
        rw [Finset.sum_eq_zero]
        · simp [hdy]
        · intro k hk
          simp [hdy, hne k hk]
      · rw [Finset.sum_eq_single j]
        · simp [hdy, hji]
        · intro k _ hk
          simp [hdy, Ne.symm hk]
        · simp [hji]
  have erase_filter (j : Fin M) : Finset.univ.erase j = Finset.univ.filter (fun i => i ≠ j) := by
    ext i; simp
  calc
    _ = ∑ j, ∑ i, if i ≠ j then outputProb W (enc i) (fun y => dec y = some j) else 0 := by
      simp only [erase_filter, Finset.sum_filter]
    _ = ∑ i, ∑ j ∈ Finset.univ.erase i, outputProb W (enc i) (fun y => dec y = some j) := by
      rw [Finset.sum_comm]
      simp only [erase_filter, Finset.sum_filter, ne_comm]
    _ ≤ ∑ _ : Fin M, undetectedMaxError W n M enc dec := by
      simp_rw [hsum]
      exact Finset.sum_le_sum fun i _ => undetectedMsg_le W enc dec i
    _ = _ := by simp

private theorem wrong_on_row {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) {n M : ℕ}
    (enc : Fin M → Word n) (dec : Word n → Option (Fin M)) (j : Fin M) (t : ℝ)
    (hcorrect : totalMaxError (bsc p hp.le hp₁.le) n M enc dec ≤ 1 / 4)
    (hgood : 3 / 4 ≤ noiseProb p (fun z => ∃ i, i ≠ j ∧
      logOdds p * ((1 - 2 * p) * (hammingDistVec (enc j) (enc i) : ℝ) -
        2 * noiseScore p (diffMask (enc j) (enc i)) z) ≤ t)) :
    Real.exp (-t) / 2 ≤
      ∑ i ∈ Finset.univ.erase j, outputProb (bsc p hp.le hp₁.le) (enc i) (fun y => dec y = some j) := by
  let W := bsc p hp.le hp₁.le
  let P (z : Word n) := ∃ i, i ≠ j ∧
      logOdds p * ((1 - 2 * p) * (hammingDistVec (enc j) (enc i) : ℝ) -
        2 * noiseScore p (diffMask (enc j) (enc i)) z) ≤ t
  let Q (z : Word n) := dec (translate (enc j) z) = some j
  have hQ : noiseProb p (fun z => ¬ Q z) ≤ 1 / 4 := by
    rw [← outputProb_bsc hp.le hp₁.le (enc j) (fun y => dec y ≠ some j)]
    exact (totalMsg_le W enc dec j).trans hcorrect
  have hg : 1 / 2 ≤ noiseProb p (fun z => P z ∧ Q z) := by
    linarith [noiseProb_inter_le_loss hp.le hp₁.le P Q]
  calc
    _ ≤ Real.exp (-t) * noiseProb p (fun z => P z ∧ Q z) := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hg (Real.exp_pos (-t)).le
    _ ≤ _ := by
      change Real.exp (-t) * noiseProb p (fun z => P z ∧ Q z) ≤
        ∑ i ∈ Finset.univ.erase j, outputProb W (enc i) (fun y => dec y = some j)
      unfold noiseProb noiseMean
      rw [Finset.mul_sum]
      have he (i : Fin M) : outputProb W (enc i) (fun y => dec y = some j) =
          ∑ z, if Q z then (W.power n).trans (enc i) (translate (enc j) z) else 0 := by
        rw [outputProb_eq_sum]
        exact ((translateEquiv (enc j)).sum_comp (fun y =>
          if dec y = some j then (W.power n).trans (enc i) y else 0)).symm
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : P z ∧ Q z
      · obtain ⟨i, hi, hscore⟩ := hz.1
        simp only [if_pos hz, mul_one, if_pos hz.2]
        exact (bsc_likelihood_lower hp hp₁ (enc j) (enc i) z hscore).trans
          (Finset.single_le_sum (fun i _ => (W.power n).nonneg _ _) (by simp [hi]))
      · simp only [if_neg hz, mul_zero]
        exact Finset.sum_nonneg fun i _ => by
          by_cases hq : Q z <;> simp [hq, DMC.nonneg]

/-- A finite block converse once the message count and blocklength can support
the prescribed separation and concentration parameters. -/
theorem bsc_finite_converse {p l : ℝ} (hp : 0 < p) (hh : p < 1 / 2)
    (hl : 0 < l) (hl₁ : l ≤ 1) {n M : ℕ} (hn : 0 < n)
    (hκ : converseGain p l / (3 * (1 - 2 * p)) ≤ 1 / 4)
    (hlarge : 4 + 1 / (converseGain p l / (3 * (1 - 2 * p))) ≤ (M : ℝ) / 2)
    (hpack : 2 * Real.exp (l ^ 2 * n) ≤ (M : ℝ) / 8)
    (hvar : (n : ℝ) / (converseGain p l * n / 12) ^ 2 ≤ 1 / 4)
    (enc : Fin M → Word n) (dec : Word n → Option (Fin M))
    (htot : totalMaxError (bsc p hp.le (by linarith)) n M enc dec ≤ 1 / 4) :
    Real.exp (-((n : ℝ) * converseThreshold p l)) / 8 ≤
      undetectedMaxError (bsc p hp.le (by linarith)) n M enc dec := by
  let g := converseGain p l
  let k := g / (3 * (1 - 2 * p))
  let t := (n : ℝ) * converseThreshold p l
  have hp₁ : p < 1 := by linarith
  let W := bsc p hp.le hp₁.le
  have h1 : 0 < 1 - 2 * p := by linarith
  have hg : 0 < g := by dsimp [g, converseGain]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hkg : 3 * (1 - 2 * p) * k = g := by
    dsimp [k]; field_simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu : 0 < g * (n : ℝ) / 12 := by positivity
  have hL := logOdds_pos hp hh
  have hM : 0 < (M : ℝ) := by linarith [Real.exp_pos (l^2*n)]
  let d (i j : Fin M) : ℝ := hammingDistVec (enc i) (enc j)
  let f (i j : Fin M) := noiseScore p (diffMask (enc i) (enc j))
  let A (j : Fin M) (z : Word n) := ∃ i, i ≠ j ∧
    logOdds p * ((1 - 2 * p) * d j i - 2 * f j i z) ≤ t
  let near := Finset.univ.filter (fun j : Fin M => ∃ i, i ≠ j ∧ d j i ≤ n * (1 / 2 - k))
  have hex : ∃ good : Finset (Fin M), (M : ℝ) / 4 ≤ good.card ∧
      ∀ j ∈ good, 3 / 4 ≤ noiseProb p (A j) := by
    by_cases hnear : (M : ℝ) / 2 ≤ near.card
    · refine ⟨near, by linarith, ?_⟩
      intro j hj
      obtain ⟨i, hij, hd⟩ := (Finset.mem_filter.mp hj).2
      let B (z : Word n) := -g * n / 12 ≤ f j i z
      have hsmall : noiseProb p (fun z => ¬ B z) ≤ 1 / 4 := by
        apply le_trans (noiseProb_le_of_unitDifferences hp.le hp₁.le
          (noiseScore_unitDifferences p (diffMask (enc j) (enc i))) hu
          (A := fun z => ¬ B z) ?_) hvar
        intro z hz
        change g * n / 12 ≤ |f j i z - noiseMean p (f j i)|
        rw [show noiseMean p (f j i) = 0 from noiseMean_score .., sub_zero]
        exact (by linarith [lt_of_not_ge hz] : g * n / 12 ≤ -(f j i z)).trans (neg_le_abs _)
      have hB : 3 / 4 ≤ noiseProb p B := by
        rw [noiseProb_compl] at hsmall
        linarith
      apply hB.trans (noiseProb_mono hp.le hp₁.le ?_)
      intro z hz
      refine ⟨i, hij, ?_⟩
      change _ ≤ (n : ℝ) * (logOdds p * ((1 - 2 * p) / 2 - g / 6))
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hL.le
      have hd' := mul_le_mul_of_nonneg_left hd h1.le
      have he : (1 - 2 * p) * (n * (1 / 2 - k)) = n * ((1 - 2 * p) / 2 - g / 3) := by
        linear_combination -(n : ℝ) / 3 * hkg
      rw [he] at hd'
      dsimp [B] at hz
      linarith
    · let s := Finset.univ \ near
      have hsc : (M : ℝ) / 2 ≤ s.card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ near)
        have h' : (s.card : ℝ) + near.card = M := by exact_mod_cast (by simpa using h)
        linarith [lt_of_not_ge hnear]
      have hs (i : Fin M) (hi : i ∈ s) (j : Fin M) (hj : j ≠ i) :
          (n : ℝ) * (1 / 2 - k) ≤ d i j := by
        have hni : i ∉ near := (Finset.mem_sdiff.mp hi).2
        exact le_of_lt (lt_of_not_ge (fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, h⟩)))
      obtain ⟨good, hgood, hcard, hc⟩ := many_short_competitors hn s enc hk hκ
        (hlarge.trans hsc) (fun i hi j _ hij => hs i hi j hij.symm)
      refine ⟨good, by linarith, ?_⟩
      intro j hj
      let C := shortCompetitors s enc k j
      have hcj : (s.card : ℝ) / 4 ≤ C.card := hc j hj
      have hC : (M : ℝ) / 8 ≤ C.card := by linarith
      let S (i : C) := diffMask (enc j) (enc i.val)
      have hmC : 2 * Real.exp (l ^ 2 * n) ≤ (Fintype.card C : ℝ) := by simpa using hpack.trans hC
      have : Nonempty C := Fintype.card_pos_iff.mp (Nat.cast_pos.mp ((by positivity : 0 < 2 * Real.exp (l ^ 2 * n)).trans_le hmC))
      have hsep (i i' : C) (hne : i ≠ i') : (n : ℝ) / 4 ≤
          (hammingDistVec (fun k => decide (k ∈ S i)) (fun k => decide (k ∈ S i')) : ℝ) := by
        rw [mask_distance]
        have h := hs i.val (mem_shortCompetitors i.property).1
          i'.val (fun h => hne (Subtype.ext h.symm))
        change _ ≤ d i.val i'.val
        have hh' := mul_le_mul_of_nonneg_left (show 1 / 4 ≤ 1 / 2 - k by linarith) hnR.le
        linarith
      let Y := maxScore p S
      have hY : 2 * g * n ≤ noiseMean p Y := by
        have h := bernoulli_mask_minoration p l hp.le hp₁.le hl hl₁ hn S hsep hmC
        dsimp [g, converseGain, Y]
        linarith
      let B (z : Word n) := g * n ≤ Y z
      have hbad : noiseProb p (fun z => ¬ B z) ≤ 1 / 4 := by
        apply le_trans (noiseProb_le_of_unitDifferences hp.le hp₁.le
          (maxScore_unitDifferences p S) hu ?_) hvar
        intro z hz
        have hz' := lt_of_not_ge hz
        change g * n / 12 ≤ |Y z - noiseMean p Y|
        apply le_trans _ (neg_le_abs _)
        nlinarith
      rw [noiseProb_compl] at hbad
      apply (by linarith : 3 / 4 ≤ noiseProb p B).trans (noiseProb_mono hp.le hp₁.le ?_)
      intro z hz
      obtain ⟨i, hi⟩ := exists_score_eq_maxScore p S z
      have hmem := mem_shortCompetitors i.property
      refine ⟨i.val, hmem.2.1, ?_⟩
      change _ ≤ (n : ℝ) * (logOdds p * ((1 - 2 * p) / 2 - g / 6))
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hL.le
      have hd' := mul_le_mul_of_nonneg_left hmem.2.2 h1.le
      have he : (1 - 2 * p) * (n * (1 / 2 + 3 * k)) = n * ((1 - 2 * p) / 2 + g) := by
        linear_combination (n : ℝ) * hkg
      rw [he] at hd'
      change f j i.val z = Y z at hi
      change g * n ≤ Y z at hz
      have hg₀ : 0 ≤ g * (n : ℝ) := by positivity
      linarith
  obtain ⟨good, hgcard, hrows⟩ := hex
  have hsum : ((good.card : ℝ) * (Real.exp (-t) / 2)) ≤
      (M : ℝ) * undetectedMaxError W n M enc dec := by
    calc
      _ = ∑ j ∈ good, Real.exp (-t) / 2 := by simp
      _ ≤ ∑ j ∈ good, ∑ i ∈ Finset.univ.erase j, outputProb W (enc i) (fun y => dec y = some j) :=
        Finset.sum_le_sum fun j hj => wrong_on_row hp hp₁ enc dec j t htot (hrows j hj)
      _ ≤ ∑ j, ∑ i ∈ Finset.univ.erase j, outputProb W (enc i) (fun y => dec y = some j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          Finset.sum_nonneg fun i _ => outputProb_nonneg W _ _
      _ ≤ _ := average_bad_le W enc dec
  apply le_of_mul_le_mul_left _ hM
  have h := mul_le_mul_of_nonneg_right hgcard (by positivity : 0 ≤ Real.exp (-t) / 2)
  nlinarith [hsum, h]

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
