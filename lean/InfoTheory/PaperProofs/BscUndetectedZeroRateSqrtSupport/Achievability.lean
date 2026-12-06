import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Tests
import InfoTheory.Known.Certificates.UndetectedErrorExponentDmc

/-! Pairwise acceptance tests on a Gilbert–Varshamov code at the prescribed size. -/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.UndetectedErrorExponentDmc

private theorem noiseCount_translate {n : ℕ} (x v z : Word n) :
    noiseCount (diffMask x v) (translate v (translate x z)) =
      (hammingDistVec x v : ℝ) - noiseCount (diffMask x v) z := by
  unfold noiseCount
  rw [← card_diffMask, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hn := (Finset.mem_filter.mp hi).2
  cases hx : x i <;> cases hv : v i <;> cases hz : z i <;>
    first | (exfalso; exact hn (hx.trans hv.symm)) | norm_num [translate, bit, hx, hv, hz]

private theorem tests_unique {n M : ℕ} (enc : Fin M → Word n) {d a : ℝ}
    (hn : 0 < n) (hd : 0 < d) (ha : a < 1 / 2)
    (henc : ∀ i j, i ≠ j → d * n ≤ (hammingDistVec (enc i) (enc j) : ℝ))
    (y : Word n) (i j : Fin M)
    (hi : ∀ k, k ≠ i → noiseCount (diffMask (enc i) (enc k)) (translate (enc i) y) ≤
      a * (hammingDistVec (enc i) (enc k) : ℝ))
    (hj : ∀ k, k ≠ j → noiseCount (diffMask (enc j) (enc k)) (translate (enc j) y) ≤
      a * (hammingDistVec (enc j) (enc k) : ℝ)) : i = j := by
  by_contra h
  have h₁ := hi j (Ne.symm h)
  have h₂ := hj i h
  rw [← card_diffMask, diffMask_comm (enc j) (enc i), card_diffMask] at h₂
  have he := noiseCount_translate (enc i) (enc j) (translate (enc i) y)
  rw [translate_translate] at he
  rw [he] at h₂
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := mul_pos (show 0 < 1 - 2 * a by linarith)
    ((mul_pos hd hnR).trans_le (henc i j h))
  nlinarith

/-- Finite block maximal-error bounds for the pairwise tests. The divergence
is in nats, and the rate entering the design is in bits. -/
theorem bsc_finite_achievability {p a d R : ℝ} (hp : 0 < p) (hpa : p < a)
    (ha : a < 1 / 2) (hd : 0 < d) (hd₁ : d < 1 / 2)
    (hR : 0 ≤ R) (hGV : R ≤ 1 - binaryEntropy d) {n : ℕ} (hn : 0 < n) :
    let W := bsc p hp.le (by linarith)
    let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
    ∃ (enc : Fin M → Word n) (dec : Word n → Option (Fin M)),
      totalMaxError W n M enc dec ≤ 2 * Real.exp (-(n : ℝ) * (d * binaryKL a p - R * Real.log 2)) ∧
      undetectedMaxError W n M enc dec ≤
        2 * Real.exp (-(n : ℝ) * (d * binaryKL a (1 - p) - R * Real.log 2)) := by
  dsimp only
  let W := bsc p hp.le (by linarith)
  let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))
  obtain ⟨enc, henc⟩ := gv_codebook hn hd hd₁ hGV
  let A (y : Word n) (i : Fin M) :=
    ∀ j, j ≠ i → noiseCount (diffMask (enc i) (enc j)) (translate (enc i) y) ≤
      a * (hammingDistVec (enc i) (enc j) : ℝ)
  let dec (y : Word n) : Option (Fin M) :=
    if h : ∃ i, A y i then some (Classical.choose h) else none
  have hdec (y : Word n) (i : Fin M) : dec y = some i ↔ A y i := by
    unfold dec
    split_ifs with h
    · constructor
      · intro he
        rw [← Option.some.inj he]
        exact Classical.choose_spec h
      · intro hi
        congr 1
        exact tests_unique enc hn hd ha henc y _ i (Classical.choose_spec h) hi
    · simpa using (show ¬ A y i from fun hi => h ⟨i, hi⟩)
  have hMp : (M : ℝ) ≤ 2 * Real.exp (n * R * Real.log 2) := by
    dsimp [M]
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
    have he : 1 ≤ Real.exp (n * R * Real.log 2) := Real.one_le_exp (by positivity)
    linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R * Real.log 2)).le]
  have hbound (b : ℝ) : (M : ℝ) * Real.exp (-(n : ℝ) * (d * b)) ≤
      2 * Real.exp (-(n : ℝ) * (d * b - R * Real.log 2)) := by
    refine (mul_le_mul_of_nonneg_right hMp (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hsum (i : Fin M) (b : ℝ) (hb : 0 ≤ b) :
      (∑ j ∈ Finset.univ.erase i, Real.exp (-(hammingDistVec (enc i) (enc j) : ℝ) * b)) ≤
        2 * Real.exp (-(n : ℝ) * (d * b - R * Real.log 2)) := by
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase i, Real.exp (-(n : ℝ) * (d * b)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Real.exp_le_exp]
        have h := mul_le_mul_of_nonneg_right (henc i j (Finset.ne_of_mem_erase hj).symm) hb
        linarith
      _ ≤ ∑ _ : Fin M, Real.exp (-(n : ℝ) * (d * b)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      _ = (M : ℝ) * Real.exp (-(n : ℝ) * (d * b)) := by simp
      _ ≤ _ := hbound b
  have hp₁ : p < 1 := by linarith
  have ha₀ : 0 < a := hp.trans hpa
  have ha₁ : a < 1 := by linarith
  have hnn₁ : 0 ≤ binaryKL a p := (by positivity : 0 ≤ 2 * (a - p) ^ 2).trans
    (binaryKL_pinsker ha₀ ha₁ hp hp₁)
  have hnn₂ : 0 ≤ binaryKL a (1 - p) := (by positivity : 0 ≤ 2 * (a - (1 - p)) ^ 2).trans
    (binaryKL_pinsker ha₀ ha₁ (by linarith) (by linarith))
  refine ⟨enc, dec, totalMax_le W enc dec (by positivity) ?_,
    undetectedMax_le W enc dec (by positivity) ?_⟩
  · intro i
    rw [outputProb_bsc]
    have he (z : Word n) : dec (translate (enc i) z) ≠ some i ↔
        ∃ j ∈ Finset.univ.erase i,
          a * (hammingDistVec (enc i) (enc j) : ℝ) <
            noiseCount (diffMask (enc i) (enc j)) z := by
      have hh := not_congr (hdec (translate (enc i) z) i)
      exact hh.trans (by simp [A, not_le] <;> rfl)
    rw [funext (fun z => propext (he z))]
    refine (noiseProb_union_le hp.le hp₁.le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans (hsum i _ hnn₁)
    have ht := count_upper_tail hp hpa ha₁ (diffMask (enc i) (enc j))
    rw [card_diffMask] at ht
    exact (noiseProb_mono hp.le hp₁.le (fun _ h => le_of_lt h)).trans ht
  · intro i
    rw [outputProb_bsc]
    have he (z : Word n) : (∃ j, dec (translate (enc i) z) = some j ∧ j ≠ i) ↔
        ∃ j ∈ Finset.univ.erase i, A (translate (enc i) z) j := by
      constructor
      · rintro ⟨j, hj, hjne⟩
        exact ⟨j, by simp [hjne], (hdec _ _).mp hj⟩
      · rintro ⟨j, hj, ha⟩
        exact ⟨j, (hdec _ _).mpr ha, Finset.ne_of_mem_erase hj⟩
    rw [funext (fun z => propext (he z))]
    refine (noiseProb_union_le hp.le hp₁.le _ _).trans ?_
    refine (Finset.sum_le_sum (fun j hj => ?_)).trans (hsum i _ hnn₂)
    have hij := (Finset.ne_of_mem_erase hj).symm
    have heq : hammingDistVec (enc j) (enc i) = hammingDistVec (enc i) (enc j) := by
      rw [← card_diffMask, diffMask_comm, card_diffMask]
    have ht := count_upper_tail hp (show p < 1 - a by linarith) (show 1 - a < 1 by linarith)
      (diffMask (enc i) (enc j))
    rw [card_diffMask, binaryKL_complement] at ht
    refine (noiseProb_mono hp.le hp₁.le (fun z h => ?_)).trans ht
    have h₁ := h i hij
    rw [diffMask_comm (enc j) (enc i), noiseCount_translate, heq] at h₁
    linarith

/-- Take the blocklength large enough to exceed any fixed linear threshold. -/
theorem eventually_le_mul_nat {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, b ≤ (n : ℝ) * c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (b / c)
  refine ⟨N, fun n hn => (div_le_iff₀ hc).mp ?_⟩
  exact hN.le.trans (by exact_mod_cast hn)

/-- The pairwise-test exponent bound under the entropy and total-error
conditions. -/
theorem bsc_achievability {p a d R : ℝ} (hp : 0 < p) (hpa : p < a) (ha : a < 1 / 2)
    (hd : 0 < d) (hd₁ : d < 1 / 2) (hR : 0 < R)
    (hGV : R ≤ 1 - binaryEntropy d) (hgap : R * Real.log 2 < d * binaryKL a p) :
    (d * binaryKL a (1 - p) - R * Real.log 2) / Real.log 2 ≤
      undetectedErrorExponent (bsc p hp.le (by linarith)) R := by
  let W := bsc p hp.le (by linarith)
  let E := (d * binaryKL a (1 - p) - R * Real.log 2) / Real.log 2
  let c := d * binaryKL a p - R * Real.log 2
  have hc : 0 < c := sub_pos.mpr hgap
  by_cases hE : 0 ≤ E
  · apply le_csSup
    · have hcle (x y : Bool) : p ≤ W.trans x y := by
        change p ≤ if x = y then 1 - p else p
        split_ifs <;> linarith
      exact ⟨-Real.logb 2 p, fun _ h =>
        Known.Certificates.UndetectedErrorExponentDmc.undetectedExponent_le_neg_logb W hp hcle hR h⟩
    · refine ⟨hE, fun ε hε => ?_⟩
      obtain ⟨N₁, hN₁⟩ := eventually_le_mul_nat hc (Real.log (2 / ε))
      have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
      obtain ⟨N₂, hN₂⟩ := eventually_le_mul_nat (mul_pos hε hl) (Real.log 2)
      refine ⟨max 1 (max N₁ N₂), fun n hn => ?_⟩
      have hn₁ : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
      have he₁ := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hn))
      have he₂ := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hn))
      obtain ⟨enc, dec, htot, hund⟩ := bsc_finite_achievability hp hpa ha hd hd₁ hR.le hGV hn₁
      refine ⟨enc, dec, htot.trans ?_, hund.trans ?_⟩
      · change 2 * Real.exp (-(n : ℝ) * c) ≤ ε
        have h := Real.exp_le_exp.mpr he₁
        rw [Real.exp_log (by positivity)] at h
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
        apply (div_le_iff₀ (Real.exp_pos _)).mpr
        simpa [mul_comm] using (div_le_iff₀ hε).mp h
      · rw [Real.rpow_def_of_pos (by norm_num)]
        have he : E * Real.log 2 = d * binaryKL a (1 - p) - R * Real.log 2 := by
          dsimp [E]
          field_simp
        conv_lhs => rw [← he]
        have htwo : ∀ x : ℝ, 2 * Real.exp x = Real.exp (Real.log 2 + x) := fun x => by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
        rw [htwo]
        rw [Real.exp_le_exp]
        change Real.log 2 + -(n : ℝ) * (E * Real.log 2) ≤
          Real.log 2 * (-(n : ℝ) * (E - ε))
        linarith only [he₂]
  · exact (le_of_lt (lt_of_not_ge hE)).trans
      (Known.Certificates.UndetectedErrorExponentDmc.undetectedErrorExponent_nonneg W R)

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
