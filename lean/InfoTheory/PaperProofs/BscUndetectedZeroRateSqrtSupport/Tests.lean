import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Channel
import InfoTheory.Bridge.Coding
import InfoTheory.Known.Coding

/-! Binary relative entropy, a product Chernoff bound, and Gilbert–Varshamov codebooks. -/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open scoped BigOperators Classical
open InfoTheory

noncomputable def binaryKL (a p : ℝ) : ℝ :=
  a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))

theorem binaryKL_pinsker {a p : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hp : 0 < p) (hp₁ : p < 1) : 2 * (a - p) ^ 2 ≤ binaryKL a p := by
  let P := ProbDist.bernoulli a ha.le ha₁.le
  let Q := ProbDist.bernoulli p hp.le hp₁.le
  have h := Bridge.pinsker_bool P Q (by
    intro b hb
    cases b <;> simp [Q, ProbDist.bernoulli] at hb <;> linarith)
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hkl : Real.log 2 * klDivergence P Q = binaryKL a p := by
    unfold klDivergence log2 binaryKL
    rw [Fintype.sum_bool]
    simp only [P, Q, ProbDist.bernoulli, Bool.false_eq_true, if_false, if_true,
      not_le.mpr ha, not_le.mpr (sub_pos.mpr ha₁)]
    field_simp
  rw [hkl] at h
  exact h

theorem binaryKL_complement (a p : ℝ) : binaryKL (1 - a) p = binaryKL a (1 - p) := by
  unfold binaryKL
  rw [sub_sub_cancel, sub_sub_cancel]
  ring

theorem binaryKL_change {a p : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hp : 0 < p) (hp₁ : p < 1) :
    binaryKL a (1 - p) = binaryKL a p + (1 - 2 * a) * logOdds p := by
  unfold binaryKL logOdds
  rw [sub_sub_cancel]
  simp_rw [Real.log_div ha.ne' hp.ne', Real.log_div ha.ne' (sub_pos.mpr hp₁).ne',
    Real.log_div (sub_pos.mpr ha₁).ne' hp.ne',
    Real.log_div (sub_pos.mpr ha₁).ne' (sub_pos.mpr hp₁).ne',
    Real.log_div (sub_pos.mpr hp₁).ne' hp.ne']
  ring

theorem binaryEntropy_gap {d : ℝ} (hd : 0 < d) (hd₁ : d < 1) :
    2 * (d - 1 / 2) ^ 2 ≤ (1 - binaryEntropy d) * Real.log 2 := by
  have h := binaryKL_pinsker hd hd₁ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  convert h using 1
  rw [sub_mul, one_mul, Known.binaryEntropy_mul_log_two hd hd₁]
  unfold binaryKL
  rw [Real.log_div hd.ne' (by norm_num), Real.log_div (sub_pos.mpr hd₁).ne' (by norm_num)]
  norm_num [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  ring

def noiseCount {n : ℕ} (S : Finset (Fin n)) (z : Word n) : ℝ :=
  ∑ k ∈ S, bit (z k)

private theorem count_mgf {n : ℕ} (p t : ℝ) (S : Finset (Fin n)) :
    noiseMean p (fun z => Real.exp (t * noiseCount S z)) =
      (1 - p + p * Real.exp t) ^ S.card := by
  let f (k : Fin n) (b : Bool) := if k ∈ S then Real.exp (t * bit b) else 1
  have h (z : Word n) : Real.exp (t * noiseCount S z) = ∏ k, f k (z k) := by
    unfold noiseCount
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    simp
  simp_rw [h]
  rw [noiseMean_product]
  have hh (k : Fin n) : (1 - p) * f k false + p * f k true =
      if k ∈ S then 1 - p + p * Real.exp t else 1 := by
    by_cases hk : k ∈ S <;> simp [f, hk, bit] <;> ring
  simp_rw [hh]
  rw [← Finset.prod_filter]
  simp

theorem count_upper_tail {n : ℕ} {p a : ℝ} (hp : 0 < p) (hpa : p < a) (ha₁ : a < 1)
    (S : Finset (Fin n)) :
    noiseProb p (fun z => a * S.card ≤ noiseCount S z) ≤
      Real.exp (-(S.card : ℝ) * binaryKL a p) := by
  have ha := hp.trans hpa
  have hp₁ := hpa.trans ha₁
  have ha' : 0 < 1 - a := sub_pos.mpr ha₁
  have hp' : 0 < 1 - p := sub_pos.mpr hp₁
  let t := Real.log (a * (1 - p) / (p * (1 - a)))
  have hr : 0 < a * (1 - p) / (p * (1 - a)) := by positivity
  have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
  have he : Real.exp t = a * (1 - p) / (p * (1 - a)) := Real.exp_log hr
  have hb : 1 - p + p * Real.exp t = (1 - p) / (1 - a) := by
    rw [he]
    field_simp
    ring
  have hmark := noiseProb_mul_le_mean hp.le hp₁.le (a := Real.exp (t * (a * S.card)))
    (f := fun z => Real.exp (t * noiseCount S z)) (fun z => (Real.exp_pos _).le)
    (A := fun z => a * S.card ≤ noiseCount S z)
    (fun z hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht))
  rw [count_mgf, hb, ← Real.exp_log (div_pos hp' ha'), ← Real.exp_nat_mul] at hmark
  have ht' : Real.log ((1 - p) / (1 - a)) - t * a = -binaryKL a p := by
    unfold t binaryKL
    rw [Real.log_div hp'.ne' ha'.ne',
      Real.log_div (mul_ne_zero ha.ne' hp'.ne') (mul_ne_zero hp.ne' ha'.ne'),
      Real.log_mul ha.ne' hp'.ne',
      Real.log_mul hp.ne' ha'.ne',
      Real.log_div ha.ne' hp.ne', Real.log_div ha'.ne' hp'.ne']
    ring
  have heq : Real.exp (t * (a * S.card)) *
      Real.exp (-(S.card : ℝ) * binaryKL a p) =
      Real.exp ((S.card : ℝ) * Real.log ((1 - p) / (1 - a))) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination -(S.card : ℝ) * ht'
  rw [← heq] at hmark
  exact le_of_mul_le_mul_left hmark (Real.exp_pos _)

theorem gv_codebook {n : ℕ} (hn : 0 < n) {d R : ℝ} (hd : 0 < d) (hd₁ : d < 1 / 2)
    (hR : R ≤ 1 - binaryEntropy d) :
    ∃ enc : Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) → Word n,
      ∀ i j, i ≠ j → d * n ≤ (hammingDistVec (enc i) (enc j) : ℝ) := by
  let D := Nat.ceil (d * n)
  let A := maxCodeSize 2 n D
  have hdN : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hgv := Known.gilbert_varshamov_bound (q := 2) (n := n) hdN
  simp only [Nat.add_one_sub_one, one_pow, mul_one] at hgv
  let m := D - 1
  have hDm : D = m + 1 := by omega
  rw [hDm] at hgv
  have hm : (m : ℝ) ≤ d * n := by
    have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ d * n)
    change (D : ℝ) < _ at h
    rw [hDm, Nat.cast_add, Nat.cast_one] at h
    linarith
  let L := d * Real.log d + (1 - d) * Real.log (1 - d)
  let V := ∑ i ∈ Finset.range (m + 1), (n.choose i : ℝ)
  have hV : V * Real.exp (n * L) ≤ 1 := Known.sum_choose_mul_exp_le_one hd hd₁.le n m hm
  have hv : (2 : ℝ) ^ n ≤ (A : ℝ) * V := by
    dsimp [A, V]
    rw [hDm]
    exact_mod_cast hgv
  have hkey : (2 : ℝ) ^ n * Real.exp (n * L) ≤ A := by
    calc
      _ ≤ (A : ℝ) * V * Real.exp (n * L) := mul_le_mul_of_nonneg_right hv (by positivity)
      _ = (A : ℝ) * (V * Real.exp (n * L)) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg A)
  have hE : Real.exp (n * R * Real.log 2) ≤ (A : ℝ) := by
    apply le_trans _ hkey
    have hp : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hp, ← Real.exp_add, Real.exp_le_exp]
    have hH := Known.binaryEntropy_mul_log_two hd (by linarith : d < 1)
    have he : (1 - binaryEntropy d) * Real.log 2 = Real.log 2 + L := by
      dsimp [L]
      linarith
    have h := mul_le_mul_of_nonneg_right hR (Real.log_pos one_lt_two).le
    rw [he] at h
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    linarith only [this]
  have hM : Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ≤ A := by
    apply Nat.ceil_le.mpr
    rwa [Real.rpow_def_of_pos (by norm_num), mul_comm]
  obtain ⟨C, hC, hcard⟩ := Known.exists_code_card_eq_maxCodeSize 2 n D
  let e : Fin A ≃ C := (Fintype.equivFinOfCardEq (by simp [hcard, A])).symm
  let b : Fin 2 ≃ Bool := Fintype.equivOfCardEq (by simp)
  let w (i : Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)))) :=
    e (Fin.castLE hM i)
  refine ⟨fun i k => b ((w i).val k), ?_⟩
  intro i j hij
  have hw : (w i).val ≠ (w j).val := fun he =>
    hij (Fin.ext (congrArg (fun f : Fin A => f.val) (e.injective (Subtype.ext he))))
  have he : hammingDistVec (fun k => b ((w i).val k)) (fun k => b ((w j).val k)) =
      hammingDistVec (w i).val (w j).val := by
    unfold hammingDistVec
    congr 1
    ext k
    simp
  rw [he]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hC _ (w i).property _ (w j).property hw)

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
