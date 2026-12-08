import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.Moments
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Real Finset

noncomputable section

/-- Entropy deficit of a binary law parametrized by its signed bias. -/
def psi (s : ℝ) : ℝ := 1 - binaryEntropy ((1 + s) / 2)

/-- The entropy deficit lost by transmitting a bias across a crossover channel. -/
def biasCost (ρ s : ℝ) : ℝ := psi s - psi (ρ * s)

private def natPsi (s : ℝ) : ℝ := log 2 - binEntropy ((1 + s) / 2)

private def biasExponent (k : ℕ) : ℕ := 2 * (k + 1)

private def denominator (k : ℕ) : ℝ := (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)

private theorem natPsi_expansion_open {s : ℝ} (hs : |s| < 1) :
    HasSum (fun k => s ^ biasExponent k / denominator k) (natPsi s) := by
  have hs' := abs_lt.mp hs
  have h₁ : 0 < 1 + s := by linarith
  have h₂ : 0 < 1 - s := by linarith
  have hs2 : |s ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_abs s]
  have hadd := (Real.hasSum_log_sub_log_of_abs_lt_one hs).mul_left s
  have hsub := (Real.hasSum_pow_div_log_of_abs_lt_one hs2)
  change HasSum (fun n : ℕ => (s ^ 2) ^ (n + 1) / (n + 1)) (-log (1 - s ^ 2)) at hsub
  have hh := (hadd.sub hsub).mul_left (1 / 2)
  convert hh using 1
  · funext k
    have heq : biasExponent k = (2 * k + 1) + 1 := by unfold biasExponent; omega
    rw [heq, pow_succ, ← pow_mul, ← show biasExponent k = 2 * (k + 1) from rfl, heq]
    unfold denominator
    have hn₁ : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hn₂ : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  · have hmul : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
    have harg : 1 - (1 + s) / 2 = (1 - s) / 2 := by ring
    unfold natPsi Real.binEntropy
    rw [harg, Real.log_inv, Real.log_inv, Real.log_div (by positivity) (by norm_num),
      Real.log_div (by positivity) (by norm_num), hmul, Real.log_mul h₁.ne' h₂.ne']
    ring

private theorem natPsi_expansion {s : ℝ} (hs : |s| ≤ 1) :
    HasSum (fun k => s ^ biasExponent k / denominator k) (natPsi s) := by
  let L := Set.Icc (-1 : ℝ) 1
  let H (x : ℝ) := ∑' k : ℕ, x ^ biasExponent k / denominator k
  have hsum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa [Nat.cast_add] using h
  have hbound (k : ℕ) (t : ℝ) (ht : t ∈ L) :
      ‖t ^ biasExponent k / denominator k‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    have hd : 0 < denominator k := by unfold denominator; positivity
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    have hpow : |t| ^ biasExponent k ≤ 1 := pow_le_one₀ (abs_nonneg _) ht'
    rw [Real.norm_eq_abs, abs_div, ← pow_abs, abs_of_pos hd]
    refine (div_le_div_of_nonneg_right hpow hd.le).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    unfold denominator
    nlinarith only [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  have hU : HasSumUniformlyOn (fun k t => t ^ biasExponent k / denominator k) H L :=
    HasSumUniformlyOn.of_norm_le_summable hsum hbound
  have hH : ContinuousOn H L := hU.tendstoUniformlyOn.continuousOn <|
    (Filter.Eventually.of_forall fun s =>
      continuousOn_finsetSum s fun k _ =>
        (by fun_prop : ContinuousOn (fun t : ℝ => t ^ biasExponent k / denominator k) L)).frequently
  have hcont : ContinuousOn natPsi L := (by unfold natPsi; fun_prop : Continuous natPsi).continuousOn
  have heq : Set.EqOn H natPsi (Set.Ioo (-1) 1) := fun t ht =>
    (natPsi_expansion_open (abs_lt.mpr ht)).tsum_eq
  have hclosed := heq.of_subset_closure hH hcont Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])
  exact (hclosed (abs_le.mp hs)) ▸ hU.hasSum (abs_le.mp hs)

private theorem psi_eq_natPsi {s : ℝ} (hs : |s| ≤ 1) : psi s = natPsi s / log 2 := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have hlog : log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold psi natPsi
  rw [Known.binaryEntropy_eq_binEntropy (by linarith) (by linarith)]
  field_simp

private theorem abs_reliability_mul_le_one {ρ s : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hs : |s| ≤ 1) : |ρ * s| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hρ]
  exact (mul_le_mul_of_nonneg_left hs hρ).trans (by simpa using hρ')

private theorem coeff_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (k : ℕ) :
    0 ≤ (1 - ρ ^ biasExponent k) / (denominator k * log 2) :=
  div_nonneg (sub_nonneg.mpr (pow_le_one₀ hρ hρ'))
    (mul_nonneg (by unfold denominator; positivity) (Real.log_nonneg one_le_two))

private theorem biasCost_expansion {ρ s : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hs : |s| ≤ 1) :
    HasSum (fun k => ((1 - ρ ^ biasExponent k) / (denominator k * log 2)) * s ^ biasExponent k)
      (biasCost ρ s) := by
  have hρs := abs_reliability_mul_le_one hρ hρ' hs
  unfold biasCost
  rw [psi_eq_natPsi hs, psi_eq_natPsi hρs]
  have h := ((natPsi_expansion hs).sub (natPsi_expansion hρs)).div_const (log 2)
  rw [sub_div] at h
  convert h using 1
  funext k
  rw [mul_pow]
  ring

private theorem biasExponent_even (k : ℕ) : Even (biasExponent k) :=
  ⟨k + 1, by unfold biasExponent; omega⟩

private theorem series_order {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (h : ∀ k, f k ≤ g k) : a ≤ b := by
  rw [← hf.tsum_eq, ← hg.tsum_eq]
  exact Summable.tsum_le_tsum h hf.summable hg.summable

private theorem hasSum_weighted {A : Type*} (w : A → ℝ) (v : A → ℝ)
    (f : A → ℕ → ℝ) (h : ∀ i, HasSum (f i) (v i)) (s : Finset A) :
    HasSum (fun k => ∑ i ∈ s, w i * f i k) (∑ i ∈ s, w i * v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [sum_insert hi] using ((h i).mul_left (w i)).add ih

/-- The separable entropy-deficit inequality for two independent finite bias laws. -/
theorem separable_bias_inequality {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (x : A → ℝ) (y : B → ℝ)
    {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ : ρ₂ ≤ ρ₁) (hρ₁ : ρ₁ < 1)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (hw₁ : ∑ i, w i = 1) (hv₁ : ∑ j, v j = 1)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (hx₀ : ∑ i, w i * x i = 0) (hy₀ : ∑ j, v j * y j = 0) :
    biasCost ρ₁ (∑ i, ∑ j, w i * v j * |x i + (ρ₂ / ρ₁) * y j|) ≤
      (∑ i, w i * biasCost ρ₁ (x i)) + (∑ j, v j * biasCost ρ₂ (y j)) := by
  let scale := ρ₂ / ρ₁
  have hρ₁₀ : 0 < ρ₁ := hρ₂.trans_le hρ
  have hscale0 : 0 ≤ scale := by positivity
  have hscale1 : scale ≤ 1 := (div_le_one hρ₁₀).mpr hρ
  let z (j : B) := scale * y j
  have hz (j : B) : |z j| ≤ 1 := abs_reliability_mul_le_one hscale0 hscale1 (hy j)
  have hz₀ : ∑ j, v j * z j = 0 := by
    simp only [z, mul_left_comm (v _), ← mul_sum, hy₀, mul_zero]
  let t := ∑ i, ∑ j, w i * v j * |x i + z j|
  have ht₀ : 0 ≤ t := sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw i) (hv j)) (abs_nonneg _)
  have ht₁ : t ≤ 1 := expected_abs_add_le_one w v x z hw hv hw₁ hv₁ hx hz hz₀
  change biasCost ρ₁ t ≤ _
  have ht := biasCost_expansion hρ₁₀.le hρ₁.le (by rwa [abs_of_nonneg ht₀])
  have hs₁ := hasSum_weighted w (fun i => biasCost ρ₁ (x i)) _
    (fun i => biasCost_expansion hρ₁₀.le hρ₁.le (hx i)) univ
  have hs₂ := hasSum_weighted v (fun j => biasCost ρ₂ (y j)) _
    (fun j => biasCost_expansion hρ₂.le (hρ.trans hρ₁.le) (hy j)) univ
  refine series_order ht (hs₁.add hs₂) ?_
  intro k
  let q := biasExponent k
  let C := fun ρ : ℝ => (1 - ρ ^ q) / (denominator k * log 2)
  change C ρ₁ * t ^ q ≤ (∑ i, w i * (C ρ₁ * x i ^ q)) + (∑ j, v j * (C ρ₂ * y j ^ q))
  have hmoment := two_variable_power_sum w v x z hw hv hw₁ hv₁ hx₀ hz₀ (k + 1) (Nat.succ_pos _)
  change t ^ q ≤ (∑ i, w i * |x i| ^ q) + (∑ j, v j * |z j| ^ q) at hmoment
  have hpa (a : ℝ) : |a| ^ q = a ^ q := (biasExponent_even k).pow_abs a
  simp only [hpa] at hmoment
  have hC : 0 ≤ C ρ₁ := coeff_nonneg hρ₁₀.le hρ₁.le k
  have hscale : C ρ₁ * scale ^ q ≤ C ρ₂ := by
    have hdiv : 0 < denominator k * log 2 :=
      mul_pos (by unfold denominator; positivity) (Real.log_pos one_lt_two)
    have hmul : ρ₁ * scale = ρ₂ := mul_div_cancel₀ _ hρ₁₀.ne'
    have hpow : scale ^ q ≤ 1 := pow_le_one₀ hscale0 hscale1
    dsimp [C]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hdiv]
    rw [sub_mul, one_mul, ← mul_pow, hmul]
    linarith only [hpow]
  calc
    _ ≤ C ρ₁ * ((∑ i, w i * x i ^ q) + (∑ j, v j * z j ^ q)) :=
      mul_le_mul_of_nonneg_left hmoment hC
    _ = (∑ i, w i * (C ρ₁ * x i ^ q)) + (∑ j, v j * ((C ρ₁ * scale ^ q) * y j ^ q)) := by
      rw [mul_add, mul_sum, mul_sum]
      congr 1
      · apply sum_congr rfl
        intro i _
        ring
      · apply sum_congr rfl
        intro j _
        dsimp only [z]
        rw [mul_pow]
        ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hscale (by rw [← hpa (y j)]; positivity)) (hv j)

/-- The bias cost is nondecreasing on the nonnegative bias interval. -/
theorem biasCost_monotoneOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    MonotoneOn (biasCost ρ) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  refine series_order (biasCost_expansion hρ hρ' (by simpa [abs_of_nonneg hx.1] using hx.2))
    (biasCost_expansion hρ hρ' (by simpa [abs_of_nonneg hy.1] using hy.2)) ?_
  intro k
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy _) (coeff_nonneg hρ hρ' k)

/-- The bias cost is convex on the nonnegative bias interval. -/
theorem biasCost_convexOn {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    ConvexOn ℝ (Set.Icc 0 1) (biasCost ρ) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  refine series_order (biasCost_expansion hρ hρ' (by simpa [abs_of_nonneg hxy.1] using hxy.2))
    (((biasCost_expansion hρ hρ' (by simpa [abs_of_nonneg hx.1] using hx.2)).mul_left a).add
      ((biasCost_expansion hρ hρ' (by simpa [abs_of_nonneg hy.1] using hy.2)).mul_left b)) ?_
  intro k
  have hq : 1 ≤ (biasExponent k : ℝ) := by unfold biasExponent; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hj := (convexOn_rpow hq).2 (show x ∈ Set.Ici 0 from hx.1)
    (show y ∈ Set.Ici 0 from hy.1) ha hb hab
  simp only [smul_eq_mul, Real.rpow_natCast] at hj
  convert mul_le_mul_of_nonneg_left hj (coeff_nonneg hρ hρ' k) using 1
  ring

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
