import InfoTheory.PaperProofs.EntropicDoublingExchangeableSupport.Hamming
import Mathlib.Analysis.SpecificLimits.Basic

/-! The asymptotic upper bound and an attaining sequence of dependent laws. -/

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set
open InfoTheory.PaperProofs.ShearerGibbsStability
open InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.EntropicDoublingExchangeable

/-- When the doubling dominates the logarithmic error, the distance-to-doubling ratio
is eventually below every number strictly above the Bernoulli constant. -/
theorem exchangeable_asymptotic_upper (P : ∀ n, ProbDist (Word n))
    (hP : ∀ n, Exchangeable (P n)) (hpos : ∀ᶠ n in atTop, 0 < doubling (P n))
    (hlog : Tendsto (fun n : ℕ => log2 (n + 1) / doubling (P n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      nearestDistance (P n) / doubling (P n) ≤ bernoulliConstant + ε := by
  intro ε hε
  have h := hlog.const_mul (3 * (bernoulliConstant + 1 / 2))
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hε, hpos, eventually_gt_atTop (0 : ℕ)] with n hn hb hd
  apply (div_le_iff₀ hb).2
  have hc := exchangeable_bernoulli_bound (P n) (hP n) hd
  have hd' := (div_lt_iff₀ hb).1 (show
      3 * (bernoulliConstant + 1 / 2) * log2 (n + 1) / doubling (P n) < ε by
        simpa only [mul_div_assoc] using hn)
  linarith

private noncomputable def singletonWeight : ProbDist Unit := ProbDist.uniform

private theorem mixture_singleton {n : ℕ} (P : ProbDist (Word n)) :
    mixture singletonWeight (fun _ => P) = P := by
  refine probDist_eq_of_pmf fun x => ?_
  simp [mixture, taggedLaw, ProbDist.fst, singletonWeight, ProbDist.uniform]

private theorem mean_singleton (x : ℝ) : mean singletonWeight (fun _ => x) = x := by
  simp [mean, singletonWeight, ProbDist.uniform]

private theorem mean_singleton_prod (x : ℝ) :
    mean (singletonWeight.prod singletonWeight) (fun _ => x) = x := by
  rw [mean, ← Finset.sum_mul, ProbDist.sum_one, one_mul]

theorem sphere_errors {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    let a := binaryEntropy ((k.val : ℝ) / n)
    |nearestDistance (sphereLaw k) - (n : ℝ) * min a (1 - a) / 2| ≤ log2 (n + 1) ∧
    |doubling (sphereLaw k) - (n : ℝ) * bernoulliGain a| ≤ 2 * log2 (n + 1) := by
  let P := sphereLaw k
  let a := binaryEntropy ((k.val : ℝ) / n)
  let K := fun _ : Unit => P
  have hcoord (i : Fin n) : shannonEntropy (P.map fun x => x i) = a := by
    rw [bit_entropy, sphereLaw_coord_mass]
  have he : latentError singletonWeight K = totalCorrelation P := by
    unfold latentError labelInformation latentCorrelation
    simp only [K, mean_singleton, mixture_singleton, sub_self, add_zero]
  have hm : marginalDistance singletonWeight K = (n : ℝ) * min a (1 - a) / 2 := by
    unfold marginalDistance conditionalMarginalEntropy
    simp only [K, mean_singleton, hcoord, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hd : marginalDoubling singletonWeight K = (n : ℝ) * bernoulliGain a := by
    unfold marginalDoubling conditionalMarginalEntropy bernoulliGain
    simp only [K, xorLaw_coord, bit_xor_entropy, hcoord, mean_singleton, mean_singleton_prod,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h1 := nearestDistance_latent_bound singletonWeight K
  have h2 := doubling_latent_bound singletonWeight K
  rw [hm, he, show mixture singletonWeight K = P from mixture_singleton P] at h1
  rw [hd, he, show mixture singletonWeight K = P from mixture_singleton P] at h2
  exact ⟨h1.trans (by linarith [sphereLaw_totalCorrelation_le hn k]),
    h2.trans (sphereLaw_totalCorrelation_le hn k)⟩

/-- The Bernoulli parameter of entropy one half, rounded down to a Hamming weight. -/
noncomputable def optimalSphereWeight (n : ℕ) : Fin (n + 1) :=
  ⟨⌊invBinaryEntropy (1 / 2) * (n : ℝ)⌋₊, by
    have hp := invBinaryEntropy_mem_Icc (u := 1 / 2) (by norm_num) (by norm_num)
    have h := Nat.floor_le (mul_nonneg hp.1 (Nat.cast_nonneg n))
    have hh : (⌊invBinaryEntropy (1 / 2) * (n : ℝ)⌋₊ : ℝ) ≤ n :=
      h.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith [hp.2]))
    exact Nat.lt_succ_of_le (by exact_mod_cast hh)⟩

private theorem optimalSphereWeight_tendsto :
    Tendsto (fun n => ((optimalSphereWeight n).val : ℝ) / n) atTop
      (𝓝 (invBinaryEntropy (1 / 2))) := by
  have hp := invBinaryEntropy_mem_Icc (u := 1 / 2) (by norm_num) (by norm_num)
  exact (tendsto_nat_floor_mul_div_atTop hp.1).comp tendsto_natCast_atTop_atTop

private theorem optimalSphereEntropy_tendsto :
    Tendsto (fun n => binaryEntropy (((optimalSphereWeight n).val : ℝ) / n)) atTop
      (𝓝 (1 / 2)) := by
  have hp := invBinaryEntropy_mem_Icc (u := 1 / 2) (by norm_num) (by norm_num)
  have hc := binaryEntropy_continuousOn.continuousWithinAt
    (show invBinaryEntropy (1 / 2) ∈ Icc 0 1 from ⟨hp.1, hp.2.trans (by norm_num)⟩)
  rw [← binaryEntropy_invBinaryEntropy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  apply hc.tendsto.comp
  rw [tendsto_nhdsWithin_iff]
  refine ⟨optimalSphereWeight_tendsto, ?_⟩
  exact Eventually.of_forall fun n => ⟨by positivity, div_le_one_of_le₀
      (by exact_mod_cast (Nat.le_of_lt_succ (optimalSphereWeight n).isLt)) (Nat.cast_nonneg _)⟩

private theorem logRatio_tendsto :
    Tendsto (fun n : ℕ => log2 (n + 1) / n) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have h₁ : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / n
    field_simp
  have h' := (h₀.mul h₁).div_const (Real.log 2)
  rw [zero_mul, zero_div] at h'
  refine h'.congr' (Eventually.of_forall fun n => ?_)
  unfold log2
  have hp : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem bernoulliGain_continuous : ContinuousOn bernoulliGain (Icc 0 1) := by
  let p := invBinaryEntropy
  have hP : ContinuousOn p (Icc 0 1) := invBinaryEntropy_continuousOn
  have hc : ContinuousOn (fun a => binaryConv (p a) (p a)) (Icc 0 1) := by
    unfold binaryConv
    fun_prop
  have hm : MapsTo (fun a => binaryConv (p a) (p a)) (Icc 0 1) (Icc 0 1) := by
    intro a ha
    have hp := invBinaryEntropy_mem_Icc ha.1 ha.2
    have hc := binaryConv_mem_Icc_half hp.1 hp.2 hp.1 hp.2
    exact ⟨hc.1, hc.2.trans (by norm_num)⟩
  exact (binaryEntropy_continuousOn.comp hc hm).sub continuousOn_id

private theorem normalized_sandwich {f g err : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop (𝓝 c)) (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |f n - (n : ℝ) * g n| ≤ (n : ℝ) * err n) :
    Tendsto (fun n => f n / n) atTop (𝓝 c) := by
  have h₁ := hg.sub he
  have h₂ := hg.add he
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hz
    change g n - err n ≤ f n / n
    apply (le_div_iff₀ (Nat.cast_pos.mpr hz)).2
    linarith [(abs_le.mp hn).1]
  · filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hz
    change f n / n ≤ g n + err n
    apply (div_le_iff₀ (Nat.cast_pos.mpr hz)).2
    linarith [(abs_le.mp hn).2]

/-- Uniform Hamming spheres attain the sharp coefficient, with doubling linear in dimension. -/
theorem sphere_asymptotic_sharp :
    let P := fun n => sphereLaw (optimalSphereWeight n)
    Tendsto (fun n => doubling (P n) / n) atTop (𝓝 (bernoulliGain (1 / 2))) ∧
      Tendsto (fun n => nearestDistance (P n) / doubling (P n)) atTop (𝓝 bernoulliConstant) ∧
      Tendsto (fun n : ℕ => log2 (n + 1) / doubling (P n)) atTop (𝓝 0) := by
  dsimp only
  let X := fun n => sphereLaw (optimalSphereWeight n)
  let a := fun n => binaryEntropy (((optimalSphereWeight n).val : ℝ) / n)
  have ha : Tendsto a atTop (𝓝 (1 / 2)) := optimalSphereEntropy_tendsto
  have ha_mem : ∀ᶠ n in atTop, a n ∈ Icc (0 : ℝ) 1 := Eventually.of_forall fun n => by
    have hp₀ : 0 ≤ ((optimalSphereWeight n).val : ℝ) / n := by positivity
    have hp₁ : ((optimalSphereWeight n).val : ℝ) / n ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (Nat.le_of_lt_succ (optimalSphereWeight n).isLt))
        (Nat.cast_nonneg _)
    exact ⟨Known.binaryEntropy_nonneg hp₀ hp₁, Known.binaryEntropy_le_one hp₀ hp₁⟩
  have hga : Tendsto (fun n => bernoulliGain (a n)) atTop (𝓝 (bernoulliGain (1 / 2))) :=
    (bernoulliGain_continuous.continuousWithinAt
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ha, ha_mem⟩)
  have hma : Tendsto (fun n => min (a n) (1 - a n) / 2) atTop (𝓝 (1 / 4)) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (ha.min (hconst.sub ha)).div_const 2
    norm_num at h
    exact h
  have hD : Tendsto (fun n => doubling (X n) / n) atTop (𝓝 (bernoulliGain (1 / 2))) := by
    refine normalized_sandwich hga (by simpa using logRatio_tendsto.const_mul 2) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
    convert (sphere_errors hn (optimalSphereWeight n)).2 using 1
    field_simp
  have hM : Tendsto (fun n => nearestDistance (X n) / n) atTop (𝓝 (1 / 4)) := by
    refine normalized_sandwich hma logRatio_tendsto ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change |nearestDistance (X n) - (n : ℝ) * (min (a n) (1 - a n) / 2)| ≤
      (n : ℝ) * (log2 (n + 1) / n)
    rw [← mul_div_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    exact (sphere_errors hn (optimalSphereWeight n)).1
  have hR := hM.div hD bernoulliGain_half_pos.ne'
  have hL := logRatio_tendsto.div hD bernoulliGain_half_pos.ne'
  have hcancel (f : ℕ → ℝ) : (fun n => f n / n / (doubling (X n) / n)) =ᶠ[atTop]
      fun n => f n / doubling (X n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨hD, ?_, ?_⟩
  · rw [show (1 / 4 : ℝ) / bernoulliGain (1 / 2) = bernoulliConstant by
      unfold bernoulliConstant; ring] at hR
    exact hR.congr' (hcancel _)
  · rw [zero_div] at hL
    exact hL.congr' (hcancel _)

-- Check the axiom dependencies of the exported results.
run_cmd do
  for result in #[
      ``exchangeable_asymptotic_upper,
      ``sphere_errors,
      ``optimalSphereWeight,
      ``sphere_asymptotic_sharp] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropicDoublingExchangeable
