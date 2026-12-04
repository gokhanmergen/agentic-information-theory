module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourDeployment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

def tourProbeBudget (q : ℝ≥0∞) (L : ℝ) : ℕ := ⌈3*Real.log (L+1)/(-Real.log q.toReal)⌉₊+1

def tourFallbackBudget (q : ℝ≥0∞) (L : ℝ) : ℕ := ⌈2*L/(-Real.log q.toReal)⌉₊+1

theorem tourProbeBudget_pos (q : ℝ≥0∞) (L : ℝ) : 0 < tourProbeBudget q L := by
  simp [tourProbeBudget]

theorem tourFallbackBudget_pos (q : ℝ≥0∞) (L : ℝ) : 0 < tourFallbackBudget q L := by
  simp [tourFallbackBudget]

theorem affinity_log_pos {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) : 0 < -Real.log q.toReal := by
  have hTop : q ≠ ⊤ := (hql.trans ENNReal.one_lt_top).ne
  exact neg_pos.mpr (Real.log_neg (ENNReal.toReal_pos hq.ne' hTop)
    (by simpa using (ENNReal.toReal_lt_toReal hTop ENNReal.one_ne_top).mpr hql))

theorem affinity_pow_toReal_le_exp {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1)
    {n : ℕ} {b : ℝ} (hn : b/(-Real.log q.toReal) ≤ (n:ℝ)) :
    (q^n).toReal ≤ Real.exp (-b) := by
  have ht := affinity_log_pos hq hql
  have hqR : 0 < q.toReal := ENNReal.toReal_pos hq.ne' (hql.trans ENNReal.one_lt_top).ne
  rw [ENNReal.toReal_pow,← Real.exp_log hqR,← Real.exp_nat_mul]
  have h := (div_le_iff₀ ht).mp hn
  apply Real.exp_le_exp.mpr
  linarith only [h]

theorem tourProbe_error_le {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) {L : ℝ} (hL : 0 ≤ L) :
    (q^tourProbeBudget q L).toReal ≤ ((L+1)^3)⁻¹ := by
  have h := affinity_pow_toReal_le_exp hq hql
    (n := tourProbeBudget q L) ((Nat.le_ceil _).trans (by
      rw [tourProbeBudget,Nat.cast_add]; exact le_add_of_nonneg_right (by positivity)))
  rw [show -(3*Real.log (L+1)) = -((3:ℕ):ℝ)*Real.log (L+1) by norm_num <;> ring,
    neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity : 0 < L+1)] at h
  exact h

theorem tourFallback_error_le {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) (L : ℝ) :
    (q^tourFallbackBudget q L).toReal ≤ Real.exp (-2*L) := by
  have h := affinity_pow_toReal_le_exp hq hql
    (n := tourFallbackBudget q L) ((Nat.le_ceil (2*L/(-Real.log q.toReal))).trans (by
      rw [tourFallbackBudget,Nat.cast_add]; exact le_add_of_nonneg_right (by positivity)))
  convert h using 2 <;> ring

theorem tourProbe_count_upper {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) {L : ℝ} (hL : 0 ≤ L) :
    (tourProbeBudget q L:ℝ) ≤ 3*Real.log (L+1)/(-Real.log q.toReal)+2 := by
  have ht := affinity_log_pos hq hql
  have hl := Real.log_nonneg (by linarith : 1 ≤ L+1)
  have h := Nat.ceil_lt_add_one (show 0 ≤ 3*Real.log (L+1)/(-Real.log q.toReal) by positivity)
  simp only [tourProbeBudget,Nat.cast_add,Nat.cast_one]
  linarith

theorem tourFallback_count_upper {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) {L : ℝ} (hL : 1 ≤ L) :
    (tourFallbackBudget q L:ℝ) ≤ (2/(-Real.log q.toReal)+2)*L := by
  have ht := affinity_log_pos hq hql
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2*L/(-Real.log q.toReal) by positivity)
  simp only [tourFallbackBudget,Nat.cast_add,Nat.cast_one]
  rw [add_mul,div_mul_eq_mul_div]
  linarith

theorem tourProbe_ratio_tendsto_zero {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1) :
    Tendsto (fun L : ℝ => (tourProbeBudget q L:ℝ)/L) atTop (𝓝 0) := by
  let t := -Real.log q.toReal
  have hlog : Tendsto (fun x : ℝ => Real.log (x+1)/(x+1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have hterm : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hratio : Tendsto (fun x : ℝ => 1+1/x) atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hc.add hterm
  have hlog' : Tendsto (fun x : ℝ => Real.log (x+1)/x) atTop (𝓝 0) := by
    apply (by simpa using hlog.mul hratio : Tendsto
      (fun x : ℝ => (Real.log (x+1)/(x+1))*(1+1/x)) atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    field_simp [show x ≠ 0 by linarith,show x+1 ≠ 0 by linarith]
    <;> ring
  have hBound : Tendsto (fun x : ℝ => (3/t)*(Real.log (x+1)/x)+2*(1/x)) atTop (𝓝 0) := by
    simpa using (hlog'.const_mul (3/t)).add (hterm.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hx)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have h := div_le_div_of_nonneg_right (tourProbe_count_upper hq hql (zero_le_one.trans hx))
      (zero_le_one.trans hx)
    have ht : t ≠ 0 := (affinity_log_pos hq hql).ne'
    have hx' : x ≠ 0 := by linarith
    convert h using 1
    dsimp only [t] at *
    field_simp [ht,hx']
    <;> ring

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
