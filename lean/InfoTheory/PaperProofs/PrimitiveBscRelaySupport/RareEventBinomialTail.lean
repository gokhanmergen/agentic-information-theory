import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventResolvability
import Mathlib.Analysis.SpecificLimits.Normed

/-! Binomial weight ratios in the rare-event resolvability estimate. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open scoped BigOperators

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Cross-multiplied adjacent ratio for the exact binomial weight. -/
theorem bernoulliWeight_succ_mul (p : ℝ) {n i : ℕ} (hi : i < n) :
    bernoulliWeight p n (i+1) * (i+1 : ℝ) * (1-p) =
      bernoulliWeight p n i * (n-i : ℝ) * p := by
  have hchoose : (n.choose (i+1) : ℝ) * (i+1 : ℝ) = (n.choose i : ℝ) * (n-i : ℝ) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq n i
  have hn : n - i = (n-(i+1))+1 := by omega
  unfold bernoulliWeight
  calc
    _ = ((n.choose (i+1) : ℝ) * (i+1 : ℝ)) *
        (p^i * p * (1-p)^(n-(i+1)) * (1-p)) := by rw [pow_succ p]; ring
    _ = _ := by
      rw [hchoose]
      rw [hn, pow_succ (1-p)]
      ring

private theorem bernoulliWeight_nonnegative {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (n i : ℕ) : 0 ≤ bernoulliWeight p n i := by
  unfold bernoulliWeight
  have : 0 ≤ 1-p := sub_nonneg.mpr hp₁
  positivity

/-- At or below the threshold, the lower binomial tail decreases by at most
`ρ₁ = t(1-p)/((1-t)p)` per step backward. -/
theorem bernoulliWeight_lower_tail_geometric {p t : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 ≤ t) (ht' : t < 1)
    {n w : ℕ} (hw : w ≤ n) (hwt : (w : ℝ) ≤ n*t) :
    let ρ₁ := t*(1-p)/((1-t)*p)
    ∀ r : ℕ, r ≤ w → bernoulliWeight p n (w-r) ≤ bernoulliWeight p n w * ρ₁^r := by
  dsimp only
  let ρ := t*(1-p)/((1-t)*p)
  have hρ : 0 ≤ ρ := by
    unfold ρ
    exact div_nonneg (mul_nonneg ht (sub_nonneg.mpr hp'.le))
      (mul_nonneg (sub_nonneg.mpr ht'.le) hp.le)
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have ht1 : 0 < 1-t := sub_pos.mpr ht'
  have hstep (i : ℕ) (hi : i+1 ≤ w) :
      bernoulliWeight p n i ≤ ρ * bernoulliWeight p n (i+1) := by
    have hin : i < n := by omega
    have hden : 0 < ((n:ℝ)-i)*p := mul_pos (sub_pos.mpr (by exact_mod_cast hin)) hp
    have hi' : (i:ℝ)+1 ≤ w := by exact_mod_cast hi
    have hsimple : ((i:ℝ)+1)*(1-t) ≤ t*(n-i) := by
      nlinarith only [hi'.trans hwt, ht]
    have hratio : ((i:ℝ)+1)*(1-p) ≤ ρ * (((n:ℝ)-i)*p) := by
      have hdiv := (le_div_iff₀ ht1).2 hsimple
      have h := mul_le_mul_of_nonneg_right hdiv hq.le
      convert h using 1
      unfold ρ
      field_simp [ht1.ne', hp.ne']
    apply (mul_le_mul_iff_right₀ hden).mp
    have h := bernoulliWeight_succ_mul p hin
    have hmul := mul_le_mul_of_nonneg_left hratio (bernoulliWeight_nonnegative hp.le hp'.le n (i+1))
    nlinarith only [h, hmul]
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have he : w - r = (w - (r+1)) + 1 := by omega
    have hstep' := hstep (w-(r+1)) (by omega)
    rw [← he] at hstep'
    calc
      _ ≤ ρ * bernoulliWeight p n (w-r) := hstep'
      _ ≤ ρ * (bernoulliWeight p n w * ρ^r) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) hρ
      _ = _ := by rw [pow_succ]; ring

/-- Above the threshold, the binomial weights multiplied by the likelihood
factor `p/(1-p)` decay geometrically under the upper-tail ratio condition. -/
theorem bernoulliWeight_upper_tail_geometric {p ρ : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hρ : 0 ≤ ρ) {n w : ℕ}
    (hcoef : ((n:ℝ)-w)*p^2 ≤ ρ*((w:ℝ)+1)*(1-p)^2) :
    ∀ r : ℕ, w+r ≤ n →
      bernoulliWeight p n (w+r) * (p/(1-p))^r ≤ bernoulliWeight p n w * ρ^r := by
  let q := 1-p
  let β := p/q
  have hq : 0 < q := sub_pos.mpr hp'
  have hβ : 0 ≤ β := div_nonneg hp.le hq.le
  have hstep (i : ℕ) (hi : w ≤ i) (hin : i < n) :
      bernoulliWeight p n (i+1) * β ≤ ρ * bernoulliWeight p n i := by
    have hwi : (w:ℝ) ≤ i := by exact_mod_cast hi
    have hA : ((n:ℝ)-i)*p^2 ≤ ((n:ℝ)-w)*p^2 :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hwi _) (sq_nonneg p)
    have hB : ρ*((w:ℝ)+1)*q^2 ≤ ρ*((i:ℝ)+1)*q^2 := by gcongr
    have hmono := hA.trans (hcoef.trans hB)
    have hden : 0 < ((i:ℝ)+1)*q^2 := mul_pos (by positivity) (sq_pos_of_pos hq)
    apply (mul_le_mul_iff_right₀ hden).mp
    calc
      _ = (bernoulliWeight p n (i+1) * (i+1:ℝ) * q) * p := by
        dsimp only [β]
        field_simp [hq.ne']
      _ = bernoulliWeight p n i * (((n:ℝ)-i)*p^2) := by
        dsimp only [q]
        rw [bernoulliWeight_succ_mul p hin]
        ring
      _ ≤ bernoulliWeight p n i * (ρ*((i:ℝ)+1)*q^2) :=
        mul_le_mul_of_nonneg_left hmono (bernoulliWeight_nonnegative hp.le hp'.le n i)
      _ = _ := by ring
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hstep' := hstep (w+r) (by omega) (by omega)
    change bernoulliWeight p n (w+(r+1)) * β^(r+1) ≤ bernoulliWeight p n w * ρ^(r+1)
    calc
      _ = (bernoulliWeight p n ((w+r)+1) * β) * β^r := by
        rw [← Nat.add_assoc, pow_succ]
        ring
      _ ≤ (ρ * bernoulliWeight p n (w+r)) * β^r :=
        mul_le_mul_of_nonneg_right hstep' (pow_nonneg hβ r)
      _ = ρ * (bernoulliWeight p n (w+r) * β^r) := by ring
      _ ≤ ρ * (bernoulliWeight p n w * ρ^r) := mul_le_mul_of_nonneg_left (ih (by omega)) hρ
      _ = _ := by rw [pow_succ]; ring

private noncomputable def blockLikelihood (p : ℝ) (n M w : ℕ) : ℝ :=
  ((2 : ℝ)^n / M) * p^w * (1-p)^(n-w)

private theorem blockLikelihood_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {n M w : ℕ} (hM : 0 < M) : 0 < blockLikelihood p n M w := by
  unfold blockLikelihood
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hq : 0 < 1-p := sub_pos.mpr hp₁
  positivity

private theorem codebook_c_log {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    log2 ((1-p)/p) * Real.log 2 = Real.log (1-p) - Real.log p := by
  have hq := sub_pos.mpr hp₁
  unfold log2
  rw [div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.log_div hq.ne' hp₀.ne']

private theorem blockLikelihood_le_exp {p t : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {n M w : ℕ} (hw : w ≤ n) (hM₀ : 0 < M)
    (hM : (2 : ℝ)^((n : ℝ)*(1 - binaryEntropy p + log2 ((1-p)/p)*(p-t)))/2 ≤ M) :
    blockLikelihood p n M w ≤ (2 : ℝ)^(1 + log2 ((1-p)/p)*((n:ℝ)*t-(w:ℝ))) := by
  have hq := sub_pos.mpr hp₁
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM₀
  have hlog := Real.log_le_log (by positivity) hM
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)] at hlog
  apply (Real.log_le_log_iff (blockLikelihood_pos hp₀ hp₁ hM₀) (by positivity)).mp
  unfold blockLikelihood
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) hM'.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num), Nat.cast_sub hw]
  have hentropy := binaryEntropy_mul_log_two hp₀ hp₁
  have hc := codebook_c_log hp₀ hp₁
  linear_combination hlog + (n:ℝ)*hentropy - ((n:ℝ)*p-w)*hc

/-- The exact finite geometric tail bound for the manuscript's resolvability
sum. Define the threshold parameter by `δ = c * (p-t)` and choose `w₀`
as `floor (n*t)`. The two sum constants are the lower and upper tail constants
in the proof of Theorem 2. The upper ratio hypothesis is written after clearing
its positive denominator. -/
theorem bsc_resolvability_sum_le_binomial_weight {p t ρ₂ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1/2) (ht₀ : 0 ≤ t) (ht₁ : t < p)
    {n M w₀ : ℕ} (hM₀ : 0 < M)
    (hM : (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p+log2 ((1-p)/p)*(p-t)))/2 ≤ M)
    (hfloor : (w₀ : ℝ) ≤ n*t) (hfloor' : (n : ℝ)*t < w₀+1)
    (hρ₂ : 0 ≤ ρ₂) (hρ₂' : ρ₂ < 1)
    (hratio : ((n:ℝ)-w₀)*p^2 ≤ ρ₂*((w₀:ℝ)+1)*(1-p)^2) :
    let c := log2 ((1-p)/p)
    let ρ₁ := t*(1-p)/((1-t)*p)
    (∑ w ∈ Finset.range (n+1), bernoulliWeight p n w * log2 (1+blockLikelihood p n M w)) ≤
      bernoulliWeight p n w₀ * ((2+c)/(1-ρ₁) + c*ρ₁/(1-ρ₁)^2 +
        (2 : ℝ)^(1+c)*ρ₂/((1-ρ₂)*Real.log 2)) := by
  dsimp only
  let c := log2 ((1-p)/p)
  let ρ₁ := t*(1-p)/((1-t)*p)
  let B (w : ℕ) := bernoulliWeight p n w
  let L (w : ℕ) := log2 (1 + blockLikelihood p n M w)
  let A := (2 : ℝ)^(1+c)/Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp : p < 1 := by linarith
  have ht : t < 1 := ht₁.trans hp
  have hq : 0 < 1-p := sub_pos.mpr hp
  have hc : 0 < c := div_pos (Real.log_pos ((lt_div_iff₀ hp₀).mpr (by linarith))) hlog
  have hρ₁ : 0 ≤ ρ₁ := div_nonneg (mul_nonneg ht₀ hq.le) (mul_nonneg (by linarith) hp₀.le)
  have hρ₁' : ρ₁ < 1 := by
    apply (div_lt_one (mul_pos (sub_pos.mpr ht) hp₀)).2
    nlinarith only [ht₁]
  have hB (w : ℕ) : 0 ≤ B w := bernoulliWeight_nonnegative hp₀.le hp.le n w
  have hw₀ : w₀ ≤ n := by
    exact_mod_cast hfloor.trans (mul_le_of_le_one_right (by positivity) ht.le)
  have hL (w : ℕ) : 0 ≤ L w := by
    exact div_nonneg (Real.log_nonneg (by linarith [blockLikelihood_pos hp₀ hp (n := n) hM₀ (w := w)])) hlog.le
  have hlower (r : ℕ) (hr : r ≤ w₀) : L (w₀-r) ≤ 2+c*(1+(r:ℝ)) := by
    have h := blockLikelihood_le_exp hp₀ hp (Nat.sub_le w₀ r |>.trans hw₀) hM₀ hM
    have hgap : (n:ℝ)*t-((w₀-r : ℕ):ℝ) ≤ 1+(r:ℝ) := by
      rw [Nat.cast_sub hr]
      linarith only [hfloor']
    let E := 1+c*(1+(r:ℝ))
    have ha : blockLikelihood p n M (w₀-r) ≤ (2:ℝ)^E :=
      h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap hc.le)))
    have he : 1 ≤ (2:ℝ)^E := Real.one_le_rpow (by norm_num) (by dsimp [E]; positivity)
    have hle : 1+blockLikelihood p n M (w₀-r) ≤ 2*(2:ℝ)^E := by linarith
    have hl := Real.log_le_log (show 0 < 1+blockLikelihood p n M (w₀-r) by
      linarith [blockLikelihood_pos hp₀ hp (n := n) hM₀ (w := w₀-r)]) hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num)] at hl
    apply (div_le_iff₀ hlog).mpr
    dsimp only [E] at hl
    linear_combination hl
  have hupper (r : ℕ) (hr : w₀+r ≤ n) : L (w₀+r) ≤ A*(p/(1-p))^r := by
    have h := blockLikelihood_le_exp hp₀ hp hr hM₀ hM
    have hgap : 1+c*((n:ℝ)*t-((w₀+r:ℕ):ℝ)) ≤ 1+c-c*(r:ℝ) := by
      rw [Nat.cast_add]
      nlinarith only [mul_le_mul_of_nonneg_left hfloor'.le hc.le]
    have hratioLog : Real.log (p/(1-p)) = -c*Real.log 2 := by
      rw [Real.log_div hp₀.ne' hq.ne']
      have he := codebook_c_log hp₀ hp
      linarith only [he]
    have hpow : (2:ℝ)^(1+c-c*(r:ℝ)) = (2:ℝ)^(1+c)*(p/(1-p))^r := by
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      rw [Real.log_rpow (by norm_num), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by norm_num), Real.log_pow, hratioLog]
      ring
    have ha := h.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap).trans_eq hpow)
    have hl : Real.log (1+blockLikelihood p n M (w₀+r)) ≤ blockLikelihood p n M (w₀+r) := by
      have hpos := blockLikelihood_pos hp₀ hp (n := n) hM₀ (w := w₀+r)
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + blockLikelihood p n M (w₀+r) by positivity)]
    change Real.log (1+blockLikelihood p n M (w₀+r))/Real.log 2 ≤ _
    calc
      _ ≤ ((2:ℝ)^(1+c)*(p/(1-p))^r)/Real.log 2 :=
        div_le_div_of_nonneg_right (hl.trans ha) hlog.le
      _ = _ := by unfold A; ring
  have hsum₁ : HasSum (fun r : ℕ => (2+c*(1+(r:ℝ)))*ρ₁^r)
      ((2+c)/(1-ρ₁)+c*ρ₁/(1-ρ₁)^2) := by
    have hnorm : ‖ρ₁‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ₁]
    convert ((hasSum_geometric_of_lt_one hρ₁ hρ₁').mul_left (2+c)).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left c) using 1
    · funext r
      ring
    · ring
  have hsum₂ : HasSum (fun r : ℕ => A*ρ₂^(r+1)) (A*ρ₂/(1-ρ₂)) := by
    convert (hasSum_geometric_of_lt_one hρ₂ hρ₂').mul_left (A*ρ₂) using 1
    · funext r
      rw [pow_succ]
      ring
    · ring
  have hlowSum : (∑ r ∈ Finset.range (w₀+1), B (w₀-r)*L (w₀-r)) ≤
      B w₀ * ((2+c)/(1-ρ₁)+c*ρ₁/(1-ρ₁)^2) := by
    calc
      _ ≤ ∑ r ∈ Finset.range (w₀+1), B w₀ * ((2+c*(1+(r:ℝ)))*ρ₁^r) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr' := Finset.mem_range_succ_iff.mp hr
        have hdec := bernoulliWeight_lower_tail_geometric hp₀ hp ht₀ ht hw₀ hfloor r hr'
        have htwo := mul_le_mul hdec (hlower r hr') (hL _)
          (mul_nonneg (hB w₀) (pow_nonneg hρ₁ r))
        convert htwo using 1 <;> ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hB w₀)
        rw [← hsum₁.tsum_eq]
        exact hsum₁.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have hhighSum : (∑ r ∈ Finset.range (n-w₀), B (w₀+(r+1))*L (w₀+(r+1))) ≤
      B w₀ * (A*ρ₂/(1-ρ₂)) := by
    calc
      _ ≤ ∑ r ∈ Finset.range (n-w₀), B w₀ * (A*ρ₂^(r+1)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr' : w₀+(r+1) ≤ n := by have := Finset.mem_range.mp hr; omega
        have hu := mul_le_mul_of_nonneg_left (hupper (r+1) hr') (hB (w₀+(r+1)))
        have hd := bernoulliWeight_upper_tail_geometric hp₀ hp hρ₂ hratio (r+1) hr'
        calc
          _ ≤ A * (B (w₀+(r+1))*(p/(1-p))^(r+1)) := by convert hu using 1 <;> ring
          _ ≤ A*(B w₀*ρ₂^(r+1)) := mul_le_mul_of_nonneg_left hd (by dsimp [A]; positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hB w₀)
        rw [← hsum₂.tsum_eq]
        exact hsum₂.summable.sum_le_tsum _ (fun _ _ => by dsimp [A]; positivity)
  change (∑ w ∈ Finset.range (n+1), B w * L w) ≤ _
  calc
    _ = (∑ r ∈ Finset.range (w₀+1), B (w₀-r)*L (w₀-r)) +
        (∑ r ∈ Finset.range (n-w₀), B (w₀+(r+1))*L (w₀+(r+1))) := by
      conv_lhs => rw [show n+1 = (w₀+1)+(n-w₀) by omega, Finset.sum_range_add]
      congr 1
      · simpa using (Finset.sum_range_reflect (fun r => B r*L r) (w₀+1)).symm
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [show w₀+1+r = w₀+(r+1) by omega]
    _ ≤ B w₀ * ((2+c)/(1-ρ₁)+c*ρ₁/(1-ρ₁)^2) + B w₀*(A*ρ₂/(1-ρ₂)) :=
      add_le_add hlowSum hhighSum
    _ = _ := by
      change B w₀ * ((2+c)/(1-ρ₁)+c*ρ₁/(1-ρ₁)^2) + B w₀*(A*ρ₂/(1-ρ₂)) =
        B w₀ * ((2+c)/(1-ρ₁)+c*ρ₁/(1-ρ₁)^2 + (2 : ℝ)^(1+c)*ρ₂/((1-ρ₂)*Real.log 2))
      have hA : A*ρ₂/(1-ρ₂) = (2 : ℝ)^(1+c)*ρ₂/((1-ρ₂)*Real.log 2) := by
        dsimp only [A]
        rw [div_mul_eq_div_div]
        ring
      simp only [hA, mul_add]

/-- Finite relative-entropy resolvability estimate for the actual i.i.d.
ensemble at the threshold, with both geometric tail constants. -/
theorem bsc_codebook_resolvability_le_binomial_weight {p t ρ₂ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1/2) (ht₀ : 0 ≤ t) (ht₁ : t < p)
    {n M w₀ : ℕ} [Nonempty (Fin M)]
    (hM : (2 : ℝ)^((n : ℝ)*(1-binaryEntropy p+log2 ((1-p)/p)*(p-t)))/2 ≤ M)
    (hfloor : (w₀ : ℝ) ≤ n*t) (hfloor' : (n : ℝ)*t < w₀+1)
    (hρ₂ : 0 ≤ ρ₂) (hρ₂' : ρ₂ < 1)
    (hratio : ((n:ℝ)-w₀)*p^2 ≤ ρ₂*((w₀:ℝ)+1)*(1-p)^2) :
    let W := (bsc p hp₀.le (by linarith)).power n
    let Q : ProbDist (Fin n → Bool) := ProbDist.uniform
    let c := log2 ((1-p)/p)
    let ρ₁ := t*(1-p)/((1-t)*p)
    (∑ C : Fin M → Fin n → Bool, (iidDist Q M).pmf C *
      klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd Q) ≤
      bernoulliWeight p n w₀ * ((2+c)/(1-ρ₁) + c*ρ₁/(1-ρ₁)^2 +
        (2 : ℝ)^(1+c)*ρ₂/((1-ρ₂)*Real.log 2)) := by
  dsimp only
  have hM₀ : 0 < M := Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin M))).isLt
  exact (bsc_codebook_resolvability_bound hp₀ hp₁ n M).trans
    (bsc_resolvability_sum_le_binomial_weight hp₀ hp₁ ht₀ ht₁ hM₀ hM
      hfloor hfloor' hρ₂ hρ₂' hratio)

/-- The upper weighted binomial tail has a single geometric ratio below one
for all sufficiently large blocklengths at any fixed admissible threshold. -/
theorem eventually_bsc_upper_ratio_lt_one {p t : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (htail : p^2/(p^2+(1-p)^2) < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ((n:ℝ)-((⌊(n:ℝ)*t⌋₊ : ℕ):ℝ))*p^2 ≤
          ρ*(((⌊(n:ℝ)*t⌋₊ : ℕ):ℝ)+1)*(1-p)^2 := by
  let q := 1-p
  have hq : 0 < q := sub_pos.mpr hp'
  have hden : 0 < p^2+q^2 := by positivity
  have hpart : (1-t)*p^2 < t*q^2 := by
    have h := (div_lt_iff₀ hden).mp htail
    nlinarith only [h]
  obtain ⟨ρ, hlo, hhi⟩ := exists_between ((div_lt_one (mul_pos ht (sq_pos_of_pos hq))).2 hpart)
  have hρ : 0 < ρ := by
    exact (div_pos (mul_pos (sub_pos.mpr ht1) (sq_pos_of_pos hp))
      (mul_pos ht (sq_pos_of_pos hq))).trans hlo
  have hmargin : 0 < ρ*t*q^2 - (1-t)*p^2 := by
    have h := (div_lt_iff₀ (mul_pos ht (sq_pos_of_pos hq))).mp hlo
    nlinarith only [h]
  obtain ⟨N, hN⟩ := exists_nat_gt (p^2/(ρ*t*q^2 - (1-t)*p^2))
  refine ⟨ρ, hρ, hhi, Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  let w := ⌊(n:ℝ)*t⌋₊
  have hw : (n:ℝ)*t < (w:ℝ)+1 := Nat.lt_floor_add_one _
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hN' := (div_le_iff₀ hmargin).mp (hN.le.trans hn')
  change ((n:ℝ)-(w:ℝ))*p^2 ≤ ρ*((w:ℝ)+1)*q^2
  calc
    _ ≤ (((n:ℝ)*(1-t)+1))*p^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hw]) (sq_nonneg p)
    _ ≤ (n:ℝ)*ρ*t*q^2 := by nlinarith only [hN']
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hw.le (mul_nonneg hρ.le (sq_nonneg q))
      convert h using 1 <;> ring

/-- The fixed `K`-shifted hit mass retains half of the exact limiting geometric
factor. The proof uses a uniform lower bound for the intervening adjacent ratios. -/
theorem eventually_bernoulliWeight_shift_lower {p t : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < p) (K : ℕ) :
    let ρ := t*(1-p)/((1-t)*p)
    ∀ᶠ n : ℕ in Filter.atTop,
      let w := ⌊(n:ℝ)*t⌋₊
      (1/2:ℝ)*ρ^K*bernoulliWeight p n w ≤ bernoulliWeight p n (w-K) := by
  dsimp only
  let q := 1-p
  let ρ := t*q/((1-t)*p)
  let e := 1/(2*((K:ℝ)+1))
  let β := ρ*(1-e)
  have hq : 0 < q := sub_pos.mpr hp'
  have ht1 : 0 < 1-t := sub_pos.mpr (ht'.trans hp')
  have hρ : 0 < ρ := div_pos (mul_pos ht hq) (mul_pos ht1 hp)
  have he : 0 < e := by dsimp [e]; positivity
  have he2 : e ≤ 1/2 := by
    dsimp only [e]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [show 0 ≤ (K:ℝ) by positivity]
  have hβ : 0 < β := mul_pos hρ (by linarith)
  have hβ' : β < ρ := by dsimp [β]; nlinarith only [mul_pos hρ he]
  have hD : 0 < t*q - β*(1-t)*p := by
    have h := (lt_div_iff₀ (mul_pos ht1 hp)).mp hβ'
    nlinarith only [h]
  let D := t*q - β*(1-t)*p
  let C := (K:ℝ)*q + β*((K:ℝ)+1)*p
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((K:ℝ)/t) (C/D))
  have hpow : (1/2:ℝ)*ρ^K ≤ β^K := by
    have hbern := one_add_mul_sub_le_pow (a := 1-e) (by linarith [he2]) K
    have hk : (K:ℝ)*e ≤ 1/2 := by
      dsimp only [e]
      rw [← mul_div_assoc, mul_one]
      exact (div_le_iff₀ (by positivity)).mpr (by ring_nf; linarith)
    have hhalf : (1/2:ℝ) ≤ (1-e)^K := by linarith only [hbern, hk]
    dsimp only [β]
    rw [mul_pow, mul_comm (ρ^K)]
    exact mul_le_mul_of_nonneg_right hhalf (pow_nonneg hρ.le K)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  let w := ⌊(n:ℝ)*t⌋₊
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hm := hN.le.trans hnn
  have hK : K ≤ w := Nat.le_floor ((div_le_iff₀ ht).mp ((le_max_left _ _).trans hm))
  have hmargin : C ≤ (n:ℝ)*D := (div_le_iff₀ hD).mp ((le_max_right _ _).trans hm)
  have hw₁ : (n:ℝ)*t < (w:ℝ)+1 := Nat.lt_floor_add_one _
  have hwn : w ≤ n := by
    have h := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht.le)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg n) (ht'.trans hp').le)
    exact_mod_cast h
  have hstep (i : ℕ) (hi₀ : w-K ≤ i) (hi₁ : i+1 ≤ w) :
      β*bernoulliWeight p n (i+1) ≤ bernoulliWeight p n i := by
    have hi : i < n := by omega
    have hwi : (w:ℝ) ≤ (i:ℝ)+K := by exact_mod_cast (show w ≤ i+K by omega)
    have hcoef : β*((n:ℝ)-i)*p ≤ ((i:ℝ)+1)*q := by
      calc
        _ ≤ β*((n:ℝ)*(1-t)+(K:ℝ)+1)*p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hw₁, hwi]) hβ.le) hp.le
        _ ≤ ((n:ℝ)*t-K)*q := by
          dsimp only [C, D] at hmargin
          nlinarith only [hmargin]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hw₁, hwi]) hq.le
    apply (mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr (show (i : ℝ) < n by exact_mod_cast hi)) hp)).mp
    have h := bernoulliWeight_succ_mul p hi
    have hh := mul_le_mul_of_nonneg_left hcoef (bernoulliWeight_nonnegative hp.le hp'.le n (i+1))
    nlinarith only [h, hh]
  have hpower (r : ℕ) (hr : r ≤ K) : β^r*bernoulliWeight p n w ≤ bernoulliWeight p n (w-r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hs := hstep (w-(r+1)) (by omega) (by omega)
      have hs' : w-(r+1)+1 = w-r := by omega
      rw [hs'] at hs
      calc
        _ = β*(β^r*bernoulliWeight p n w) := by rw [pow_succ]; ring
        _ ≤ β*bernoulliWeight p n (w-r) := mul_le_mul_of_nonneg_left (ih (by omega)) hβ.le
        _ ≤ _ := hs
  exact (mul_le_mul_of_nonneg_right hpow (bernoulliWeight_nonnegative hp.le hp'.le n w)).trans
    (hpower K le_rfl)

end InfoTheory.PaperProofs.PrimitiveBscRelay
