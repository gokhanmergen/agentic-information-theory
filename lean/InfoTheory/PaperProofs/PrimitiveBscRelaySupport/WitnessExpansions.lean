import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.Majority
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TwoRepetition
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.Order.LeftRightNhds

/-! Fourth-order remainder bounds for the two rates in Theorem 4. -/

open InfoTheory Filter Set
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport
open scoped Topology Asymptotics

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- The three-repetition rate minus the single-letter ceiling at budget `1/3`.
The crossover is `(1-k)/2`. -/
noncomputable def threeRepetitionGap (k : ℝ) : ℝ :=
  let p := (1-k)/2
  let q := 3*p^2*(1-p)+p^3
  let w := q^2+(1-q)^2
  w*(1-binaryEntropy (q^2/w))/3 -
    (1-binaryEntropy p+(k^2/(1+k^2))/3)

/-- The two-repetition rate minus the single-letter ceiling at its exact pipe
cost. The crossover is `(1-k)/2`. -/
noncomputable def twoRepetitionGap (k : ℝ) : ℝ :=
  let p := (1-k)/2
  let w₃ := p^3+(1-p)^3
  let w₂ := p^2+(1-p)^2
  let r := (1-w₃*binaryEntropy (p^3/w₃)-3*p*(1-p)*binaryEntropy p)/2
  let cost := w₂*binaryEntropy (p*(1-p)/w₂)/2
  r-(1-binaryEntropy p+(k^2/(1+k^2))*cost)

private noncomputable def logScale : ℝ := 2*Real.log 2
private noncomputable def scaledEntropyDeficit (t : ℝ) : ℝ :=
  logScale*(1-binaryEntropy ((1-t)/2))

private theorem logScale_pos : 0 < logScale := mul_pos (by norm_num) (Real.log_pos one_lt_two)

private theorem scaledEntropyDeficit_bounds {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/2) :
    t^2 ≤ scaledEntropyDeficit t ∧ scaledEntropyDeficit t ≤ t^2+t^4/2 := by
  have hcenter : 1-2*((1-t)/2) = t := by ring
  have hlo := one_sub_binaryEntropy_ge (x := (1-t)/2) (by linarith) (by linarith)
  have hhi := one_sub_binaryEntropy_le (x := (1-t)/2) (by linarith) (by linarith)
  rw [hcenter] at hlo hhi
  change t^2/logScale ≤ _ at hlo
  change _ ≤ (t^2+t^4/2)/logScale at hhi
  unfold scaledEntropyDeficit
  rw [mul_comm logScale]
  exact ⟨(div_le_iff₀ logScale_pos).mp hlo, (le_div_iff₀ logScale_pos).mp hhi⟩

private theorem scaledEntropyDeficit_near_triple {k x : ℝ}
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1/8) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 3*k)
    (hshift : 3*k-x ≤ 8*k^3) :
    |scaledEntropyDeficit x-9*k^2| ≤ 48*k^4 := by
  have hx := scaledEntropyDeficit_bounds hx₀ (by linarith)
  have hs : 0 ≤ 3*k-x := sub_nonneg.mpr hx₁
  have hmul := mul_le_mul hshift (show 3*k+x ≤ 6*k by linarith)
    (by linarith only [hk₀,hx₀] : 0 ≤ 3*k+x) (by positivity : 0 ≤ 8*k^3)
  have hsq := pow_le_pow_left₀ hx₀ hx₁ 2
  have hfour := pow_le_pow_left₀ hx₀ hx₁ 4
  rw [abs_le]
  constructor
  · nlinarith only [hmul,hx.1]
  · nlinarith only [hx.2,hsq,hfour,pow_nonneg hk₀ 4]

private theorem threeRepetitionGap_scaled_bound {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1/8) :
    |logScale*threeRepetitionGap k-(3-4*Real.log 2)/6*k^2| ≤ 100*k^4 := by
  let u := k*(3-k^2)/2
  let a := 1+u^2
  let w := a/2
  let x := 2*u/a
  have hk₂ : k^2 ≤ 1 := by
    calc k^2 ≤ (1/8:ℝ)^2 := pow_le_pow_left₀ hk₀ hk₁ 2
         _ ≤ 1 := by norm_num
  have hu₀ : 0 ≤ u := div_nonneg (mul_nonneg hk₀ (by linarith only [hk₂])) (by norm_num)
  have hu₁ : u ≤ 3*k/2 := by
    dsimp [u]
    nlinarith only [pow_nonneg hk₀ 3]
  have hu₂ := pow_le_pow_left₀ hu₀ hu₁ 2
  have ha : 1 ≤ a := le_add_of_nonneg_right (sq_nonneg u)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hw₁ : w ≤ 1 := by
    have : u ≤ 1 := by linarith only [hu₁,hk₁]
    have h := pow_le_pow_left₀ hu₀ this 2
    dsimp [w,a]
    nlinarith only [h]
  have hx₀ : 0 ≤ x := div_nonneg (by positivity) ha₀.le
  have hx₁ : x ≤ 3*k := (div_le_self (show 0 ≤ 2*u by positivity) ha).trans (by linarith only [hu₁])
  have hshift : 3*k-x ≤ 8*k^3 := by
    have huEq : 3*k-2*u = k^3 := by dsimp [u]; ring
    have he : 3*k-x = (k^3+3*k*u^2)/a := by
      dsimp only [x]
      apply (eq_div_iff ha₀.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ ha₀.ne']
      dsimp [a]
      nlinarith only [huEq]
    rw [he]
    refine (div_le_self (by positivity : 0 ≤ k^3+3*k*u^2) ha).trans ?_
    have hm := mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ 3*k by positivity)
    nlinarith only [hm,pow_nonneg hk₀ 3]
  have hpost := abs_le.mp (scaledEntropyDeficit_near_triple hk₀ hk₁ hx₀ hx₁ hshift)
  have hbase := scaledEntropyDeficit_bounds hk₀ (by linarith)
  let p := (1-k)/2
  let q := 3*p^2*(1-p)+p^3
  have hq : q = (1-u)/2 := by dsimp [q,p,u]; ring
  have hqmass : q^2+(1-q)^2 = w := by rw [hq]; dsimp [w,a]; ring
  have hqp : q^2/(q^2+(1-q)^2) = (1-x)/2 := by
    rw [hqmass,hq]
    dsimp only [w,x]
    field_simp [ha₀.ne']
    dsimp [a]
    ring
  let D := logScale/3*(k^2/(1+k^2))
  have hscaled : logScale*threeRepetitionGap k =
      w*scaledEntropyDeficit x/3-scaledEntropyDeficit k-D := by
    change logScale*((q^2+(1-q)^2)*(1-binaryEntropy (q^2/(q^2+(1-q)^2)))/3-
      (1-binaryEntropy p+(k^2/(1+k^2))/3)) = _
    rw [hqp,hqmass]
    unfold scaledEntropyDeficit D
    dsimp [p]
    ring
  have hmajor : |w*scaledEntropyDeficit x/3-(3/2)*k^2| ≤ 20*k^4 := by
    have h₁ := mul_le_mul_of_nonneg_left hpost.1 hw₀
    have h₂ := mul_le_mul_of_nonneg_left hpost.2 hw₀
    have h₃ := mul_le_mul_of_nonneg_right hw₁ (pow_nonneg hk₀ 4)
    have h₄ := mul_le_mul_of_nonneg_right hu₂ (sq_nonneg k)
    have h₅ := mul_nonneg (sq_nonneg u) (sq_nonneg k)
    rw [abs_le]
    dsimp only [w,a] at h₁ h₂ h₃ ⊢
    exact ⟨by nlinarith only [h₁,h₃,h₅],
      by nlinarith only [h₂,h₃,h₄,pow_nonneg hk₀ 4]⟩
  have hD : |D-(logScale/3)*k^2| ≤ k^4 := by
    have hℓ : logScale/3 ≤ 1 := by
      unfold logScale
      linarith [Real.log_two_lt_d9]
    have he : D-(logScale/3)*k^2 = -(logScale/3)*(k^4/(1+k^2)) := by
      dsimp [D]
      field_simp
      ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg logScale_pos.le (by norm_num : 0 ≤ (3:ℝ))),
      abs_of_nonneg (by positivity : 0 ≤ k^4/(1+k^2))]
    calc
      _ ≤ 1*(k^4/(1+k^2)) := mul_le_mul_of_nonneg_right hℓ (by positivity)
      _ ≤ k^4 := by
        rw [one_mul]
        exact div_le_self (pow_nonneg hk₀ _) (le_add_of_nonneg_right (sq_nonneg k))
  have hR := abs_le.mp hmajor
  have hpipe := abs_le.mp hD
  rw [hscaled, abs_le]
  unfold logScale at hpipe
  exact ⟨by nlinarith only [hR.1,hbase.2,hpipe.2,pow_nonneg hk₀ 4],
    by nlinarith only [hR.2,hbase.1,hpipe.1,pow_nonneg hk₀ 4]⟩

private theorem twoRepetitionGap_scaled_bound {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1/8) :
    |logScale*twoRepetitionGap k-(1-Real.log 2)/2*k^2| ≤ 100*k^4 := by
  let a := 1+3*k^2
  let x := (3*k+k^3)/a
  let w := a/4
  let b := 1+k^2
  let d := 2*k^2/b
  have hk₂ : k^2 ≤ 1/64 := by
    exact (pow_le_pow_left₀ hk₀ hk₁ 2).trans (by norm_num)
  have ha : 1 ≤ a := le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg k))
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb : 1 ≤ b := le_add_of_nonneg_right (sq_nonneg k)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hw₀ : 0 ≤ w := div_nonneg ha₀.le (by norm_num)
  have hw₁ : w ≤ 1 := by dsimp [w,a]; linarith only [hk₂]
  have hx₀ : 0 ≤ x := div_nonneg (by positivity) ha₀.le
  have hdx : 3*k-x = 8*k^3/a := by
    dsimp only [x]
    field_simp [ha₀.ne']
    dsimp [a]
    ring
  have hx₁ : x ≤ 3*k := by
    have : 0 ≤ 8*k^3/a := by positivity
    linarith only [hdx,this]
  have hshift : 3*k-x ≤ 8*k^3 := by rw [hdx]; exact div_le_self (by positivity) ha
  have hpost := abs_le.mp (scaledEntropyDeficit_near_triple hk₀ hk₁ hx₀ hx₁ hshift)
  have hbase := scaledEntropyDeficit_bounds hk₀ (by linarith)
  have hd₀ : 0 ≤ d := div_nonneg (by positivity) hb₀.le
  have hd₁ : d ≤ 2*k^2 := div_le_self (by positivity) hb
  have hd₂ := scaledEntropyDeficit_bounds hd₀ (by linarith only [hd₁,hk₂])
  let p := (1-k)/2
  have hmass₃ : p^3+(1-p)^3 = w := by dsimp [p,w,a]; ring
  have hmass₁ : 3*p*(1-p) = 1-w := by dsimp [p,w,a]; ring
  have hpp₃ : p^3/w = (1-x)/2 := by
    dsimp only [p,w,x]
    field_simp [ha₀.ne']
    dsimp [a]
    ring
  have hmass₂ : p^2+(1-p)^2 = b/2 := by dsimp [p,b]; ring
  have hpp₂ : p*(1-p)/(p^2+(1-p)^2) = (1-d)/2 := by
    rw [hmass₂]
    dsimp only [p,d]
    field_simp [hb₀.ne']
    dsimp [b]
    ring
  have hscaled : logScale*twoRepetitionGap k =
      (w*scaledEntropyDeficit x+(1-w)*scaledEntropyDeficit k)/2-
        scaledEntropyDeficit k-(Real.log 2/2*k^2-k^2*scaledEntropyDeficit d/4) := by
    unfold twoRepetitionGap
    change logScale*((1-(p^3+(1-p)^3)*binaryEntropy (p^3/(p^3+(1-p)^3))-
      3*p*(1-p)*binaryEntropy p)/2-(1-binaryEntropy p+
      (k^2/(1+k^2))*((p^2+(1-p)^2)*binaryEntropy (p*(1-p)/(p^2+(1-p)^2))/2))) = _
    rw [hpp₂,hmass₂,hmass₃,hmass₁,hpp₃]
    unfold scaledEntropyDeficit logScale
    dsimp only [p]
    have hcancel : (k^2/(1+k^2))*(b/2) = k^2/2 := by
      dsimp [b]
      field_simp
    rw [mul_div_assoc, ← mul_assoc, hcancel]
    ring
  have htwo :
      |(w*scaledEntropyDeficit x+(1-w)*scaledEntropyDeficit k)/2-(3/2)*k^2| ≤ 27*k^4 := by
    have h₁ := mul_le_mul_of_nonneg_left hpost.1 hw₀
    have h₂ := mul_le_mul_of_nonneg_left hpost.2 hw₀
    have h₃ : -48*k^4 ≤ scaledEntropyDeficit k-k^2 := by
      nlinarith only [hbase.1,pow_nonneg hk₀ 4]
    have h₄ : scaledEntropyDeficit k-k^2 ≤ 48*k^4 := by
      nlinarith only [hbase.2,pow_nonneg hk₀ 4]
    have h₅ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hw₁)
    have h₆ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hw₁)
    rw [abs_le]
    dsimp only [w,a] at h₁ h₂ h₅ h₆ ⊢
    exact ⟨by nlinarith only [h₁,h₅,pow_nonneg hk₀ 4], by nlinarith only [h₂,h₆]⟩
  have hD₀ : 0 ≤ k^2*scaledEntropyDeficit d/4 := by
    have hd : 0 ≤ scaledEntropyDeficit d := (sq_nonneg d).trans hd₂.1
    positivity
  have hD₁ : k^2*scaledEntropyDeficit d/4 ≤ k^4 := by
    have hdle : d ≤ 1 := by linarith only [hd₁,hk₂]
    have hd2 : d^2 ≤ d := by nlinarith only [mul_nonneg hd₀ (sub_nonneg.mpr hdle)]
    have hd4 : d^4 ≤ d^2 := by
      have hs : d^2 ≤ 1 := (pow_le_pow_left₀ hd₀ hdle 2).trans (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg d)]
    have hcost : scaledEntropyDeficit d ≤ 3*k^2 := by
      linarith only [hd₂.2,hd2,hd4,hd₁]
    have hm := mul_le_mul_of_nonneg_left hcost (sq_nonneg k)
    nlinarith only [hm,pow_nonneg hk₀ 4]
  have hr := abs_le.mp htwo
  rw [hscaled,abs_le]
  exact ⟨by nlinarith only [hr.1,hbase.2,hD₀,pow_nonneg hk₀ 4],
    by nlinarith only [hr.2,hbase.1,hD₁,pow_nonneg hk₀ 4]⟩

private theorem gapExpansion_of_scaledQuartic (f : ℝ → ℝ) {a : ℝ} (ha : 1/40 ≤ a)
    (h : ∀ k : ℝ, 0 ≤ k → k ≤ 1/8 → |logScale*f k-a*k^2| ≤ 100*k^4) :
    (fun k => f k-(a/logScale)*k^2) =O[𝓝[>] (0:ℝ)] (fun k => k^4) ∧
      ∀ᶠ k : ℝ in 𝓝[>] (0:ℝ), 0 < f k := by
  constructor
  · apply Asymptotics.IsBigO.of_bound (100/logScale)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hk.1.le _)]
    have he : f k-(a/logScale)*k^2 = (logScale*f k-a*k^2)/logScale := by
      field_simp [logScale_pos.ne']
    rw [he, abs_div, abs_of_pos logScale_pos]
    calc
      _ ≤ (100*k^4)/logScale := div_le_div_of_nonneg_right (h k hk.1.le hk.2.le) logScale_pos.le
      _ = _ := by ring
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/100)] with k hk
    have hε : 100*k^4 ≤ (1/100)*k^2 := by
      have hs := pow_le_pow_left₀ hk.1.le hk.2.le 2
      nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg k)]
    have hL := (abs_le.mp (h k hk.1.le (by linarith only [hk.2]))).1
    have hpos : 0 < logScale*f k := by
      have h₀ := mul_le_mul_of_nonneg_right ha (sq_nonneg k)
      nlinarith only [hL,hε,h₀,sq_pos_of_pos hk.1]
    exact (mul_pos_iff_of_pos_left logScale_pos).mp hpos

/-- The exact three-repetition excess in Theorem 4(a), with a fourth-order
remainder and strict positivity for all sufficiently small positive biases. -/
theorem threeRepetition_gap_expansion :
    (fun k => threeRepetitionGap k-(3-4*Real.log 2)/(12*Real.log 2)*k^2)
      =O[𝓝[>] (0:ℝ)] (fun k => k^4) ∧
    ∀ᶠ k : ℝ in 𝓝[>] (0:ℝ), 0 < threeRepetitionGap k := by
  have hcoef : (3-4*Real.log 2)/6/logScale = (3-4*Real.log 2)/(12*Real.log 2) := by
    unfold logScale
    ring
  rw [← hcoef]
  exact gapExpansion_of_scaledQuartic _ (by linarith [Real.log_two_lt_d9])
    (fun _ hk₀ hk₁ => threeRepetitionGap_scaled_bound hk₀ hk₁)

/-- The two-repetition excess in Theorem 4(b) has the stated leading
coefficient at its exact pipe cost, with a two-sided fourth-order remainder. -/
theorem twoRepetition_gap_expansion :
    (fun k => twoRepetitionGap k-(1-Real.log 2)/(4*Real.log 2)*k^2)
      =O[𝓝[>] (0:ℝ)] (fun k => k^4) ∧
    ∀ᶠ k : ℝ in 𝓝[>] (0:ℝ), 0 < twoRepetitionGap k := by
  have hcoef : (1-Real.log 2)/2/logScale = (1-Real.log 2)/(4*Real.log 2) := by
    unfold logScale
    ring
  rw [← hcoef]
  exact gapExpansion_of_scaledQuartic _ (by linarith [Real.log_two_lt_d9])
    (fun _ hk₀ hk₁ => twoRepetitionGap_scaled_bound hk₀ hk₁)

end InfoTheory.PaperProofs.PrimitiveBscRelay
