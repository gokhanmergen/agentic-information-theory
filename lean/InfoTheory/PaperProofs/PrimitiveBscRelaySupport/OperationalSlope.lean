import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventWitness
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.OperationalTimeSharing

/-! Exact initial operational slope of the symmetric primitive BSC relay. -/

open InfoTheory InfoTheory.Bridge Filter Set
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc
open scoped Topology

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

private theorem binaryRelativeEntropy_nonneg {p q : ℝ} (hp : 0 < p)
    (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) : 0 ≤ binaryRelativeEntropy q p := by
  have hp₁ := sub_pos.mpr hp'
  have hq₁ := sub_pos.mpr hq'
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hq.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp₁ hq₁)) hq₁.le
  have hre₁ : q*(p/q-1) = p-q := by field_simp [hq.ne']
  have hre₂ : (1-q)*((1-p)/(1-q)-1) = q-p := by field_simp [hq₁.ne'] <;> ring
  rw [hre₁, Real.log_div hp.ne' hq.ne'] at h₁
  rw [hre₂, Real.log_div hp₁.ne' hq₁.ne'] at h₂
  unfold binaryRelativeEntropy log2
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
    Real.log_div hq.ne' hp.ne', Real.log_div hq₁.ne' hp₁.ne']
  exact div_nonneg (by linarith only [h₁,h₂]) (Real.log_pos one_lt_two).le

/-- The Allerton 2007 primitive-channel CF bound for the sequence of physical
BSC block channels. Young-Han Kim, Proposition 3, Eq. (6), p. 132, with the
code definition on p. 130. Each block is itself a finite memoryless channel,
so each instance retains the same hard budget and test-alphabet restriction. -/
def BscBlockKimBound {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) : Prop :=
  ∀ n : ℕ, 0 < n → KimPrimitiveCfBound
    (primitiveBlockChannel (bscRelayBroadcast p p hp.le (by linarith) hp.le (by linarith)) n)

private theorem bscOperationalSlope_eventually_gt {p t slope : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hKim : BscBlockKimBound hp hp')
    (ht : 0 < t) (ht' : t < p) (htail : p^2/(p^2+(1-p)^2) < t)
    (hslope : 0 ≤ slope) (hgap : let δ := log2 ((1-p)/p)*(p-t)
      slope*(δ+binaryRelativeEntropy t p) < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, slope <
      (primitiveBscRelayCapacity p p hp.le (by linarith) hp.le (by linarith) r -
        (1-binaryEntropy p))/r := by
  obtain ⟨n,hn,w,hcard,C,hscore⟩ :=
    exists_bscCodebook_positive_score hp hp' ht ht' htail hslope hgap
  let hp1 : p ≤ 1 := by linarith
  let B := bscRelayBroadcast p p hp.le hp1 hp.le hp1
  let W := primitiveBlockChannel B n
  let M := primitiveCodeSize n (1-binaryEntropy p+log2 ((1-p)/p)*(p-t))
  let P := (ProbDist.uniform : ProbDist (Fin M)).map C
  let Q := deterministicRelayTest (fun z => (finSuccEquiv M).symm (thresholdErasureDecoder C w z))
  let q := primitiveTestCost W P Q/(n:ℝ)
  let cap := primitiveBscRelayCapacity p p hp.le hp1 hp.le hp1
  let direct := 1-binaryEntropy p
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hcost : 0 ≤ primitiveTestCost W P Q := condMutualInfo_nonneg _
  have hq : 0 ≤ q := div_nonneg hcost hn'.le
  have hc : M+1 ≤ Fintype.card (Fin n → Bool)+1 := by
    simpa [Fintype.card_fun] using Nat.add_le_add_right hcard 1
  have hcap : primitiveTestRate W P Q/(n:ℝ) ≤ cap q :=
    primitiveBscRelayCapacity_ge_superLetterCf hp.le hp1 hp.le hp1 hq hn
      (hKim n hn) P Q hc (by
        change primitiveTestCost W P Q ≤ primitiveTestCost W P Q/(n:ℝ)*(n:ℝ)
        rw [div_mul_cancel₀ _ hn'.ne'])
  have hscoreEq := (bscCodebookScore_superLetter_eq hp hp' w slope C).2
  change primitiveTestRate W P Q-(n:ℝ)*direct-slope*primitiveTestCost W P Q =
      bscCodebookScore hp hp' w slope C at hscoreEq
  have hlt : direct+slope*q < cap q := by
    apply lt_of_lt_of_le ?_ hcap
    apply (lt_div_iff₀ hn').mpr
    change (direct+slope*(primitiveTestCost W P Q/(n:ℝ)))*(n:ℝ) < _
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne']
    linarith only [hscoreEq,hscore]
  have hzero : cap 0 = direct := primitiveBscRelayCapacity_zero hp.le hp1 hp.le hp1
  have hq' : 0 < q := by
    by_contra h
    have hqz : q = 0 := le_antisymm (le_of_not_gt h) hq
    rw [hqz,hzero,mul_zero,add_zero] at hlt
    exact (lt_irrefl _) hlt
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      (eventually_lt_nhds hq').filter_mono nhdsWithin_le_nhds] with r hr hrq
  change 0 < r at hr
  let k := r/q
  have hk : 0 < k := div_pos hr hq'
  have hk' : k < 1 := (div_lt_one hq').mpr hrq
  have hkr : k*q = r := div_mul_cancel₀ _ hq'.ne'
  have h := primitiveBscRelayCapacity_zero_timeShare hp hp' hq hk hk'
  change k*cap q+(1-k)*cap 0 ≤ cap (k*q) at h
  rw [hkr,hzero] at h
  have hs := mul_lt_mul_of_pos_left hlt hk
  have hscale : k*(slope*q) = slope*r := by rw [← mul_assoc, mul_comm k slope, mul_assoc, hkr]
  rw [mul_add, hscale] at hs
  apply (lt_div_iff₀ hr).mpr
  change slope*r < cap r-direct
  linarith only [h,hs]

/-- The unit right-hand operational slope and ensuing strict separation of
Theorem 2, with Kim's published coding input for the finite super-channels.
The finite-parameter lower bound and its scalar limit are included. -/
theorem operational_slope_one {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hKim : BscBlockKimBound hp hp') :
    let cap := primitiveBscRelayCapacity p p hp.le (by linarith) hp.le (by linarith)
    let shared := primitiveBscCFRateConcave p p hp.le (by linarith) hp.le (by linarith)
    let c := log2 ((1-p)/p)
    Tendsto (fun r => (cap r-(1-binaryEntropy p))/r) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
      (∀ δ, 0 < δ →
        δ < p*(1-p)*(1-2*p)*c/(p^2+(1-p)^2) →
        δ/(δ+binaryRelativeEntropy (p-δ/c) p) ≤ 1) ∧
      Tendsto (fun δ => δ/(δ+binaryRelativeEntropy (p-δ/c) p))
        (𝓝[>] (0:ℝ)) (𝓝 1) ∧
      ∃ ε > 0, ∀ r, 0 < r → r < ε → shared r < cap r := by
  dsimp only
  let hp1 : p ≤ 1 := by linarith
  let cap := primitiveBscRelayCapacity p p hp.le hp1 hp.le hp1
  let c := log2 ((1-p)/p)
  let τ := p*(1-p)*(1-2*p)*c/(p^2+(1-p)^2)
  have hc : 0 < c := positive_log_odds hp hp'
  have hpos : 0 < τ := by
    unfold τ
    have : 0 < 1-p := by linarith
    have : 0 < 1-2*p := by linarith
    positivity
  have hwidth (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < τ) :
      p^2/(p^2+(1-p)^2) < p-δ/c ∧ p-δ/c < p := by
    have hd : 0 < p^2+(1-p)^2 := by positivity
    have hfrac : δ/c < τ/c := div_lt_div_of_pos_right hδ' hc
    have he : τ/c = p-p^2/(p^2+(1-p)^2) := by
      unfold τ
      field_simp [hc.ne',hd.ne'] <;> ring
    rw [he] at hfrac
    exact ⟨by linarith only [hfrac], by linarith only [div_pos hδ hc]⟩
  have hlow (slope : ℝ) (hs : 0 ≤ slope) (hs' : slope < 1) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, slope < (cap r-(1-binaryEntropy p))/r := by
    have htend := operationalSlope_ratio_limit hp hp'
    have hτ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < τ :=
      (eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds
    have hδpositive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ :=
      self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)
    obtain ⟨δ,⟨hδ,hδ'⟩,hsl⟩ := ((hδpositive.and hτ).and
      (htend.eventually (eventually_gt_nhds hs'))).exists
    let t := p-δ/c
    have htail : p^2/(p^2+(1-p)^2) < t := (hwidth δ hδ hδ').1
    have ht : 0 < t := (by positivity : 0 ≤ p^2/(p^2+(1-p)^2)).trans_lt htail
    have ht' : t < p := (hwidth δ hδ hδ').2
    have hD : 0 ≤ binaryRelativeEntropy t p := binaryRelativeEntropy_nonneg hp
      (by linarith) ht (by linarith)
    have hscale : c*(p-t) = δ := by dsimp only [t]; field_simp [hc.ne'] <;> ring
    have hg : slope*(c*(p-t)+binaryRelativeEntropy t p) < c*(p-t) := by
      rw [hscale]
      exact (lt_div_iff₀ (add_pos_of_pos_of_nonneg hδ hD)).mp hsl
    exact bscOperationalSlope_eventually_gt hp hp' hKim ht ht' htail hs hg
  have hlimit : Tendsto (fun r => (cap r-(1-binaryEntropy p))/r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let s := max 0 (1-ε/2)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s < 1 := max_lt_iff.mpr ⟨by norm_num, by linarith⟩
    filter_upwards [hlow s hs0 hs1,
      self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hL hr
    have hr' : 0 < r := hr
    have hcap := primitiveBscRelayCapacity_le_destinationCut hp.le hp1 hp.le hp1 hr'.le
    have hU : (cap r-(1-binaryEntropy p))/r ≤ 1 := (div_le_iff₀ hr').mpr (by
      change cap r ≤ _ at hcap
      linarith only [hcap])
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hU)]
    linarith only [hL,le_max_right (0:ℝ) (1-ε/2),hε,show s = max 0 (1-ε/2) by rfl]
  refine ⟨hlimit,?_,operationalSlope_ratio_limit hp hp',strict_cf_gap_of_operational_slope hp hp' hlimit⟩
  intro δ hδ hδ'
  have ht := hwidth δ hδ hδ'
  have h₀ : 0 < p-δ/c := (by positivity : 0 ≤ p^2/(p^2+(1-p)^2)).trans_lt ht.1
  have hD := binaryRelativeEntropy_nonneg hp (by linarith) h₀ (by linarith only [ht.2,hp'])
  apply (div_le_one (add_pos_of_pos_of_nonneg hδ hD)).mpr
  exact le_add_of_nonneg_right hD

end InfoTheory.PaperProofs.PrimitiveBscRelay
