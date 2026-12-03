import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventDecoder
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventEntropyRate
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SuperLetter

/-! The exact rate, decoding radius, and normalized entropy bounds of the
opportunistic threshold-erasure construction. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

theorem positive_log_odds {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    0 < log2 ((1-p)/p) :=
  div_pos (Real.log_pos ((lt_div_iff₀ hp).mpr (by linarith))) (Real.log_pos one_lt_two)

private theorem log2_two_rpow_eq (x : ℝ) : log2 ((2:ℝ)^x) = x := by
  unfold log2
  rw [Real.log_rpow (by norm_num), mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]

private theorem log2_mono_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log2 a ≤ log2 b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

/-- Exact deterministic size estimates for the exponentially sized codebook. -/
theorem eventually_primitiveCodeSize_bounds {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop,
      (2:ℝ)^((n:ℝ)*R)/2 ≤ primitiveCodeSize n R ∧
        (primitiveCodeSize n R : ℝ) ≤ (2:ℝ)^((n:ℝ)*R) := by
  filter_upwards [eventually_ge_atTop ⌈R⁻¹⌉₊] with n hn
  have hnr : R⁻¹ ≤ (n:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hnR : (1:ℝ) ≤ (n:ℝ)*R := by
    have h := mul_le_mul_of_nonneg_right hnr hR.le
    rwa [inv_mul_cancel₀ hR.ne'] at h
  let v := (2:ℝ)^((n:ℝ)*R)
  have hv : 2 ≤ v := by
    simpa [v] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hnR
  have hfloor : (1:ℕ) ≤ ⌊v⌋₊ := Nat.le_floor (by simp only [Nat.cast_one]; linarith only [hv])
  change v/2 ≤ ((max 1 ⌊v⌋₊ : ℕ) : ℝ) ∧ ((max 1 ⌊v⌋₊ : ℕ) : ℝ) ≤ v
  rw [max_eq_right hfloor]
  exact ⟨by linarith [Nat.lt_floor_add_one v], Nat.floor_le (by linarith)⟩

/-- Dividing the exact log of the codebook size by blocklength yields
the prescribed codebook rate. -/
theorem log2_primitiveCodeSize_div_tendsto {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ => log2 (primitiveCodeSize n R : ℝ)/(n:ℝ)) atTop (𝓝 R) := by
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlower : Tendsto (fun n : ℕ => R-(n:ℝ)⁻¹) atTop (𝓝 R) := by
    simpa using tendsto_const_nhds.sub hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [eventually_primitiveCodeSize_bounds hR, eventually_gt_atTop (0:ℕ)]
      with n ⟨hlo,_⟩ hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have h := log2_mono_of_pos (show 0<(2:ℝ)^((n:ℝ)*R)/2 by positivity) hlo
    rw [log2_div_pos (by positivity) (by norm_num), log2_two_rpow_eq,
      ← Real.rpow_one (2:ℝ), log2_two_rpow_eq] at h
    apply (le_div_iff₀ hn').mpr
    rwa [sub_mul, inv_mul_cancel₀ hn'.ne', mul_comm R]
  · filter_upwards [eventually_primitiveCodeSize_bounds hR, eventually_gt_atTop (0:ℕ)]
      with n ⟨_,hhi⟩ hn
    have h := log2_mono_of_pos (Nat.cast_pos.mpr (primitiveCodeSize_pos n R)) hhi
    rw [log2_two_rpow_eq] at h
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by simpa [mul_comm] using h)

private theorem eventually_shifted_floor_le {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K ≤ ⌊(n:ℝ)*t⌋₊ := by
  filter_upwards [eventually_ge_atTop ⌈(K:ℝ)/t⌉₊] with n hn
  apply Nat.le_floor
  exact (div_le_iff₀ ht).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))

/-- The shifted threshold is eventually interior and obeys the false-alarm
margin with the original shift K. -/
theorem eventually_shifted_threshold_bounds {t : ℝ} (ht : 0 < t) (ht' : t < 1) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, let w := ⌊(n:ℝ)*t⌋₊ - K
      0 < w ∧ w < n ∧ (w:ℝ)+K ≤ (n:ℝ)*t := by
  filter_upwards [eventually_shifted_floor_le ht (K+1),
    eventually_gt_atTop (0:ℕ)] with n hKn hn
  dsimp only
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hfloor := Nat.floor_le (show 0 ≤ (n:ℝ)*t by positivity)
  have hlt : ⌊(n:ℝ)*t⌋₊ < n := Nat.cast_lt.mp
    (hfloor.trans_lt (by nlinarith only [mul_lt_mul_of_pos_left ht' hn']))
  refine ⟨by omega, by omega, ?_⟩
  rwa [Nat.cast_sub (by omega : K ≤ ⌊(n:ℝ)*t⌋₊), sub_add_cancel]

/-- The empirical threshold still tends to its prescribed interior point
after the integer floor and any fixed shift. -/
theorem shifted_threshold_div_tendsto {t : ℝ} (ht : 0 < t) (K : ℕ) :
    Tendsto (fun n : ℕ => ((⌊(n:ℝ)*t⌋₊ - K : ℕ) : ℝ)/(n:ℝ)) atTop (𝓝 t) := by
  have hf : Tendsto (fun n : ℕ => (⌊(n:ℝ)*t⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 t) := by
    have h := (tendsto_nat_floor_mul_div_atTop ht.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun n : ℕ => (⌊t*(n:ℝ)⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 t) at h
    simpa only [mul_comm] using h
  have hK : Tendsto (fun n : ℕ => (K:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (K:ℝ)
  have h := (hf.sub hK)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_shifted_floor_le ht K] with n hn
  rw [Nat.cast_sub hn, sub_div]

private theorem log_over_blocklength_tendsto_zero (b : ℝ) :
    Tendsto (fun n : ℕ => (b + log2 ((n:ℝ)+1))/(n:ℝ)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hshift).congr
    intro n
    change Real.log ((n:ℝ)+1)^1/(1*((n:ℝ)+1)+(-1)) = Real.log ((n:ℝ)+1)/(n:ℝ)
    rw [pow_one, one_mul, add_neg_cancel_right]
  have h₁ : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul b
  have h₂ : Tendsto (fun n : ℕ => log2 ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
    simpa [log2, div_right_comm] using hlog.div_const (Real.log 2)
  simpa [add_div] using h₁.add h₂

private theorem binaryRelativeEntropy_continuousAt {p t : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1) :
    ContinuousAt (fun q => binaryRelativeEntropy q p) t := by
  unfold binaryRelativeEntropy log2
  apply ContinuousAt.add
  · exact continuousAt_id.mul
      (((continuousAt_id.div_const p).log (div_pos ht hp).ne').div_const (Real.log 2))
  · exact (continuousAt_const.sub continuousAt_id).mul
      ((((continuousAt_const.sub continuousAt_id).div_const (1-p)).log
        (div_pos (sub_pos.mpr ht') (sub_pos.mpr hp')).ne').div_const (Real.log 2))

private theorem scaled_hit_entropy_upper_tendsto {p t β : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1) (K : ℕ) :
    Tendsto (fun n : ℕ => β * (binaryRelativeEntropy
      ((↑(⌊(n:ℝ)*t⌋₊ - K : ℕ) : ℝ)/n) p +
      ((Real.log 2)⁻¹-log2 β+log2 ((n:ℝ)+1))/(n:ℝ))) atTop
      (𝓝 (β*binaryRelativeEntropy t p)) := by
  have hd := (binaryRelativeEntropy_continuousAt hp hp' ht ht').tendsto.comp
      (shifted_threshold_div_tendsto ht K)
  have hsmall := log_over_blocklength_tendsto_zero ((Real.log 2)⁻¹ - log2 β)
  simpa only [Function.comp_def, add_zero] using (hd.add hsmall).const_mul β

/-- Finite flag entropy divided by n times the hit probability is eventually
below any strict upper target above the corresponding threshold divergence. -/
theorem eventually_scaled_hit_entropy_lt {p t β u : ℝ}
    (hp : 0 < p) (hp' : p < 1) (ht : 0 < t) (ht' : t < 1) (K : ℕ)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hu : β * binaryRelativeEntropy t p < u) :
    ∀ᶠ n : ℕ in atTop, let a := bscHitMass p n (⌊(n:ℝ)*t⌋₊ - K)
      binaryEntropy (β*a) / ((n:ℝ)*a) < u := by
  have h := scaled_hit_entropy_upper_tendsto (β := β) hp hp' ht ht' K
  filter_upwards [h.eventually (eventually_lt_nhds hu), eventually_shifted_threshold_bounds ht ht' K]
    with n hlimit ⟨hw,hw',_⟩
  exact (bscHitMass_scaled_binaryEntropy_le hp hp' hw hw' hβ hβ').trans_lt hlimit

/-- The BSC trial with independent destination and relay observations. -/
noncomputable def bscOrdinaryTrial {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M : ℕ) [Nonempty (Fin M)] : ProbDist (RelayTrial n M) :=
  relayTrialLaw hp (by linarith) ((bsc p hp.le (by linarith)).power n)

def relayTrialLabel {n M : ℕ} (x : RelayTrial n M) : Fin M := x.1.1.1

def relayTrialSide {n M : ℕ} (x : RelayTrial n M) : RelayWord n × RelayCodebook n M :=
  (x.1.2, x.1.1.2)

noncomputable def relayTrialDecision {n M : ℕ} (w : ℕ) (x : RelayTrial n M) : Option (Fin M) :=
  thresholdErasureDecoder x.1.1.2 w x.2

/-- Conditional gain of the actual random-codebook threshold relay. -/
noncomputable def bscEnsembleGain {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M w : ℕ) [Nonempty (Fin M)] : ℝ :=
  condMutualInfo ((bscOrdinaryTrial hp hp' n M).map
    (fun x => (relayTrialLabel x, relayTrialDecision w x, relayTrialSide x)))

/-- Conditional entropy of the actual threshold relay given output and codebook. -/
noncomputable def bscEnsembleCost {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M w : ℕ) [Nonempty (Fin M)] : ℝ :=
  relayConditionalEntropy (bscOrdinaryTrial hp hp' n M) (relayTrialDecision w) relayTrialSide

instance primitiveCodeSize_nonempty (n : ℕ) (R : ℝ) : Nonempty (Fin (primitiveCodeSize n R)) :=
  ⟨⟨0, primitiveCodeSize_pos n R⟩⟩

/-- The exact lower and upper limiting comparisons for Terms 1 and 3.
The strict test values express the liminf and limsup bounds without
assuming either normalized quantity converges. -/
theorem eventually_bscEnsemble_gain_cost {p t lo hi : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (ht : 0 < t) (ht' : t < p)
    (htail : p^2/(p^2+(1-p)^2) < t) (K : ℕ)
    (hη : (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ)) ≤ 1/2)
    (hlo : let δ := log2 ((1-p)/p)*(p-t)
      let R := 1-binaryEntropy p+δ
      let η := (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))
      lo < δ-η*(R+binaryRelativeEntropy t p))
    (hhi : let δ := log2 ((1-p)/p)*(p-t)
      let R := 1-binaryEntropy p+δ
      let η := (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))
      δ+binaryRelativeEntropy t p+η*(2*R+binaryRelativeEntropy t p) < hi) :
    ∀ᶠ n : ℕ in atTop, let δ := log2 ((1-p)/p)*(p-t)
      let M := primitiveCodeSize n (1-binaryEntropy p+δ)
      let w := ⌊(n:ℝ)*t⌋₊ - K
      let a := bscHitMass p n w
      lo < bscEnsembleGain hp hp' n M w / ((n:ℝ)*a) ∧
        bscEnsembleCost hp hp' n M w / ((n:ℝ)*a) < hi := by
  let c := log2 ((1-p)/p)
  let δ := c*(p-t)
  let R := 1-binaryEntropy p+δ
  let η := (2:ℝ)^(-c*(K:ℝ))
  let M (n : ℕ) := primitiveCodeSize n R
  let w (n : ℕ) := ⌊(n:ℝ)*t⌋₊ - K
  let a (n : ℕ) := bscHitMass p n (w n)
  let H (n : ℕ) := relayConditionalEntropy (bscOrdinaryTrial hp hp' n (M n))
    relayTrialLabel relayTrialSide
  let L (n : ℕ) := log2 (M n:ℝ)
  let F (β : ℝ) (n : ℕ) := β * (binaryRelativeEntropy ((w n:ℝ)/n) p +
    ((Real.log 2)⁻¹-log2 β+log2 ((n:ℝ)+1))/(n:ℝ))
  let D := binaryRelativeEntropy t p
  have hc : 0 < c := positive_log_odds hp hp'
  have hp1 : p < 1 := by linarith
  have ht1 : t < 1 := ht'.trans hp1
  have hR : 0 < R := by
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (binaryEntropy_le_one hp.le hp1.le))
      (mul_pos hc (sub_pos.mpr ht'))
  have ηpos : 0 < η := by positivity
  have ηle : η ≤ 1 := hη.trans (by norm_num)
  have hsize := eventually_primitiveCodeSize_bounds hR
  have hthr := eventually_shifted_threshold_bounds ht ht1 K
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hKL := bsc_resolvability_div_hit_tendsto_zero hp hp' ht ht' htail K M
    (hsize.mono fun _ h => h.1)
  have hKL' : Tendsto (fun n : ℕ => bscCodebookMeanOutputKL hp hp' n (M n)/(n:ℝ))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg (bscCodebookMeanOutputKL_nonneg hp hp' n (M n)) (Nat.cast_nonneg n)) ?_ hKL
    filter_upwards [eventually_gt_atTop (0:ℕ),hthr] with n hn ⟨_,hw,_⟩
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have ha : 0 < a n := bscHitMass_pos hp hp1 n (w n)
    have ha' : a n ≤ 1 := bscHitMass_le_one hp.le hp1.le hw.le
    exact div_le_div_of_nonneg_left (bscCodebookMeanOutputKL_nonneg hp hp' n (M n))
      (mul_pos hn' ha) (mul_le_of_le_one_right hn'.le ha')
  have hL : Tendsto (fun n : ℕ => L n/(n:ℝ)) atTop (𝓝 R) :=
    log2_primitiveCodeSize_div_tendsto hR
  have hH : Tendsto (fun n : ℕ => H n/(n:ℝ)) atTop (𝓝 δ) := by
    have h := (hL.sub (tendsto_const_nhds (x := 1-binaryEntropy p))).add hKL'
    rw [add_zero, show R-(1-binaryEntropy p) = δ by dsimp only [R]; ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have he := relayTrialLaw_label_conditionalEntropy hp hp1
      ((bsc p hp.le hp1.le).power n) (M := M n)
    change H n = L n-(n:ℝ)*(1-binaryEntropy p)+bscCodebookMeanOutputKL hp hp' n (M n) at he
    change L n/(n:ℝ)-(1-binaryEntropy p)+_/(n:ℝ) = H n/(n:ℝ)
    rw [he]
    field_simp [hn'.ne']
  have hηdiv : Tendsto (fun n : ℕ => binaryEntropy η/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (binaryEntropy η)
  have hF (β : ℝ) : Tendsto (F β) atTop (𝓝 (β*D)) :=
    scaled_hit_entropy_upper_tendsto hp hp1 ht ht1 K
  have hG : Tendsto (fun n : ℕ => H n/n-binaryEntropy η/n-η*(L n/n)-F η n)
      atTop (𝓝 (δ-η*(R+D))) := by
    convert (((hH.sub hηdiv).sub (hL.const_mul η)).sub (hF η)) using 1
    rw [sub_zero]
    congr 1
    ring
  have hC : Tendsto (fun n : ℕ => F 1 n+(H n/n+binaryEntropy η/n+η*(L n/n))+
      (F η n+η*(L n/n))) atTop (𝓝 (δ+D+η*(2*R+D))) := by
    convert ((hF 1).add ((hH.add hηdiv).add (hL.const_mul η))).add
      ((hF η).add (hL.const_mul η)) using 1
    congr 1
    ring
  filter_upwards [hsize,hthr,eventually_gt_atTop (0:ℕ),
      hG.eventually (eventually_gt_nhds hlo),hC.eventually (eventually_lt_nhds hhi)]
    with n ⟨_,hM⟩ ⟨hw,hw',hmargin⟩ hn hgn hcn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ha : 0 < a n := bscHitMass_pos hp hp1 n (w n)
  have ha' : a n ≤ 1 := bscHitMass_le_one hp.le hp1.le hw'.le
  have hL₀ : 0 ≤ L n := by
    have hMpos : (1:ℝ) ≤ M n := by exact_mod_cast primitiveCodeSize_pos n R
    exact div_nonneg (Real.log_nonneg hMpos) (Real.log_pos one_lt_two).le
  have heq : p-δ/c = t := by dsimp only [δ]; field_simp [hc.ne']; ring
  have hfano := bsc_threshold_relay_fano hp hp' hw' hM
    (show (w n:ℝ)+K ≤ n*(p-δ/c) by rwa [heq]) hη
  dsimp only at hfano
  have hf1 : a n*(H n-binaryEntropy η-η*L n)-binaryEntropy (η*a n) ≤
      bscEnsembleGain hp hp' n (M n) (w n) := hfano.1
  have hf3 : bscEnsembleCost hp hp' n (M n) (w n) ≤ binaryEntropy (a n)+
      a n*(H n+binaryEntropy η+η*L n)+
      (1-a n)*(binaryEntropy (η*a n)+η*a n*L n) := hfano.2
  have hFη : binaryEntropy (η*a n)/((n:ℝ)*a n) ≤ F η n :=
    bscHitMass_scaled_binaryEntropy_le hp hp1 hw hw' ηpos ηle
  have hF1 : binaryEntropy (a n)/((n:ℝ)*a n) ≤ F 1 n := by
    simpa only [F, w, a, one_mul] using
      bscHitMass_scaled_binaryEntropy_le hp hp1 hw hw' zero_lt_one le_rfl
  have hnorm := mul_pos hn' ha
  constructor
  · apply hgn.trans_le
    have hf := div_le_div_of_nonneg_right hf1 hnorm.le
    have hsplit : (a n*(H n-binaryEntropy η-η*L n)-binaryEntropy (η*a n)) /
        ((n:ℝ)*a n) = H n/n-binaryEntropy η/n-η*(L n/n)-
          binaryEntropy (η*a n)/((n:ℝ)*a n) := by
      field_simp [hn'.ne',ha.ne']
    rw [hsplit] at hf
    linarith only [hf,hFη]
  · apply lt_of_le_of_lt ?_ hcn
    have hpair : 0 ≤ binaryEntropy (η*a n)+η*a n*L n :=
      add_nonneg (binaryEntropy_nonneg (by positivity)
        ((mul_le_mul_of_nonneg_right ηle ha.le).trans (by simpa using ha'))) (by positivity)
    have h3 : bscEnsembleCost hp hp' n (M n) (w n) ≤ binaryEntropy (a n)+
        a n*(H n+binaryEntropy η+η*L n)+(binaryEntropy (η*a n)+η*a n*L n) := by
      linarith only [hf3, mul_le_of_le_one_left hpair (show 1-a n ≤ 1 by linarith [ha])]
    have hf := div_le_div_of_nonneg_right h3 hnorm.le
    have hsplit : (binaryEntropy (a n)+a n*(H n+binaryEntropy η+η*L n)+
        (binaryEntropy (η*a n)+η*a n*L n))/((n:ℝ)*a n) =
        binaryEntropy (a n)/((n:ℝ)*a n)+(H n/n+binaryEntropy η/n+η*(L n/n))+
        (binaryEntropy (η*a n)/((n:ℝ)*a n)+η*(L n/n)) := by
      field_simp [hn'.ne',ha.ne']
    rw [hsplit] at hf
    linarith only [hf,hFη,hF1]

end InfoTheory.PaperProofs.PrimitiveBscRelay
