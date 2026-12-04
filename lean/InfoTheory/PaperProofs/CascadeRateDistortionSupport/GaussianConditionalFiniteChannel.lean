import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianFiniteChannelKL
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureAveraging

/-!
# Conditional information for a finite quantized Gaussian channel

The side-information value selects the mean of the reference output
law. A common reference variance is determined by the average moment.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open InfoTheory.Bridge
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.CascadeRateDistortion

/-- A source pair followed by a stochastic finite-output channel. The
output and side information are ordered for conditional information. -/
def cascadeConditionalChannelJoint {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (P : ProbDist (X × Y)) (W : X → Y → ProbDist A) : ProbDist (X × A × Y) where
  pmf z := P.pmf (z.1,z.2.2)*(W z.1 z.2.2).pmf z.2.1
  nonneg z := mul_nonneg (P.nonneg _) ((W _ _).nonneg _)
  sum_one := by
    simp only [Fintype.sum_prod_type]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Y)),
      ← Finset.mul_sum,ProbDist.sum_one,mul_one]
    exact (Fintype.sum_prod_type _).symm.trans P.sum_one

set_option maxHeartbeats 1100000 in
/-- Finite conditional information is bounded by the averaged divergence
to any reference output distribution selected by the side information. -/
theorem cascade_conditional_bayes_bound {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (P : ProbDist (X × Y)) (W : X → Y → ProbDist A) (Q : Y → ProbDist A)
    (hAC : ∀ x y, AbsCont (W x y) (Q y)) :
    condMutualInfo (cascadeConditionalChannelJoint P W) ≤
      ∑ xy, P.pmf xy * klDivergence (W xy.1 xy.2) (Q xy.2) := by
  let J := cascadeConditionalChannelJoint P W
  let J' := J.map (fun z => ((z.1,z.2.1),z.2.2))
  have hJ' (x : X) (a : A) (y : Y) :
      J'.pmf ((x,a),y) = P.pmf (x,y)*(W x y).pmf a := by
    let e : (X × A × Y) ≃ ((X × A) × Y) := (Equiv.prodAssoc X A Y).symm
    change (J.map e).pmf _ = _
    classical
    rw [map_pmf_apply, Finset.sum_eq_single (x,a,y)]
    · simp [e,J,cascadeConditionalChannelJoint]
    · intro z _ hz
      exact if_neg (fun hs => hz (e.injective hs))
    · simp
  have hMarg (y : Y) : J'.snd.pmf y = P.snd.pmf y := by
    change (∑ xa : X × A, J'.pmf (xa,y)) = _
    rw [Fintype.sum_prod_type]
    simp_rw [hJ', ← Finset.mul_sum,ProbDist.sum_one,mul_one]
    rfl
  have hC := corner_condMutualInfo_eq_slice_sum J
  change condMutualInfo J = ∑ y : Y, if hy : 0 < J'.snd.pmf y then
    J'.snd.pmf y * mutualInfo (cornerConditionalSlice J' y hy) else 0 at hC
  change condMutualInfo J ≤ _
  rw [hC,Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : 0 < J'.snd.pmf y
  · let P_y := cornerConditionalSlice P y (by simpa only [hMarg] using hy)
    have hSlice : cornerConditionalSlice J' y hy = jointPrior P_y (fun x => W x y) := by
      apply probability_dist_ext
      rintro ⟨x,a⟩
      change J'.pmf ((x,a),y)/J'.snd.pmf y = (P.pmf (x,y)/P.snd.pmf y)*(W x y).pmf a
      rw [hJ',hMarg,div_mul_eq_mul_div]
    rw [dif_pos hy,hSlice]
    have hDec := bayes_kl_decomposition P_y (fun x => W x y) (Q y) (fun x _ => hAC x y)
    have hd : 0 ≤ klDivergence (bayesMixture P_y (fun x => W x y)) (Q y) :=
      klDivergence_nonneg _ _ (fun a ha => by
        have hh : ∀ x, (W x y).pmf a = 0 := fun x => hAC x y a ha
        simp [bayesMixture,ProbDist.snd,jointPrior,hh])
    have hB : mutualInfo (jointPrior P_y (fun x => W x y)) ≤
        ∑ x, P_y.pmf x * klDivergence (W x y) (Q y) := by rw [hDec]; exact le_add_of_nonneg_right hd
    refine (mul_le_mul_of_nonneg_left hB hy.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hMarg]
    change P.snd.pmf y * ((P.pmf (x,y)/P.snd.pmf y)*klDivergence (W x y) (Q y)) = _
    have hne : P.snd.pmf y ≠ 0 := by simpa only [hMarg] using hy.ne'
    rw [← mul_assoc]
    congr 1
    field_simp
  · rw [dif_neg hy]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (klDivergence_nonneg _ _ (hAC x y))

/-- The conditional Gaussian channel upper bound, in bits, for arbitrary
finite input and output and a squared error about a side-information
predictor. -/
theorem cascade_conditional_gaussian_quantized_rate {X Y A : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (P : ProbDist (X × Y)) (m : X → Y → ℝ) (c : Y → ℝ)
    (q : ℝ → A) (hq : Measurable q) {v : ℝ≥0} (hv : 0 < v) {S : ℝ} (hS : 0 ≤ S)
    (hMom : ∑ xy, P.pmf xy*(m xy.1 xy.2-c xy.2)^2 ≤ S) :
    condMutualInfo (cascadeConditionalChannelJoint P
      (fun x y => cascadeGaussianQuantizedOutput q hq (m x y) v)) ≤
      (1/2 : ℝ)*log2 (1+S/(v : ℝ)) := by
  let W := fun x y => cascadeGaussianQuantizedOutput q hq (m x y) v
  let w : ℝ≥0 := ⟨(v : ℝ)+S,add_nonneg v.coe_nonneg hS⟩
  let Q := fun y => cascadeGaussianQuantizedOutput q hq (c y) w
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hw' : 0 < (w : ℝ) := add_pos_of_pos_of_nonneg hv' hS
  have hw : 0 < w := by exact_mod_cast hw'
  have hBound (x : X) (y : Y) := cascade_gaussian_quantized_kl q hq (m x y) (c y) hv hw
  have hB := cascade_conditional_bayes_bound P W Q (fun x y => (hBound x y).1)
  refine hB.trans ?_
  have hsum : (∑ xy, P.pmf xy*klDivergence (W xy.1 xy.2) (Q xy.2)) ≤
      ∑ xy, P.pmf xy * (((1/2 : ℝ)/Real.log 2) *
        (Real.log ((w : ℝ)/v) + ((v : ℝ)+(m xy.1 xy.2-c xy.2)^2)/w - 1)) :=
    Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hBound xy.1 xy.2).2 (P.nonneg xy)
  refine hsum.trans ?_
  calc
    _ = ((1/2 : ℝ)/Real.log 2) * (Real.log ((w : ℝ)/v) +
          ((v : ℝ)+(∑ xy, P.pmf xy*(m xy.1 xy.2-c xy.2)^2))/w - 1) :=
      cascade_gaussian_reference_average P (fun xy => m xy.1 xy.2-c xy.2) v w
    _ ≤ ((1/2 : ℝ)/Real.log 2) * (Real.log ((w : ℝ)/v) + ((v : ℝ)+S)/w - 1) := by gcongr
    _ = _ := by
      have hratio : ((w : ℝ)/v) = 1 + S/(v : ℝ) := by
        change ((v : ℝ)+S)/(v : ℝ) = _
        rw [add_div,div_self hv'.ne']
      rw [hratio,show ((v : ℝ)+S)/(w : ℝ) = 1 from div_self hw'.ne',add_sub_cancel_right,log2]
      ring

end InfoTheory.PaperProofs.CascadeRateDistortion
