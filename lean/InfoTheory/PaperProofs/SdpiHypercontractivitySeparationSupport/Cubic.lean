import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Circulant
import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

open InfoTheory Filter Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

noncomputable section

open InfoTheory.Problems.SdpiKlVsChisqEquality

private theorem third_nonpos {f d e : ℝ → ℝ} {c r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Ioo (-r) r, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Ioo (-r) r, HasDerivAt d (e t) t)
    (he : HasDerivAt e c 0) (hd0 : d 0 = 0) (he0 : e 0 = 0)
    (hmax : ∀ t ∈ Ioo (-r) r, f t ≤ f 0) : c ≤ 0 := by
  by_contra! hc
  have hnear := he.tendsto_slope_zero_right.eventually_const_lt hc
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < e t := by
    filter_upwards [hnear, self_mem_nhdsWithin] with t h ht
    have htpos : 0 < t := ht
    simpa [zero_add, he0, smul_eq_mul, inv_pos.mpr htpos] using h
  obtain ⟨b, hb, hinterval⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  change 0 < b at hb
  let s := min (r / 2) (b / 2)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith)
  have hsb : s < b := (min_le_right _ _).trans_lt (by linarith)
  have hincl : Icc 0 s ⊆ Ioo (-r) r :=
    fun _ ht => ⟨(neg_neg_of_pos hr).trans_le ht.1, ht.2.trans_lt hsr⟩
  have hmonoD : StrictMonoOn d (Icc 0 s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t (hincl ht)).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (hincl ⟨ht.1.le, ht.2.le⟩)).deriv]
    exact hinterval ⟨ht.1, ht.2.trans hsb⟩
  have hmonoF : StrictMonoOn f (Icc 0 s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hf t (hincl ht)).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hf t (hincl ⟨ht.1.le, ht.2.le⟩)).deriv, ← hd0]
    exact hmonoD ⟨le_rfl, hs.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  exact (not_lt_of_ge (hmax s (hincl ⟨hs.le, le_rfl⟩)))
    (hmonoF ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs)

private theorem third_zero {f d e : ℝ → ℝ} {c r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Ioo (-r) r, HasDerivAt f (d t) t)
    (hd : ∀ t ∈ Ioo (-r) r, HasDerivAt d (e t) t)
    (he : HasDerivAt e c 0) (hd0 : d 0 = 0) (he0 : e 0 = 0)
    (hmax : ∀ t ∈ Ioo (-r) r, f t ≤ f 0) : c = 0 := by
  have hc := third_nonpos hr hf hd he hd0 he0 hmax
  have hneg (t : ℝ) (ht : t ∈ Ioo (-r) r) : -t ∈ Ioo (-r) r := by
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hf' (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      HasDerivAt (fun u => f (-u)) (-d (-t)) t := by
    convert (hf (-t) (hneg t ht)).comp t (hasDerivAt_neg t) using 1 <;> first | rfl | simp
  have hd' (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      HasDerivAt (fun u => -d (-u)) (e (-t)) t := by
    convert ((hd (-t) (hneg t ht)).comp t (hasDerivAt_neg t)).neg using 1 <;> first | rfl | simp
  have he' : HasDerivAt (fun u => e (-u)) (-c) 0 := by
    have hzero : HasDerivAt e c (-(0 : ℝ)) := by simpa using he
    convert hzero.comp 0 (hasDerivAt_neg (0 : ℝ)) using 1 <;> first | rfl | simp
  have hcn := third_nonpos hr hf' hd' he' (by simp [hd0]) (by simp [he0])
    (fun t ht => by simpa using hmax (-t) (hneg t ht))
  linarith

private theorem positive_tilt_near_zero (a : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * a := by
  have h : ContinuousAt (fun t : ℝ => 1 + t * a) 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  have hz : 0 < (fun t : ℝ => 1 + t * a) 0 := by
    simpa only [zero_mul, add_zero] using (zero_lt_one : 0 < (1 : ℝ))
  exact h.eventually_const_lt hz

private theorem weighted_mul_sum_zero {I : Type*} [Fintype I] (w u : I → ℝ) (t : ℝ)
    (hmean : ∑ i, w i * u i = 0) : ∑ i, w i * (t * u i) = 0 := by
  calc
    ∑ i, w i * (t * u i) = ∑ i, t * (w i * u i) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [← Finset.mul_sum, hmean, mul_zero]

private def klCurve {I : Type*} [Fintype I] (w u : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * ((1 + t * u i) * Real.log (1 + t * u i) - t * u i)

private def klCurveFirst {I : Type*} [Fintype I] (w u : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * (u i * Real.log (1 + t * u i))

private def klCurveSecond {I : Type*} [Fintype I] (w u : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * (u i ^ 2 / (1 + t * u i))

private theorem klCurve_hasDerivAt {I : Type*} [Fintype I] (w u : I → ℝ) {t : ℝ}
    (ht : ∀ i, 0 < 1 + t * u i) : HasDerivAt (klCurve w u) (klCurveFirst w u t) t := by
  unfold klCurve klCurveFirst
  apply HasDerivAt.fun_sum
  intro i _
  have hlin : HasDerivAt (fun z => 1 + z * u i) (u i) t := by
    simpa using ((hasDerivAt_id t).mul_const (u i)).const_add 1
  have hlog := hlin.log (ht i).ne'
  convert ((hlin.mul hlog).sub ((hasDerivAt_id t).mul_const (u i))).const_mul (w i) using 1
  · rfl
  · rw [mul_div_cancel₀ (u i) (ht i).ne']
    ring

private theorem klCurveFirst_hasDerivAt {I : Type*} [Fintype I] (w u : I → ℝ)
    {t : ℝ} (ht : ∀ i, 0 < 1 + t * u i) :
    HasDerivAt (klCurveFirst w u) (klCurveSecond w u t) t := by
  unfold klCurveFirst klCurveSecond
  apply HasDerivAt.fun_sum
  intro i _
  have hlin : HasDerivAt (fun z => 1 + z * u i) (u i) t := by
    simpa using ((hasDerivAt_id t).mul_const (u i)).const_add 1
  convert ((hlin.log (ht i).ne').const_mul (u i)).const_mul (w i) using 1
  ring

private theorem klCurveSecond_hasDerivAt_zero {I : Type*} [Fintype I] (w u : I → ℝ) :
    HasDerivAt (klCurveSecond w u) (∑ i, w i * (-(u i ^ 3))) 0 := by
  unfold klCurveSecond
  apply HasDerivAt.fun_sum
  intro i _
  have hlin : HasDerivAt (fun z => 1 + z * u i) (u i) 0 := by
    simpa using ((hasDerivAt_id 0).mul_const (u i)).const_add 1
  have h := (hasDerivAt_const (0 : ℝ) (u i ^ 2)).div hlin (by simp)
  convert h.const_mul (w i) using 1
  simp [pow_succ]

/-- Third-moment equality from the local KL contraction in the direction of the
two prescribed perturbations. The second-moment hypothesis cancels the
quadratic term. Both signs of the perturbation are allowed. -/
theorem third_moment_of_kl_perturbations {I J : Type*} [Fintype I] [Fintype J]
    (w u : I → ℝ) (w' v : J → ℝ) (η : ℝ)
    (h2 : (∑ j, w' j * v j ^ 2) = η * ∑ i, w i * u i ^ 2)
    (hlocal : ∀ᶠ t : ℝ in 𝓝 0, klCurve w' v t ≤ η * klCurve w u t) :
    (∑ j, w' j * v j ^ 3) = η * ∑ i, w i * u i ^ 3 := by
  let f : ℝ → ℝ := fun t => klCurve w' v t - η * klCurve w u t
  let d : ℝ → ℝ := fun t => klCurveFirst w' v t - η * klCurveFirst w u t
  let e : ℝ → ℝ := fun t => klCurveSecond w' v t - η * klCurveSecond w u t
  have hall : ∀ᶠ t : ℝ in 𝓝 0,
      (∀ i, 0 < 1 + t * u i) ∧ (∀ j, 0 < 1 + t * v j) ∧
        klCurve w' v t ≤ η * klCurve w u t :=
    ((Filter.eventually_all.mpr fun i => positive_tilt_near_zero (u i))).and
      ((Filter.eventually_all.mpr fun j => positive_tilt_near_zero (v j)).and hlocal)
  obtain ⟨r, hr, hbig⟩ := Metric.mem_nhds_iff.mp hall
  have hrestrict (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      (∀ i, 0 < 1 + t * u i) ∧ (∀ j, 0 < 1 + t * v j) ∧
        klCurve w' v t ≤ η * klCurve w u t := by
    apply hbig
    simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using And.intro ht.1 ht.2
  have hd0 : d 0 = 0 := by simp [d, klCurveFirst]
  have he0 : e 0 = 0 := by simp [e, klCurveSecond, h2]
  have hf0 : f 0 = 0 := by simp [f, klCurve]
  have hh := third_zero hr
    (fun t ht => (klCurve_hasDerivAt w' v (hrestrict t ht).2.1).sub
      ((klCurve_hasDerivAt w u (hrestrict t ht).1).const_mul η))
    (fun t ht => (klCurveFirst_hasDerivAt w' v (hrestrict t ht).2.1).sub
      ((klCurveFirst_hasDerivAt w u (hrestrict t ht).1).const_mul η))
    ((klCurveSecond_hasDerivAt_zero w' v).sub ((klCurveSecond_hasDerivAt_zero w u).const_mul η))
    hd0 he0 (fun t ht => by
      change f t ≤ f 0
      rw [hf0]
      exact sub_nonpos.mpr (hrestrict t ht).2.2)
  simp only [mul_neg, Finset.sum_neg_distrib] at hh
  linarith

/-- The paper’s conditional expectation operator for the finite joint law `Q × W`. -/
def conditionalDirection {I J : Type*} [Fintype I] [Fintype J]
    (Q : ProbDist I) (W : DMC I J) (u : I → ℝ) (j : J) : ℝ :=
  (∑ i, Q.pmf i * W.trans i j * u i) / (W.joint Q).snd.pmf j

private theorem kl_contraction_of_sdpi_eq {I J : Type*} [Fintype I] [Fintype J]
    {Q : ProbDist I} {W : DMC I J} {η : ℝ} (hs : sdpiKLAt Q W = η)
    (hQ : ∀ i, 0 < Q.pmf i) (P : ProbDist I) :
    klDivergence (W.joint P).snd (W.joint Q).snd ≤ η * klDivergence P Q := by
  have hac : AbsCont P Q := fun i hi => ((hQ i).ne' hi).elim
  have hnonneg := InfoTheory.Bridge.klDivergence_nonneg P Q hac
  by_cases hpos : 0 < klDivergence P Q
  · have hbd : BddAbove { r : ℝ | ∃ (R : ProbDist I),
        AbsCont R Q ∧ klDivergence R Q > 0 ∧
        r = klDivergence (W.joint R).snd (W.joint Q).snd / klDivergence R Q } := by
      refine ⟨1, ?_⟩
      rintro _ ⟨R, hR, hRp, rfl⟩
      exact (div_le_iff₀ hRp).mpr (by simpa using InfoTheory.Bridge.klDivergence_channel_le W R Q hR)
    have h := le_csSup hbd ⟨P, hac, hpos, rfl⟩
    change klDivergence (W.joint P).snd (W.joint Q).snd / klDivergence P Q ≤ sdpiKLAt Q W at h
    rw [hs, div_le_iff₀ hpos] at h
    simpa [mul_comm] using h
  · have hz : klDivergence P Q = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
    rw [hz, mul_zero]
    exact (InfoTheory.Bridge.klDivergence_channel_le W P Q hac).trans_eq hz

private theorem klCurve_eq_klDivergence {I : Type*} [Fintype I] {Q P : ProbDist I}
    (hQ : ∀ i, 0 < Q.pmf i) {u : I → ℝ} {t : ℝ} (hp : ∀ i, 0 < 1 + t * u i)
    (hP : ∀ i, P.pmf i = Q.pmf i * (1 + t * u i)) (hmean : ∑ i, Q.pmf i * u i = 0) :
    klCurve Q.pmf u t = Real.log 2 * klDivergence P Q := by
  unfold klDivergence log2
  have hPpos (i : I) : 0 < P.pmf i := by rw [hP i]; exact mul_pos (hQ i) (hp i)
  simp only [not_le.mpr (hPpos _), ite_false]
  rw [Finset.mul_sum]
  unfold klCurve
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [weighted_mul_sum_zero Q.pmf u t hmean, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hP i]
  have hratio : Q.pmf i * (1 + t * u i) / Q.pmf i = 1 + t * u i := by
    field_simp [(hQ i).ne']
  rw [hratio]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Theorem 2. For a finite full-support source, every centered direction
attaining the maximal-correlation second-moment ratio has the stated
third-moment equality under KL/chi-square SDPI equality. -/
theorem third_order_necessary {I J : Type*} [Fintype I] [Fintype J]
    (Q : ProbDist I) (W : DMC I J) (hQ : ∀ i, 0 < Q.pmf i)
    (hQ' : ∀ j, 0 < (W.joint Q).snd.pmf j) {ρ : ℝ} (_hρ : 0 < ρ ∧ ρ < 1)
    (hkl : sdpiKLAt Q W = ρ ^ 2) (_hchi : sdpiChiSqAt Q W = ρ ^ 2)
    (u : I → ℝ) (_hu : u ≠ 0) (hmeanu : ∑ i, Q.pmf i * u i = 0)
    (h2 : ∑ j, (W.joint Q).snd.pmf j * (conditionalDirection Q W u j)^2 =
      ρ ^ 2 * ∑ i, Q.pmf i * (u i)^2) :
    ∑ j, (W.joint Q).snd.pmf j * (conditionalDirection Q W u j)^3 =
      ρ ^ 2 * ∑ i, Q.pmf i * (u i)^3 := by
  classical
  let Q' := (W.joint Q).snd
  let v := conditionalDirection Q W u
  have hv (j : J) : Q'.pmf j * v j = ∑ i, Q.pmf i * W.trans i j * u i := by
    change (W.joint Q).snd.pmf j *
      ((∑ i, Q.pmf i * W.trans i j * u i) / (W.joint Q).snd.pmf j) = _
    field_simp [(hQ' j).ne']
  have hmeanv : ∑ j, Q'.pmf j * v j = 0 := by
    simp_rw [hv]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext i
      rw [show (∑ j, Q.pmf i * W.trans i j * u i) =
        (Q.pmf i * u i) * (∑ j, W.trans i j) from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)]
    simp [W.sum_one, hmeanu]
  refine third_moment_of_kl_perturbations Q.pmf u Q'.pmf v (ρ ^ 2) h2 ?_
  filter_upwards [Filter.eventually_all.mpr (fun i => positive_tilt_near_zero (u i)),
    Filter.eventually_all.mpr (fun j => positive_tilt_near_zero (v j))] with t hposu hposv
  let P : ProbDist I :=
    { pmf := fun i => Q.pmf i * (1 + t * u i)
      nonneg := fun i => mul_nonneg (Q.nonneg i) (hposu i).le
      sum_one := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        rw [Q.sum_one, weighted_mul_sum_zero Q.pmf u t hmeanu, add_zero] }
  have hP' (j : J) : (W.joint P).snd.pmf j = Q'.pmf j * (1 + t * v j) := by
    rw [mul_add, mul_one, show Q'.pmf j * (t * v j) = t * (Q'.pmf j * v j) from by ring, hv]
    change (∑ i, (Q.pmf i * (1 + t * u i)) * W.trans i j) =
      (∑ i, Q.pmf i * W.trans i j) + t * ∑ i, Q.pmf i * W.trans i j * u i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [klCurve_eq_klDivergence hQ hposu (P := P) (fun _ => rfl) hmeanu,
    klCurve_eq_klDivergence hQ' hposv hP' hmeanv]
  have h := mul_le_mul_of_nonneg_left (kl_contraction_of_sdpi_eq hkl hQ P)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith only [h, show Real.log 2 * (ρ ^ 2 * klDivergence P Q) =
    ρ ^ 2 * (Real.log 2 * klDivergence P Q) from by ring]

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
