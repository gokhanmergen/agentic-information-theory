import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Attainment
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Antiblocker
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A prior supported on the rows active at a primal optimum. -/

open scoped BigOperators Topology
open Set Filter

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private theorem convex_no_descent {A : Type*} [Fintype A] [Nonempty A]
    {C : Set (A → ℝ)} (hc : Convex ℝ C) (h0 : 0 ∈ C)
    (hn : ∀ x ∈ C, ¬ ∀ a, x a < 0) :
    ∃ p : ProbDist A, ∀ x ∈ C, 0 ≤ ∑ a, p.pmf a * x a := by
  classical
  let S : Set (A → ℝ) := {z | ∃ x ∈ C, ∀ a, x a < z a}
  have hs : Convex ℝ S := by
    rintro z ⟨x, hx, hz⟩ y ⟨w, hw, hy⟩ a b ha hb hab
    refine ⟨a • x + b • w, hc hx hw ha hb hab, fun i => ?_⟩
    change a * x i + b * w i < a * z i + b * y i
    rcases ha.eq_or_lt with h | h
    · have hb' : 0 < b := by linarith
      simpa [← h] using mul_lt_mul_of_pos_left (hy i) hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hz i) h)
        (mul_le_mul_of_nonneg_left (hy i).le hb)
  have ho : IsOpen S := by
    have he : S = ⋃ x : C, ⋂ i : A, (fun z : A → ℝ => z i) ⁻¹' Ioi (x.val i) := by
      ext z
      simp [S]
    rw [he]
    exact isOpen_iUnion fun x => isOpen_iInter_of_finite fun i =>
      isOpen_Ioi.preimage (continuous_apply i)
  have hnot : 0 ∉ S := fun ⟨x, hx, he⟩ => hn x hx he
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hs ho hnot
  let ones : A → ℝ := fun _ => 1
  have hone : 0 < f ones := by simpa using hf ones ⟨0, h0, fun _ => zero_lt_one⟩
  have hle (x : A → ℝ) (hx : ∃ w ∈ C, ∀ a, w a ≤ x a) : 0 ≤ f x := by
    by_contra! hbad
    let t := (-f x) / (2 * f ones)
    have ht : 0 < t := div_pos (neg_pos.mpr hbad) (mul_pos (by norm_num) hone)
    obtain ⟨w, hw, he⟩ := hx
    have hz : x + t • ones ∈ S := by
      refine ⟨w, hw, fun i => (he i).trans_lt ?_⟩
      change x i < x i + t * 1
      simpa using lt_add_of_pos_right (x i) ht
    have hb := hf _ hz
    simp only [map_zero, map_add, map_smul, smul_eq_mul] at hb
    have ht' : t * f ones = -f x / 2 := by
      dsimp [t]
      field_simp [hone.ne']
    linarith
  let e (a : A) : A → ℝ := Pi.single a 1
  have he (a : A) : 0 ≤ f (e a) :=
    hle _ ⟨0, h0, Pi.single_nonneg.mpr zero_le_one⟩
  have hre (x : A → ℝ) : f x = ∑ a, x a * f (e a) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [e, smul_eq_mul]
  let p : ProbDist A :=
    ⟨fun a => f (e a) / f ones, fun a => div_nonneg (he a) hone.le, by
      rw [← Finset.sum_div]
      have h := hre ones
      simp only [ones, one_mul] at h
      rw [← h, div_self hone.ne']⟩
  refine ⟨p, fun x hx => ?_⟩
  change 0 ≤ ∑ a, (f (e a) / f ones) * x a
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_comm (f (e _)) _]
  rw [← hre]
  exact div_nonneg (hle x ⟨x, hx, fun _ => le_rfl⟩) hone.le

variable {X Y : Type*} [Fintype X] [Fintype Y]

private noncomputable def rowDirection (W : DMC X Y) (w v : Supp W → ℝ) (x : X) : ℝ :=
  ∑ y, W.trans x y * (1 - supportWeight W v x y / supportWeight W w x y)

private theorem rowDirection_mix (W : DMC X Y) (w v z : Supp W → ℝ)
    {a b : ℝ} (hab : a + b = 1) (x : X) :
    rowDirection W w (a • v + b • z) x =
      a * rowDirection W w v x + b * rowDirection W w z x := by
  unfold rowDirection
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : 0 < W.trans x y
  · simp only [supportWeight_of_pos _ h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
    linear_combination -(W.trans x y) * hab
  · have hz := le_antisymm (le_of_not_gt h) (W.nonneg x y)
    simp [hz]

private theorem rowDirection_self (W : DMC X Y) {w : Supp W → ℝ} (hp : ∀ p, 0 < w p) (x : X) :
    rowDirection W w w x = 0 := by
  unfold rowDirection
  simp [div_self (supportWeight_pos hp _ _).ne']

private theorem rowCost_segment_hasDerivAt (W : DMC X Y) {w : Supp W → ℝ}
    (hp : ∀ p, 0 < w p) (v : Supp W → ℝ) (x : X) :
    HasDerivAt (fun t : ℝ => rowCost W ((1 - t) • w + t • v) x)
      (rowDirection W w v x / Real.log 2) 0 := by
  unfold rowDirection rowCost
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro y _
  by_cases h : 0 < W.trans x y
  · let p : Supp W := ⟨(x, y), h⟩
    have hlin : HasDerivAt (fun t : ℝ => (1 - t) * w p + t * v p) (v p - w p) 0 := by
      convert ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id _)).mul_const
        (w p)).add ((hasDerivAt_id _).mul_const (v p))) using 1
      · funext t
        simp only [Pi.add_apply, Pi.sub_apply, id_eq]
      · ring
    have hh0 : (1 - (0 : ℝ)) * w p + 0 * v p ≠ 0 := by simpa using (hp p).ne'
    have hlog := (hlin.log hh0)
    have hder := ((hasDerivAt_const (0 : ℝ) (Real.log (W.trans x y))).sub hlog).div_const (Real.log 2)
    have he : (fun t : ℝ => W.trans x y * logLikelihood W ((1 - t) • w + t • v) x y) =ᶠ[𝓝 0]
        fun t : ℝ => W.trans x y * ((Real.log (W.trans x y) -
          Real.log ((1 - t) * w p + t * v p)) / Real.log 2) := by
      have hne : ∀ᶠ t : ℝ in 𝓝 0, (1 - t) * w p + t * v p ≠ 0 :=
        hlin.continuousAt.eventually_ne hh0
      filter_upwards [hne] with t ht
      simp [logLikelihood, log2, supportWeight_of_pos _ h, Pi.smul_apply, smul_eq_mul,
        Real.log_div h.ne' ht, p]
    have hd := (hder.const_mul (W.trans x y)).congr_of_eventuallyEq he
    convert hd using 1
    simp only [supportWeight_of_pos _ h, sub_zero, sub_self, zero_mul, add_zero, one_mul, p]
    have hw : w ⟨(x, y), h⟩ ≠ 0 := (hp _).ne'
    field_simp [hw, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] <;> ring
  · have hz := le_antisymm (le_of_not_gt h) (W.nonneg x y)
    simpa [hz] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

/-- A supporting prior makes the average row derivative nonnegative in every
feasible direction and gives mass only to the worst rows. -/
theorem exists_active_prior (W : DMC X Y) [Nonempty X] {w : Supp W → ℝ}
    (hw : InThetaBody (compatGraph W)ᶜ w) (hp : ∀ p, 0 < w p)
    (hm : witnessCost W w = thetaCirc W) :
    ∃ P : ProbDist X,
      (∀ x, 0 < P.pmf x → rowCost W w x = witnessCost W w) ∧
      ∀ v, InThetaBody (compatGraph W)ᶜ v → 0 ≤ ∑ x, P.pmf x * rowDirection W w v x := by
  classical
  let A := {x : X // rowCost W w x = witnessCost W w}
  letI : Fintype A := Fintype.ofFinite _
  have hA : Nonempty A := by
    obtain ⟨x, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rowCost W w)
    have hmax : witnessCost W w = rowCost W w x :=
      IsGreatest.csSup_eq ⟨⟨x, rfl⟩,
        fun _ ⟨y, hy⟩ => hy ▸ (h ▸ Finset.le_sup' (rowCost W w) (Finset.mem_univ y))⟩
    exact ⟨⟨x, hmax.symm⟩⟩
  let C : Set (A → ℝ) := {d | ∃ v, InThetaBody (compatGraph W)ᶜ v ∧
    ∀ x : A, d x = rowDirection W w v x.val}
  have hc : Convex ℝ C := by
    rintro d ⟨v, hv, hd⟩ e ⟨z, hz, he⟩ a b ha hb hab
    refine ⟨a • v + b • z, (thetaBody_convex _) hv hz ha hb hab, fun x => ?_⟩
    simp [rowDirection_mix W w v z hab, hd, he, smul_eq_mul]
  have h0 : 0 ∈ C := ⟨w, hw, fun x => (rowDirection_self W hp x.val).symm⟩
  have hneg : ∀ d ∈ C, ¬ ∀ x, d x < 0 := by
    rintro d ⟨v, hv, hd⟩ hall
    let seg (t : ℝ) := (1 - t) • w + t • v
    have hzero : seg 0 = w := by simp [seg]
    have hevent (x : X) : ∀ᶠ t : ℝ in 𝓝[>] 0, rowCost W (seg t) x < witnessCost W w := by
      have hder := rowCost_segment_hasDerivAt W hp v x
      by_cases hx : rowCost W w x = witnessCost W w
      · have hlt : rowDirection W w v x / Real.log 2 < 0 :=
          div_neg_of_neg_of_pos (hd ⟨x, hx⟩ ▸ hall ⟨x, hx⟩) (Real.log_pos (by norm_num))
        have hl := hder.tendsto_slope_zero_right.eventually (Iio_mem_nhds hlt)
        filter_upwards [hl, self_mem_nhdsWithin] with t ht htp
        change 0 < t at htp
        change t⁻¹ * (rowCost W (seg (0 + t)) x - rowCost W (seg 0) x) < 0 at ht
        rw [zero_add, hzero, hx] at ht
        exact sub_neg.mp (neg_of_mul_neg_right ht (inv_pos.mpr htp).le)
      · have hlt := (rowCost_le_witnessCost W w x).lt_of_ne hx
        exact (hder.continuousAt.eventually (Iio_mem_nhds (by simpa [seg] using hlt))).filter_mono
          nhdsWithin_le_nhds
    have htSet : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨t, ⟨ht, ht'⟩, hallt⟩ := (htSet.and (eventually_all.mpr hevent)).exists
    have hfeas : InThetaBody (compatGraph W)ᶜ (seg t) :=
      (thetaBody_convex _) hw hv (sub_nonneg.mpr ht'.le) ht.le (by ring)
    have hpp (p : Supp W) : 0 < seg t p :=
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (hp p))
        (mul_nonneg ht.le (thetaBody_nonneg hv p))
    have hf : witnessCost W (seg t) < witnessCost W w := by
      obtain ⟨x, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (rowCost W (seg t))
      have hmax : witnessCost W (seg t) = rowCost W (seg t) x :=
        IsGreatest.csSup_eq ⟨⟨x, rfl⟩, fun _ ⟨y, hy⟩ =>
          hy ▸ (h ▸ Finset.le_sup' (rowCost W (seg t)) (Finset.mem_univ y))⟩
      exact hmax ▸ hallt x
    exact hf.not_ge ((thetaCirc_le_witnessCost W hfeas hpp).trans_eq' hm.symm)
  obtain ⟨p, hop⟩ := convex_no_descent hc h0 hneg
  have hsum (f : A → ℝ) : (∑ x : X, if h : rowCost W w x = witnessCost W w
      then f ⟨x, h⟩ else 0) = ∑ x : A, f x := by
    let F (x : X) := if h : rowCost W w x = witnessCost W w then f ⟨x,h⟩ else 0
    have he (x : X) : (if h : rowCost W w x = witnessCost W w then f ⟨x, h⟩ else 0) =
        if rowCost W w x = witnessCost W w then F x else 0 := by
      by_cases h : rowCost W w x = witnessCost W w <;> simp [F, h]
    simp_rw [he, ← Finset.sum_filter]
    rw [Finset.sum_subtype (p := fun x => rowCost W w x = witnessCost W w) _ (by simp)]
    exact Finset.sum_congr rfl fun x _ => by simp [F, x.property]
  let P : ProbDist X :=
    ⟨fun x => if h : rowCost W w x = witnessCost W w then p.pmf ⟨x,h⟩ else 0,
      fun x => by split <;> first | exact p.nonneg _ | exact le_rfl,
      by
        rw [← p.sum_one]
        exact hsum p.pmf⟩
  refine ⟨P, fun x hx => ?_, fun v hv => ?_⟩
  · by_contra h
    simpa [P, h] using hx
  · have h := hop (fun x => rowDirection W w v x.val) ⟨v, hv, fun _ => rfl⟩
    have he (x : X) : P.pmf x * rowDirection W w v x =
        if ha : rowCost W w x = witnessCost W w then
          p.pmf ⟨x, ha⟩ * rowDirection W w v x else 0 := by
      by_cases ha : rowCost W w x = witnessCost W w <;> simp [P, ha]
    simp_rw [he]
    exact (hsum (fun x : A => p.pmf x * rowDirection W w v x.val)).symm ▸ h


private theorem rowGeom_active (W : DMC X Y) {w : Supp W → ℝ} (hp : ∀ p, 0 < w p)
    (P : ProbDist X) (x : X) :
    rowGeom W (fun p => P.pmf p.val.1 * W.trans p.val.1 p.val.2 / w p) x =
      P.pmf x * (2 : ℝ)^rowCost W w x := by
  classical
  rw [rpow_rowCost W hp, rowGeom]
  let q (y : Y) := if 0 < W.trans x y then W.trans x y / supportWeight W w x y else 1
  have he (y : Y) :
      (supportWeight W (fun p => P.pmf p.val.1 * W.trans p.val.1 p.val.2 / w p) x y)
        ^ W.trans x y = (P.pmf x)^W.trans x y * (q y)^W.trans x y := by
    by_cases h : 0 < W.trans x y
    · rw [supportWeight_of_pos _ h]
      change (P.pmf x * W.trans x y / w ⟨(x, y), h⟩) ^ W.trans x y = _
      simp only [q, if_pos h, supportWeight_of_pos _ h, mul_div_assoc]
      exact Real.mul_rpow (P.nonneg x) (div_nonneg h.le (hp _).le)
    · have hz := le_antisymm (le_of_not_gt h) (W.nonneg x y)
      simp [hz]
  simp_rw [he, Finset.prod_mul_distrib]
  congr 1
  rw [← Real.rpow_sum_of_nonneg (P.nonneg x) (fun y _ => W.nonneg x y), W.sum_one, Real.rpow_one]

/-- A primal optimizer yields a dual optimizer, through a supporting prior
and the antiblocker identity. -/
theorem thetaCirc_eq_thetaCircDual (W : DMC X Y) [Nonempty X] :
    thetaCirc W = thetaCircDual W := by
  classical
  obtain ⟨w, hw, hp, heq⟩ := thetaCirc_attained W
  obtain ⟨P, hactive, hP⟩ := exists_active_prior W hw hp heq
  let u (p : Supp W) := P.pmf p.val.1 * W.trans p.val.1 p.val.2 / w p
  have hu : InThetaBody (compatGraph W) u := by
    apply thetaBody_antiblocker.mpr
    refine ⟨fun p => div_nonneg (mul_nonneg (P.nonneg _) p.property.le) (hp _).le, ?_⟩
    intro v hv
    have hs := hP v hv
    rw [← sum_support_rows W]
    have he (x : X) (y : Y) :
        P.pmf x * (W.trans x y * (1 - supportWeight W v x y / supportWeight W w x y)) =
          P.pmf x * W.trans x y -
          (if 0 < W.trans x y then supportWeight W (fun p => u p * v p) x y else 0) := by
      by_cases hy : 0 < W.trans x y
      · simp only [if_pos hy, supportWeight_of_pos _ hy, u]
        ring
      · have hz := le_antisymm (le_of_not_gt hy) (W.nonneg x y)
        simp [hz]
    have hx (x : X) : P.pmf x * rowDirection W w v x =
        P.pmf x - ∑ y, if 0 < W.trans x y then supportWeight W (fun p => u p * v p) x y else 0 := by
      unfold rowDirection
      simp_rw [Finset.mul_sum, he, Finset.sum_sub_distrib, ← Finset.mul_sum, W.sum_one, mul_one]
    simp_rw [hx] at hs
    rw [Finset.sum_sub_distrib, P.sum_one] at hs
    exact sub_nonneg.mp hs
  have hobj : (∑ x, rowGeom W u x) = (2 : ℝ)^witnessCost W w := by
    calc
      _ = ∑ x, P.pmf x * (2 : ℝ)^witnessCost W w := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [rowGeom_active W hp]
        rcases (P.nonneg x).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · rw [hactive x h]
      _ = _ := by rw [← Finset.sum_mul, P.sum_one, one_mul]
  obtain ⟨z, hz, hm, hd⟩ := thetaCircDual_attained W
  have h := hm u hu
  rw [hobj] at h
  apply le_antisymm ?_ (thetaCircDual_le_thetaCirc W)
  rw [← heq, hd]
  unfold log2
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hh := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) h
  simpa [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_comm] using hh

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
