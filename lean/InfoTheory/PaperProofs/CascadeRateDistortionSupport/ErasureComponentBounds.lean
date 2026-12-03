import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureCorner
import Mathlib.Analysis.Convex.Jensen

open InfoTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

/-- Bernoulli parameter after a binary symmetric channel of crossover q. -/
def becNoise (q u : ℝ) : ℝ := q + (1 - 2 * q) * u

private theorem logRatio_hasDerivAt {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) :
    HasDerivAt (fun v : ℝ => Real.log (1 - v) - Real.log v)
      (-1 / (x * (1 - x))) x := by
  have hd := (((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr h₁).ne').sub
    ((hasDerivAt_id x).log h₀.ne')
  convert hd using 1 <;> try rfl
  simp only [id_eq]
  field_simp [h₀.ne', (sub_pos.mpr h₁).ne']
  ring

/-- The exact entropy-difference convexity used for the erased-branch
binary symmetric contraction in the manuscript. The entropy is in bits. -/
theorem bec_entropy_difference_convex {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun u =>
      binaryEntropy (becNoise q u) - (1 - 2 * q) ^ 2 * binaryEntropy u) := by
  let s : ℝ := 1 - 2 * q
  let c (u : ℝ) := becNoise q u
  let f (u : ℝ) := Real.binEntropy (c u) - s ^ 2 * Real.binEntropy u
  let ratio (u : ℝ) := Real.log (1 - u) - Real.log u
  let f₁ (u : ℝ) := s * ratio (c u) - s ^ 2 * ratio u
  let f₂ (u : ℝ) := s ^ 2 * (1 / (u * (1 - u)) - 1 / (c u * (1 - c u)))
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hs' : s ≤ 1 := by dsimp [s]; linarith
  have hc (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < c u ∧ c u < 1 := by
    have hb := mul_le_mul_of_nonneg_left hu.2 hs
    have ha := mul_nonneg hs hu.1
    change 0 < q + s * u ∧ q + s * u < 1
    dsimp only [s] at hb ha ⊢
    constructor <;> linarith
  have hc' (u : ℝ) : HasDerivAt c s u := by
    simpa only [c, becNoise, s, id_eq, mul_one] using
      (((hasDerivAt_id u).const_mul s).const_add q)
  have hcont : Continuous f :=
    (Real.binEntropy_continuous.comp
      (continuous_iff_continuousAt.mpr fun u => (hc' u).continuousAt)).sub
      (continuous_const.mul Real.binEntropy_continuous)
  have h₁ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (f₁ u) u := by
    have hcu := hc u (Ioo_subset_Icc_self hu)
    have hleft := (Real.hasDerivAt_binEntropy hcu.1.ne' (ne_of_lt hcu.2)).comp u (hc' u)
    have hright := (Real.hasDerivAt_binEntropy hu.1.ne' (ne_of_lt hu.2)).const_mul (s ^ 2)
    convert hleft.sub hright using 1
    · rfl
    · dsimp only [f₁, ratio]
      ring
  have h₂ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt f₁ (f₂ u) u := by
    have hcu := hc u (Ioo_subset_Icc_self hu)
    have hleft := ((logRatio_hasDerivAt hcu.1 hcu.2).comp u (hc' u)).const_mul s
    have hright := (logRatio_hasDerivAt hu.1 hu.2).const_mul (s ^ 2)
    convert hleft.sub hright using 1
    · rfl
    · dsimp only [f₂]
      field_simp [hu.1.ne', (sub_pos.mpr hu.2).ne', hcu.1.ne',
        (sub_pos.mpr hcu.2).ne']
      ring
  have hnonneg (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ f₂ u := by
    have hs₂ : s ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs') (by linarith : 0 ≤ 1 + s)]
    have hden : u * (1 - u) ≤ c u * (1 - c u) := by
      have he : c u * (1 - c u) - u * (1 - u) =
          (1 - s ^ 2) * (u - 1/2) ^ 2 := by
        dsimp only [c, s, becNoise]
        ring
      apply sub_nonneg.mp
      rw [he]
      exact mul_nonneg (sub_nonneg.mpr hs₂) (sq_nonneg _)
    have hp : 0 < u * (1 - u) := mul_pos hu.1 (sub_pos.mpr hu.2)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_div_le_one_div_of_le hp hden))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont.continuousOn
      (f' := f₁) (f'' := f₂) ?_ ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (h₁ u hu).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (h₂ u hu).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact hnonneg u hu
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (hconv.smul (inv_nonneg.mpr hl.le)).congr
  intro u hu
  have hcu := hc u hu
  change (Real.log 2)⁻¹ * f u = binaryEntropy (c u) - s ^ 2 * binaryEntropy u
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy hcu.1.le hcu.2.le,
    InfoTheory.Known.binaryEntropy_eq_binEntropy hu.1 hu.2]
  dsimp only [f, s, c]
  ring

/-- Binary symmetric contraction of the conditional entropy difference,
for every finite mixture of Bernoulli parameters. -/
theorem bec_bsc_entropy_contraction {I : Type*} [Fintype I] {q : ℝ}
    (hq : 0 < q) (hq' : q < 1 / 2) (w : ProbDist I) (u : I → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    binaryEntropy (∑ i, w.pmf i * becNoise q (u i)) -
      ∑ i, w.pmf i * binaryEntropy (becNoise q (u i)) ≤
      (1 - 2 * q) ^ 2 * (binaryEntropy (∑ i, w.pmf i * u i) -
        ∑ i, w.pmf i * binaryEntropy (u i)) := by
  have hmean : (∑ i, w.pmf i * becNoise q (u i)) = becNoise q (∑ i, w.pmf i * u i) := by
    calc
      _ = ∑ i, (w.pmf i * q + (1-2*q) * (w.pmf i * u i)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold becNoise
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, w.sum_one, one_mul, ← Finset.mul_sum]
        rfl
  have hJ := (bec_entropy_difference_convex hq hq').map_sum_le
    (t := Finset.univ) (w := w.pmf) (p := u) (fun i _ => w.nonneg i) w.sum_one (fun i _ => hu i)
  have hfactor : (∑ i, w.pmf i * ((1 - 2 * q) ^ 2 * binaryEntropy (u i))) =
      (1 - 2 * q) ^ 2 * ∑ i, w.pmf i * binaryEntropy (u i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, hfactor] at hJ
  rw [hmean]
  linarith only [hJ]

/-- The bit entropy deficit is bounded by the exact quadratic envelope on
the interval appearing in the first conditional information bound. -/
theorem bec_entropy_deficit_quadratic {q p : ℝ} (hq : 0 < q) (hq' : q < 1 / 2)
    (hp : p ∈ Icc q (1 - q)) :
    1 - binaryEntropy p ≤ (p - 1/2) ^ 2 / (2 * q * (1-q) * Real.log 2) := by
  let c := 1 / (q * (1-q))
  let f (u : ℝ) := c / 2 * (u - 1/2)^2 + Real.binEntropy u
  let f₁ (u : ℝ) := c * (u - 1/2) + (Real.log (1-u) - Real.log u)
  let f₂ (u : ℝ) := c - 1 / (u * (1-u))
  have hq₁ : q < 1 := by linarith
  have hcont : Continuous f :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).add
      Real.binEntropy_continuous
  have h₁ (u : ℝ) (hu : u ∈ Ioo q (1-q)) : HasDerivAt f (f₁ u) u := by
    have hu₀ := hq.trans hu.1
    have hu₁ : u < 1 := hu.2.trans (by linarith)
    have hquad := (((hasDerivAt_id u).sub_const (1/2)).pow 2).const_mul (c/2)
    have h := hquad.add (Real.hasDerivAt_binEntropy hu₀.ne' hu₁.ne)
    convert h using 1 <;> try rfl
    simp only [f₁, id_eq, Nat.cast_ofNat, mul_one]
    ring
  have h₂ (u : ℝ) (hu : u ∈ Ioo q (1-q)) : HasDerivAt f₁ (f₂ u) u := by
    have hu₀ := hq.trans hu.1
    have hu₁ : u < 1 := hu.2.trans (by linarith)
    have hlin := ((hasDerivAt_id u).sub_const (1/2)).const_mul c
    convert hlin.add (logRatio_hasDerivAt hu₀ hu₁) using 1 <;> try rfl
    simp only [f₂, mul_one, div_eq_mul_inv, sub_eq_add_neg, neg_one_mul, one_mul]
  have hn (u : ℝ) (hu : u ∈ Ioo q (1-q)) : 0 ≤ f₂ u := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (mul_pos hq (sub_pos.mpr hq₁))
    have hprod := mul_nonneg (sub_nonneg.mpr hu.1.le) (sub_nonneg.mpr hu.2.le)
    nlinarith only [hprod]
  have hconv : ConvexOn ℝ (Icc q (1-q)) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont.continuousOn
      (f' := f₁) (f'' := f₂) ?_ ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (h₁ u hu).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact (h₂ u hu).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact hn u hu
  have hmirror : 1 - p ∈ Icc q (1-q) := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hsym : f (1-p) = f p := by
    dsimp only [f]
    rw [Real.binEntropy_one_sub]
    ring
  have hhalf : f (1/2) = Real.log 2 := by
    dsimp only [f]
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, one_div,
      Real.binEntropy_two_inv]
  have hmid : f ((1/2 : ℝ) • p + (1/2 : ℝ) • (1-p)) ≤
      (1/2 : ℝ) • f p + (1/2 : ℝ) • f (1-p) :=
    hconv.2 hp hmirror (by norm_num) (by norm_num) (by norm_num)
  change f ((1/2 : ℝ) * p + (1/2 : ℝ) * (1-p)) ≤
    (1/2 : ℝ) * f p + (1/2 : ℝ) * f (1-p) at hmid
  rw [show (1/2 : ℝ) * p + (1/2 : ℝ) * (1-p) = 1/2 by ring, hhalf, hsym] at hmid
  have hnat : Real.log 2 - Real.binEntropy p ≤ c / 2 * (p-1/2)^2 := by
    dsimp only [f] at hmid
    linarith only [hmid]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp₀ : 0 ≤ p := hq.le.trans hp.1
  have hp₁ : p ≤ 1 := by linarith [hp.2]
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy hp₀ hp₁]
  calc
    _ = (Real.log 2 - Real.binEntropy p) / Real.log 2 := by
      rw [sub_div, div_self hl.ne']
    _ ≤ (c / 2 * (p - 1/2)^2) / Real.log 2 := div_le_div_of_nonneg_right hnat hl.le
    _ = _ := by
      dsimp only [c]
      field_simp [hq.ne', (sub_pos.mpr hq₁).ne', hl.ne']

private theorem convexOn_neg_binEntropy_sub_sq :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun u => -Real.binEntropy u - 2*u^2) := by
  let f (u : ℝ) := -Real.binEntropy u - 2*u^2
  let f₁ (u : ℝ) := -(Real.log (1-u) - Real.log u)-4*u
  let f₂ (u : ℝ) := 1/(u*(1-u))-4
  have hcont : Continuous f := Real.binEntropy_continuous.neg.sub (continuous_const.mul (continuous_id.pow 2))
  have h₁ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (f₁ u) u := by
    have h := (Real.hasDerivAt_binEntropy hu.1.ne' hu.2.ne).neg.sub
      (((hasDerivAt_id u).pow 2).const_mul 2)
    convert h using 1
    · rfl
    · simp [f₁]
      ring
  have h₂ (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivAt f₁ (f₂ u) u := by
    have h := (logRatio_hasDerivAt hu.1 hu.2).neg.sub ((hasDerivAt_id u).const_mul 4)
    convert h using 1
    · rfl
    · change 1/(u*(1-u))-4 = -(-1/(u*(1-u)))-4*1
      ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont.continuousOn
    (f' := f₁) (f'' := f₂) ?_ ?_ ?_
  · intro u hu
    rw [interior_Icc] at hu
    exact (h₁ u hu).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (h₂ u hu).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have hpos : 0 < u * (1-u) := mul_pos hu.1 (sub_pos.mpr hu.2)
    exact sub_nonneg.mpr ((le_div_iff₀ hpos).mpr (by nlinarith [sq_nonneg (2*u-1)]))

/-- The entropy gain of mixing two Bernoulli laws, with the bit-normalized
quadratic constant from the manuscript's flag-information bound. -/
theorem bec_bernoulli_mixing_gain {ε p r : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    2*ε*(1-ε)*(r-p)^2/Real.log 2 ≤
      binaryEntropy ((1-ε)*p+ε*r) - (1-ε)*binaryEntropy p - ε*binaryEntropy r := by
  have he : 0 ≤ 1-ε := sub_nonneg.mpr he₁
  have hs : (1-ε)+ε = 1 := by ring
  have hm : (1-ε)*p+ε*r ∈ Icc (0 : ℝ) 1 := by
    exact (convex_Icc _ _ hp hr he he₀ hs)
  have hj := convexOn_neg_binEntropy_sub_sq.2 hp hr he he₀ hs
  simp only [smul_eq_mul] at hj
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy hm.1 hm.2,
    InfoTheory.Known.binaryEntropy_eq_binEntropy hp.1 hp.2,
    InfoTheory.Known.binaryEntropy_eq_binEntropy hr.1 hr.2]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hright :
      Real.binEntropy ((1-ε)*p+ε*r) / Real.log 2 -
        (1-ε)*(Real.binEntropy p / Real.log 2) - ε*(Real.binEntropy r / Real.log 2) =
      (Real.binEntropy ((1-ε)*p+ε*r) - (1-ε)*Real.binEntropy p - ε*Real.binEntropy r) /
        Real.log 2 := by ring
  rw [hright]
  refine div_le_div_of_nonneg_right ?_ hl.le
  nlinarith only [hj]

/-- The per-fiber flag-information lower bound with the paper's exact
coefficient. Here r is the erased reconstruction parameter and
p is the source parameter certified by the reverse BSC identity. -/
theorem bec_flag_information_lower {ε q r : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hq : 0 < q) (hq' : q < 1/2) (hr : r ∈ Icc (0 : ℝ) 1) :
    let p := becNoise q r
    becGapCoefficient ε q * (1-binaryEntropy p) ≤
      binaryEntropy ((1-ε)*p+ε*r) - (1-ε)*binaryEntropy p - ε*binaryEntropy r := by
  dsimp only
  let p := becNoise q r
  let t := 1-2*q
  have ht : 0 < t := by dsimp [t]; linarith
  have hp₀ : q ≤ p := le_add_of_nonneg_right (mul_nonneg ht.le hr.1)
  have hp₁ : p ≤ 1-q := by
    have h := mul_le_mul_of_nonneg_left hr.2 ht.le
    dsimp only [p, t, becNoise] at h ⊢
    linarith
  have hdef := bec_entropy_deficit_quadratic hq hq' ⟨hp₀,hp₁⟩
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq'1 : 0 < 1-q := by linarith
  have hden : 0 < 2*q*(1-q)*Real.log 2 := by positivity
  have hdef' := (le_div_iff₀ hden).mp hdef
  have he := sub_nonneg.mpr he₁
  have hpos : 0 ≤ 8*ε*(1-ε)*q^2/(t^2*Real.log 2) := by positivity
  have hJ := bec_bernoulli_mixing_gain he₀ he₁ ⟨hq.le.trans hp₀,hp₁.trans (by linarith)⟩ hr
  have hd : r-p = (2*q/t)*(p-1/2) := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff ht.ne').mpr
    dsimp only [t, p, becNoise]
    ring
  apply le_trans _ hJ
  calc
    _ = (8*ε*(1-ε)*q^2/(t^2*Real.log 2)) * ((1-binaryEntropy p)*(2*q*(1-q)*Real.log 2)) := by
      unfold becGapCoefficient
      dsimp only [t]
      field_simp [ht.ne',hln.ne']
      ring
    _ ≤ (8*ε*(1-ε)*q^2/(t^2*Real.log 2))*(p-1/2)^2 :=
      mul_le_mul_of_nonneg_left hdef' hpos
    _ = _ := by rw [hd]; field_simp [ht.ne',hln.ne']; ring

/-- Average the exact first component bound with arbitrary finite mixing
weights, using the posterior affine relation in each fiber. -/
theorem bec_flag_information_average {V : Type*} [Fintype V] {ε q : ℝ}
    (w : ProbDist V) (r : V → ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hq : 0 < q) (hq' : q < 1/2) (hr : ∀ v, r v ∈ Icc (0 : ℝ) 1) :
    let p := fun v => becNoise q (r v)
    becGapCoefficient ε q * (∑ v, w.pmf v * (1-binaryEntropy (p v))) ≤
      ∑ v, w.pmf v * (binaryEntropy ((1-ε)*p v+ε*r v) -
        (1-ε)*binaryEntropy (p v) - ε*binaryEntropy (r v)) := by
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_left_comm (becGapCoefficient ε q)]
  exact mul_le_mul_of_nonneg_left
    (bec_flag_information_lower he₀ he₁ hq hq' (hr v)) (w.nonneg v)

/-- Average the erased-branch BSC contraction over the forward alphabet,
with separate probability weights on every recompression fiber. -/
theorem bec_bsc_entropy_contraction_average {U V : Type*} [Fintype U] [Fintype V]
    {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) (w : ProbDist V)
    (s : V → ProbDist U) (r : V → U → ℝ) (hr : ∀ v u, r v u ∈ Icc (0 : ℝ) 1) :
    (∑ v, w.pmf v * (binaryEntropy (∑ u, (s v).pmf u * becNoise q (r v u)) -
      ∑ u, (s v).pmf u * binaryEntropy (becNoise q (r v u)))) ≤
    (1-2*q)^2 * (∑ v, w.pmf v * (binaryEntropy (∑ u, (s v).pmf u * r v u) -
      ∑ u, (s v).pmf u * binaryEntropy (r v u))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_left_comm ((1-2*q)^2)]
  exact mul_le_mul_of_nonneg_left (bec_bsc_entropy_contraction hq hq' (s v) (r v) (hr v)) (w.nonneg v)

end

end InfoTheory.PaperProofs.CascadeRateDistortion
