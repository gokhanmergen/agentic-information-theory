import InfoTheory.PaperProofs.CantorMmseMidpointSupport.CantorTruncationLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

/-- The noise-only risk bound on the complement of the half-gap event. -/
def clusterRiskTail (W gap s : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ, (if gap ≤ 2*|z|/s then ENNReal.ofReal ((W+2*|z|/s)^2) else 0)
    ∂gaussianReal 0 1

private theorem lintegral_risk_independent_sum (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (s : ℝ) (G : ℝ → ℝ) (hG : Measurable G) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1-G (s*p.1+p.2))^2)
      ∂((independentSum ν μ).prod (gaussianReal 0 1))) =
      ∫⁻ u : ℝ, ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal ((u+p.1-G (s*(u+p.1)+p.2))^2) ∂(μ.prod (gaussianReal 0 1)) ∂ν := by
  let Z := gaussianReal 0 1
  let h : ℝ × ℝ → ℝ := fun p => p.1+p.2
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((p.1-G (s*p.1+p.2))^2)
  let k : ℝ × ℝ × ℝ → ℝ≥0∞ :=
    fun p => ENNReal.ofReal ((p.1+p.2.1-G (s*(p.1+p.2.1)+p.2.2))^2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hh : Measurable h := by dsimp [h]; fun_prop
  have hprod : (independentSum ν μ).prod Z =
      ((ν.prod μ).prod Z).map (Prod.map h id) := by
    simpa only [independentSum, h, Measure.map_id] using
      Measure.map_prod_map (ν.prod μ) Z hh measurable_id
  change (∫⁻ p, f p ∂(independentSum ν μ).prod Z) =
    ∫⁻ u, ∫⁻ p, k (u,p) ∂(μ.prod Z) ∂ν
  rw [hprod, lintegral_map hf (by fun_prop), ← lintegral_prod k hk.aemeasurable,
    ← Measure.prodAssoc_prod, lintegral_map hk MeasurableEquiv.prodAssoc.measurable]
  rfl

set_option maxHeartbeats 1000000 in
/-- The scalar MMSE of separated, equally wide clusters is at most the common
in-cluster MMSE plus the published noise-tail bound. The estimator is
constructed from any measurable in-cluster estimator by clipping and taking
the nearest cluster. -/
theorem mmse_independentSum_le_cluster_tail {I : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    (a : I → ℝ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W gap γ : ℝ) (hW : 0 ≤ W) (hγ : 0 < γ)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) W)
    (hν : ∀ᵐ u ∂ν, u ∈ Set.range a)
    (hsep : ∀ i j, i ≠ j → W+gap ≤ |a i-a j|) :
    mmse (independentSum ν μ) γ ≤ mmse μ γ + clusterRiskTail W gap (√γ) := by
  let s := √γ
  have hs : 0 < s := Real.sqrt_pos.mpr hγ
  let Z := gaussianReal 0 1
  let T := clusterRiskTail W gap s
  let tail (z : ℝ) : ℝ≥0∞ :=
    if gap ≤ 2*|z|/s then ENNReal.ofReal ((W+2*|z|/s)^2) else 0
  have htail : Measurable tail := by
    apply Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
  obtain ⟨pick, hpick, hnear⟩ := exists_measurable_nearest_cluster a W
  have ha : Measurable a := Measurable.of_discrete
  have htest (g : ℝ → ℝ) (hg : Measurable g) :
      mmse (independentSum ν μ) γ ≤
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1-g (s*p.1+p.2))^2) ∂(μ.prod Z)) + T := by
    let G (y : ℝ) : ℝ :=
      let u := a (pick (y/s))
      u + clampCluster 0 W (g (y-s*u))
    have hG : Measurable G := by dsimp [G,clampCluster]; fun_prop
    let r (p : ℝ × ℝ) := ENNReal.ofReal ((p.1-g (s*p.1+p.2))^2)
    have hr : Measurable r := by dsimp [r]; fun_prop
    have hpoint (i : I) (x z : ℝ) (hx : x ∈ Icc (0 : ℝ) W) :
        ENNReal.ofReal ((a i+x-G (s*(a i+x)+z))^2) ≤ r (x,z) + tail z := by
      let y := s*(a i+x)+z
      let j := pick (y/s)
      have hv : G y ∈ Icc (a j) (a j+W) := by
        change a j+max 0 (min (0+W) _) ∈ _
        have h₀ : 0 ≤ max (0 : ℝ) (min (0+W) (g (y-s*a j))) := le_max_left _ _
        have h₁ : max (0 : ℝ) (min (0+W) (g (y-s*a j))) ≤ W :=
          max_le hW (by simpa only [zero_add] using min_le_left (0+W) (g (y-s*a j)))
        exact ⟨by linarith, by linarith⟩
      have hxi : a i+x ∈ Icc (a i) (a i+W) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h := nearest_cluster_identification_and_error a W gap (a i+x) (y/s) (G y)
        hW i j hsep hxi hv (hnear _)
      have hnoise : |y/s-(a i+x)| = |z|/s := by
        rw [show y/s-(a i+x) = z/s by dsimp [y]; field_simp [hs.ne']; ring,
          abs_div, abs_of_pos hs]
      rw [hnoise, ← mul_div_assoc] at h
      by_cases hbad : gap ≤ 2*|z|/s
      · have hsquare : (a i+x-G y)^2 ≤ (W+2*|z|/s)^2 := by
          have habs : |a i+x-G y| ≤ W+2*|z|/s := calc
            _ = |G y-(a i+x)| := abs_sub_comm _ _
            _ ≤ _ := h.2
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        exact (ENNReal.ofReal_le_ofReal hsquare).trans
          (by rw [show tail z = _ from ite_eq_left hbad]
              exact le_add_of_nonneg_left (zero_le : 0 ≤ r (x,z)))
      · have hj : j = i := h.1 (lt_of_not_ge hbad)
        have hGy : G y = a i + clampCluster 0 W (g (s*x+z)) := by
          change a j+clampCluster 0 W (g (y-s*a j)) = _
          rw [hj, show y-s*a i = s*x+z by dsimp [y]; ring]
        have hclip (v : ℝ) : |clampCluster 0 W v-x| ≤ |v-x| := by
          unfold clampCluster
          rcases le_or_gt v 0 with hv | hv
          · rw [min_eq_right (by linarith), max_eq_left hv, abs_of_nonpos (by linarith [hx.1]),
              abs_of_nonpos (by linarith [hx.1])]
            linarith
          · rcases le_or_gt v W with hvW | hvW
            · rw [min_eq_right (by simpa only [zero_add] using hvW), max_eq_right hv.le]
            · rw [zero_add, min_eq_left hvW.le, max_eq_right hW,
                abs_of_nonneg (by linarith [hx.2]), abs_of_nonneg (by linarith [hx.2])]
              linarith
        have hsquare : (a i+x-G y)^2 ≤ (x-g (s*x+z))^2 := by
          rw [hGy, show a i+x-(a i+clampCluster 0 W (g (s*x+z))) =
            x-clampCluster 0 W (g (s*x+z)) by ring]
          have habs : |x-clampCluster 0 W (g (s*x+z))| ≤ |x-g (s*x+z)| := by
            rw [abs_sub_comm x, abs_sub_comm x]
            exact hclip _
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa [tail, hbad, r] using ENNReal.ofReal_le_ofReal hsquare
    have hsupport : ∀ᵐ p ∂(μ.prod Z), p.1 ∈ Icc (0 : ℝ) W :=
      Measure.quasiMeasurePreserving_fst.ae hμ
    have htailInt : (∫⁻ p : ℝ × ℝ, tail p.2 ∂(μ.prod Z)) = T := by
      rw [lintegral_prod (fun p : ℝ × ℝ => tail p.2)
        (show Measurable (fun p : ℝ × ℝ => tail p.2) from htail.comp measurable_snd).aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      rfl
    have hind (u : ℝ) (hu : u ∈ Set.range a) :
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((u+p.1-G (s*(u+p.1)+p.2))^2)
          ∂(μ.prod Z)) ≤ (∫⁻ p, r p ∂(μ.prod Z)) + T := by
      obtain ⟨i,rfl⟩ := hu
      have h := lintegral_mono_ae (f := fun p : ℝ × ℝ =>
        ENNReal.ofReal ((a i+p.1-G (s*(a i+p.1)+p.2))^2))
        (g := fun p => r p + tail p.2) (hsupport.mono fun p hp => hpoint i p.1 p.2 hp)
      rw [lintegral_add_left hr, htailInt] at h
      exact h
    calc
      _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1-G (s*p.1+p.2))^2) ∂((independentSum ν μ).prod Z) :=
        mmse_le_lintegral _ _ hG
      _ = ∫⁻ u : ℝ, ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal ((u+p.1-G (s*(u+p.1)+p.2))^2) ∂(μ.prod Z) ∂ν :=
        lintegral_risk_independent_sum ν μ s G hG
      _ ≤ ∫⁻ _ : ℝ, (∫⁻ p, r p ∂(μ.prod Z)) + T ∂ν :=
        lintegral_mono_ae (hν.mono fun u hu => hind u hu)
      _ = _ := by simp [r]
  rw [← tsub_le_iff_right]
  exact le_iInf₂ fun g hg => tsub_le_iff_right.mpr (htest g hg)

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
