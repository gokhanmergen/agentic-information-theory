import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.ForwardGaussianTransportTests

/-!
# Strong score convergence along the forward transport map

Compact continuous approximation controls the source score in L².
Conditional Jensen controls its noisy regression against the same
test, while the small-displacement estimate controls the test pulled
back by the heat transport.
-/

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace InfoTheory.PaperProofs.RdpFisherWassersteinLaw

noncomputable section

variable {d : ℕ}

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private theorem integral_sq_triangle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    (∫ x, (f x-h x)^2 ∂μ) ≤ 2 * (∫ x, (f x-g x)^2 ∂μ) + 2 * (∫ x, (g x-h x)^2 ∂μ) := by
  have h₁ : Integrable (fun x => (f x-g x)^2) μ := (hf.sub hg).integrable_sq
  have h₂ : Integrable (fun x => (g x-h x)^2) μ := (hg.sub hh).integrable_sq
  have h₃ : Integrable (fun x => (f x-h x)^2) μ := (hf.sub hh).integrable_sq
  have he (x : Ω) : (f x-h x)^2 ≤ 2*(f x-g x)^2 + 2*(g x-h x)^2 := by
    nlinarith only [sq_nonneg (f x - 2*g x + h x)]
  have hle := integral_mono h₃ ((h₁.const_mul 2).add (h₂.const_mul 2)) he
  change _ ≤ ∫ x, 2 * (f x-g x)^2 + 2 * (g x-h x)^2 ∂μ at hle
  rw [integral_add (h₁.const_mul 2) (h₂.const_mul 2), integral_const_mul,
    integral_const_mul] at hle
  exact hle

private theorem forwardGaussianScore_conditional_test_le
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ) (i : Fin d) {t : ℝ} (ht : 0 < t)
    (f : Coordinates d → ℝ) (hf : Measurable f) (hf₂ : MemLp f 2 (forwardGaussianLaw ξ t)) :
    (∫ p, (forwardGaussianScore ξ t p.2 i - f p.2)^2 ∂forwardGaussianJoint ξ t) ≤
      ∫ p, (s p.1 i - f p.2)^2 ∂forwardGaussianJoint ξ t := by
  let μ := forwardGaussianJoint ξ t
  let g (p : Coordinates d × Coordinates d) := s p.1 i
  let h (p : Coordinates d × Coordinates d) := f p.2
  have hμ : MeasurePreserving Prod.fst μ ξ := ⟨measurable_fst, forwardGaussianJoint_fst ξ t⟩
  have hg : MemLp g 2 μ := (hs i).comp_measurePreserving hμ
  have hh : MemLp h 2 μ := hf₂.comp_of_map measurable_snd.aemeasurable
  have hgm := hg.integrable (by norm_num)
  have hhm := hh.integrable (by norm_num)
  let m := MeasurableSpace.comap (Prod.snd : Coordinates d × Coordinates d → Coordinates d) inferInstance
  have hhsm : StronglyMeasurable[m] h := (hf.comp (comap_measurable Prod.snd)).stronglyMeasurable
  have he := condExp_sub hgm hhm m
  rw [condExp_of_stronglyMeasurable measurable_snd.comap_le hhsm hhm] at he
  have hc := forwardGaussianScore_ae_condExp ξ s hweak hs ht i
  have hEq : (fun p => (forwardGaussianScore ξ t p.2 i - f p.2)^2) =ᵐ[μ]
      (fun p => ‖μ[g-h|m] p‖ ^ (2 : ℝ)) := by
    filter_upwards [he,hc] with p hep hcp
    change μ[g-h|m] p = μ[g|m] p - h p at hep
    rw [hep, ← hcp, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hi : Integrable (fun p => ‖(g-h) p‖ ^ (2 : ℝ)) μ := by
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact (hg.sub hh).integrable_sq
  have hcin := integral_norm_condExp_rpow_le (m := m) (by norm_num : (1:ℝ) ≤ 2) hi
  rw [integral_congr_ae hEq]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hcin ⊢
  exact hcin

/-- If the observation is produced by a family of transports with
vanishing quadratic displacements, its score pulled back to the source
converges strongly in L² to the source score. -/
theorem forwardGaussianScore_transport_tendsto
    (ξ : Measure (Coordinates d)) [IsProbabilityMeasure ξ]
    (hξ : ∀ i, MemLp (fun x : Coordinates d => x i) 2 ξ)
    (s : Coordinates d → Coordinates d) (hweak : HasWeakScore ξ s)
    (hs : ∀ i, MemLp (fun x => s x i) 2 ξ)
    (S : ℝ → Coordinates d → Coordinates d) (hm : ∀ t > 0, Measurable (S t))
    (hmap : ∀ t > 0, ξ.map (S t) = forwardGaussianLaw ξ t)
    (hcost : Tendsto (fun t => ∫ x, squaredError (S t x) x ∂ξ) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun t => ∫ x, squaredError (forwardGaussianScore ξ t (S t x)) (s x) ∂ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsS (t : ℝ) (ht : 0 < t) (i : Fin d) : MemLp (fun x => S t x i) 2 ξ :=
    (forwardGaussianLaw_memLp ξ hξ t i).comp_measurePreserving ⟨hm t ht, hmap t ht⟩
  have hcostI : ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (fun x => squaredError (S t x) x) ξ :=
    hp.mono fun t ht => integrable_finsetSum _ fun i _ => ((hsS t ht i).sub (hξ i)).integrable_sq
  have hsPull (t : ℝ) (ht : 0 < t) (i : Fin d) : MemLp (fun x => forwardGaussianScore ξ t (S t x) i) 2 ξ :=
    (forwardGaussianScore_memLp ξ hξ ht i).comp_measurePreserving ⟨hm t ht, hmap t ht⟩
  have hcoordinate (i : Fin d) : Tendsto
      (fun t => ∫ x, (forwardGaussianScore ξ t (S t x) i - s x i)^2 ∂ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      exact Eventually.of_forall fun _ => hb.trans_le (integral_nonneg fun _ => sq_nonneg _)
    · intro b hb
      let ε := b/40
      have hε : 0 < ε := by positivity
      have hs' : MemLp (fun x => s x i) (ENNReal.ofReal 2) ξ := by simpa using hs i
      obtain ⟨f, hfc, htest, hfm, _⟩ := hs'.exists_hasCompactSupport_integral_rpow_sub_le
        (by norm_num) hε
      have happrox : (∫ x, (s x i - f x)^2 ∂ξ) ≤ ε := by
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using htest
      obtain ⟨M, hM'⟩ := hfc.exists_bound_of_continuous hfm
      have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hM' 0)
      let F : Coordinates d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f,hfm⟩ (2*M)
        (fun x y => by
          rw [dist_eq_norm]
          exact (norm_sub_le _ _).trans ((add_le_add (hM' x) (hM' y)).trans_eq (by ring)))
      have hraw := (tendsto_order.1 (bounded_test_increment_tendsto ξ F)).2 ε hε
      have hmove := (tendsto_order.1 (bounded_uniform_test_transport_tendsto ξ f
        (hfc.uniformContinuous_of_continuous hfm) hM hM' S (hp.mono fun t ht => hm t ht) hcostI hcost)).2 ε hε
      filter_upwards [hp, hraw, hmove] with t ht hraw hmove
      let μ := forwardGaussianJoint ξ t
      let ν := forwardGaussianLaw ξ t
      have hmem (μ' : Measure (Coordinates d)) [IsFiniteMeasure μ'] : MemLp f 2 μ' :=
        MemLp.of_bound hfm.aestronglyMeasurable M (ae_of_all _ hM')
      have hX : MeasurePreserving Prod.fst μ ξ := ⟨measurable_fst, forwardGaussianJoint_fst ξ t⟩
      have hY : MeasurePreserving Prod.snd μ ν := ⟨measurable_snd, rfl⟩
      have hS : MeasurePreserving (S t) ξ ν := ⟨hm t ht, hmap t ht⟩
      have hh := integral_sq_triangle ((hs i).comp_measurePreserving hX)
        ((hmem ξ).comp_measurePreserving hX) ((hmem ν).comp_measurePreserving hY)
      have h1 : (∫ p : Coordinates d × Coordinates d, (s p.1 i - f p.1)^2 ∂μ) =
          ∫ x, (s x i - f x)^2 ∂ξ := by
        have hI : AEStronglyMeasurable (fun x => (s x i - f x)^2) ξ :=
          ((hs i).sub (hmem ξ)).integrable_sq.aestronglyMeasurable
        rw [← hX.map_eq] at hI
        conv_rhs => rw [← hX.map_eq, integral_map measurable_fst.aemeasurable hI]
      have hmid := forwardGaussianScore_conditional_test_le ξ s hweak hs i ht f hfm.measurable (hmem ν)
      have h2 : (∫ x, (forwardGaussianScore ξ t (S t x) i - f (S t x))^2 ∂ξ) =
          ∫ p : Coordinates d × Coordinates d, (forwardGaussianScore ξ t p.2 i - f p.2)^2 ∂μ := by
        have hI : Measurable (fun y => (forwardGaussianScore ξ t y i - f y)^2) :=
          (((measurable_pi_apply i).comp (forwardGaussianScore_measurable ξ hξ ht)).sub
            hfm.measurable).pow_const 2
        have hl := integral_map (μ := ξ) (hm t ht).aemeasurable hI.aestronglyMeasurable
        have hr := integral_map (μ := μ) measurable_snd.aemeasurable hI.aestronglyMeasurable
        rw [hS.map_eq] at hl
        rw [hY.map_eq] at hr
        exact hl.symm.trans hr
      have hsum₁ := integral_sq_triangle (hsPull t ht i)
        ((hmem ν).comp_measurePreserving hS) (hmem ξ)
      have hsum₂ := integral_sq_triangle (hsPull t ht i) (hmem ξ) (hs i)
      change (∫ p, (s p.1 i - f p.2)^2 ∂μ) ≤
        2 * (∫ p, (s p.1 i - f p.1)^2 ∂μ) + 2 * (∫ p, (f p.1 - f p.2)^2 ∂μ) at hh
      rw [h1] at hh
      change (∫ x, (forwardGaussianScore ξ t (S t x) i - f x)^2 ∂ξ) ≤
        2 * (∫ x, (forwardGaussianScore ξ t (S t x) i - f (S t x))^2 ∂ξ) +
        2 * (∫ x, (f (S t x) - f x)^2 ∂ξ) at hsum₁
      rw [h2] at hsum₁
      change (∫ p, (f p.1 - f p.2)^2 ∂μ) < ε at hraw
      have hrev : (∫ x, (f x-s x i)^2 ∂ξ) = (∫ x, (s x i-f x)^2 ∂ξ) := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by ring
      rw [hrev] at hsum₂
      change (∫ x, (f (S t x)-f x)^2 ∂ξ) < ε at hmove
      dsimp [ε] at *
      linarith only [hh, hmid, hsum₁, hsum₂, happrox, hraw, hmove, hb]
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => hcoordinate i)
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr' (hp.mono fun t ht => ?_)
  unfold squaredError
  exact (integral_finsetSum _ fun i _ => ((hsPull t ht i).sub (hs i)).integrable_sq).symm

end
end InfoTheory.PaperProofs.RdpFisherWassersteinLaw
