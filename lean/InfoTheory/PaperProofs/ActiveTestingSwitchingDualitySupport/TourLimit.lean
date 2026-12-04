module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TourAchievement

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]

namespace MacroscopicExperiment

variable (M : MacroscopicExperiment H A Y) {a₀ : A} (t : AdaptiveTree M.divergence a₀)

def plannedSampling (i : H) : ℝ :=
  ((t.topology.path i).map fun u => M.sampling (t.topology.action u)*t.dwell u).sum

theorem plannedSampling_nonneg (i : H) : 0 ≤ M.plannedSampling t i :=
  List.sum_nonneg fun _ hx =>
    let ⟨u,_,he⟩ := List.mem_map.mp hx
    he ▸ mul_nonneg (M.samplingPositive (t.topology.action u)).le (t.nonnegative u)

/-- The expected normalized cost of the executable traversal approaches
the tree cost, with an arbitrarily small prescribed inflation of dwell. -/
theorem traversalTest_expected_atTop {q : ℝ≥0∞} (hq : 0 < q) (hql : q < 1)
    (hAff : ∀ i j a, M.law i a ≠ M.law j a → CausalPolicy.halfAffinity (M.law i) (M.law j) a ≤ q)
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) (initial : H) (label : H → ℕ) :
    ∀ᶠ L : ℝ in atTop,
      let X := M.traversalTest t q ε L initial label
      X.integrableCost a₀ L ∧
      X.cost a₀ L ≤ t.bayesCost M.prior M.sampling M.transition M.κ +
        ε*(∑ i, M.prior i*M.plannedSampling t i) + η := by
  classical
  obtain ⟨B,hB,hCap⟩ := t.exists_tour_duration_bounds hq hql he.le initial
  let sMax := ∑ a, M.sampling a
  let wMax := ∑ ab : A × A, M.κ*M.transition ab.1 ab.2
  let F := (Fintype.card A:ℝ)*((2/(-Real.log q.toReal)+2)*sMax+wMax)
  let f (x : H × H × A) := |variance (llr (M.law x.1 x.2.2) (M.law x.2.1 x.2.2)) (M.law x.1 x.2.2)|
  let v := ∑ x, f x
  have hv : 0 ≤ v := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hs₀ : 0 ≤ sMax := Finset.sum_nonneg fun a _ => (M.samplingPositive a).le
  have hw₀ : 0 ≤ wMax := Finset.sum_nonneg fun a _ => mul_nonneg M.κPositive.le (M.transition_nonneg _ _)
  have hF : 0 ≤ F := by dsimp [F]; have := affinity_log_pos hq hql; positivity
  have hVar (i j : H) (a : A) : variance (llr (M.law i a) (M.law j a)) (M.law i a) ≤ v :=
    (le_abs_self _).trans (Finset.single_le_sum (f := f) (fun k _ => abs_nonneg _) (Finset.mem_univ (i,j,a)))
  have hs (a : A) : M.sampling a ≤ sMax := Finset.single_le_sum (fun b _ => (M.samplingPositive b).le) (Finset.mem_univ a)
  have hw (a b : A) : M.κ*M.transition a b ≤ wMax :=
    Finset.single_le_sum (f := fun c : A × A => M.κ*M.transition c.1 c.2)
      (fun c _ => mul_nonneg M.κPositive.le (M.transition_nonneg c.1 c.2)) (Finset.mem_univ (a,b))
  let g (i : H) := (((t.topology.path i).map fun u => M.sampling (t.topology.action u)).sum)
  let C (i : H) := F*((Fintype.card H:ℝ)*(4*v*B/ε^2)) +
    B*(sMax+wMax)*((t.topology.path i).length:ℝ)*(Fintype.card H:ℝ)
  have hInv : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hProbe : Tendsto (fun L : ℝ => ((tourProbeBudget q L:ℝ)+1)/L) atTop (𝓝 0) := by
    simpa only [← add_div,add_zero] using (tourProbe_ratio_tendsto_zero hq hql).add hInv
  have hLimit (i : H) : Tendsto (fun L : ℝ => ((tourProbeBudget q L:ℝ)+1)/L*g i + C i/L) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,add_zero,mul_one_div] using
      ((hProbe.mul_const (g i)).add (hInv.const_mul (C i)))
  have hEventually : ∀ᶠ L : ℝ in atTop, ∀ i, ((tourProbeBudget q L:ℝ)+1)/L*g i+C i/L < η :=
    eventually_all.mpr fun i => (hLimit i).eventually (Iio_mem_nhds hη)
  have hThreshold : ∀ᶠ L : ℝ in atTop,
      AdaptiveTree.tourThreshold (H := H) L + ε*L/2 ≤ (1+ε)*L := by
    filter_upwards [eventually_ge_atTop (2*Real.log (2*(Fintype.card H:ℝ))/ε)] with L hL
    have ht := (div_le_iff₀ he).mp hL
    dsimp [AdaptiveTree.tourThreshold]
    nlinarith only [ht]
  filter_upwards [eventually_ge_atTop (1:ℝ),hEventually,hThreshold] with L hL hSmall hTh
  dsimp only
  let c := t.tourCount q ε L
  let x := AdaptiveTree.tourFallback (A := A) q L
  let th := AdaptiveTree.tourThreshold (H := H) L
  let T := t.deploy c x initial th
  let test := M.traversalTest t q ε L initial label
  let tr := CausalTrace.realizedTrace (R := PUnit.{u+1}) (Y := Y)
  let seed : Measure PUnit.{u+1} := Measure.dirac PUnit.unit
  letI : IsProbabilityMeasure seed := by dsimp [seed]; infer_instance
  let p := (T.controller M.law initial label).policy seed
  let d := (T.controller M.law initial label).stopped tr
  let μ (j : H) := p.realizedLaw (M.law j)
  letI (j : H) : IsProbabilityMeasure (μ j) := inferInstanceAs
    (IsProbabilityMeasure (p.realizedLaw (M.law j)))
  have hLaw j : tr.HasCausalLaw (μ j) p (M.law j) :=
    p.realizedLaw_hasCausalLaw (M.law j)
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hCap' : (T.durationBound initial:ℝ) ≤ B*L := (hCap L hL).1
  have hBatch a := M.tourFallback_cost_le (a₀ := a₀) hq hql hL hs hw a
  have hCost i : Integrable (M.normalizedCost tr p d a₀ L) (μ i) :=
    M.deployed_cost_integrable t c x initial th label tr seed hp hs hw
  refine ⟨hCost,?_⟩
  have hEach (i : H) : (∫ ω, M.normalizedCost tr p d a₀ L ω ∂μ i) ≤
      t.cost M.sampling M.transition M.κ i + ε*M.plannedSampling t i+η := by
    have hE := M.deployed_expected_cost_le t c x initial th label tr seed i (hLaw i)
      (t.tourCount_pos _ _ _) hp hs hw hBatch
    have hLeaf := M.tour_leaf_failure_le t hp he hB hv hVar (q := q)
      initial label tr seed i hTh (hLaw i) ((hCap L hL).2 i)
    have hBranch := M.badBranch_measure_le t c x initial th label tr seed i (hLaw i)
      (tourProbeBudget q L) (fun _ => Nat.le_add_right _ _) hql.le hAff
    have hBranch' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
        (ENNReal.pow_ne_top (hql.trans ENNReal.one_lt_top).ne)) hBranch
    have hP : M.plannedNormalizedCost t c x initial th L i ≤
        t.cost M.sampling M.transition M.κ i + ε*M.plannedSampling t i +
          ((tourProbeBudget q L:ℝ)+1)/L*g i := by
      have hh := tree_route_cost_le t i M.sampling M.transition (fun a => (M.samplingPositive a).le)
        M.transitionZero (κ := M.κ) hp he.le (tourProbeBudget_pos q L)
      have hPlan : M.plannedNormalizedCost t c x initial th L i ≤
          (1+ε)*M.plannedSampling t i + M.κ*directedSwitchCost M.transition a₀
            ((t.topology.path i).map t.topology.action) + ((tourProbeBudget q L:ℝ)+1)/L*g i := by
        dsimp only [plannedNormalizedCost,TreeControllerPlan.samples,AdaptiveTree.deploy]
        simp only [List.take_length]
        exact hh
      unfold AdaptiveTree.cost plannedSampling at *
      linarith only [hPlan]
    let K := ((t.topology.path i).length:ℝ)*(Fintype.card H:ℝ)
    let C₀ := B*(sMax+wMax)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hProb : (μ i).real (M.badBranch t c x initial th label tr seed i) ≤ K*((L+1)^3)⁻¹ := by
      have hh := mul_le_mul_of_nonneg_left (tourProbe_error_le hq hql hp.le) hK
      simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hBranch'
      exact hBranch'.trans hh
    have hPrice : sMax/L+wMax ≤ sMax+wMax := by
      have h : sMax/L ≤ sMax := (div_le_iff₀ hp).mpr (le_mul_of_one_le_right hs₀ hL)
      exact add_le_add h le_rfl
    have hDuration : ((T.durationBound initial:ℝ)*(sMax/L+wMax)) ≤ C₀*L := by
      have h := mul_le_mul hCap' hPrice (by positivity) (mul_nonneg hB hp.le)
      simpa only [C₀,mul_assoc,mul_comm,mul_left_comm] using h
    have hPoly : L*((L+1)^3)⁻¹ ≤ 1/L := by
      have hpos : 0 < (L+1)^3 := by positivity
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ hpos hp).mpr
      have h₁ : L*L ≤ (L+1)^2 := by nlinarith
      have h₂ : (L+1)^2 ≤ (L+1)^3 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
      simpa only [one_mul] using h₁.trans h₂
    have hMisbranch : ((T.durationBound initial:ℝ)*(sMax/L+wMax)) *
        (μ i).real (M.badBranch t c x initial th label tr seed i) ≤ C₀*K/L := by
      have hh := mul_le_mul hDuration hProb ENNReal.toReal_nonneg (mul_nonneg hC₀ hp.le)
      refine hh.trans ?_
      convert mul_le_mul_of_nonneg_left hPoly (mul_nonneg hC₀ hK) using 1 <;> ring
    have hLeaf' := mul_le_mul_of_nonneg_left hLeaf hF
    have hCost' := hE.trans (add_le_add (add_le_add hP hLeaf') hMisbranch)
    calc
      _ ≤ t.cost M.sampling M.transition M.κ i + ε*M.plannedSampling t i +
          ((tourProbeBudget q L:ℝ)+1)/L*g i + F*((Fintype.card H:ℝ)*(4*v*B/ε^2)/L) +
            C₀*K/L := hCost'
      _ = t.cost M.sampling M.transition M.κ i + ε*M.plannedSampling t i +
          (((tourProbeBudget q L:ℝ)+1)/L*g i + C i/L) := by
        dsimp only [C,C₀,K]
        ring
      _ ≤ _ := add_le_add le_rfl (hSmall i).le
  unfold OperationalTest.cost bayesianCost AdaptiveTree.bayesCost
  have hWeighted := Finset.sum_le_sum (s := (Finset.univ : Finset H))
    (fun i _ => mul_le_mul_of_nonneg_left (hEach i) (M.priorPositive i).le)
  calc
    _ ≤ ∑ i, M.prior i*(t.cost M.sampling M.transition M.κ i + ε*M.plannedSampling t i+η) := hWeighted
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,M.priorSum,one_mul]
      congr 2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end MacroscopicExperiment

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
