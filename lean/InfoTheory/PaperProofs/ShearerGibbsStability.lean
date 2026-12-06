import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Prefixes
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.EndpointLaw
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Transport
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.TwoSpins
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Correlation
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.PairedDeficit
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.ThreeSpins

/-!
# Dimension-free Shearer product-mixture stability

A single Gibbs scan of a finite product law uses exactly the dual total
correlation in mutual information. The mean residual total correlation is
bounded by the same budget. All entropies in the main statements are in bits.
-/

open scoped BigOperators Topology
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ShearerGibbsStability

variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]

/-- Conditional total correlation, expressed by the conditional entropies of
the individual sites and the whole configuration. -/
noncomputable def residualCorrelation {U : Type*} [Fintype U]
    (J : ProbDist (Configuration A × U)) : ℝ :=
  (∑ i, condEntropy (J.map fun p => (p.1 i, p.2))) - condEntropy J

/-- The cost of a finite auxiliary for product-mixture stability. -/
noncomputable def mixtureCost {U : Type*} [Fintype U]
    (J : ProbDist (Configuration A × U)) : ℝ :=
  mutualInfo J + residualCorrelation J

/-- The infimum over all finite auxiliary alphabet sizes and couplings. -/
noncomputable def productMixture (μ : ProbDist (Configuration A)) : ℝ :=
  sInf {c : ℝ | ∃ m : ℕ, ∃ J : ProbDist (Configuration A × Fin m),
    J.fst = μ ∧ mixtureCost J = c}

/-- The two endpoints of the scan both have the stationary law. -/
theorem gibbsSweep_stationary (μ : ProbDist (Configuration A)) :
    (gibbsSweep μ).fst = μ ∧ (gibbsSweep μ).snd = μ :=
  ⟨partialSweep_fst μ n, partialSweep_snd μ n⟩

/-- The mutual information of the scan is exactly the Shearer deficit. -/
theorem gibbsSweep_information (μ : ProbDist (Configuration A)) :
    mutualInfo (gibbsSweep μ) = shearerDeficit μ := by
  have hh := partialSweep_entropy μ n
  have hf : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  rw [hf] at hh
  unfold gibbsSweep mutualInfo shearerDeficit
  rw [partialSweep_fst, partialSweep_snd, hh]
  ring

/-- The residual conditional total correlation costs at most a second Shearer deficit. -/
theorem gibbsSweep_residual (μ : ProbDist (Configuration A)) :
    residualCorrelation (gibbsSweep μ) ≤ shearerDeficit μ := by
  have hsite (i : Fin n) :
      condEntropy ((gibbsSweep μ).map fun p => (p.1 i, p.2)) ≤ prefixEntropy μ i := by
    have hc := conditional_entropy_coarsen (gibbsSweep μ) (fun p => p.1 i) Prod.snd (takePrefix i.val)
    rw [gibbsSweep_old_prefix] at hc
    exact hc
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsite i)
  rw [prefixEntropy_sum] at hs
  have hmi := gibbsSweep_information μ
  unfold mutualInfo at hmi
  rw [(gibbsSweep_stationary μ).1] at hmi
  unfold residualCorrelation
  have hc : condEntropy (gibbsSweep μ) =
      shannonEntropy (gibbsSweep μ) - shannonEntropy (gibbsSweep μ).snd := rfl
  rw [hc]
  linarith only [hs, hmi]

/-- Both budgets hold for the same auxiliary, namely the final Gibbs configuration. -/
theorem gibbsSweep_cost (μ : ProbDist (Configuration A)) :
    mixtureCost (gibbsSweep μ) ≤ 2 * shearerDeficit μ := by
  unfold mixtureCost
  rw [gibbsSweep_information]
  linarith only [gibbsSweep_residual μ]

private theorem snd_relabel {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]
    (e : U ≃ V) (P : ProbDist (S × U)) :
    (P.map (Equiv.prodCongr (Equiv.refl S) e)).snd = P.snd.map e := by
  simp only [← InfoTheory.Known.Operational.map_snd_eq_snd, map_comp_eq]
  rfl

private theorem condEntropy_relabel {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]
    (e : U ≃ V) (P : ProbDist (S × U)) :
    condEntropy (P.map (Equiv.prodCongr (Equiv.refl S) e)) = condEntropy P := by
  unfold condEntropy
  rw [snd_relabel e P, shannonEntropy_map_equiv, shannonEntropy_map_equiv]

private theorem mixtureCost_relabel {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) (J : ProbDist (Configuration A × U)) :
    mixtureCost (J.map (Equiv.prodCongr (Equiv.refl _) e)) = mixtureCost J := by
  have hf : (J.map (Equiv.prodCongr (Equiv.refl _) e)).fst = J.fst := by
    simp only [← InfoTheory.Known.Operational.map_fst_eq_fst, map_comp_eq]
    rfl
  have hm (i : Fin n) : ((J.map (Equiv.prodCongr (Equiv.refl _) e)).map
      (fun p => (p.1 i, p.2))) =
      (J.map (fun p => (p.1 i, p.2))).map (Equiv.prodCongr (Equiv.refl _) e) := by
    rw [map_comp_eq, map_comp_eq]
    rfl
  unfold mixtureCost mutualInfo residualCorrelation
  rw [hf, snd_relabel e J, shannonEntropy_map_equiv e, shannonEntropy_map_equiv,
    condEntropy_relabel e J]
  simp_rw [hm, condEntropy_relabel e]

/-- The single Gibbs sweep is admissible in the infimum over finite auxiliaries. -/
theorem productMixture_le_gibbsSweep (μ : ProbDist (Configuration A)) :
    productMixture μ ≤ mixtureCost (gibbsSweep μ) := by
  have hbounded : BddBelow {c : ℝ | ∃ m : ℕ, ∃ J : ProbDist (Configuration A × Fin m),
      J.fst = μ ∧ mixtureCost J = c} := by
    refine ⟨-shannonEntropy μ, ?_⟩
    rintro c ⟨m, J, hJ, rfl⟩
    have hsum : 0 ≤ ∑ i, condEntropy (J.map fun p => (p.1 i, p.2)) :=
      Finset.sum_nonneg fun _ _ => condEntropy_nonneg _
    have hcond := condEntropy_le_shannonEntropy J
    rw [hJ] at hcond
    unfold mixtureCost residualCorrelation
    linarith only [hcond, hsum, mutualInfo_nonneg J]
  let e := Fintype.equivFin (Configuration A)
  let J := gibbsSweep μ
  let J' := J.map (Equiv.prodCongr (Equiv.refl _) e)
  have hf : J'.fst = μ := by
    have he : J'.fst = J.fst := by
      simp only [← InfoTheory.Known.Operational.map_fst_eq_fst, J', map_comp_eq]
      rfl
    exact he.trans (gibbsSweep_stationary μ).1
  have hm : mixtureCost J' = mixtureCost J := mixtureCost_relabel e J
  exact (csInf_le hbounded ⟨_, J', hf, rfl⟩).trans_eq hm

/-- Dimension-free factor two, with an unrestricted finite auxiliary alphabet. -/
theorem productMixture_le_two (μ : ProbDist (Configuration A)) :
    productMixture μ ≤ 2 * shearerDeficit μ :=
  (productMixture_le_gibbsSweep μ).trans (gibbsSweep_cost μ)

/-- The entropy expression for the residual is the mean forward KL divergence
to the product of the actual component marginals. -/
theorem residualCorrelation_eq_mean_kl {U : Type*} [Fintype U]
    (J : ProbDist (Configuration A × U)) :
    residualCorrelation J =
      ∑ u, J.snd.pmf u * klDivergence (conditionalRow J u)
        (marginalProduct (conditionalRow J u)) := by
  simp_rw [← totalCorrelation_eq_kl]
  unfold residualCorrelation
  have hsite (i : Fin n) :
      condEntropy (J.map fun p => (p.1 i, p.2)) =
        ∑ u, J.snd.pmf u * shannonEntropy ((conditionalRow J u).map (fun x => x i)) :=
    coord_condEntropy_as_mean J (fun x => x i)
  rw [condEntropy_as_mean J]
  simp_rw [hsite]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [totalCorrelation, mul_sub, Finset.mul_sum]

/-- The product reconstruction with the auxiliary label retained. -/
noncomputable def taggedProduct {U : Type*} [Fintype U]
    (J : ProbDist (Configuration A × U)) : ProbDist (Configuration A × U) :=
  taggedLaw J.snd (fun u => marginalProduct (conditionalRow J u))

/-- The source law is absolutely continuous with respect to the marginalized
product mixture produced by discarding the Gibbs label. -/
theorem gibbsSweep_forward_kl_absCont (μ : ProbDist (Configuration A)) :
    AbsCont μ (taggedProduct (gibbsSweep μ)).fst := by
  intro x hq
  let J := gibbsSweep μ
  have hac : AbsCont J (taggedProduct J) :=
    absCont_taggedLaw J _ (fun u _ => absCont_marginalProduct (conditionalRow J u))
  have hzero (u : Configuration A) : (taggedProduct J).pmf (x, u) = 0 := by
    have hle := Finset.single_le_sum (f := fun u => (taggedProduct J).pmf (x, u))
      (fun u _ => (taggedProduct J).nonneg (x, u)) (Finset.mem_univ u)
    exact le_antisymm (hle.trans hq.le) ((taggedProduct J).nonneg (x, u))
  rw [← (gibbsSweep_stationary μ).1]
  change (∑ u, J.pmf (x, u)) = 0
  exact Finset.sum_eq_zero fun u _ => hac (x, u) (hzero u)

/-- Discarding the Gibbs label gives a mixture of products within forward
relative entropy equal to at most the Shearer deficit. -/
theorem gibbsSweep_forward_kl (μ : ProbDist (Configuration A)) :
    klDivergence μ (taggedProduct (gibbsSweep μ)).fst ≤ shearerDeficit μ := by
  let J := gibbsSweep μ
  have hac : AbsCont J (taggedProduct J) :=
    absCont_taggedLaw J _ (fun u _ => absCont_marginalProduct (conditionalRow J u))
  have h := klDivergence_map_le Prod.fst J (taggedProduct J) hac
  rw [InfoTheory.Known.Operational.map_fst_eq_fst,
    InfoTheory.Known.Operational.map_fst_eq_fst, (gibbsSweep_stationary μ).1] at h
  refine h.trans ?_
  unfold taggedProduct
  rw [kl_taggedLaw, ← residualCorrelation_eq_mean_kl]
  exact gibbsSweep_residual μ

/-- The mean normalized Hamming transportation cost has the square-root
bound under the same information budget. The factor `log 2` converts bits
to nats. The stated family consists of actual couplings. -/
theorem gibbsSweep_transport (μ : ProbDist (Configuration A)) (hn : 0 < n) :
    ∃ R : Configuration A → ProbDist (Configuration A × Configuration A),
      (∀ u, (R u).fst = conditionalRow (gibbsSweep μ) u ∧
        (R u).snd = marginalProduct (conditionalRow (gibbsSweep μ) u)) ∧
      mean (gibbsSweep μ).snd
        (fun u => mean (R u) (fun xy => normalizedHamming xy.1 xy.2)) ≤
          Real.sqrt (Real.log 2 * shearerDeficit μ / (2 * n)) := by
  let J := gibbsSweep μ
  choose R hRf hRs hR using fun u => marginalProduct_coupling (conditionalRow J u)
  refine ⟨R, fun u => ⟨hRf u, hRs u⟩, ?_⟩
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f := fun u => Real.log 2 * totalCorrelation (conditionalRow J u) / (2 * n)
  have hf (u) : 0 ≤ f u := by
    have h := klDivergence_nonneg _ _ (absCont_marginalProduct (conditionalRow J u))
    rw [← totalCorrelation_eq_kl] at h
    exact div_nonneg (mul_nonneg hlog.le h) (by positivity)
  have hpoint (u) : mean (R u) (fun xy => normalizedHamming xy.1 xy.2) ≤ Real.sqrt (f u) := by
    have he : mean (R u) (fun xy => normalizedHamming xy.1 xy.2) =
        mean (R u) (fun xy => hammingCount xy.1 xy.2) / n := by
      simp only [mean, normalizedHamming, mul_div_assoc, Finset.sum_div]
    rw [he, div_le_iff₀ hN]
    refine (hR u).trans_eq ?_
    calc
      _ = Real.sqrt ((n : ℝ) ^ 2 * f u) := by
        congr 1
        dsimp only [f]
        field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN.le, mul_comm]
  have havg : mean J.snd f = Real.log 2 * residualCorrelation J / (2 * n) := by
    rw [residualCorrelation_eq_mean_kl]
    simp_rw [← totalCorrelation_eq_kl]
    unfold mean
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => ?_
    dsimp only [f]
    ring
  calc
    _ ≤ mean J.snd (fun u => Real.sqrt (f u)) := mean_mono _ hpoint
    _ ≤ Real.sqrt (mean J.snd f) := mean_sqrt_le _ _ hf
    _ ≤ _ := by
      rw [havg]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (gibbsSweep_residual μ) hlog.le) (by positivity))

/-- Exact cost of the Gibbs scan for a fair two-spin law. -/
theorem twoSpinSweep_cost (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    mixtureCost (gibbsSweep (twoSpinLaw t ht)) =
      2 * binaryPairDeficit t - binaryPairDeficit (t ^ 2) := by
  let μ := twoSpinLaw t ht
  have h := partialSweep_entropy μ 2
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt)] at h
  have hfull : condEntropy (gibbsSweep μ) = ∑ i, siteEntropy μ i := by
    unfold condEntropy gibbsSweep
    rw [h, partialSweep_snd]
    ring
  unfold mixtureCost residualCorrelation
  rw [gibbsSweep_information, twoSpin_deficit, hfull]
  simp only [μ, Fin.sum_univ_two, twoSpin_siteEntropy, twoSpin_condEntropy,
    ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
    binaryPairDeficit]
  ring

/-- The ratio of actual sweep cost to deficit approaches two as the
correlation of the fair binary pair decreases to zero. -/
theorem twoSpinSweep_limit :
    Filter.Tendsto (fun t : ℝ =>
      if h : t ∈ Set.Icc (-1 : ℝ) 1 then
        mixtureCost (gibbsSweep (twoSpinLaw t h)) / shearerDeficit (twoSpinLaw t h)
      else 0) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 2) := by
  classical
  apply binaryPairDeficit_sweep_limit.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioo (0 : ℝ) 1)] with t ht
  have h : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
  rw [dite_eq_left h, twoSpinSweep_cost, twoSpin_deficit]
  rfl

/-- Any finite-auxiliary coupling of a Boolean-cube law satisfying the Hellinger
product-atom bound has stability cost at least `d - H(ν)`. -/
theorem productAtom_mixtureCost_lower {d : ℕ} {U : Type*} [Fintype U]
    (ν : ProbDist (BinaryCube d)) (hν : ∀ x, 0 < ν.pmf x)
    (hc : ∀ q, mean ν (productAtom q) ≤ 1)
    (J : ProbDist (BinaryCube d × U)) (hJ : J.fst = ν) :
    (d : ℝ) - shannonEntropy ν ≤ mixtureCost J := by
  have h (u : U) :
      J.snd.pmf u * ((d : ℝ) - ∑ i : Fin d, shannonEntropy ((conditionalRow J u).map (fun x => x i))) ≤
      J.snd.pmf u * (2 * klDivergence (conditionalRow J u) ν) :=
    mul_le_mul_of_nonneg_left
      (productAtom_entropy_certificate ν (conditionalRow J u) hν hc) (J.snd.nonneg u)
  have hs := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => h u)
  have hsum :
      (∑ u, J.snd.pmf u * ((d : ℝ) - ∑ i : Fin d, shannonEntropy ((conditionalRow J u).map (fun x => x i)))) =
        (d : ℝ) - ∑ i : Fin d, condEntropy (J.map (fun p => (p.1 i, p.2))) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (coord_condEntropy_as_mean J (fun x => x i)).symm
  have hkl := conditionalRow_kl_to_marginal J
  rw [hJ] at hkl
  rw [hsum] at hs
  have hr :
      (∑ u, J.snd.pmf u * (2 * klDivergence (conditionalRow J u) ν)) =
        2 * mutualInfo J := by
    rw [← hkl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hr] at hs
  have hmi : mutualInfo J = shannonEntropy ν - condEntropy J := by
    unfold mutualInfo condEntropy
    rw [hJ]
    ring
  unfold mixtureCost residualCorrelation
  linarith only [hs, hmi]

/-- Unconditional lower bound on `productMixture` from a Hellinger product-atom certificate. -/
theorem productAtom_productMixture_lower {d : ℕ}
    (ν : ProbDist (BinaryCube d)) (hν : ∀ x, 0 < ν.pmf x)
    (hc : ∀ q, mean ν (productAtom q) ≤ 1) :
    (d : ℝ) - shannonEntropy ν ≤ productMixture ν := by
  unfold productMixture
  apply le_csInf
  · let J := ν.map (fun x => (x, (0 : Fin 1)))
    have hf : J.fst = ν := by
      unfold J
      rw [← InfoTheory.Known.Operational.map_fst_eq_fst, map_comp_eq]
      exact InfoTheory.Known.Operational.probDist_eq_of_pmf (map_equiv_pmf ν (Equiv.refl _))
    exact ⟨mixtureCost J, 1, J, hf, rfl⟩
  · rintro c ⟨m, J, hJ, rfl⟩
    exact productAtom_mixtureCost_lower ν hν hc J hJ

/-- A finite Boolean witness for a universal constant strictly above four thirds. -/
theorem productMixture_threeSpin_strict :
    (4 / 3) * shearerDeficit threeSpinLaw < productMixture threeSpinLaw :=
  threeSpinLaw_strict.trans_le
    (productAtom_productMixture_lower threeSpinLaw threeSpinLaw_positive threeSpinLaw_atom)

/-- Every universal Boolean-cube coefficient exceeds four thirds. -/
theorem universal_factor_gt_four_thirds (C : ℝ)
    (h : ∀ (n : ℕ) (μ : ProbDist (BinaryCube n)),
      productMixture μ ≤ C * shearerDeficit μ) : (4 / 3 : ℝ) < C := by
  have hstrict := productMixture_threeSpin_strict.trans_le (h 3 threeSpinLaw)
  have hb := mutualInfo_nonneg (gibbsSweep threeSpinLaw)
  rw [gibbsSweep_information] at hb
  by_contra! hC
  exact hstrict.not_ge (mul_le_mul_of_nonneg_right hC hb)

run_cmd do
  for result in #[``gibbsSweep_stationary, ``gibbsSweep_forward_reverse, ``gibbsSweep_information, ``gibbsSweep_residual,
      ``gibbsSweep_cost, ``productMixture_le_gibbsSweep, ``productMixture_le_two, ``residualCorrelation_eq_mean_kl,
      ``gibbsSweep_forward_kl_absCont, ``gibbsSweep_forward_kl, ``gibbsSweep_transport,
      ``twoSpinSweep_cost, ``twoSpinSweep_limit,
      ``paired_transport_lower, ``paired_transport_square_root,
      ``productAtom_mixtureCost_lower, ``productAtom_productMixture_lower,
      ``productMixture_threeSpin_strict, ``universal_factor_gt_four_thirds, ``flatPairedSource_deficit,
      ``pairedDistance_eq_normalizedHamming, ``flatPaired_transport_square_root] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ShearerGibbsStability
