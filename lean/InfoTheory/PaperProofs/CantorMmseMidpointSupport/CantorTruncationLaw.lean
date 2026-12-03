import InfoTheory.PaperProofs.CantorMmseMidpointSupport.FiniteCantorLaw
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.Truncation
import Mathlib.Probability.Independence.InfinitePi
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.FineTailRisk

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

/-- The first (k) coordinates and the entire shifted suffix are independent
under the Cantor construction. The prefix has its exact fair product law and
the shifted suffix has the same law as the full digit sequence. -/
theorem cantor_digit_prefix_suffix_law (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => coin)).map
      (fun b : ℕ → Bool => ((fun j : Fin k => b j), fun j : ℕ => b (k+j))) =
    (Measure.pi (fun _ : Fin k => coin)).prod (Measure.infinitePi (fun _ : ℕ => coin)) := by
  let μ := Measure.infinitePi (fun _ : ℕ => coin)
  let front (b : ℕ → Bool) : Fin k → Bool := fun j => b j
  let tail (b : ℕ → Bool) : ℕ → Bool := fun j => b (k+j)
  let S := Iio k
  let T := Ici k
  let frontReindex (b : S → Bool) : Fin k → Bool := fun j => b ⟨j, j.isLt⟩
  let tailReindex (b : T → Bool) : ℕ → Bool := fun j => b ⟨k+j, Nat.le_add_right _ _⟩
  have hfront : Measurable front := by dsimp [front]; fun_prop
  have htail : Measurable tail := by dsimp [tail]; fun_prop
  have hS : Disjoint S T := by
    apply disjoint_left.mpr
    intro b hb hc
    exact (not_le_of_gt (show b < k from hb)) (show k ≤ b from hc)
  have hi : iIndepFun (fun (j : ℕ) (b : ℕ → Bool) => b j) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => id) (fun _ => measurable_id)
  have h := hi.indepFun_set S T hS (fun j => measurable_pi_apply j)
  have hind : IndepFun front tail μ :=
    h.comp (show Measurable frontReindex by dsimp [frontReindex]; fun_prop)
      (show Measurable tailReindex by dsimp [tailReindex]; fun_prop)
  change μ.map (fun b => (front b, tail b)) = _
  rw [hind.map_prod_eq_prod_map_map hfront.aemeasurable htail.aemeasurable]
  have hfmap : μ.map front = Measure.pi (fun _ : Fin k => coin) :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => coin)
      (f := fun j : Fin k => j.val) Fin.val_injective).trans (Measure.infinitePi_eq_pi _)
  have htmap : μ.map tail = Measure.infinitePi (fun _ : ℕ => coin) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => coin)
      (f := fun j : ℕ => k+j) (fun _ _ h => Nat.add_left_cancel h)
  rw [hfmap, htmap]

private theorem coin_singleton (b : Bool) : coin {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [coin]

private theorem finite_coin_singleton (k : ℕ) (b : Fin k → Bool) :
    Measure.pi (fun _ : Fin k => coin) {b} = ((2 : ℝ≥0∞)^k)⁻¹ := by
  rw [Measure.pi_singleton]
  simp [coin_singleton, ENNReal.inv_pow]

/-- The finite approximation is the pushforward of two independent fair
digit blocks by the displayed atom map. This counts atoms with multiplicity. -/
theorem finiteCantorLaw_eq_digit_pushforward (M m r : ℕ) :
    finiteCantorLaw M m r =
      ((Measure.pi (fun _ : Fin m => coin)).prod (Measure.pi (fun _ : Fin r => coin))).map
        (finiteCantorAtom M m r) := by
  classical
  let μ := (Measure.pi (fun _ : Fin m => coin)).prod (Measure.pi (fun _ : Fin r => coin))
  let w := fun b : CantorDigitBlocks m r => ENNReal.ofReal (finiteCantorMass m r b)
  let a := finiteCantorAtom M m r
  have hμ (b : CantorDigitBlocks m r) : μ {b} = w b := by
    obtain ⟨a', b'⟩ := b
    rw [show ({(a',b')} : Set (CantorDigitBlocks m r)) = {a'} ×ˢ {b'} by
      ext ⟨x,y⟩; simp [Prod.mk.injEq]]
    dsimp only [μ]
    rw [Measure.prod_prod, finite_coin_singleton, finite_coin_singleton]
    change ((2 : ℝ≥0∞)^m)⁻¹ * ((2 : ℝ≥0∞)^r)⁻¹ =
      ENNReal.ofReal (((2 : ℝ)^(m+r))⁻¹)
    rw [ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, pow_add]
    exact (ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inr (pow_ne_zero _ two_ne_zero))).symm
  have ha : Measurable a := Measurable.of_discrete
  change (∑ b, w b • Measure.dirac (a b)) = μ.map a
  have hm : μ = ∑ b, w b • Measure.dirac b := by
    apply Measure.ext_of_singleton
    intro b
    rw [hμ, Measure.finsetSum_apply Finset.univ (fun x => w x • Measure.dirac x) {b}]
    simp [smul_apply, Set.indicator_apply]
  rw [hm, ← Measure.mapₗ_apply_of_measurable ha, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Measure.mapₗ_apply_of_measurable ha, Measure.map_smul _ ha.aemeasurable, Measure.map_dirac]

private theorem cantorMap_prefix_suffix_value {M : ℕ} (hM : 2 ≤ M) (b : ℕ → Bool) (r : ℕ) :
    cantorMap M b =
      (∑ j : Fin r, cantorTerm M b j) +
        ((M : ℝ)^r)⁻¹ * cantorMap M (fun j => b (r+j)) := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [cantorMap, ← (summable_cantorTerm hM b).sum_add_tsum_nat_add r]
  congr 1
  · exact (Fin.sum_univ_eq_sum_range (cantorTerm M b) r).symm
  · rw [cantorMap, ← tsum_mul_left]
    apply tsum_congr
    intro j
    have h : j+r+1 = (j+1)+r := by omega
    simp only [cantorTerm, h, Nat.add_comm r j, pow_add]
    field_simp [hm]

/-- Finite fractional digits followed by a fresh independent full Cantor tail
give the original Cantor law. -/
theorem cantorLaw_eq_fine_prefix_prod {M : ℕ} (hM : 2 ≤ M) (r : ℕ) :
    cantorLaw M =
      ((Measure.pi (fun _ : Fin r => coin)).prod (cantorLaw M)).map
        (fun p : (Fin r → Bool) × ℝ =>
          (∑ j : Fin r, ((M : ℝ)-1) * (if p.1 j then 1 else 0) / (M : ℝ)^(j.val+1)) +
            ((M : ℝ)^r)⁻¹ * p.2) := by
  let μ := Measure.infinitePi (fun _ : ℕ => coin)
  let μr := Measure.pi (fun _ : Fin r => coin)
  let m := cantorMap M
  let split (b : ℕ → Bool) : (Fin r → Bool) × (ℕ → Bool) :=
    ((fun j => b j), fun j => b (r+j))
  let meas (p : (Fin r → Bool) × ℝ) : ℝ :=
    (∑ j : Fin r, ((M : ℝ)-1) * (if p.1 j then 1 else 0) / (M : ℝ)^(j.val+1)) +
      ((M : ℝ)^r)⁻¹*p.2
  have hm : Measurable m := measurable_cantorMap hM
  have hms : Measurable meas := by
    apply Measurable.add _ (measurable_const.mul measurable_snd)
    exact (Measurable.of_discrete : Measurable (fun w : Fin r → Bool =>
      ∑ j : Fin r, ((M : ℝ)-1) * (if w j then 1 else 0) / (M : ℝ)^(j.val+1))).comp measurable_fst
  have hs : Measurable split := by dsimp [split]; fun_prop
  have hjoin : Measurable (Prod.map id m : (Fin r → Bool) × (ℕ → Bool) → _) := by
    fun_prop
  change μ.map m = (μr.prod (μ.map m)).map meas
  rw [show μr.prod (μ.map m) = (μr.prod μ).map (Prod.map id m) by
    simpa only [Measure.map_id] using Measure.map_prod_map μr μ measurable_id hm,
    ← cantor_digit_prefix_suffix_law r, Measure.map_map hms hjoin, Measure.map_map
      (hms.comp hjoin) hs]
  congr 1
  funext b
  exact cantorMap_prefix_suffix_value hM b r

/-- The coarse finite digit value, written in increasing power order. -/
noncomputable def cantorCoarseBlock (M m : ℕ) (b : Fin m → Bool) : ℝ :=
  ∑ j : Fin m, ((M : ℝ)-1) * (if b j then 1 else 0) * (M : ℝ)^j.val

/-- The full cluster law X_m from the manuscript. -/
noncomputable def cantorClusterLaw (M m : ℕ) : Measure ℝ :=
  ((Measure.pi (fun _ : Fin m => coin)).prod (cantorLaw M)).map
    (fun p => cantorCoarseBlock M m p.1+p.2)

/-- The centered Cantor residual that remains after the r fine digits. -/
noncomputable def cantorCenteredResidual (M r : ℕ) : Measure ℝ :=
  (cantorLaw M).map (fun x => ((M : ℝ)^r)⁻¹ * (x-1/2))

/-- The actual cluster law is the finite approximation plus the independent
rescaled, centered Cantor residual. The centering in the finite atom cancels
exactly against the centering of the residual. -/
theorem cantorClusterLaw_eq_finite_add_residual {M : ℕ} (hM : 2 ≤ M) (m r : ℕ) :
    cantorClusterLaw M m = independentSum (cantorCenteredResidual M r) (finiteCantorLaw M m r) := by
  let μc := Measure.pi (fun _ : Fin m => coin)
  let μf := Measure.pi (fun _ : Fin r => coin)
  let ν := cantorLaw M
  let _ : IsProbabilityMeasure ν := by dsimp only [ν,cantorLaw]; infer_instance
  let δ := fun x : ℝ => ((M : ℝ)^r)⁻¹*(x-1/2)
  let A := finiteCantorAtom M m r
  let C := fun x : (Fin m → Bool) × ℝ => cantorCoarseBlock M m x.1+x.2
  let F := fun p : (Fin r → Bool) × ℝ =>
    (∑ j : Fin r, ((M : ℝ)-1) * (if p.1 j then 1 else 0) / (M : ℝ)^(j.val+1)) +
      ((M : ℝ)^r)⁻¹*p.2
  let add : ℝ × ℝ → ℝ := fun q => q.1+q.2
  let move (p : (CantorDigitBlocks m r) × ℝ) := (p.1.1, p.1.2, p.2)
  have hδ : Measurable δ := by dsimp [δ]; fun_prop
  have hA : Measurable A := Measurable.of_discrete
  have hC : Measurable C := by
    exact ((Measurable.of_discrete :
      Measurable (cantorCoarseBlock M m)).comp measurable_fst).add measurable_snd
  have hF : Measurable F := by
    apply Measurable.add _ (measurable_const.mul measurable_snd)
    exact (Measurable.of_discrete : Measurable (fun w : Fin r → Bool =>
      ∑ j : Fin r, ((M : ℝ)-1) * (if w j then 1 else 0) / (M : ℝ)^(j.val+1))).comp measurable_fst
  have hadd : Measurable add := by dsimp [add]; fun_prop
  have hmove : Measurable move := by dsimp [move]; fun_prop
  change (μc.prod ν).map C = ((ν.map δ).prod (finiteCantorLaw M m r)).map add
  rw [finiteCantorLaw_eq_digit_pushforward]
  change (μc.prod ν).map C = ((ν.map δ).prod ((μc.prod μf).map A)).map add
  have hν : ν = (μf.prod ν).map F := cantorLaw_eq_fine_prefix_prod hM r
  have hid : μc.prod ν = (μc.prod (μf.prod ν)).map (Prod.map id F) := by
    rw [← Measure.map_prod_map μc (μf.prod ν) measurable_id hF, Measure.map_id, ← hν]
  have hswap : ν.prod (μc.prod μf) = (((μc.prod μf).prod ν).map Prod.swap) :=
    Measure.prod_swap.symm
  rw [hid, Measure.map_prod_map ν (μc.prod μf) hδ hA, hswap,
    Measure.map_map hC (by fun_prop), Measure.map_map hadd (by fun_prop),
    Measure.map_map (by fun_prop) measurable_swap]
  have hassoc : (((μc.prod μf).prod ν).map move) = μc.prod (μf.prod ν) :=
    Measure.prodAssoc_prod
  rw [← hassoc, Measure.map_map (by fun_prop) hmove]
  congr 1
  funext q
  rcases q with ⟨⟨b,c⟩,x⟩
  change cantorCoarseBlock M m b + F (c,x) = δ x + A (b,c)
  let v := ∑ j : Fin r, ((M : ℝ)-1) * (if c j then 1 else 0) / (M : ℝ)^(j.val+1)
  change cantorCoarseBlock M m b + (v + ((M : ℝ)^r)⁻¹*x) =
    ((M : ℝ)^r)⁻¹*(x-1/2) + ((cantorCoarseBlock M m b + v) + ((M : ℝ)^r)⁻¹/2)
  ring

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The sharp support-diameter upper bound for every posterior variance. -/
theorem finite_posteriorVariance_mem_Icc (a w : I → ℝ) (hw : ∀ i, 0 < w i)
    (s y l u : ℝ) (ha₀ : ∀ i, l ≤ a i) (ha₁ : ∀ i, a i ≤ u) :
    posteriorVariance (fun n => gaussianPosteriorMoment a w s n y) ∈ Icc 0 ((u-l)^2/4) := by
  have hpos := gaussianRawMoment_zero_pos a w hw s y
  have hn := finiteMMSEIntegrand_nonneg a w hw s y
  have hupper : finiteMMSEIntegrand a w s y ≤
      ((u-l)^2/4) * gaussianRawMoment a w s 0 y := by
    refine (finiteMMSEIntegrand_le_riskDensity a w hw s y ((l+u)/2)).trans ?_
    unfold finiteGaussianRiskDensity gaussianRawMoment
    simp only [pow_zero, mul_one, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm ((u-l)^2/4)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i).le (Real.exp_pos _).le)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (ha₀ i)) (sub_nonneg.mpr (ha₁ i))]
  constructor
  · by_contra! h
    exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg hpos h)
  · apply (mul_le_mul_iff_right₀ hpos).mp
    simpa only [finiteMMSEIntegrand, mul_comm (gaussianRawMoment a w s 0 y)] using hupper

/-- A normalized finite law and a bounded support interval give both
directions of the independent-residual risk comparison with the exact
posterior variance supremum. -/
theorem mmse_finiteAtomicLaw_independentSum_bounds
    (a p : I → ℝ) (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (γ : ℝ) (hγ : 0 ≤ γ)
    (l u : ℝ) (ha₀ : ∀ i, l ≤ a i) (ha₁ : ∀ i, a i ≤ u) :
    let V := ⨆ y, posteriorVariance
      (fun n => gaussianPosteriorMoment a (finiteGaussianWeights p) (√γ) n y)
    V ≤ (u-l)^2/4 ∧
    mmse (finiteAtomicLaw a p) γ ≤ mmse (independentSum ν (finiteAtomicLaw a p)) γ ∧
    mmse (independentSum ν (finiteAtomicLaw a p)) γ ≤
      mmse (finiteAtomicLaw a p) γ + ENNReal.ofReal (max 1 ((γ*V-1)^2)) *
        ∫⁻ u, ENNReal.ofReal (u^2) ∂ν := by
  dsimp only
  let W := fun y => posteriorVariance
    (fun n => gaussianPosteriorMoment a (finiteGaussianWeights p) (√γ) n y)
  have hB (y : ℝ) : W y ∈ Icc 0 ((u-l)^2/4) :=
    finite_posteriorVariance_mem_Icc a (finiteGaussianWeights p)
      (finiteGaussianWeights_pos p hp) (√γ) y l u ha₀ ha₁
  have hbdd : BddAbove (Set.range W) :=
    ⟨(u-l)^2/4, by rintro x ⟨y, rfl⟩; exact (hB y).2⟩
  let _ : IsProbabilityMeasure (finiteAtomicLaw a p) := ⟨by
    have h : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂finiteAtomicLaw a p) = 1 := by
      rw [finiteAtomicLaw, lintegral_finsetSum_measure]
      simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_one]
      exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le)).symm.trans
        (by rw [hp₁, ENNReal.ofReal_one])
    simpa only [lintegral_const, one_mul] using h⟩
  exact ⟨ciSup_le fun y => (hB y).2, mmse_le_independentSum _ _ _,
    mmse_finiteAtomicLaw_independentSum_le a p hp hp₁ ν γ _ hγ
      (fun y => (hB y).1) (fun y => le_ciSup hbdd y)⟩

/-- The atoms occupy a strict subinterval of [0,M^m]. Its width is the
diameter bound used for the fine-tail posterior variance. -/
theorem fine_cantorAtom_mem_Icc (M m r : ℕ) (hM : 1 ≤ M) (b : CantorDigitBlocks m r) :
    finiteCantorAtom M m r b ∈ Icc (((M : ℝ)^r)⁻¹/2) ((M : ℝ)^m-((M : ℝ)^r)⁻¹/2) := by
  let l := ((M : ℝ)^r)⁻¹/2
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlow (z : CantorDigitBlocks m r) : l ≤ finiteCantorAtom M m r z := by
    unfold finiteCantorAtom
    change l ≤ cantorCoarseBlock M m z.1 +
      (∑ i : Fin r, ((M : ℝ)-1) * (if z.2 i then 1 else 0)/(M : ℝ)^(i.val+1)) + l
    apply le_add_of_nonneg_left
    apply add_nonneg
    · unfold cantorCoarseBlock
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by split_ifs <;> norm_num)) (by positivity)
    · apply Finset.sum_nonneg
      intro j _
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by split_ifs <;> norm_num)) (by positivity)
  obtain ⟨e, he, _⟩ := finiteCantorAtom_reflect M m r hM
  refine ⟨hlow b, ?_⟩
  have h := hlow (e b)
  rw [he] at h
  change (((M : ℝ)^r)⁻¹/2) ≤ (M : ℝ)^m - finiteCantorAtom M m r b at h
  linarith

/-- Fine-tail risk bounds for the actual Cantor cluster law, with the
residual second moment written as an integral under its independent law. -/
theorem cantorClusterLaw_mmse_fineTail_bounds {M : ℕ} (hM : 2 ≤ M) (m r : ℕ)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    let V := ⨆ y, posteriorVariance (fun n =>
      gaussianPosteriorMoment (finiteCantorAtom M m r)
        (finiteGaussianWeights (finiteCantorMass m r)) (√γ) n y)
    V ≤ ((M : ℝ)^m-((M : ℝ)^r)⁻¹)^2/4 ∧
    mmse (finiteCantorLaw M m r) γ ≤ mmse (cantorClusterLaw M m) γ ∧
    mmse (cantorClusterLaw M m) γ ≤ mmse (finiteCantorLaw M m r) γ +
      ENNReal.ofReal (max 1 ((γ*V-1)^2)) *
        ∫⁻ u, ENNReal.ofReal (u^2) ∂cantorCenteredResidual M r := by
  let _ : IsProbabilityMeasure (cantorCenteredResidual M r) := by
    unfold cantorCenteredResidual cantorLaw
    infer_instance
  have hM' : 1 ≤ M := by omega
  let l := ((M : ℝ)^r)⁻¹/2
  let u := (M : ℝ)^m-l
  obtain ⟨hV,hlo,hhi⟩ := mmse_finiteAtomicLaw_independentSum_bounds
    (finiteCantorAtom M m r) (finiteCantorMass m r) (finiteCantorMass_pos m r)
    (finiteCantorMass_sum m r) (cantorCenteredResidual M r) γ hγ l u
    (fun i => (fine_cantorAtom_mem_Icc M m r hM' i).1)
    (fun i => (fine_cantorAtom_mem_Icc M m r hM' i).2)
  have hwidth : u-l = (M : ℝ)^m-((M : ℝ)^r)⁻¹ := by unfold u l; ring
  rw [hwidth] at hV
  change mmse (finiteCantorLaw M m r) γ ≤
    mmse (independentSum (cantorCenteredResidual M r) (finiteCantorLaw M m r)) γ at hlo
  change mmse (independentSum (cantorCenteredResidual M r) (finiteCantorLaw M m r)) γ ≤
    mmse (finiteCantorLaw M m r) γ + _ at hhi
  rw [← cantorClusterLaw_eq_finite_add_residual hM m r] at hlo hhi
  exact ⟨hV,hlo,hhi⟩

end

/-- Closest point in a cluster interval with left endpoint a and width W. -/
def clampCluster (a W y : ℝ) : ℝ := max a (min (a+W) y)

private theorem clampCluster_mem (a W y : ℝ) (hW : 0 ≤ W) :
    clampCluster a W y ∈ Icc a (a+W) :=
  ⟨le_max_left _ _, max_le (le_add_of_nonneg_right hW) (min_le_left _ _)⟩

private theorem clampCluster_dist_le (a W y x : ℝ) (hx : x ∈ Icc a (a+W)) :
    |clampCluster a W y-y| ≤ |x-y| := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  unfold clampCluster
  rcases lt_or_ge y a with hy | hy
  · rw [min_eq_right (by linarith), max_eq_left hy.le,
      abs_of_nonneg (by linarith : 0 ≤ a-y), abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  · rcases le_or_gt y (a+W) with hya | hya
    · rw [min_eq_right hya, max_eq_right hy, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hya.le, max_eq_right (by linarith),
        abs_of_nonpos (by linarith : a+W-y ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0)]
      linarith

private theorem separated_cluster_points (a b W gap x z : ℝ)
    (hsep : W+gap ≤ |a-b|) (hx : x ∈ Icc a (a+W)) (hz : z ∈ Icc b (b+W)) :
    gap ≤ |x-z| := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hz₀ := hz.1
  have hz₁ := hz.2
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hsep
    exact (by linarith : gap ≤ -(x-z)).trans (neg_le_abs _)
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hab))] at hsep
    exact (by linarith : gap ≤ x-z).trans (le_abs_self _)

/-- A nearest-cluster rule identifies the true interval below the half-gap
noise threshold. Every estimate in the selected interval satisfies the
off-event deterministic error bound used for the upper cluster estimate. -/
theorem nearest_cluster_identification_and_error {I : Type*} (a : I → ℝ)
    (W gap x y v : ℝ) (hW : 0 ≤ W) (i j : I)
    (hsep : ∀ i j, i ≠ j → W+gap ≤ |a i-a j|)
    (hx : x ∈ Icc (a i) (a i+W))
    (hv : v ∈ Icc (a j) (a j+W))
    (hnearest : ∀ k, |clampCluster (a j) W y-y| ≤ |clampCluster (a k) W y-y|) :
    (2*|y-x| < gap → j = i) ∧ |v-x| ≤ W + 2*|y-x| := by
  let z := clampCluster (a j) W y
  have hz : z ∈ Icc (a j) (a j+W) := clampCluster_mem _ _ _ hW
  have hzy : |z-y| ≤ |y-x| := by
    calc
      _ ≤ |clampCluster (a i) W y-y| := hnearest i
      _ ≤ |x-y| := clampCluster_dist_le _ _ _ _ hx
      _ = _ := abs_sub_comm _ _
  have hzx : |z-x| ≤ 2*|y-x| := by
    calc
      _ ≤ |z-y|+|y-x| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  constructor
  · intro hg
    by_contra h
    exact (not_le_of_gt (hg.trans_le' hzx)) (separated_cluster_points
      (a j) (a i) W gap z x (hsep j i h) hz hx)
  · have hvz : |v-z| ≤ W := by
      rw [abs_le]
      constructor <;> linarith only [hv.1,hv.2,hz.1,hz.2]
    exact (abs_sub_le v z x).trans (add_le_add hvz hzx)

/-- A deterministic nearest-cluster selector is measurable. On ties a fixed
enumeration decides which cluster to return. -/
theorem exists_measurable_nearest_cluster {I : Type*} [Fintype I] [Nonempty I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I] (a : I → ℝ) (W : ℝ) :
    ∃ f : ℝ → I, Measurable f ∧ ∀ y k,
      |clampCluster (a (f y)) W y-y| ≤ |clampCluster (a k) W y-y| := by
  classical
  let d := fun (i : I) (y : ℝ) => |clampCluster (a i) W y-y|
  have hd {f : ℝ → I} (hf : Measurable f) : Measurable (fun y => d (f y) y) := by
    have ha : Measurable a := Measurable.of_discrete
    dsimp [d, clampCluster]
    fun_prop
  let init : I := Classical.arbitrary I
  have aux (l : List I) :
      ∃ f : ℝ → I, Measurable f ∧ (∀ y, d (f y) y ≤ d init y) ∧
        (∀ y k, k ∈ l → d (f y) y ≤ d k y) := by
    induction l with
    | nil => exact ⟨fun _ => init, measurable_const, fun _ => le_rfl, by simp⟩
    | cons k l ih =>
      obtain ⟨f,hf,hinit,hmin⟩ := ih
      let S := {y : ℝ | d k y ≤ d (f y) y}
      have hS : MeasurableSet S := measurableSet_le (hd (f := fun _ => k) measurable_const) (hd hf)
      let f' := S.piecewise (fun _ => k) f
      have hf' : Measurable f' := measurable_const.piecewise hS hf
      have hle (y : ℝ) : d (f' y) y ≤ d (f y) y := by
        by_cases hy : y ∈ S
        · simp [f', hy]
          exact hy
        · simp [f', hy]
      refine ⟨f', hf', fun y => (hle y).trans (hinit y), ?_⟩
      intro y j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · by_cases hy : y ∈ S
        · simp [f', hy]
        · rw [show f' y = f y by simp [f', hy]]
          exact (lt_of_not_ge hy).le
      · exact (hle y).trans (hmin y j hj)
  obtain ⟨f,hf,_,hmin⟩ := aux (Finset.univ : Finset I).toList
  exact ⟨f,hf,fun y k => hmin y k (by simp)⟩

end InfoTheory.PaperProofs.CantorMmseMidpoint
