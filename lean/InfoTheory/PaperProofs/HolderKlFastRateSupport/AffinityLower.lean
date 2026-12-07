import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.CellLower

/-! # Hypercube lower bound for forward KL risk via the Bhattacharyya affinity

The suite's lower bound (`minimaxRisk_ge_disjointCells`) charges for mass that the
estimator places on cells left unobserved, which needs competing densities that
vanish on the cells. This module gives an Assouad-type lower bound for families
of densities that are bounded away from zero:

* the extended KL integrand satisfies the pointwise pairing inequality
  `klIntegrand a q + klIntegrand a' q ≥ (√a - √a')²/4` (`pair_klIntegrand_sqrt`);
* the i.i.d. law of a density is the product law with the likelihood as density
  (`iid_densityMeasure_eq`);
* the Bhattacharyya affinity tensorizes, `∫ √(L_f L_g) = (∫ √(fg))^n`, and controls
  the overlap `∫ min(L_f, L_g) ≥ (2/3)(2 ∫√(L_f L_g) - 1)`.

`minimaxRisk_ge_affinityCells`: a family indexed by `Mask m`, with per-cell
separation `Δ` and affinity `∫ √(f_b f_{b'}) ≥ 1 - η` between neighbours, has
minimax forward KL risk at least `m Δ (2(1-η)^n - 1)/3`.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators Function

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk
open InfoTheory.Problems.NonparametricHolderKlRiskLogGap (klIntegrand)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The i.i.d. law of a density is the product law with the likelihood as density. -/
theorem iid_densityMeasure_eq {f : X → ℝ} (hf : IsDensity μ f) (n : ℕ) :
    iid (densityMeasure μ f) n =
      (iid μ n).withDensity (fun w => ENNReal.ofReal (likelihood f n w)) := by
  induction n with
  | zero =>
    simp only [iid, likelihood, ENNReal.ofReal_one]
    exact (withDensity_one).symm
  | succ n ih =>
    change (iid (densityMeasure μ f) n).prod (densityMeasure μ f) =
      ((iid μ n).prod μ).withDensity _
    rw [ih, densityMeasure, prod_withDensity
      (measurable_likelihood hf.measurable n).ennreal_ofReal hf.measurable.ennreal_ofReal]
    congr 1
    funext w
    change _ = ENNReal.ofReal (likelihood f n w.1 * f w.2)
    rw [ENNReal.ofReal_mul (likelihood_nonneg hf.nonneg n w.1)]

theorem likelihood_sqrt {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (n : ℕ)
    (w : Word X n) :
    likelihood (fun x => √(f x * g x)) n w = √(likelihood f n w * likelihood g n w) := by
  induction n with
  | zero => simp [likelihood]
  | succ n ih =>
    change likelihood (fun x => √(f x * g x)) n w.1 * √(f w.2 * g w.2) =
      √(likelihood f n w.1 * f w.2 * (likelihood g n w.1 * g w.2))
    rw [ih w.1, ← Real.sqrt_mul (mul_nonneg (likelihood_nonneg hf n w.1)
      (likelihood_nonneg hg n w.1))]
    congr 1
    ring

theorem integral_likelihood (h : X → ℝ) (n : ℕ) :
    (∫ w, likelihood h n w ∂iid μ n) = (∫ x, h x ∂μ)^n := by
  induction n with
  | zero =>
    simp [likelihood, measureReal_def]
  | succ n ih =>
    change (∫ w, likelihood h n w.1 * h w.2 ∂(iid μ n).prod μ) = _
    rw [integral_prod_mul, ih, pow_succ]

/-- Pointwise overlap inequality `2√(xy) ≤ (3/2) min(x,y) + (x+y)/2`. -/
theorem two_sqrt_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * √(x * y) ≤ 3/2 * min x y + (x + y)/2 := by
  have ha := Real.sq_sqrt hx
  have hb := Real.sq_sqrt hy
  have ha0 := Real.sqrt_nonneg x
  have hb0 := Real.sqrt_nonneg y
  rw [Real.sqrt_mul hx]
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (√x - √y/2)]
  · rw [min_eq_right h]
    nlinarith [sq_nonneg (√y - √x/2)]

theorem sqrt_mul_le_avg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ (x + y)/2 := by
  have ha := Real.sq_sqrt hx
  have hb := Real.sq_sqrt hy
  rw [Real.sqrt_mul hx]
  nlinarith [sq_nonneg (√x - √y)]

/-- `a (log a - log q) + q - a ≥ (√a - √q)²`. -/
theorem sq_sqrt_sub_le_kl {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) :
    (√a - √q)^2 ≤ a * (Real.log a - Real.log q) + q - a := by
  rcases ha.eq_or_lt with h | h
  · subst h
    simp only [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hq.le, zero_mul, zero_add, sub_zero]
    exact le_rfl
  set s := √a
  set r := √q
  have hs : 0 < s := Real.sqrt_pos.mpr h
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have has : a = s^2 := (Real.sq_sqrt ha).symm
  have hqr : q = r^2 := (Real.sq_sqrt hq.le).symm
  have hla : Real.log a = 2 * Real.log s := by rw [has, Real.log_pow]; push_cast; ring
  have hlq : Real.log q = 2 * Real.log r := by rw [hqr, Real.log_pow]; push_cast; ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr hs)
  rw [Real.log_div hr.ne' hs.ne'] at hlog
  have key : s - r ≤ s * (Real.log s - Real.log r) := by
    have := mul_le_mul_of_nonneg_left hlog hs.le
    have e : s * (r/s - 1) = r - s := by field_simp
    linarith
  rw [hla, hlq, has, hqr]
  nlinarith [mul_le_mul_of_nonneg_left key hs.le]

/-- **Pairing inequality for the extended KL integrand.** -/
theorem pair_klIntegrand_sqrt {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (q : ℝ) :
    ENNReal.ofReal ((√a - √a')^2 / 4) ≤ klIntegrand a q + klIntegrand a' q := by
  rcases le_or_gt q 0 with hq | hq
  · rcases ha.eq_or_lt with h | h
    · rcases ha'.eq_or_lt with h' | h'
      · subst h; subst h'
        simp
      · have : klIntegrand a' q = ⊤ := by
          simp [klIntegrand, not_le.mpr h', hq]
        rw [this, add_top]
        exact le_top
    · have : klIntegrand a q = ⊤ := by
        simp [klIntegrand, not_le.mpr h, hq]
      rw [this, top_add]
      exact le_top
  · rw [klIntegrand_eq_ofReal ha hq, klIntegrand_eq_ofReal ha' hq,
      ← ENNReal.ofReal_add (klIntegrand_nonneg_term ha hq) (klIntegrand_nonneg_term ha' hq)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := sq_sqrt_sub_le_kl ha hq
    have h2 := sq_sqrt_sub_le_kl ha' hq
    nlinarith [sq_nonneg (√a + √a' - 2 * √q)]

/-- Overlap of two product densities from the one-observation affinity. -/
theorem integral_min_likelihood_ge {f g : X → ℝ} (hf : IsDensity μ f) (hg : IsDensity μ g)
    (n : ℕ) :
    2/3 * (2 * (∫ x, √(f x * g x) ∂μ)^n - 1) ≤
      ∫ w, min (likelihood f n w) (likelihood g n w) ∂iid μ n := by
  have hLf := likelihood_density hf n
  have hLg := likelihood_density hg n
  have hmin : Integrable (fun w => min (likelihood f n w) (likelihood g n w)) (iid μ n) := by
    refine hLf.integrable.mono' ((hLf.measurable.min hLg.measurable).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (le_min (hLf.nonneg w) (hLg.nonneg w))]
    exact min_le_left _ _
  have hsq : Integrable (fun w => √(likelihood f n w * likelihood g n w)) (iid μ n) := by
    refine ((hLf.integrable.add hLg.integrable).div_const 2).mono'
      ((hLf.measurable.mul hLg.measurable).sqrt.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_mul_le_avg (hLf.nonneg w) (hLg.nonneg w)
  have hBC : (∫ w, √(likelihood f n w * likelihood g n w) ∂iid μ n) =
      (∫ x, √(f x * g x) ∂μ)^n := by
    rw [← integral_likelihood]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
      (likelihood_sqrt hf.nonneg hg.nonneg n w).symm)
  have hpt : ∀ w, 2 * √(likelihood f n w * likelihood g n w) ≤
      3/2 * min (likelihood f n w) (likelihood g n w) +
        (likelihood f n w + likelihood g n w)/2 :=
    fun w => two_sqrt_mul_le (hLf.nonneg w) (hLg.nonneg w)
  have hsum : Integrable (fun w => (likelihood f n w + likelihood g n w)/2) (iid μ n) :=
    (hLf.integrable.add hLg.integrable).div_const 2
  have hI : (∫ w, 2 * √(likelihood f n w * likelihood g n w) ∂iid μ n) ≤
      ∫ w, (3/2 * min (likelihood f n w) (likelihood g n w) +
        (likelihood f n w + likelihood g n w)/2) ∂iid μ n :=
    integral_mono (hsq.const_mul 2) ((hmin.const_mul (3/2)).add hsum) hpt
  have e1 : (∫ w, (3/2 * min (likelihood f n w) (likelihood g n w) +
        (likelihood f n w + likelihood g n w)/2) ∂iid μ n) =
      3/2 * (∫ w, min (likelihood f n w) (likelihood g n w) ∂iid μ n) + 1 := by
    rw [integral_add (hmin.const_mul (3/2)) hsum, integral_const_mul, integral_div,
      integral_add hLf.integrable hLg.integrable, hLf.integral, hLg.integral]
    ring
  rw [e1, integral_const_mul, hBC] at hI
  linarith

/-- A hypercube family of densities with per-cell separation and neighbour affinity. -/
structure AffinityCellFamily (μ : Measure X) (m : ℕ) (Δ η : ℝ) where
  cell : Fin m → Set X
  measurable_cell : ∀ j, MeasurableSet (cell j)
  disjoint : Pairwise (Disjoint on cell)
  f : Mask m → X → ℝ
  density : ∀ b, IsDensity μ (f b)
  separated : ∀ b j, ENNReal.ofReal Δ ≤
    ∫⁻ x in cell j, ENNReal.ofReal ((√(f b x) - √(f (HolderKlLogFreeRisk.flip j b) x))^2 / 4) ∂μ
  affinity : ∀ b j, 1 - η ≤ ∫ x, √(f b x * f (HolderKlLogFreeRisk.flip j b) x) ∂μ

variable {m n : ℕ} {Δ η : ℝ} (H : AffinityCellFamily μ m Δ η)
variable {e : Word X n → X → ℝ}

/-- The loss of the estimate on a cell. -/
noncomputable def cellLoss (b : Mask m) (j : Fin m) (w : Word X n) : ℝ≥0∞ :=
  ∫⁻ x in H.cell j, klIntegrand (H.f b x) (e w x) ∂μ

theorem cellLoss_measurable (he : IsEstimator μ n e) (b : Mask m) (j : Fin m) :
    Measurable (cellLoss H (e := e) b j) :=
  (measurable_klIntegrand ((H.density b).measurable.comp measurable_snd)
    he.measurable).lintegral_prod_right'

/-- The expected loss on a cell. -/
noncomputable def cellRisk (b : Mask m) (j : Fin m) : ℝ≥0∞ :=
  ∫⁻ w, cellLoss H (e := e) b j w ∂iid (densityMeasure μ (H.f b)) n

omit [IsProbabilityMeasure μ] in
theorem paired_cellLoss (he : IsEstimator μ n e) (b : Mask m) (j : Fin m) (w : Word X n) :
    ENNReal.ofReal Δ ≤ cellLoss H (e := e) b j w + cellLoss H (e := e) (HolderKlLogFreeRisk.flip j b) j w := by
  refine (H.separated b j).trans ?_
  unfold cellLoss
  rw [← lintegral_add_left (measurable_klIntegrand (H.density b).measurable
    (he.density w).measurable)]
  exact lintegral_mono fun x =>
    pair_klIntegrand_sqrt ((H.density b).nonneg x) ((H.density (HolderKlLogFreeRisk.flip j b)).nonneg x) (e w x)

theorem paired_cellRisk (hΔ : 0 ≤ Δ) (hη1 : η ≤ 1) (he : IsEstimator μ n e) (b : Mask m)
    (j : Fin m) :
    ENNReal.ofReal (Δ * (2/3 * (2 * (1-η)^n - 1))) ≤
      cellRisk H (e := e) b j + cellRisk H (e := e) (HolderKlLogFreeRisk.flip j b) j := by
  set b' := HolderKlLogFreeRisk.flip j b
  have hf := H.density b
  have hg := H.density b'
  have hLf := likelihood_density hf n
  have hLg := likelihood_density hg n
  have hmeas (c : Mask m) := cellLoss_measurable H he c j
  unfold cellRisk
  rw [iid_densityMeasure_eq hf, iid_densityMeasure_eq hg,
    lintegral_withDensity_eq_lintegral_mul _ hLf.measurable.ennreal_ofReal (hmeas b),
    lintegral_withDensity_eq_lintegral_mul _ hLg.measurable.ennreal_ofReal (hmeas b'),
    ← lintegral_add_left (hLf.measurable.ennreal_ofReal.mul (hmeas b))]
  have hpt : ∀ w, ENNReal.ofReal (min (likelihood (H.f b) n w) (likelihood (H.f b') n w)) *
      ENNReal.ofReal Δ ≤
      ((fun w => ENNReal.ofReal (likelihood (H.f b) n w)) * cellLoss H (e := e) b j) w +
        ((fun w => ENNReal.ofReal (likelihood (H.f b') n w)) * cellLoss H (e := e) b' j) w := by
    intro w
    simp only [Pi.mul_apply]
    have h1 : ENNReal.ofReal (min (likelihood (H.f b) n w) (likelihood (H.f b') n w)) ≤
        ENNReal.ofReal (likelihood (H.f b) n w) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have h2 : ENNReal.ofReal (min (likelihood (H.f b) n w) (likelihood (H.f b') n w)) ≤
        ENNReal.ofReal (likelihood (H.f b') n w) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
    calc ENNReal.ofReal (min (likelihood (H.f b) n w) (likelihood (H.f b') n w)) * ENNReal.ofReal Δ
        ≤ ENNReal.ofReal (min (likelihood (H.f b) n w) (likelihood (H.f b') n w)) *
            (cellLoss H (e := e) b j w + cellLoss H (e := e) b' j w) :=
          by gcongr; exact paired_cellLoss H he b j w
      _ = ENNReal.ofReal (min (likelihood (H.f b) n w) (likelihood (H.f b') n w)) *
            cellLoss H (e := e) b j w +
          ENNReal.ofReal (min (likelihood (H.f b) n w) (likelihood (H.f b') n w)) *
            cellLoss H (e := e) b' j w := mul_add _ _ _
      _ ≤ _ := by gcongr
  refine le_trans ?_ (lintegral_mono hpt)
  have hminI : Integrable (fun w => min (likelihood (H.f b) n w) (likelihood (H.f b') n w))
      (iid μ n) := by
    refine hLf.integrable.mono' ((hLf.measurable.min hLg.measurable).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (le_min (hLf.nonneg w) (hLg.nonneg w))]
    exact min_le_left _ _
  rw [lintegral_mul_const _ (hLf.measurable.min hLg.measurable).ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hminI
      (Filter.Eventually.of_forall fun w => le_min (hLf.nonneg w) (hLg.nonneg w)),
    ← ENNReal.ofReal_mul' hΔ, mul_comm Δ]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right ?_ hΔ
  refine le_trans ?_ (integral_min_likelihood_ge hf hg n)
  have haff := H.affinity b j
  have hpow : (1 - η)^n ≤ (∫ x, √(H.f b x * H.f b' x) ∂μ)^n :=
    pow_le_pow_left₀ (by linarith) haff n
  linarith

theorem sum_cellRisk_le (he : IsEstimator μ n e) (b : Mask m) :
    ∑ j, cellRisk H (e := e) b j ≤ forwardRisk μ n (H.f b) e := by
  calc
    _ = ∫⁻ w, ∑ j : Fin m, cellLoss H (e := e) b j w ∂iid (densityMeasure μ (H.f b)) n :=
      (lintegral_finsetSum _ fun j _ => cellLoss_measurable H he b j).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro w
      change (∑ j, cellLoss H (e := e) b j w) ≤ forwardKL μ (H.f b) (e w)
      have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) H.cell :=
        fun _ _ _ _ hij => H.disjoint hij
      rw [show (∑ j, cellLoss H (e := e) b j w) = ∫⁻ x in ⋃ j ∈ (Finset.univ : Finset (Fin m)),
          H.cell j, klIntegrand (H.f b x) (e w x) ∂μ from
        (lintegral_biUnion_finset hd (fun j _ => H.measurable_cell j) _).symm]
      exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem flip_flip' (j : Fin m) (b : Mask m) : HolderKlLogFreeRisk.flip j (HolderKlLogFreeRisk.flip j b) = b := by
  funext i
  by_cases h : i = j
  · subst i
    simp [HolderKlLogFreeRisk.flip]
  · simp [HolderKlLogFreeRisk.flip, Function.update_of_ne h]

/-- **Affinity hypercube lower bound.** -/
theorem minimaxRisk_ge_affinityCells {F : Set (X → ℝ)} (hF : ∀ b, H.f b ∈ F)
    (hΔ : 0 ≤ Δ) (hη1 : η ≤ 1) (n : ℕ) :
    (m : ℝ≥0∞) * ENNReal.ofReal (Δ * (2 * (1-η)^n - 1) / 3) ≤ minimaxForwardRisk μ F n := by
  classical
  unfold minimaxForwardRisk
  refine le_iInf fun e => le_iInf fun he => ?_
  let B := ⨆ f : F, forwardRisk μ n f e
  let c := ENNReal.ofReal (Δ * (2 * (1-η)^n - 1) / 3)
  have hcc : c + c ≤ ENNReal.ofReal (Δ * (2/3 * (2 * (1-η)^n - 1))) := by
    rcases le_total 0 (Δ * (2 * (1-η)^n - 1) / 3) with h | h
    · rw [← ENNReal.ofReal_add h h]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · have : c = 0 := ENNReal.ofReal_of_nonpos h
      rw [this, add_zero]
      exact bot_le
  have hOne (j : Fin m) :
      (Fintype.card (Mask m) : ℝ≥0∞) * (c+c) ≤
        (∑ b : Mask m, cellRisk H (e := e) b j) + (∑ b : Mask m, cellRisk H (e := e) b j) := by
    let swap : Mask m ≃ Mask m := (show Function.Involutive (HolderKlLogFreeRisk.flip j) from flip_flip' j).toPerm
    have hPerm := swap.sum_comp (fun b => cellRisk H (e := e) b j)
    calc
      _ = ∑ _ : Mask m, (c+c) := by simp [nsmul_eq_mul, mul_add]
      _ ≤ ∑ b : Mask m, (cellRisk H (e := e) b j + cellRisk H (e := e) (HolderKlLogFreeRisk.flip j b) j) :=
        Finset.sum_le_sum (s := Finset.univ) fun b _ =>
          hcc.trans (paired_cellRisk H hΔ hη1 he b j)
      _ = _ := by rw [Finset.sum_add_distrib]; congr 1
  have hBound : (m : ℝ≥0∞) * c + (m : ℝ≥0∞) * c ≤ B+B := by
    have h2 : (Fintype.card (Mask m) : ℝ≥0∞) * ((m : ℝ≥0∞)*c+(m : ℝ≥0∞)*c) ≤
        (Fintype.card (Mask m) : ℝ≥0∞) * (B+B) := by
      calc
        _ = ∑ _ : Fin m, (Fintype.card (Mask m) : ℝ≥0∞) * (c+c) := by
          simp [nsmul_eq_mul, mul_add, mul_left_comm]
        _ ≤ ∑ j : Fin m, ((∑ b : Mask m, cellRisk H (e := e) b j) +
            (∑ b : Mask m, cellRisk H (e := e) b j)) := Finset.sum_le_sum fun j _ => hOne j
        _ = ∑ b : Mask m, ((∑ j, cellRisk H (e := e) b j) +
            (∑ j, cellRisk H (e := e) b j)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        _ ≤ ∑ _ : Mask m, (B+B) := by
          apply Finset.sum_le_sum
          intro b _
          have hb : forwardRisk μ n (H.f b) e ≤ B :=
            le_iSup (fun f : F => forwardRisk μ n f e) ⟨H.f b, hF b⟩
          have h := (sum_cellRisk_le H he b).trans hb
          exact add_le_add h h
        _ = _ := by simp [nsmul_eq_mul, mul_add]
    exact (ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)).mp h2
  rw [← two_mul, ← two_mul] at hBound
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by finiteness)).mp hBound

run_cmd do
  for result in #[``iid_densityMeasure_eq, ``likelihood_sqrt, ``integral_likelihood,
      ``two_sqrt_mul_le, ``sq_sqrt_sub_le_kl, ``pair_klIntegrand_sqrt,
      ``integral_min_likelihood_ge, ``paired_cellRisk, ``sum_cellRisk_le,
      ``minimaxRisk_ge_affinityCells] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
