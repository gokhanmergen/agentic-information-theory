import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.GapCoordinates
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialBlock
import Lean.Util.CollectAxioms

open scoped BigOperators ENNReal Classical

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory
open InfoTheory.Problems.TimingChannelGeneralQueue

/-- The inverse change from arrival gaps to epochs holds for every arrival vector. -/
theorem gapEpochs_epochGaps {n : ℕ} (a : Fin n → ℝ) : gapEpochs (epochGaps a) = a := by
  cases n with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    funext i
    refine Fin.inductionOn i ?_ (fun j ih => ?_)
    · rw [gapEpochs, Fin.partialSum_succ]
      change Fin.partialSum (epochGaps a) 0 + (a 0 - 0) = a 0
      simp
    · rw [gapEpochs, Fin.partialSum_succ, Fin.castSucc_succ]
      change gapEpochs (epochGaps a) j.castSucc + (a j.succ - a j.castSucc) = a j.succ
      rw [ih]
      ring

/-- Unit-service product density in the exact frozen code integrals. -/
noncomputable def fifoUnitWeight {n : ℕ} (s : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, unitExponentialService.pdf (s i))

@[fun_prop] theorem fifoUnitWeight_measurable (n : ℕ) :
    Measurable (fifoUnitWeight (n := n)) :=
  (Finset.measurable_prod _ (fun i _ =>
    unitExponentialPdf_measurable.comp (measurable_pi_apply i))).ennreal_ofReal

theorem fifoUnitWeight_lintegral (n : ℕ) :
    (∫⁻ s : Fin n → ℝ, fifoUnitWeight s) = 1 := by
  unfold fifoUnitWeight
  rw [volume_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun _ : Fin n => unitExponentialService.integrable))
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ =>
      unitExponentialService.nonneg _)]
  rw [← volume_pi, integral_fintype_prod_volume_eq_prod (fun _ : Fin n => unitExponentialService.pdf)]
  simp [unitExponentialService.integral_one]

/-- A product of unit service densities is dominated on a bounded-time
region by the unit-exponential reference product for the departure gaps. -/
theorem fifoUnitWeight_le_reference {n : ℕ} {T : ℝ} {r y : Fin n → ℝ}
    (hr : ∀ i, r i ≤ y i) (hT : (∑ i, y i) ≤ T) :
    fifoUnitWeight r ≤ ENNReal.ofReal (Real.exp T) * fifoUnitWeight y := by
  by_cases hy : ∀ i, 0 < y i
  · have hp (x : ℝ) : unitExponentialService.pdf x ≤ 1 := by
      change unitExponentialPdf x ≤ 1
      by_cases hx : 0 < x
      · rw [unitExponentialPdf, Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)
      · simp [unitExponentialPdf, show x ∉ Set.Ioi (0 : ℝ) from hx]
    have hprod : (∏ i, unitExponentialService.pdf (r i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => unitExponentialService.nonneg (r i)) (fun i _ => hp (r i))
    have href : fifoUnitWeight y = ENNReal.ofReal (Real.exp (-(∑ i, y i))) := by
      unfold fifoUnitWeight
      congr 1
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      change unitExponentialPdf (y i) = Real.exp (-(y i))
      exact Set.indicator_of_mem (show y i ∈ Set.Ioi (0 : ℝ) from hy i) _
    rw [href, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal
      (hprod.trans (Real.one_le_exp_iff.mpr (by linarith only [hT])))
  · push Not at hy
    obtain ⟨i, hi⟩ := hy
    have hz : unitExponentialService.pdf (r i) = 0 :=
      unitExponentialService.pos_support _ ((hr i).trans hi)
    have hz' := Finset.prod_eq_zero (f := fun j => unitExponentialService.pdf (r j))
      (Finset.mem_univ i) hz
    simp [fifoUnitWeight, hz']

/-- Service weight restricted by a measurable event on the output gaps. -/
noncomputable def fifoSelectedWeight {n : ℕ}
    (A : Set (Fin n → ℝ)) (y s : Fin n → ℝ) : ℝ≥0∞ :=
  if y ∈ A then fifoUnitWeight s else 0

/-- The bounded-time output probability of each decoder region is dominated
by a multiple of its probability under independent unit exponential gaps. -/
def FifoEarlyDomination : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (T : ℝ) (A : Set (Fin n → ℝ)),
    MeasurableSet A → (∀ y ∈ A, (∑ i, y i) ≤ T) →
    (∫⁻ s, fifoSelectedWeight A (fifoGapRun n 0 x s).1 s) ≤
      ENNReal.ofReal (Real.exp T) * (∫⁻ y, fifoSelectedWeight A y y)

set_option maxHeartbeats 1000000 in
/-- Given output domination, the exact finite-code constraints imply an
exponential message bound. The deadline and error budgets are averaged over all messages. -/
theorem fifoFiniteCode_message_bound (hdom : FifoEarlyDomination)
    {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (enc : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ) → Fin M) (hdec : Measurable dec)
    (hgap : ∀ (x s : Fin n → ℝ),
      gapEpochs (fifoGapRun n 0 x s).1 = lindleyDepartures n (gapEpochs x) s)
    (hdeadline : (∑ m : Fin M, ∫⁻ s : Fin n → ℝ,
        ENNReal.ofReal (lastDeparture n (enc m) s * ∏ i, unitExponentialService.pdf (s i))) ≤
      ENNReal.ofReal ((M : ℝ) * ((n : ℝ) / (1/2))))
    (herr : ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M, (∫⁻ s : Fin n → ℝ,
        if dec (lindleyDepartures n (enc m) s) ≠ m then fifoUnitWeight s else 0).toReal ≤ 1/4) :
    (M : ℝ) ≤ 4 * Real.exp (4 * n) := by
  let T : ℝ := 4*n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : 0 < T := by dsimp [T]; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let X (m : Fin M) := epochGaps (enc m)
  let Y (m : Fin M) (s : Fin n → ℝ) := (fifoGapRun n 0 (X m) s).1
  let D (y : Fin n → ℝ) := dec (gapEpochs y)
  let time (y : Fin n → ℝ) := ∑ i, y i
  have hY (m : Fin M) : Measurable (Y m) := by
    exact ((fifoGapRun_measurable n).comp (show Measurable
      (fun s : Fin n → ℝ => ((0 : ℝ), X m, s)) by fun_prop)).fst
  have hD : Measurable D := hdec.comp continuous_gapEpochs.measurable
  have htime : Measurable time := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hdep (m : Fin M) (s : Fin n → ℝ) :
      gapEpochs (Y m s) = lindleyDepartures n (enc m) s := by
    simpa [Y, X, gapEpochs_epochGaps] using hgap (X m) s
  have hlast (m : Fin M) (s : Fin n → ℝ) :
      lastDeparture n (enc m) s = time (Y m s) :=
    lastDeparture_eq_sum_of_gapEpochs _ _ _ (hdep m s)
  let A (m : Fin M) := {y : Fin n → ℝ | D y = m ∧ time y ≤ T}
  have hA (m : Fin M) : MeasurableSet (A m) :=
    ((measurableSet_singleton m).preimage hD).inter
      (measurableSet_le htime measurable_const)
  let Error (m : Fin M) (s : Fin n → ℝ) :=
    if D (Y m s) ≠ m then fifoUnitWeight s else 0
  let Late (m : Fin M) (s : Fin n → ℝ) :=
    if T < time (Y m s) then fifoUnitWeight s else 0
  let Early (m : Fin M) (s : Fin n → ℝ) :=
    fifoSelectedWeight (A m) (Y m s) s
  have hError (m : Fin M) : Measurable (Error m) :=
    (fifoUnitWeight_measurable n).ite
      (((measurableSet_singleton m).preimage (hD.comp (hY m))).compl) measurable_const
  have hLate (m : Fin M) : Measurable (Late m) :=
    (fifoUnitWeight_measurable n).ite
      (measurableSet_lt measurable_const (htime.comp (hY m))) measurable_const
  have he1 (m : Fin M) : (∫⁻ s, Error m s) ≤ 1 := by
    rw [← fifoUnitWeight_lintegral n]
    exact lintegral_mono fun s => by by_cases hs : D (Y m s) = m <;> simp [Error, hs]
  have hl1 (m : Fin M) : (∫⁻ s, Late m s) ≤ 1 := by
    rw [← fifoUnitWeight_lintegral n]
    exact lintegral_mono fun s => by by_cases hs : T < time (Y m s) <;> simp [Late, hs]
  have hc1 (m : Fin M) : (∫⁻ s, Early m s) ≤ 1 := by
    rw [← fifoUnitWeight_lintegral n]
    exact lintegral_mono fun s => by by_cases hs : Y m s ∈ A m <;> simp [Early, fifoSelectedWeight, hs]
  have hsum_one (m : Fin M) : (1 : ℝ≥0∞) ≤
      (∫⁻ s, Error m s) + (∫⁻ s, Late m s) + (∫⁻ s, Early m s) := by
    calc
      1 = ∫⁻ s : Fin n → ℝ, fifoUnitWeight s := (fifoUnitWeight_lintegral n).symm
      _ ≤ ∫⁻ s, (Error m + Late m) s + Early m s := by
        apply lintegral_mono
        intro s
        by_cases he : D (Y m s) = m
        · by_cases hl : T < time (Y m s) <;>
            simp [Error, Late, Early, fifoSelectedWeight, A, he, hl, le_of_not_gt]
        · simp only [Pi.add_apply, Error, ne_eq, he, not_false_eq_true, ite_true]
          exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
      _ = _ := by
        rw [lintegral_add_left ((hError m).add (hLate m))]
        exact congrArg (· + (∫⁻ s, Early m s)) (lintegral_add_left (hError m) _)
  have hsum_real (m : Fin M) : (1 : ℝ) ≤ (∫⁻ s, Error m s).toReal +
      (∫⁻ s, Late m s).toReal + (∫⁻ s, Early m s).toReal := by
    have he : (∫⁻ s, Error m s) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (he1 m)
    have hl : (∫⁻ s, Late m s) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hl1 m)
    have hc : (∫⁻ s, Early m s) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hc1 m)
    have hel := ENNReal.add_ne_top.mpr ⟨he, hl⟩
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hel, hc⟩) (hsum_one m)
    simpa only [ENNReal.toReal_one, ENNReal.toReal_add hel hc, ENNReal.toReal_add he hl] using hh
  have htotal : (M : ℝ) ≤ (∑ m, (∫⁻ s, Error m s).toReal) +
      (∑ m, (∫⁻ s, Late m s).toReal) + (∑ m, (∫⁻ s, Early m s).toReal) := by
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun m _ => hsum_real m)
  have herr' : (∑ m, (∫⁻ s, Error m s).toReal) ≤ (M : ℝ)/4 := by
    have heq (m : Fin M) (s : Fin n → ℝ) :
        Error m s = if dec (lindleyDepartures n (enc m) s) ≠ m then fifoUnitWeight s else 0 := by
      simp only [Error, D, hdep]
    simp_rw [← heq] at herr
    rwa [one_div_mul_eq_div, div_le_iff₀ hM', div_mul_eq_mul_div, one_mul] at herr
  have hlate : ENNReal.ofReal T * (∑ m, ∫⁻ s, Late m s) ≤
      ENNReal.ofReal ((M : ℝ) * ((n : ℝ) / (1/2))) := by
    refine le_trans ?_ hdeadline
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← lintegral_const_mul _ (hLate m)]
    apply lintegral_mono
    intro s
    by_cases hl : T < time (Y m s)
    · simp only [Late, hl, ite_true, fifoUnitWeight, hlast]
      rw [← ENNReal.ofReal_mul hT.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl.le
        (Finset.prod_nonneg fun _ _ => unitExponentialService.nonneg _))
    · simp [Late, hl]
  have hlateReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlate
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le,
    ENNReal.toReal_ofReal (by positivity)] at hlateReal
  rw [ENNReal.toReal_sum (fun m _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hl1 m))]
    at hlateReal
  have hLate' : (∑ m, (∫⁻ s, Late m s).toReal) ≤ (M : ℝ)/2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    dsimp [T] at hlateReal
    have hh : (2 * (n : ℝ)) * (2 * ∑ m, (∫⁻ s, Late m s).toReal) ≤
        (2 * (n : ℝ)) * (M : ℝ) := by linarith only [hlateReal]
    linarith only [le_of_mul_le_mul_left hh (by positivity : 0 < 2 * (n : ℝ))]
  have hEarly' : (∑ m, ∫⁻ s, Early m s) ≤ ENNReal.ofReal (Real.exp T) := by
    calc
      _ ≤ ∑ m, ENNReal.ofReal (Real.exp T) * (∫⁻ y, fifoSelectedWeight (A m) y y) :=
        Finset.sum_le_sum fun m _ => hdom n (X m) T (A m) (hA m) (fun _ hy => hy.2)
      _ = ENNReal.ofReal (Real.exp T) * (∫⁻ y,
          ∑ m, fifoSelectedWeight (A m) y y) := by
        rw [← Finset.mul_sum, lintegral_finsetSum _]
        intro m _
        exact (fifoUnitWeight_measurable n).ite (hA m) measurable_const
      _ ≤ ENNReal.ofReal (Real.exp T) * 1 := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        rw [← fifoUnitWeight_lintegral n]
        apply lintegral_mono
        intro y
        by_cases ht : time y ≤ T <;> simp [fifoSelectedWeight, A, ht]
      _ = _ := mul_one _
  have hEarlyReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEarly'
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_sum (fun m _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hc1 m))]
    at hEarlyReal
  dsimp [T] at hEarlyReal
  linarith only [htotal, herr', hLate', hEarlyReal]

run_cmd do
  for decl in [`gapEpochs_epochGaps, `fifoUnitWeight_lintegral, `fifoUnitWeight_le_reference,
    `fifoFiniteCode_message_bound] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "Nonstandard axioms in {decl}: {axioms}"

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
