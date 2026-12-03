import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.GapCoordinates
import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialBlock

open scoped BigOperators ENNReal

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory Set
open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Known.Certificates.TimingChannelGeneralQueue

/-- Service time inferred from arrival and departure gaps, allowing the
server to start with a departure lag relative to the arrival time origin. -/
def fifoResidual {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  y i - max (gapEpochs x i - t - Fin.partialSum y i.castSucc) 0

@[fun_prop] theorem continuous_fifoResidual {n : ℕ} (i : Fin n) :
    Continuous (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      fifoResidual p.1 p.2.1 p.2.2 i) := by
  unfold fifoResidual
  exact (continuous_apply i |>.comp (continuous_snd.comp continuous_snd)).sub
    (((continuous_fifoPartialSum i.succ).comp (continuous_fst.comp continuous_snd)).sub
      continuous_fst |>.sub
        ((continuous_fifoPartialSum i.castSucc).comp (continuous_snd.comp continuous_snd))
      |>.max continuous_const)

@[simp] theorem fifoResidual_cons_zero {n : ℕ} (t x y : ℝ) (xs ys : Fin n → ℝ) :
    fifoResidual t (Fin.cons x xs) (Fin.cons y ys) 0 = y - max (x - t) 0 := by
  unfold fifoResidual gapEpochs
  rw [Fin.partialSum_succ]
  simp [show (0 : Fin (n+1)).castSucc = 0 from rfl]

@[simp] theorem fifoResidual_cons_succ {n : ℕ} (t x y : ℝ) (xs ys : Fin n → ℝ)
    (i : Fin n) :
    fifoResidual t (Fin.cons x xs) (Fin.cons y ys) i.succ =
      fifoResidual (y + t - x) xs ys i := by
  unfold fifoResidual gapEpochs
  rw [Fin.castSucc_succ, Fin.partialSum_succ', Fin.partialSum_succ']
  simp only [Fin.cons_succ, Fin.cons_zero, Fin.tail_cons]
  congr 2
  ring

private theorem fifoLag_update (t x s : ℝ) :
    s + max (t - x) 0 = (s + max (x - t) 0) + t - x := by
  rcases le_total t x with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

/-- The service vector can be recovered coordinate by coordinate from the
corresponding arrival and FIFO departure gaps. -/
theorem fifoResidual_run (n : ℕ) (t : ℝ) (x s : Fin n → ℝ) (i : Fin n) :
    fifoResidual t x (fifoGapRun n t x s).1 i = s i := by
  induction n generalizing t with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail s, fifoGapRun_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [← Fin.cons_self_tail x, fifoResidual_cons_zero]
      exact add_sub_cancel_right _ _
    · simpa only [Fin.cons_succ, fifoResidual_cons_succ, ← fifoLag_update] using
        ih (s 0 + max (t - x 0) 0) (Fin.tail x) (Fin.tail s) j

theorem gapEpochs_fifoGapRun_zero (n : ℕ) (x s : Fin n → ℝ) :
    gapEpochs (fifoGapRun n 0 x s).1 = lindleyDepartures n (gapEpochs x) s :=
  gapEpochs_eq_lindley_of_recursion x s _ fun i => by
    simpa only [fifoResidual, sub_zero] using fifoResidual_run n 0 x s i

theorem lastDeparture_fifoGapRun_zero (n : ℕ) (x s : Fin n → ℝ) :
    lastDeparture n (gapEpochs x) s = ∑ i, (fifoGapRun n 0 x s).1 i :=
  lastDeparture_eq_sum_of_gapEpochs _ _ _ (gapEpochs_fifoGapRun_zero n x s)

theorem fifoGapRun_pos (n : ℕ) (t : ℝ) (x s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (i : Fin n) : 0 < (fifoGapRun n t x s).1 i := by
  have h := fifoResidual_run n t x s i
  unfold fifoResidual at h
  linarith [hs i, le_max_right (gapEpochs x i - t -
    Fin.partialSum (fifoGapRun n t x s).1 i.castSucc) 0]

/-- The product density of independent exponential gaps. -/
noncomputable def exponentialVectorDensity (a : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, exponentialDensity a (x i)

/-- Conditional density of FIFO output gaps relative to product Lebesgue measure. -/
noncomputable def fifoGapDensity {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, exponentialDensity 1 (fifoResidual t x y i)

@[fun_prop] theorem exponentialVectorDensity_measurable (a : ℝ) (n : ℕ) :
    Measurable (exponentialVectorDensity a (n := n)) := by
  unfold exponentialVectorDensity
  exact Finset.measurable_prod _ fun i _ => (exponentialDensity_measurable a).comp (measurable_pi_apply i)

@[fun_prop] theorem fifoGapDensity_measurable (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => fifoGapDensity p.1 p.2.1 p.2.2) := by
  unfold fifoGapDensity
  exact Finset.measurable_prod _ fun i _ => (exponentialDensity_measurable 1).comp
    (continuous_fifoResidual i).measurable

@[simp] theorem exponentialVectorDensity_cons (a x : ℝ) {n : ℕ} (xs : Fin n → ℝ) :
    exponentialVectorDensity a (Fin.cons x xs) =
      exponentialDensity a x * exponentialVectorDensity a xs := by
  simp [exponentialVectorDensity, Fin.prod_univ_succ]

@[simp] theorem fifoGapDensity_cons {n : ℕ} (t x y : ℝ) (xs ys : Fin n → ℝ) :
    fifoGapDensity t (Fin.cons x xs) (Fin.cons y ys) =
      exponentialDensity 1 (y - max (x - t) 0) * fifoGapDensity (y + t - x) xs ys := by
  simp [fifoGapDensity, Fin.prod_univ_succ]

theorem fifoGapDensity_run (n : ℕ) (t : ℝ) (x s : Fin n → ℝ) :
    fifoGapDensity t x (fifoGapRun n t x s).1 = exponentialVectorDensity 1 s := by
  simp [fifoGapDensity, exponentialVectorDensity, fifoResidual_run]

private theorem fifo_lintegral_zero_dim (m : Measure (Fin 0 → ℝ)) (hm : m univ = 1)
    (F : (Fin 0 → ℝ) → ℝ≥0∞) :
    (∫⁻ s, F s ∂m) = F Fin.elim0 := by
  calc
    _ = ∫⁻ _, F Fin.elim0 ∂m := lintegral_congr fun s =>
      congrArg F (Subsingleton.elim s Fin.elim0)
    _ = _ := by rw [lintegral_const, hm, mul_one]

private theorem fifo_volume_zero_dim :
    (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
  rw [volume_pi, Measure.pi_empty_univ]

/-- Integration against the exponential vector equals integration against
its product density. -/
theorem exponentialVectorDensity_lintegral (a : ℝ) (ha : 0 < a) (n : ℕ)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s, F s ∂expVectorMeasure a n) =
      ∫⁻ s, exponentialVectorDensity a s * F s := by
  induction n with
  | zero =>
    let hp := expVectorMeasure_isProbabilityMeasure a ha 0
    rw [fifo_lintegral_zero_dim _ measure_univ, fifo_lintegral_zero_dim _ fifo_volume_zero_dim]
    simp [exponentialVectorDensity]
  | succ n ih =>
    let k (x : ℝ) (s : Fin n → ℝ) := exponentialVectorDensity a s * F (Fin.cons x s)
    have hk : Measurable (fun p : ℝ × (Fin n → ℝ) => k p.1 p.2) :=
      ((exponentialVectorDensity_measurable a n).comp measurable_snd).mul
        (hF.comp measurable_fifoFinCons)
    rw [expVectorMeasure_lintegral_cons a ha n F hF,
      lintegral_fin_cons_volume n (fun s => exponentialVectorDensity a s * F s)
        ((exponentialVectorDensity_measurable a _).mul hF)]
    calc
      _ = ∫⁻ x, (∫⁻ s, k x s) ∂expMeasure a := by
        apply lintegral_congr
        intro x
        exact ih _ (hF.comp (measurable_fifoFinCons.comp
          (measurable_const.prodMk measurable_id)))
      _ = ∫⁻ x, exponentialDensity a x * (∫⁻ s, k x s) := by
        exact lintegral_withDensity_eq_lintegral_mul volume
          (exponentialDensity_measurable a) hk.lintegral_prod_right'
      _ = _ := by
        apply lintegral_congr
        intro x
        have hsection (z : ℝ) : Measurable (k z) := by
          change Measurable ((fun p : ℝ × (Fin n → ℝ) => k p.1 p.2) ∘ (fun y => (z, y)))
          exact hk.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_const_mul _ (hsection _)]
        exact lintegral_congr fun s => by simp [k, mul_assoc]

/-- With a fixed arrival vector and initial lag, the FIFO output law has the
product density of its inferred service times. -/
theorem fifoGapDensity_lintegral (n : ℕ) (t : ℝ) (x : Fin n → ℝ)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s, F (fifoGapRun n t x s).1 ∂expVectorMeasure 1 n) =
      ∫⁻ y, fifoGapDensity t x y * F y := by
  induction n generalizing t with
  | zero =>
    let hp := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one 0
    rw [fifo_lintegral_zero_dim _ measure_univ, fifo_lintegral_zero_dim _ fifo_volume_zero_dim]
    simp [fifoGapRun, fifoGapDensity]
  | succ n ih =>
    rw [← Fin.cons_self_tail x]
    let c := max (x 0 - t) 0
    have hrun : Measurable (fun s : Fin (n+1) → ℝ =>
        (fifoGapRun (n+1) t (Fin.cons (x 0) (Fin.tail x)) s).1) :=
      ((fifoGapRun_measurable (n+1)).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).fst
    have hdensity : Measurable (fun y : Fin (n+1) → ℝ =>
        fifoGapDensity t (Fin.cons (x 0) (Fin.tail x)) y) := by
      change Measurable ((fun p : ℝ × (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) =>
        fifoGapDensity p.1 p.2.1 p.2.2) ∘ (fun y => (t, Fin.cons (x 0) (Fin.tail x), y)))
      exact (fifoGapDensity_measurable (n+1)).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    let k (y : ℝ) (ys : Fin n → ℝ) :=
      fifoGapDensity (y + t - x 0) (Fin.tail x) ys * F (Fin.cons y ys)
    have hk : Measurable (fun p : ℝ × (Fin n → ℝ) => k p.1 p.2) :=
      ((fifoGapDensity_measurable n).comp
        (((measurable_fst.add_const t).sub_const (x 0)).prodMk
          (measurable_const.prodMk measurable_snd))).mul (hF.comp measurable_fifoFinCons)
    have hk' : Measurable (fun s : ℝ => ∫⁻ ys, k (s + c) ys) :=
      hk.lintegral_prod_right'.comp (measurable_id.add_const c)
    rw [expVectorMeasure_lintegral_cons 1 zero_lt_one n
      (fun s => F (fifoGapRun (n+1) t (Fin.cons (x 0) (Fin.tail x)) s).1) (hF.comp hrun),
      lintegral_fin_cons_volume n (fun y => fifoGapDensity t (Fin.cons (x 0) (Fin.tail x)) y * F y)
        (hdensity.mul hF)]
    calc
      _ = ∫⁻ s, (∫⁻ ys, k (s + c) ys) ∂expMeasure 1 := by
        apply lintegral_congr
        intro s
        simp only [fifoGapRun_cons]
        unfold k
        rw [← fifoLag_update]
        exact ih _ _ _ (hF.comp (measurable_fifoFinCons.comp
          (measurable_const.prodMk measurable_id)))
      _ = ∫⁻ s, exponentialDensity 1 s * (∫⁻ ys, k (s + c) ys) :=
        lintegral_withDensity_eq_lintegral_mul volume
          (exponentialDensity_measurable 1) hk'
      _ = ∫⁻ y, exponentialDensity 1 (y - c) * (∫⁻ ys, k y ys) := by
        rw [← lintegral_add_right_eq_self (fun y : ℝ =>
          exponentialDensity 1 (y - c) * (∫⁻ ys, k y ys)) c]
        exact lintegral_congr fun s => by rw [add_sub_cancel_right]
      _ = _ := by
        apply lintegral_congr
        intro y
        have hsection (z : ℝ) : Measurable (k z) := by
          change Measurable ((fun p : ℝ × (Fin n → ℝ) => k p.1 p.2) ∘ (fun y => (z, y)))
          exact hk.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_const_mul _ (hsection _)]
        exact lintegral_congr fun ys => by simp only [fifoGapDensity_cons, k, c, mul_assoc]

theorem exponentialDensity_eq_of_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    exponentialDensity a x = ENNReal.ofReal (a * Real.exp (-a * x)) := by
  rw [exponentialDensity, unitExponentialPdf, indicator_of_mem
    (show a * x ∈ Ioi 0 from mul_pos ha hx)]
  ring_nf

theorem exponentialVectorDensity_eq_of_pos {n : ℕ} {a : ℝ} (ha : 0 < a)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    exponentialVectorDensity a x =
      ENNReal.ofReal (Real.exp ((n : ℝ) * Real.log a - a * ∑ i, x i)) := by
  calc
    _ = ∏ i, ENNReal.ofReal (a * Real.exp (-a * x i)) := by
      simp [exponentialVectorDensity, exponentialDensity_eq_of_pos ha (hx _)]
    _ = ENNReal.ofReal (∏ i, a * Real.exp (-a * x i)) :=
      (ENNReal.ofReal_prod_of_nonneg fun _ _ => (mul_pos ha (Real.exp_pos _)).le).symm
    _ = _ := by
      congr 1
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← Real.exp_log ha, ← Real.exp_nat_mul,
        ← Real.exp_add, Real.log_exp]
      ring_nf

theorem exponentialVectorDensity_run_pos {n : ℕ} {a : ℝ} (ha : 0 < a)
    {t : ℝ} {x s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    exponentialVectorDensity a (fifoGapRun n t x s).1 ≠ 0 := by
  rw [exponentialVectorDensity_eq_of_pos ha (fifoGapRun_pos n t x s hs)]
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem exponentialVectorDensity_ne_top {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    exponentialVectorDensity a x ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem sum_le_sum_fifoGapRun_zero (n : ℕ) (x s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∑ i, x i ≤ ∑ i, (fifoGapRun n 0 x s).1 i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← lastDeparture_fifoGapRun_zero]
    have hn : 0 < n + 1 := Nat.succ_pos n
    rw [lastDeparture, dite_eq_left hn]
    let j : Fin (n + 1) := ⟨n, Nat.lt_succ_self _⟩
    have hj : j.succ = Fin.last (n + 1) := rfl
    have he : gapEpochs x j = ∑ i, x i := by
      rw [gapEpochs, hj, partialSum_last_eq_sum]
    have h := le_lindleyDepartures (gapEpochs x) s j
    change _ ≤ lindleyDepartures (n+1) (gapEpochs x) s j
    linarith [hs j]

/-- Bounds on the service sum and arrival sum imply a pointwise likelihood
threshold, using only that the last departure follows the last arrival. -/
theorem fifoGapDensity_ge_threshold {n : ℕ} {a γ δ : ℝ} (ha : 0 < a)
    (hγ : γ ≤ -Real.log a - 2 * δ) {x s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    (hService : ∑ i, s i ≤ (1 + δ) * n) (hArrival : (1 - δ) * n ≤ a * ∑ i, x i) :
    ENNReal.ofReal (Real.exp ((n : ℝ) * γ)) *
        exponentialVectorDensity a (fifoGapRun n 0 x s).1 ≤
      fifoGapDensity 0 x (fifoGapRun n 0 x s).1 := by
  rw [fifoGapDensity_run, exponentialVectorDensity_eq_of_pos zero_lt_one hs,
    exponentialVectorDensity_eq_of_pos ha (fifoGapRun_pos n 0 x s hs),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [Real.log_one, mul_zero, one_mul]
  have hDep := mul_le_mul_of_nonneg_left (sum_le_sum_fifoGapRun_zero n x s fun i => (hs i).le) ha.le
  have hProduct := mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  linarith

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
