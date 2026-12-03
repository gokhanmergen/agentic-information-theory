import InfoTheory.Solutions.TimingChannelGeneralQueueSupport.ExponentialDeparture
import Mathlib.MeasureTheory.Constructions.Pi

open scoped ENNReal BigOperators

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory Set Function

/-- Exponential law, normalized for positive rates. -/
noncomputable def expMeasure (a : ℝ) : Measure ℝ :=
  volume.withDensity (exponentialDensity a)

theorem expMeasure_isProbabilityMeasure (a : ℝ) (ha : 0 < a) :
    IsProbabilityMeasure (expMeasure a) := by
  constructor
  rw [expMeasure, withDensity_apply _ MeasurableSet.univ]
  simpa using exponentialDensity_lintegral a ha

/-- Independent exponential coordinates at common rate `a`. -/
noncomputable def expVectorMeasure (a : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => expMeasure a)

theorem expVectorMeasure_isProbabilityMeasure (a : ℝ) (ha : 0 < a) (n : ℕ) :
    IsProbabilityMeasure (expVectorMeasure a n) := by
  let hp := expMeasure_isProbabilityMeasure a ha
  unfold expVectorMeasure
  infer_instance

theorem expMeasure_ae_pos (a : ℝ) (ha : 0 < a) : ∀ᵐ x ∂expMeasure a, 0 < x := by
  rw [ae_iff]
  have hzero (x : ℝ) (hx : x ∈ {x : ℝ | ¬ 0 < x}) : exponentialDensity a x = 0 := by
    unfold exponentialDensity unitExponentialPdf
    rw [indicator_of_notMem (show a * x ∉ Ioi 0 from not_lt.mpr
      (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hx))), mul_zero, ENNReal.ofReal_zero]
  have hs : MeasurableSet {x : ℝ | ¬ 0 < x} :=
    (measurableSet_Ioi (a := (0 : ℝ))).compl
  rw [expMeasure, withDensity_apply _ hs]
  calc
    _ = ∫⁻ x in {x : ℝ | ¬ 0 < x}, (0 : ℝ≥0∞) :=
      setLIntegral_congr_fun hs hzero
    _ = 0 := lintegral_zero

theorem expVectorMeasure_ae_pos (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∀ᵐ x ∂expVectorMeasure a n, ∀ i, 0 < x i := by
  let hp := expMeasure_isProbabilityMeasure a ha
  rw [Filter.eventually_all]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => expMeasure a) i).quasiMeasurePreserving.ae
    (expMeasure_ae_pos a ha)

/-- Departure gaps and final lag for given FIFO interarrival gaps and service
times. A positive initial lag gives the phantom queue. -/
noncomputable def fifoGapRun : (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) × ℝ)
  | 0, t, _, _ => (Fin.elim0, t)
  | n + 1, t, x, s =>
      let y := s 0 + max (x 0 - t) 0
      let u := s 0 + max (t - x 0) 0
      let tail := fifoGapRun n u (Fin.tail x) (Fin.tail s)
      (Fin.cons y tail.1, tail.2)

@[simp]
theorem fifoGapRun_cons (n : ℕ) (t x s : ℝ) (xs ss : Fin n → ℝ) :
    fifoGapRun (n + 1) t (Fin.cons x xs) (Fin.cons s ss) =
      (Fin.cons (s + max (x - t) 0) (fifoGapRun n (s + max (t - x) 0) xs ss).1,
        (fifoGapRun n (s + max (t - x) 0) xs ss).2) := by
  simp [fifoGapRun]

@[fun_prop]
theorem measurable_fifoFinCons {n : ℕ} : Measurable (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  · simp only [Fin.cons_succ]
    fun_prop

@[fun_prop]
theorem fifoGapRun_measurable (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => fifoGapRun n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero =>
      change Measurable (fun p : ℝ × (Fin 0 → ℝ) × (Fin 0 → ℝ) => (Fin.elim0, p.1))
      fun_prop
  | succ n ih =>
      let u (p : ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
        p.2.2 0 + max (p.1 - p.2.1 0) 0
      have hu : Measurable u := by unfold u; fun_prop
      let tail (p : ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
        fifoGapRun n (u p) (Fin.tail p.2.1) (Fin.tail p.2.2)
      have ht : Measurable tail := by
        have htails : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
            (Fin.tail (α := fun _ => ℝ) p.2.1, Fin.tail (α := fun _ => ℝ) p.2.2)) := by
          refine (Measurable.of_eval (fun _ => ?_)).prodMk
            (Measurable.of_eval (fun _ => ?_))
          all_goals
            simp only [Fin.tail]
            fun_prop
        exact ih.comp (hu.prodMk htails)
      change Measurable (fun p =>
        (Fin.cons (α := fun _ => ℝ) (p.2.2 0 + max (p.2.1 0 - p.1) 0) (tail p).1, (tail p).2))
      exact (measurable_fifoFinCons.comp ((by fun_prop :
        Measurable fun p : ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
          p.2.2 0 + max (p.2.1 0 - p.1) 0).prodMk ht.fst)).prodMk ht.snd

/-- Split an independent exponential vector into its head and tail. -/
theorem expVectorMeasure_lintegral_cons (a : ℝ) (ha : 0 < a) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂expVectorMeasure a (n + 1)) =
      ∫⁻ x, ∫⁻ xs, F (Fin.cons x xs) ∂expVectorMeasure a n ∂expMeasure a := by
  let hp := expMeasure_isProbabilityMeasure a ha
  let hv := expVectorMeasure_isProbabilityMeasure a ha n
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have he : MeasurePreserving e ((expMeasure a).prod (expVectorMeasure a n))
      (expVectorMeasure a (n + 1)) := (measurePreserving_piFinSuccAbove (fun _ => expMeasure a) 0).symm
  rw [← he.lintegral_comp_emb e.measurableEmbedding]
  have hcomp : Measurable (fun z : ℝ × (Fin n → ℝ) => F (e z)) := hF.comp e.measurable
  rw [lintegral_prod _ hcomp.aemeasurable]
  simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private theorem lintegral_expMeasure (a : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x, F x ∂expMeasure a) = ∫⁻ x, exponentialDensity a x * F x := by
  unfold expMeasure
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable volume (exponentialDensity_measurable a)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F

@[local fun_prop]
private theorem measurable_lintegral_parameter {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure B} [SFinite μ] {F : A → B → ℝ≥0∞}
    (hF : Measurable (fun p : A × B => F p.1 p.2)) :
    Measurable (fun a => ∫⁻ b, F a b ∂μ) :=
  hF.lintegral_prod_right' (ν := μ)

private theorem exponentialDeparture_update_measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (uncurry F)) :
    (∫⁻ x, ∫⁻ t, ∫⁻ s, F (s + max (x - t) 0) (s + max (t - x) 0)
      ∂expMeasure 1 ∂expMeasure b ∂expMeasure a) =
      ∫⁻ y, ∫⁻ u, F y u ∂expMeasure b ∂expMeasure a := by
  simp_rw [lintegral_expMeasure]
  simp_rw [← lintegral_const_mul' (exponentialDensity a _) _ ENNReal.ofReal_ne_top]
  simpa only [mul_assoc] using exponentialDeparture_update ha hb hsum F hF

private theorem exponentialDeparture_update_swapped {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (uncurry F)) :
    (∫⁻ t, ∫⁻ x, ∫⁻ s, F (s + max (x - t) 0) (s + max (t - x) 0)
      ∂expMeasure 1 ∂expMeasure a ∂expMeasure b) =
      ∫⁻ y, ∫⁻ u, F y u ∂expMeasure b ∂expMeasure a := by
  let hA := expMeasure_isProbabilityMeasure a ha
  let hB := expMeasure_isProbabilityMeasure b hb
  let hOne := expMeasure_isProbabilityMeasure 1 zero_lt_one
  have h : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      F (p.2 + max (p.1.2 - p.1.1) 0) (p.2 + max (p.1.1 - p.1.2) 0)) :=
    hF.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ =>
      (p.2 + max (p.1.2 - p.1.1) 0, p.2 + max (p.1.1 - p.1.2) 0))
  have hm : Measurable (uncurry fun t x => ∫⁻ s,
      F (s + max (x - t) 0) (s + max (t - x) 0) ∂expMeasure 1) :=
    h.lintegral_prod_right' (ν := expMeasure 1)
  exact (lintegral_lintegral_swap hm.aemeasurable).trans
    (exponentialDeparture_update_measure ha hb hsum F hF)

private theorem exponentialDeparture_conditioned_gap_measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x, ∫⁻ t, if t < x then G (x - t) else 0 ∂expMeasure b ∂expMeasure a) =
      ENNReal.ofReal b * ∫⁻ d, G d ∂expMeasure a := by
  simp_rw [lintegral_expMeasure]
  have h (x : ℝ) :
      (∫⁻ t, exponentialDensity b t * (if t < x then G (x - t) else 0)) =
      ∫⁻ t, if t < x then exponentialDensity b t * G (x - t) else 0 := by
    simp only [mul_ite, mul_zero]
  simp_rw [h, ← lintegral_const_mul' (exponentialDensity a _) _ ENNReal.ofReal_ne_top]
  simpa only [mul_ite, mul_zero, mul_assoc] using exponentialDeparture_conditioned_gap ha hb hsum G hG

private theorem expVector_pair_lintegral_cons (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ≥0∞)
    (hF : Measurable (uncurry F)) :
    (∫⁻ x, ∫⁻ s, F x s ∂expVectorMeasure r (n + 1) ∂expVectorMeasure a (n + 1)) =
      ∫⁻ x, ∫⁻ s, ∫⁻ xs, ∫⁻ ss, F (Fin.cons x xs) (Fin.cons s ss)
        ∂expVectorMeasure r n ∂expVectorMeasure a n ∂expMeasure r ∂expMeasure a := by
  let hR := expMeasure_isProbabilityMeasure r hr
  let hRtail := expVectorMeasure_isProbabilityMeasure r hr n
  let hRfull := expVectorMeasure_isProbabilityMeasure r hr (n + 1)
  let hAtail := expVectorMeasure_isProbabilityMeasure a ha n
  have hFx (x : Fin (n + 1) → ℝ) : Measurable (F x) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hMean : Measurable (fun x => ∫⁻ s, F x s ∂expVectorMeasure r (n + 1)) :=
    hF.lintegral_prod_right' (ν := expVectorMeasure r (n + 1))
  rw [expVectorMeasure_lintegral_cons a ha n _ hMean]
  simp_rw [expVectorMeasure_lintegral_cons r hr n _ (hFx _)]
  apply lintegral_congr
  intro x
  apply lintegral_lintegral_swap
  have hM : Measurable (fun p : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
      F (Fin.cons (α := fun _ => ℝ) x p.1.1) (Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) :=
    hF.comp ((measurable_fifoFinCons.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (measurable_fifoFinCons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact (hM.lintegral_prod_right' (ν := expVectorMeasure r n)).aemeasurable

set_option maxHeartbeats 1000000 in
/-- The phantom queue has independent exponential departure gaps and an
independent exponential final lag, for every finite block length. -/
theorem fifoGapRun_phantom_lintegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (n : ℕ) (F : (Fin n → ℝ) → ℝ → ℝ≥0∞)
    (hF : Measurable (uncurry F)) :
    (∫⁻ t, ∫⁻ x, ∫⁻ s, F (fifoGapRun n t x s).1 (fifoGapRun n t x s).2
      ∂expVectorMeasure 1 n ∂expVectorMeasure a n ∂expMeasure b) =
      ∫⁻ y, ∫⁻ u, F y u ∂expMeasure b ∂expVectorMeasure a n := by
  let hA := expMeasure_isProbabilityMeasure a ha
  let hB := expMeasure_isProbabilityMeasure b hb
  let hOne := expMeasure_isProbabilityMeasure 1 zero_lt_one
  induction n with
  | zero =>
      let hSzero := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one 0
      let hAzero := expVectorMeasure_isProbabilityMeasure a ha 0
      have h (x : Fin 0 → ℝ) : x = Fin.elim0 := Subsingleton.elim _ _
      simp_rw [fifoGapRun, lintegral_const, measure_univ, mul_one, h]
      rw [lintegral_const, measure_univ, mul_one]
  | succ n ih =>
      let hAtail := expVectorMeasure_isProbabilityMeasure a ha n
      let hStail := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one n
      let H (y u : ℝ) := ∫⁻ xs, ∫⁻ ss,
        F (Fin.cons (α := fun _ => ℝ) y (fifoGapRun n u xs ss).1) (fifoGapRun n u xs ss).2
          ∂expVectorMeasure 1 n ∂expVectorMeasure a n
      have hH : Measurable (uncurry H) := by
        unfold H uncurry
        apply measurable_lintegral_parameter
        apply measurable_lintegral_parameter
        have hRun : Measurable (fun p : ((ℝ × ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
            fifoGapRun n p.1.1.2 p.1.2 p.2) :=
          (fifoGapRun_measurable n).comp (by fun_prop : Measurable
            fun p : ((ℝ × ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) => (p.1.1.2, p.1.2, p.2))
        exact hF.comp ((measurable_fifoFinCons.comp
          ((by fun_prop : Measurable (fun p : ((ℝ × ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
            p.1.1.1)).prodMk hRun.fst)).prodMk hRun.snd)
      have hJoint (t : ℝ) : Measurable (uncurry fun x s =>
          F (fifoGapRun (n + 1) t x s).1 (fifoGapRun (n + 1) t x s).2) :=
        hF.comp ((fifoGapRun_measurable (n + 1)).comp (measurable_const.prodMk measurable_id))
      simp_rw [expVector_pair_lintegral_cons a 1 ha zero_lt_one n _ (hJoint _), fifoGapRun_cons]
      change (∫⁻ t, ∫⁻ x, ∫⁻ s, H (s + max (x - t) 0) (s + max (t - x) 0)
        ∂expMeasure 1 ∂expMeasure a ∂expMeasure b) = _
      rw [exponentialDeparture_update_swapped ha hb hsum H hH]
      have hReduce (y : ℝ) : (∫⁻ u, H y u ∂expMeasure b) =
          ∫⁻ ys, ∫⁻ u, F (Fin.cons y ys) u ∂expMeasure b ∂expVectorMeasure a n := by
        exact ih (fun ys u => F (Fin.cons y ys) u) (hF.comp
          ((measurable_fifoFinCons.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
      simp_rw [hReduce]
      have hY : Measurable (fun ys : Fin (n + 1) → ℝ => ∫⁻ u, F ys u ∂expMeasure b) :=
        hF.lintegral_prod_right' (ν := expMeasure b)
      exact (expVectorMeasure_lintegral_cons a ha n _ hY).symm

set_option maxHeartbeats 1000000 in
/-- Multiplying the empty-queue kernel by the probability of the conditioning
event makes it dominated by the independent departure-gap kernel. -/
theorem fifoGapRun_empty_mul_lintegral_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (n : ℕ) (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ENNReal.ofReal b * (∫⁻ x, ∫⁻ s, F (fifoGapRun n 0 x s).1
      ∂expVectorMeasure 1 n ∂expVectorMeasure a n) ≤
      ∫⁻ y, F y ∂expVectorMeasure a n := by
  let hA := expMeasure_isProbabilityMeasure a ha
  let hB := expMeasure_isProbabilityMeasure b hb
  let hOne := expMeasure_isProbabilityMeasure 1 zero_lt_one
  cases n with
  | zero =>
      let hSzero := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one 0
      let hAzero := expVectorMeasure_isProbabilityMeasure a ha 0
      have h (x : Fin 0 → ℝ) : x = Fin.elim0 := Subsingleton.elim _ _
      simp_rw [fifoGapRun, lintegral_const, measure_univ, mul_one, h]
      rw [lintegral_const, measure_univ, mul_one]
      calc
        _ ≤ 1 * F Fin.elim0 := mul_le_mul' (ENNReal.ofReal_le_one.mpr (by linarith)) le_rfl
        _ = _ := one_mul _
  | succ n =>
      let hAtail := expVectorMeasure_isProbabilityMeasure a ha n
      let hStail := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one n
      let H (d : ℝ) := ∫⁻ s, ∫⁻ xs, ∫⁻ ss,
        F (Fin.cons (α := fun _ => ℝ) (s + d) (fifoGapRun n s xs ss).1)
        ∂expVectorMeasure 1 n ∂expVectorMeasure a n ∂expMeasure 1
      have hH : Measurable H := by
        unfold H
        apply measurable_lintegral_parameter
        apply measurable_lintegral_parameter
        apply measurable_lintegral_parameter
        have hR : Measurable (fun p : ((ℝ × ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
            fifoGapRun n p.1.1.2 p.1.2 p.2) :=
          (fifoGapRun_measurable n).comp (by fun_prop : Measurable
            fun p : ((ℝ × ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) => (p.1.1.2, p.1.2, p.2))
        exact hF.comp (measurable_fifoFinCons.comp ((by fun_prop :
          Measurable fun p : ((ℝ × ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) => p.1.1.2 + p.1.1.1).prodMk hR.fst))
      have hJoint (t : ℝ) : Measurable (uncurry fun x s => F (fifoGapRun (n + 1) t x s).1) :=
        hF.comp (((fifoGapRun_measurable (n + 1)).comp (measurable_const.prodMk measurable_id)).fst)
      have hSplit (t : ℝ) :
          (∫⁻ x, ∫⁻ s, F (fifoGapRun (n + 1) t x s).1
              ∂expVectorMeasure 1 (n + 1) ∂expVectorMeasure a (n + 1)) =
          ∫⁻ x, ∫⁻ s, ∫⁻ xs, ∫⁻ ss, F (fifoGapRun (n + 1) t (Fin.cons x xs) (Fin.cons s ss)).1
            ∂expVectorMeasure 1 n ∂expVectorMeasure a n ∂expMeasure 1 ∂expMeasure a :=
        expVector_pair_lintegral_cons a 1 ha zero_lt_one n _ (hJoint t)
      have hEmpty :
          (∫⁻ x, ∫⁻ s, F (fifoGapRun (n + 1) 0 x s).1
              ∂expVectorMeasure 1 (n + 1) ∂expVectorMeasure a (n + 1)) =
            ∫⁻ x, H x ∂expMeasure a := by
        rw [hSplit]
        apply lintegral_congr_ae
        filter_upwards [expMeasure_ae_pos a ha] with x hx
        simp [H, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
      have hCond : Measurable (uncurry fun x t => if t < x then H (x - t) else 0) :=
        Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          (hH.comp (by fun_prop)) measurable_const
      rw [hEmpty, ← exponentialDeparture_conditioned_gap_measure ha hb hsum H hH,
        lintegral_lintegral_swap hCond.aemeasurable]
      calc
        _ ≤ ∫⁻ t, ∫⁻ x, ∫⁻ s, F (fifoGapRun (n + 1) t x s).1
              ∂expVectorMeasure 1 (n + 1) ∂expVectorMeasure a (n + 1) ∂expMeasure b := by
          apply lintegral_mono
          intro t
          simp only
          rw [hSplit]
          apply lintegral_mono
          intro x
          by_cases hx : t < x
          · simp only [ite_eq_left hx, H, fifoGapRun_cons]
            simp only [max_eq_left (sub_nonneg.mpr hx.le), max_eq_right (sub_nonpos.mpr hx.le), add_zero]
            exact le_rfl
          · simp [hx]
        _ = _ := by
          have he := fifoGapRun_phantom_lintegral ha hb hsum (n + 1) (fun ys _ => F ys)
            (hF.comp measurable_fst)
          simpa [lintegral_const, measure_univ] using he

/-- The empty-start departure-gap law is dominated by independent exponential
gaps at the input rate, with the uniform likelihood factor `1 / b`. -/
theorem fifoGapRun_empty_lintegral_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (n : ℕ) (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, ∫⁻ s, F (fifoGapRun n 0 x s).1 ∂expVectorMeasure 1 n ∂expVectorMeasure a n) ≤
      (ENNReal.ofReal b)⁻¹ * ∫⁻ y, F y ∂expVectorMeasure a n := by
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
  have h := mul_le_mul' (le_rfl : (ENNReal.ofReal b)⁻¹ ≤ (ENNReal.ofReal b)⁻¹)
    (fifoGapRun_empty_mul_lintegral_le ha hb hsum n F hF)
  rwa [← mul_assoc, ENNReal.inv_mul_cancel hb0 ENNReal.ofReal_ne_top, one_mul] at h

/-- The first moment of an exponential waiting time. -/
theorem expMeasure_lintegral_ofReal (a : ℝ) (ha : 0 < a) :
    (∫⁻ x, ENNReal.ofReal x ∂expMeasure a) = ENNReal.ofReal (1 / a) := by
  let m (x : ℝ) := x * unitExponentialPdf x
  have hm : ∫ x, m x = 1 := unitExponentialService.mean_eq
  have hmi : Integrable m volume := by
    by_contra hi
    rw [integral_undef hi] at hm
    norm_num at hm
  rw [lintegral_expMeasure a]
  have hEq (x : ℝ) :
      exponentialDensity a x * ENNReal.ofReal x = ENNReal.ofReal (m (a * x)) := by
    have hnon : 0 ≤ a * unitExponentialPdf (a * x) :=
      mul_nonneg ha.le (unitExponentialService.nonneg _)
    rw [exponentialDensity, ← ENNReal.ofReal_mul hnon]
    congr 1
    unfold m
    ring
  simp_rw [hEq]
  have hn (x : ℝ) : 0 ≤ m (a * x) := by
    unfold m
    by_cases hx : 0 ≤ a * x
    · exact mul_nonneg hx (unitExponentialService.nonneg _)
    · have hzero : unitExponentialPdf (a * x) = 0 := unitExponentialService.pos_support _ (le_of_not_ge hx)
      rw [hzero, mul_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal (hmi.comp_mul_left' ha.ne')
    (Filter.Eventually.of_forall hn), Measure.integral_comp_mul_left, hm, smul_eq_mul,
    abs_of_pos (inv_pos.mpr ha), mul_one, one_div]

/-- Expected sum of independent exponential coordinates. -/
theorem expVectorMeasure_lintegral_sum (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (∑ i, x i) ∂expVectorMeasure a n) = ENNReal.ofReal ((n : ℝ) / a) := by
  let hp := expMeasure_isProbabilityMeasure a ha
  have hEq : (fun x : Fin n → ℝ => ENNReal.ofReal (∑ i, x i)) =ᵐ[expVectorMeasure a n]
      fun x => ∑ i, ENNReal.ofReal (x i) := by
    filter_upwards [expVectorMeasure_ae_pos a ha n] with x hx
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => (hx i).le)
  rw [lintegral_congr_ae hEq]
  have hEval (i : Fin n) : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (x i)) := by fun_prop
  rw [lintegral_finsetSum _ (fun i _ => hEval i)]
  have hCoord (i : Fin n) :
      (∫⁻ x, ENNReal.ofReal (x i) ∂expVectorMeasure a n) = ENNReal.ofReal (1 / a) := by
    have h := measurePreserving_eval (fun _ : Fin n => expMeasure a) i
    change MeasurePreserving (fun x : Fin n → ℝ => x i) (expVectorMeasure a n) (expMeasure a) at h
    rw [← expMeasure_lintegral_ofReal a ha, ← h.map_eq, lintegral_map (by fun_prop) h.measurable]
  simp_rw [hCoord, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => one_div_nonneg.mpr ha.le)]
  simp [div_eq_mul_inv]

/-- Final FIFO lag is monotone in the initial lag under a common input trace. -/
theorem fifoGapRun_lag_mono (n : ℕ) (x s : Fin n → ℝ) {t u : ℝ} (htu : t ≤ u) :
    (fifoGapRun n t x s).2 ≤ (fifoGapRun n u x s).2 := by
  induction n generalizing t u with
  | zero => exact htu
  | succ n ih =>
      simp only [fifoGapRun]
      exact ih (Fin.tail x) (Fin.tail s) (add_le_add le_rfl (max_le_max (sub_le_sub_right htu _) le_rfl))

/-- Packet conservation: elapsed time is elapsed arrival time plus the
change in the lag, even for arbitrary signed deterministic traces. -/
theorem fifoGapRun_sum_eq (n : ℕ) (t : ℝ) (x s : Fin n → ℝ) :
    (∑ i, (fifoGapRun n t x s).1 i) = (∑ i, x i) + (fifoGapRun n t x s).2 - t := by
  induction n generalizing t with
  | zero => simp [fifoGapRun]
  | succ n ih =>
      simp only [Fin.sum_univ_succ, fifoGapRun, Fin.cons_zero, Fin.cons_succ]
      rw [ih (s 0 + max (t - x 0) 0) (Fin.tail x) (Fin.tail s)]
      have h : max (x 0 - t) 0 - max (t - x 0) 0 = x 0 - t := by
        rcases le_total t (x 0) with hx | hx
        · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx), sub_zero]
        · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
          ring
      simp only [Fin.tail]
      linarith

/-- With unit service rate, the empty queue's expected final departure is
at most the mean duration of the phantom block plus its mean initial lag. -/
theorem fifoGapRun_empty_duration_lintegral_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = 1) (n : ℕ) :
    (∫⁻ x, ∫⁻ s, ENNReal.ofReal (∑ i, (fifoGapRun n 0 x s).1 i)
      ∂expVectorMeasure 1 n ∂expVectorMeasure a n) ≤
      ENNReal.ofReal ((n : ℝ) / a + 1 / b) := by
  let hB := expMeasure_isProbabilityMeasure b hb
  let hS := expVectorMeasure_isProbabilityMeasure 1 zero_lt_one n
  let hA := expVectorMeasure_isProbabilityMeasure a ha n
  let F (y : Fin n → ℝ) := ENNReal.ofReal (∑ i, y i)
  have hF : Measurable F := by unfold F; fun_prop
  let E t := ∫⁻ x, ∫⁻ s, F (fifoGapRun n t x s).1
    ∂expVectorMeasure 1 n ∂expVectorMeasure a n
  have hDom (t : ℝ) (ht : 0 ≤ t) : E 0 ≤ ENNReal.ofReal t + E t := by
    change E 0 ≤ ENNReal.ofReal t + ∫⁻ x, ∫⁻ s, F (fifoGapRun n t x s).1
      ∂expVectorMeasure 1 n ∂expVectorMeasure a n
    have hMove (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (G : (Fin n → ℝ) → ℝ≥0∞) :
        (∫⁻ y, ENNReal.ofReal t + G y ∂μ) = ENNReal.ofReal t + ∫⁻ y, G y ∂μ := by
      rw [lintegral_add_left (f := fun _ => ENNReal.ofReal t) measurable_const,
        lintegral_const, measure_univ, mul_one]
    rw [← hMove (expVectorMeasure a n)]
    simp_rw [← hMove (expVectorMeasure 1 n)]
    apply lintegral_mono
    intro x
    apply lintegral_mono
    intro s
    have hLag := fifoGapRun_lag_mono n x s ht
    have hl := fifoGapRun_sum_eq n 0 x s
    have hu := fifoGapRun_sum_eq n t x s
    exact (ENNReal.ofReal_le_ofReal (show _ ≤ t + ∑ i, (fifoGapRun n t x s).1 i by linarith)).trans
      ENNReal.ofReal_add_le
  change E 0 ≤ _
  calc
    E 0 = ∫⁻ _, E 0 ∂expMeasure b := by rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ t, ENNReal.ofReal t + E t ∂expMeasure b := by
      apply lintegral_mono_ae
      filter_upwards [expMeasure_ae_pos b hb] with t ht
      exact hDom t ht.le
    _ = _ := by
      rw [lintegral_add_left (f := ENNReal.ofReal) (by fun_prop), expMeasure_lintegral_ofReal b hb]
      have h := fifoGapRun_phantom_lintegral ha hb hsum n (fun y _ => F y) (hF.comp measurable_fst)
      have hE : (∫⁻ t, E t ∂expMeasure b) = ∫⁻ y, F y ∂expVectorMeasure a n := by
        simpa only [lintegral_const, measure_univ, mul_one] using h
      rw [hE]
      unfold F
      rw [expVectorMeasure_lintegral_sum a ha n, ← ENNReal.ofReal_add
        (one_div_nonneg.mpr hb.le) (div_nonneg (Nat.cast_nonneg n) ha.le), add_comm]

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
