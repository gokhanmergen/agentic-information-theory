import InfoTheory.Known.Certificates.TimingChannelGeneralQueue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

open scoped BigOperators Classical ENNReal

namespace InfoTheory.Solutions.TimingChannelGeneralQueueSupport

open MeasureTheory
open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Known.Certificates.TimingChannelGeneralQueue

/-- An additive service delay is equivalent on each finite trace to
shifting the zero-based arrival and departure epochs by adjacent offsets. -/
theorem lindleyDepartures_indexShift {n : ℕ} (a s : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    lindleyDepartures n (fun j => a j + (j.val : ℝ) * c) (fun j => s j + c) i =
      lindleyDepartures n a s i + ((i.val : ℝ) + 1) * c := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      rw [lindleyDepartures_zero, lindleyDepartures_zero]
      simp
      ring
  | succ k ih =>
      rw [lindleyDepartures_succ _ _ k hk, lindleyDepartures_succ a s k hk, ih (by omega)]
      simp only [Nat.cast_succ]
      rw [max_add_add_right]
      ring

theorem lastDeparture_indexShift (n : ℕ) (a s : Fin n → ℝ) (c : ℝ) :
    lastDeparture n (fun j => a j + (j.val : ℝ) * c) (fun j => s j + c) =
      lastDeparture n a s + (n : ℝ) * c := by
  unfold lastDeparture
  split_ifs with hn
  · rw [lindleyDepartures_indexShift, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  · have hz : n = 0 := by omega
    simp [hz]

/-- The nonnegative prefix maximum of the arrival epochs, computed by a
queue with zero service times. -/
def orderedArrivals {n : ℕ} (a : Fin n → ℝ) : Fin n → ℝ :=
  lindleyDepartures n a fun _ => 0

theorem orderedArrivals_nonnegative {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    0 ≤ orderedArrivals a i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      simp [orderedArrivals, lindleyDepartures_zero]
  | succ k ih =>
      unfold orderedArrivals
      rw [lindleyDepartures_succ a _ k hk, add_zero]
      exact (ih (by omega)).trans (le_max_right _ _)

theorem orderedArrivals_monotone {n : ℕ} (a : Fin n → ℝ) : Monotone (orderedArrivals a) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      exact lindleyDepartures_mono a (fun _ => 0) (fun _ => le_rfl) (i.val) (by omega)

theorem orderedArrivals_le_lindleyDepartures {n : ℕ} (a s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (i : Fin n) : orderedArrivals a i ≤ lindleyDepartures n a s i := by
  unfold orderedArrivals
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      rw [lindleyDepartures_zero, lindleyDepartures_zero]
      exact add_le_add le_rfl (hs ⟨0, hk⟩)
  | succ k ih =>
      rw [lindleyDepartures_succ _ _ k hk, lindleyDepartures_succ a s k hk]
      exact add_le_add (max_le_max le_rfl (ih (by omega))) (hs ⟨k + 1, hk⟩)

/-- Repairing arbitrary real arrival epochs by the nonnegative prefix maximum
does not change departures when service times are nonnegative. -/
theorem lindleyDepartures_orderedArrivals {n : ℕ} (a s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (i : Fin n) :
    lindleyDepartures n (orderedArrivals a) s i = lindleyDepartures n a s i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
      rw [lindleyDepartures_zero, lindleyDepartures_zero]
      simp [orderedArrivals, lindleyDepartures_zero]
  | succ k ih =>
      rw [lindleyDepartures_succ _ _ k hk, lindleyDepartures_succ a s k hk, ih (by omega)]
      have hb := orderedArrivals_le_lindleyDepartures a s hs ⟨k, by omega⟩
      unfold orderedArrivals at *
      rw [lindleyDepartures_succ a _ k hk, add_zero, max_assoc, max_eq_right hb]

/-- A shifted queue can also be run as an unshifted queue with valid emission
epochs by taking the nonnegative prefix maximum after subtracting index offsets. -/
theorem lindleyDepartures_indexUnshift {n : ℕ} (a s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (c : ℝ) (i : Fin n) :
    lindleyDepartures n a (fun j => s j + c) i =
      lindleyDepartures n (orderedArrivals (fun j => a j - (j.val : ℝ) * c)) s i +
        ((i.val : ℝ) + 1) * c := by
  rw [lindleyDepartures_orderedArrivals _ s hs]
  have h := lindleyDepartures_indexShift (fun j => a j - (j.val : ℝ) * c) s c i
  simpa only [sub_add_cancel] using h

/-- Translating a density leaves the frozen differential entropy expression unchanged. -/
private theorem differentialEntropy_shift (p q : ℝ → ℝ) (c : ℝ)
    (h : ∀ x, p (x + c) = q x) :
    (∫ x : ℝ, if p x ≤ 0 then 0 else -p x * Real.log (p x)) =
      ∫ x : ℝ, if q x ≤ 0 then 0 else -q x * Real.log (q x) := by
  calc
    _ = ∫ x : ℝ, if p (x + c) ≤ 0 then 0 else -p (x + c) * Real.log (p (x + c)) :=
      (integral_add_right_eq_self (fun x : ℝ =>
        if p x ≤ 0 then 0 else -p x * Real.log (p x)) c).symm
    _ = _ := by simp only [h]

/-- When the reciprocal packet rates differ by the service delay, the two
frozen feedback capacity expressions agree per packet. -/
theorem queueFeedbackCapacity_perPacket_shift
    (S T : ServiceDensity) (c lam lam₀ : ℝ) (hlam : lam ≠ 0) (hlam₀ : lam₀ ≠ 0)
    (hpdf : ∀ x, S.pdf (x + c) = T.pdf x) (hmean : S.mean = T.mean + c)
    (hrate : 1 / lam = 1 / lam₀ + c) :
    queueFeedbackCapacity S lam / lam = queueFeedbackCapacity T lam₀ / lam₀ := by
  have hbudget : 1 / lam - S.mean = 1 / lam₀ - T.mean := by
    rw [hrate, hmean]
    ring
  have hconv (W : ServiceDensity) (y : ℝ) :
      (∫ w : ℝ, W.pdf w * S.pdf ((y + c) - w)) =
        ∫ w : ℝ, W.pdf w * T.pdf (y - w) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => by
      change W.pdf w * S.pdf ((y + c) - w) = W.pdf w * T.pdf (y - w)
      rw [show (y + c) - w = (y - w) + c by ring, hpdf]
  unfold queueFeedbackCapacity
  simp only [mul_div_cancel_left₀ _ hlam, mul_div_cancel_left₀ _ hlam₀]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, hbudget, differentialEntropy_shift _ _ c hpdf]
  apply exists_congr
  intro W
  have hWS := differentialEntropy_shift
    (fun y => ∫ w : ℝ, W.pdf w * S.pdf (y - w))
    (fun y => ∫ w : ℝ, W.pdf w * T.pdf (y - w)) c (hconv W)
  rw [hWS]

private noncomputable def serviceProduct {n : ℕ} (S : ServiceDensity) (s : Fin n → ℝ) : ℝ :=
  ∏ i, S.pdf (s i)

private theorem serviceProduct_nonneg {n : ℕ} (S : ServiceDensity) (s : Fin n → ℝ) :
    0 ≤ serviceProduct S s := Finset.prod_nonneg fun _ _ => S.nonneg _

private theorem serviceProduct_zero {n : ℕ} (S : ServiceDensity) (s : Fin n → ℝ)
    (hs : ¬ ∀ i, 0 ≤ s i) : serviceProduct S s = 0 := by
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  exact Finset.prod_eq_zero (Finset.mem_univ i) (S.pos_support _ hi.le)

private theorem serviceProduct_integrable (S : ServiceDensity) (n : ℕ) :
    Integrable (serviceProduct (n := n) S) volume :=
  Integrable.fintype_prod fun _ => S.integrable

private theorem serviceProduct_lintegral (S : ServiceDensity) (n : ℕ) :
    (∫⁻ s : Fin n → ℝ, ENNReal.ofReal (serviceProduct S s)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (serviceProduct_integrable S n)
    (Filter.Eventually.of_forall (serviceProduct_nonneg S))]
  unfold serviceProduct
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin n => S.pdf)]
  simp [S.integral_one]

private theorem lastDeparture_nonnegative {n : ℕ} (a s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) : 0 ≤ lastDeparture n a s := by
  unfold lastDeparture
  split_ifs
  · exact (orderedArrivals_nonnegative a _).trans (orderedArrivals_le_lindleyDepartures a s hs _)
  · exact le_rfl

private theorem duration_lintegral_shift {n : ℕ} (S T : ServiceDensity) (c : ℝ)
    (hc : 0 ≤ c) (hpdf : ∀ x, S.pdf (x + c) = T.pdf x)
    (a b : Fin n → ℝ)
    (htrace : ∀ (s : Fin n → ℝ), (∀ i, 0 ≤ s i) → ∀ i,
      lindleyDepartures n a (fun j => s j + c) i =
        lindleyDepartures n b s i + ((i.val : ℝ) + 1) * c) :
    (∫⁻ s : Fin n → ℝ, ENNReal.ofReal (lastDeparture n a s * serviceProduct S s)) =
      (∫⁻ s : Fin n → ℝ, ENNReal.ofReal (lastDeparture n b s * serviceProduct T s)) +
        ENNReal.ofReal ((n : ℝ) * c) := by
  let L (s : Fin n → ℝ) := ENNReal.ofReal (lastDeparture n a s * serviceProduct S s)
  change (∫⁻ s, L s) = _
  rw [← lintegral_add_right_eq_self L (fun _ => c)]
  have hprod (s : Fin n → ℝ) : serviceProduct S (s + fun _ => c) = serviceProduct T s := by
    simp only [serviceProduct, Pi.add_apply, hpdf]
  have hlast (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
      lastDeparture n a (s + fun _ => c) = lastDeparture n b s + (n : ℝ) * c := by
    unfold lastDeparture
    split_ifs with hn
    · have ht := htrace s hs ⟨n - 1, by omega⟩
      rw [show (s + fun _ => c) = (fun j => s j + c) from rfl, ht, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    · have hz : n = 0 := by omega
      simp [hz]
  have heq (s : Fin n → ℝ) :
      L (s + fun _ => c) =
        ENNReal.ofReal (lastDeparture n b s * serviceProduct T s) +
          ENNReal.ofReal ((n : ℝ) * c) * ENNReal.ofReal (serviceProduct T s) := by
    change ENNReal.ofReal
      (lastDeparture n a (s + fun _ => c) * serviceProduct S (s + fun _ => c)) = _
    rw [hprod s]
    by_cases hs : ∀ i, 0 ≤ s i
    · have hc' : 0 ≤ (n : ℝ) * c := mul_nonneg (Nat.cast_nonneg n) hc
      have hf := serviceProduct_nonneg T s
      rw [hlast s hs, add_mul, ENNReal.ofReal_add
        (mul_nonneg (lastDeparture_nonnegative b s hs) hf) (mul_nonneg hc' hf),
        ENNReal.ofReal_mul hc']
    · simp [serviceProduct_zero T s hs]
  simp_rw [heq]
  have hP := (serviceProduct_integrable T n).aemeasurable.ennreal_ofReal
  have hadd : AEMeasurable
      (fun x : Fin n → ℝ => ENNReal.ofReal ((n : ℝ) * c) * ENNReal.ofReal (serviceProduct T x))
      volume := aemeasurable_const.mul hP
  rw [lintegral_add_right' _ hadd,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, serviceProduct_lintegral, mul_one]

private theorem error_lintegral_shift {n M : ℕ} (S T : ServiceDensity) (c : ℝ)
    (hpdf : ∀ x, S.pdf (x + c) = T.pdf x)
    (a b : Fin n → ℝ) (decS decT : (Fin n → ℝ) → Fin M) (m : Fin M)
    (htrace : ∀ (s : Fin n → ℝ), (∀ i, 0 ≤ s i) → ∀ i,
      lindleyDepartures n a (fun j => s j + c) i =
        lindleyDepartures n b s i + ((i.val : ℝ) + 1) * c)
    (hdec : ∀ d, decS (d + fun i => ((i.val : ℝ) + 1) * c) = decT d) :
    (∫⁻ s : Fin n → ℝ, if decS (lindleyDepartures n a s) ≠ m
      then ENNReal.ofReal (serviceProduct S s) else 0) =
      ∫⁻ s : Fin n → ℝ, if decT (lindleyDepartures n b s) ≠ m
        then ENNReal.ofReal (serviceProduct T s) else 0 := by
  let L (s : Fin n → ℝ) := if decS (lindleyDepartures n a s) ≠ m
    then ENNReal.ofReal (serviceProduct S s) else 0
  change (∫⁻ s, L s) = _
  rw [← lintegral_add_right_eq_self L (fun _ => c)]
  apply lintegral_congr
  intro s
  have hprod : serviceProduct S (s + fun _ => c) = serviceProduct T s := by
    simp only [serviceProduct, Pi.add_apply, hpdf]
  dsimp only [L]
  rw [hprod]
  by_cases hs : ∀ i, 0 ≤ s i
  · have hx : lindleyDepartures n a (s + fun _ => c) =
        lindleyDepartures n b s + fun i => ((i.val : ℝ) + 1) * c :=
      funext (htrace s hs)
    rw [hx, hdec]
  · simp [serviceProduct_zero T s hs]

private def HasCode (S : ServiceDensity) (n M : ℕ) (time ε : ℝ) : Prop :=
  ∃ (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ) → Fin M),
    Measurable dec ∧
    (∀ m : Fin M, ∀ i : Fin n, 0 ≤ enc m i) ∧
    (∀ m : Fin M, ∀ i j : Fin n, i ≤ j → enc m i ≤ enc m j) ∧
    (∑ m : Fin M, ∫⁻ s : Fin n → ℝ, ENNReal.ofReal (lastDeparture n (enc m) s *
        serviceProduct S s)) ≤ ENNReal.ofReal ((M : ℝ) * time) ∧
    ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M, (∫⁻ s : Fin n → ℝ, if dec (lindleyDepartures n (enc m) s) ≠ m
        then ENNReal.ofReal (serviceProduct S s) else 0).toReal ≤ ε

private theorem hasCode_shift (S T : ServiceDensity) (c : ℝ) (hc : 0 ≤ c)
    (hpdf : ∀ x, S.pdf (x + c) = T.pdf x)
    (n M : ℕ) (time ε : ℝ) (htime : 0 ≤ time) :
    HasCode S n M (time + (n : ℝ) * c) ε ↔ HasCode T n M time ε := by
  let δ : Fin n → ℝ := fun i => ((i.val : ℝ) + 1) * c
  have hnc : 0 ≤ (n : ℝ) * c := mul_nonneg (Nat.cast_nonneg n) hc
  have hdeadline : ENNReal.ofReal ((M : ℝ) * (time + (n : ℝ) * c)) =
      ENNReal.ofReal ((M : ℝ) * time) +
        (M : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) * c) := by
    have hm : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
    simp only [mul_add, ENNReal.ofReal_add (mul_nonneg hm htime) (mul_nonneg hm hnc),
      ENNReal.ofReal_mul hm, ENNReal.ofReal_natCast]
  have hfinite : (M : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ) * c) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) ENNReal.ofReal_ne_top
  constructor
  · rintro ⟨a, dec, hdec, _, _, htimeS, herrS⟩
    let b (m : Fin M) := orderedArrivals (fun i => a m i - (i.val : ℝ) * c)
    have htrace (m : Fin M) := fun s hs => lindleyDepartures_indexUnshift (a m) s hs c
    let dec' (d : Fin n → ℝ) := dec (d + δ)
    refine ⟨b, dec', hdec.comp (by fun_prop), fun m => orderedArrivals_nonnegative _,
      fun m i j hij => orderedArrivals_monotone _ hij, ?_, ?_⟩
    · simp_rw [duration_lintegral_shift S T c hc hpdf _ _ (htrace _)] at htimeS
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hdeadline] at htimeS
      exact ENNReal.le_of_add_le_add_right hfinite htimeS
    · simpa only [error_lintegral_shift S T c hpdf _ _ dec dec' _ (htrace _) (fun _ => rfl)]
        using herrS
  · rintro ⟨b, dec, hdec, hb, hbmono, htimeT, herrT⟩
    let a (m : Fin M) (i : Fin n) := b m i + (i.val : ℝ) * c
    have htrace (m : Fin M) (s : Fin n → ℝ) (_hs : ∀ i, 0 ≤ s i) (i : Fin n) :
        lindleyDepartures n (a m) (fun j => s j + c) i =
          lindleyDepartures n (b m) s i + δ i :=
      lindleyDepartures_indexShift (b m) s c i
    let dec' (d : Fin n → ℝ) := dec (d - δ)
    have hdec' (d : Fin n → ℝ) : dec' (d + δ) = dec d := by
      simp [dec']
    refine ⟨a, dec', hdec.comp (by fun_prop), fun m i =>
      add_nonneg (hb m i) (mul_nonneg (Nat.cast_nonneg _) hc), fun m i j hij =>
      add_le_add (hbmono m i j hij) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hc),
      ?_, ?_⟩
    · have hd (m : Fin M) := duration_lintegral_shift S T c hc hpdf
        (a m) (b m) (htrace m)
      simp_rw [hd]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hdeadline]
      exact add_le_add htimeT le_rfl
    · have he (m : Fin M) := error_lintegral_shift S T c hpdf
        (a m) (b m) dec' dec m (htrace m) hdec'
      simp_rw [he]
      exact herrT

private def achievableRates (S : ServiceDensity) (lam : ℝ) : Set ℝ :=
  { R : ℝ | 0 ≤ R ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let M : ℕ := Nat.max 1 (Nat.floor (Real.exp (((n : ℝ) / lam) * R)))
      HasCode S n M ((n : ℝ) / lam) ε }

private def achievablePacketRates (S : ServiceDensity) (lam : ℝ) : Set ℝ :=
  { u : ℝ | 0 ≤ u ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let M : ℕ := Nat.max 1 (Nat.floor (Real.exp ((n : ℝ) * u)))
      HasCode S n M ((n : ℝ) / lam) ε }

private theorem packetRates_image (S : ServiceDensity) (lam : ℝ) (hlam : 0 < lam) :
    (OrderIso.divRight₀ lam hlam : ℝ → ℝ) '' achievableRates S lam =
      achievablePacketRates S lam := by
  ext u
  have hR (n : ℕ) (R : ℝ) : ((n : ℝ) / lam) * R = (n : ℝ) * (R / lam) := by ring
  change (∃ R ∈ achievableRates S lam, R / lam = u) ↔ u ∈ achievablePacketRates S lam
  simp only [achievableRates, achievablePacketRates, Set.mem_ofPred_eq, hR]
  constructor
  · rintro ⟨R, ⟨hRnonneg, hRcode⟩, rfl⟩
    exact ⟨div_nonneg hRnonneg hlam.le, hRcode⟩
  · intro hu
    refine ⟨u * lam, ?_, mul_div_cancel_right₀ u hlam.ne'⟩
    simpa only [mul_div_cancel_right₀ _ hlam.ne'] using
      And.intro (mul_nonneg hu.1 hlam.le) hu.2

private theorem sSup_divRate_image (lam : ℝ) (hlam : 0 < lam) (r : Set ℝ) :
    sSup r / lam = sSup ((OrderIso.divRight₀ lam hlam : ℝ → ℝ) '' r) := by
  let e := OrderIso.divRight₀ lam hlam
  change e (sSup r) = sSup (e '' r)
  rcases r.eq_empty_or_nonempty with rfl | hne
  · simp [e, Real.sSup_empty]
  by_cases hbdd : BddAbove r
  · exact e.map_csSup' hne hbdd
  · have himage : ¬ BddAbove (e '' r) := by
      rintro ⟨u, hu⟩
      refine hbdd ⟨e.symm u, ?_⟩
      intro x hx
      exact e.le_symm_apply.mpr (hu ⟨x, hx, rfl⟩)
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove himage]
    exact zero_div _

/-- Shifting service times by a nonnegative constant preserves the frozen
operational no-feedback capacity per packet after adjusting the packet rate. -/
theorem queueNoFeedbackCapacity_perPacket_shift
    (S T : ServiceDensity) (c lam lam₀ : ℝ) (hc : 0 ≤ c)
    (hlam : 0 < lam) (hlam₀ : 0 < lam₀)
    (hpdf : ∀ x, S.pdf (x + c) = T.pdf x) (hrate : 1 / lam = 1 / lam₀ + c) :
    queueNoFeedbackCapacity S lam / lam = queueNoFeedbackCapacity T lam₀ / lam₀ := by
  change sSup (achievableRates S lam) / lam = sSup (achievableRates T lam₀) / lam₀
  rw [sSup_divRate_image _ hlam, sSup_divRate_image _ hlam₀,
    packetRates_image _ _ hlam, packetRates_image _ _ hlam₀]
  congr 1
  ext u
  have htime (n : ℕ) : (n : ℝ) / lam = (n : ℝ) / lam₀ + (n : ℝ) * c := by
    rw [div_eq_mul_one_div, hrate]
    ring
  have hcode (n M : ℕ) (ε : ℝ) :
      HasCode S n M ((n : ℝ) / lam) ε ↔ HasCode T n M ((n : ℝ) / lam₀) ε := by
    rw [htime]
    exact hasCode_shift S T c hc hpdf n M _ ε (div_nonneg (Nat.cast_nonneg _) hlam₀.le)
  simp only [achievablePacketRates, Set.mem_ofPred_eq, hcode]


/-- Any positive shift of a service density has a zero-density interval of
positive length, which rules out the frozen memoryless predicate. -/
theorem not_isExponential_of_shift (S T : ServiceDensity) (c : ℝ) (hc : 0 < c)
    (hpdf : ∀ x, S.pdf (x + c) = T.pdf x) : ¬ IsExponential S := by
  rintro ⟨μ, hμ, hExp⟩
  have hzero : volume (Set.Ioo 0 c) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hExp)
    intro x hx
    change ¬ (0 < x → S.pdf x = μ * Real.exp (-μ * x))
    intro hf
    have h : S.pdf x = 0 := by
      rw [← sub_add_cancel x c, hpdf, T.pos_support _ (sub_nonpos.mpr hx.2.le)]
    have hp := mul_pos hμ (Real.exp_pos (-μ * x))
    rw [← hf hx.1, h] at hp
    exact (lt_irrefl 0) hp
  rw [Real.volume_Ioo, sub_zero] at hzero
  exact (ENNReal.ofReal_pos.mpr hc).ne' hzero

/-- Any service density for which feedback gives equal rates yields another
equal-rate instance under a positive shift, in the non-exponential class. -/
theorem not_statement_of_shift_equal (S T : ServiceDensity) (c lam lam₀ : ℝ)
    (hc : 0 < c) (hlam : 0 < lam) (hlam₀ : 0 < lam₀) (hlamMean : lam < 1 / S.mean)
    (hpdf : ∀ x, S.pdf (x + c) = T.pdf x) (hmean : S.mean = T.mean + c)
    (hrate : 1 / lam = 1 / lam₀ + c)
    (hequal : queueNoFeedbackCapacity T lam₀ = queueFeedbackCapacity T lam₀) :
    ¬ Statement := by
  intro h
  have hlt := h S (not_isExponential_of_shift S T c hc hpdf) lam hlam hlamMean
  have hNo := queueNoFeedbackCapacity_perPacket_shift S T c lam lam₀ hc.le hlam hlam₀ hpdf hrate
  have hFb := queueFeedbackCapacity_perPacket_shift S T c lam lam₀ hlam.ne' hlam₀.ne' hpdf hmean hrate
  have heq : queueNoFeedbackCapacity S lam / lam = queueFeedbackCapacity S lam / lam :=
    hNo.trans ((congrArg (fun r => r / lam₀) hequal).trans hFb.symm)
  exact (ne_of_lt ((div_lt_div_iff_of_pos_right hlam).mpr hlt)) heq

private theorem integrable_sub_const {f : ℝ → ℝ} (hf : Integrable f volume) (c : ℝ) :
    Integrable (fun x => f (x - c)) volume := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-c)).integrable_comp_emb
    (MeasurableEquiv.addRight (-c)).measurableEmbedding (g := f)
  simp only [sub_eq_add_neg]
  change Integrable (f ∘ fun x => x + -c) volume
  exact h.mpr hf

/-- The service-density structure is closed under nonnegative shifts. -/
noncomputable def shiftedServiceDensity (T : ServiceDensity) (c : ℝ) (hc : 0 ≤ c) :
    ServiceDensity where
  pdf x := T.pdf (x - c)
  nonneg x := T.nonneg (x - c)
  pos_support x hx := T.pos_support _ (by linarith)
  integrable := integrable_sub_const T.integrable c
  integral_one := by
    simp_rw [sub_eq_add_neg, integral_add_right_eq_self, T.integral_one]
  finite_entropy := integrable_sub_const T.finite_entropy c
  mean := T.mean + c
  mean_pos := add_pos_of_pos_of_nonneg T.mean_pos hc
  mean_eq := by
    have hmoment : Integrable (fun x : ℝ => x * T.pdf x) volume := by
      by_contra h
      have he := T.mean_eq
      rw [integral_undef h] at he
      exact T.mean_pos.ne' he.symm
    calc
      (∫ x : ℝ, x * T.pdf (x - c)) =
          ∫ x : ℝ, (x + c) * T.pdf x := by
        rw [← integral_add_right_eq_self (fun x : ℝ => x * T.pdf (x - c)) c]
        simp only [add_sub_cancel_right]
      _ = (∫ x : ℝ, x * T.pdf x) + c * ∫ x : ℝ, T.pdf x := by
        simp_rw [add_mul]
        rw [integral_add hmoment (T.integrable.const_mul c), integral_const_mul]
      _ = T.mean + c := by rw [T.mean_eq, T.integral_one, mul_one]

/-- The frozen strict-gain statement implies strict gain even for exponential
service, by translating the service law. -/
theorem statement_iff_all_strict :
    Statement ↔ ∀ (T : ServiceDensity) (lam₀ : ℝ), 0 < lam₀ → lam₀ < 1 / T.mean →
      queueNoFeedbackCapacity T lam₀ < queueFeedbackCapacity T lam₀ := by
  refine ⟨?_, fun h T _ lam₀ hlam₀ hMean => h T lam₀ hlam₀ hMean⟩
  intro h T lam₀ hlam₀ hlamMean
  let S := shiftedServiceDensity T 1 zero_le_one
  let lam := 1 / (1 / lam₀ + 1)
  have hlamPos : 0 < 1 / lam₀ + 1 := by positivity
  have hlam : 0 < lam := one_div_pos.mpr hlamPos
  have hmean : S.mean = T.mean + 1 := rfl
  have hpdf (x : ℝ) : S.pdf (x + 1) = T.pdf x := by
    change T.pdf (x + 1 - 1) = T.pdf x
    rw [add_sub_cancel_right]
  have hrate : 1 / lam = 1 / lam₀ + 1 := by simp [lam]
  have hsubcritical : lam < 1 / S.mean := by
    have hbase : T.mean < 1 / lam₀ := by
      simpa using one_div_lt_one_div_of_lt hlam₀ hlamMean
    rw [hmean]
    exact one_div_lt_one_div_of_lt (by linarith [T.mean_pos]) (by linarith)
  have hlt := h S (not_isExponential_of_shift S T 1 zero_lt_one hpdf) lam hlam hsubcritical
  apply (div_lt_div_iff_of_pos_right hlam₀).mp
  rw [← queueNoFeedbackCapacity_perPacket_shift S T 1 lam lam₀ zero_le_one hlam hlam₀ hpdf hrate,
    ← queueFeedbackCapacity_perPacket_shift S T 1 lam lam₀ hlam.ne' hlam₀.ne' hpdf hmean hrate]
  exact (div_lt_div_iff_of_pos_right hlam).mpr hlt

/-- An equal-capacity base instance at any subcritical rate would disprove
the frozen strict-gain statement. -/
theorem not_statement_of_equal (T : ServiceDensity) (lam₀ : ℝ)
    (hlam₀ : 0 < lam₀) (hlamMean : lam₀ < 1 / T.mean)
    (hequal : queueNoFeedbackCapacity T lam₀ = queueFeedbackCapacity T lam₀) :
    ¬ Statement :=
  fun h => (ne_of_lt (statement_iff_all_strict.mp h T lam₀ hlam₀ hlamMean)) hequal

end InfoTheory.Solutions.TimingChannelGeneralQueueSupport
