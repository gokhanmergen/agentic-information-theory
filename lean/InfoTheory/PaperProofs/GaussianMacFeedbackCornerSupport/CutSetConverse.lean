import InfoTheory.Bridge.GaussianConverse
import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.CornerAlgebra
import InfoTheory.Problems.GaussianMacFeedbackLinearOptimality

/-! The fixed-predictor cut converse by a strictly causal change of output coordinates. -/

open MeasureTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.GaussianMacFeedbackLinearOptimality

noncomputable section

variable {K n : ℕ} {M : Fin K → ℕ}

abbrev CutMessage (M : Fin K → ℕ) (S : Finset (Fin K)) :=
  (j : S) → Fin (M j)

abbrev SideMessage (M : Fin K → ℕ) (S : Finset (Fin K)) :=
  (j : {j : Fin K // j ∉ S}) → Fin (M j)

def combine {S : Finset (Fin K)} (a : CutMessage M S) (c : SideMessage M S) :
    (j : Fin K) → Fin (M j) := fun j => if h : j ∈ S then a ⟨j, h⟩ else c ⟨j, h⟩

def weightedInput (C : MacFeedbackCode K n M) (u : Fin K → ℝ)
    (m : (j : Fin K) → Fin (M j)) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, u j * C.input j m z i

def sideDrift (C : MacFeedbackCode K n M) (S : Finset (Fin K)) (u : Fin K → ℝ)
    (c : SideMessage M S) (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin K, if h : j ∈ S then 0 else (1-u j)*C.enc j i (c ⟨j,h⟩) y

theorem sideDrift_causal (C : MacFeedbackCode K n M) (S : Finset (Fin K)) (u : Fin K → ℝ)
    (c : SideMessage M S) : IsStrictlyCausal (sideDrift C S u c) := by
  intro i y y' hy
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ S
  · simp [sideDrift, h]
  · simp [sideDrift, h, C.causal j i (c ⟨j,h⟩) y y' hy]

theorem sideDrift_measurable (C : MacFeedbackCode K n M) (S : Finset (Fin K))
    (u : Fin K → ℝ) (c : SideMessage M S) (i : Fin n) :
    Measurable (sideDrift C S u c i) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases h : j ∈ S
  · simpa only [dite_eq_left h] using (measurable_const (a := (0 : ℝ)))
  · simpa only [dite_eq_right h] using (C.measurable_enc j i (c ⟨j,h⟩)).const_mul (1-u j)

def reducedDrift (C : MacFeedbackCode K n M) (S : Finset (Fin K)) (u : Fin K → ℝ)
    (c : SideMessage M S) (a : CutMessage M S) (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  ∑ j, u j * C.enc j i (combine a c j) (causalOutput (sideDrift C S u c) y)

theorem reducedDrift_causal (C : MacFeedbackCode K n M) (S : Finset (Fin K))
    (u : Fin K → ℝ) (c : SideMessage M S) (a : CutMessage M S) :
    IsStrictlyCausal (reducedDrift C S u c a) := by
  intro i y y' hy
  apply Finset.sum_congr rfl
  intro j _
  rw [C.causal j i (combine a c j) _ _
    (causalOutput_congr_lt (sideDrift_causal C S u c) (k := i.val) hy)]

theorem reducedDrift_measurable (C : MacFeedbackCode K n M) (S : Finset (Fin K))
    (u : Fin K → ℝ) (c : SideMessage M S) (a : CutMessage M S) (i : Fin n) :
    Measurable (reducedDrift C S u c a i) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((C.measurable_enc j i (combine a c j)).comp
    (measurable_causalOutput (sideDrift_measurable C S u c))).const_mul _

theorem recovered_output (C : MacFeedbackCode K n M) (S : Finset (Fin K))
    (u : Fin K → ℝ) (hu : ∀ j ∈ S, u j = 1) (c : SideMessage M S)
    (a : CutMessage M S) (z : Fin n → ℝ) :
    causalOutput (sideDrift C S u c) (causalOutput (reducedDrift C S u c a) z) =
      C.output (combine a c) z := by
  let y := C.output (combine a c) z
  let side := sideDrift C S u c
  have hs := sideDrift_causal C S u c
  have hy : causalOutput side (causalInverse side y) = y := causalOutput_causalInverse hs y
  have he : causalInverse side y = causalOutput (reducedDrift C S u c a) z := by
    apply causalOutput_unique (reducedDrift_causal C S u c a)
    intro i
    have hyi : y i = ∑ j, C.enc j i (combine a c j) y + z i :=
      causalOutput_eq (drift := fun i v => ∑ j, C.enc j i (combine a c j) v)
        (fun i v v' h => Finset.sum_congr rfl fun j _ => C.causal j i (combine a c j) v v' h) z i
    have hside : side i y + ∑ j, u j * C.enc j i (combine a c j) y =
        ∑ j, C.enc j i (combine a c j) y := by
      unfold side sideDrift
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j ∈ S
      · simp [h, hu j h]
      · simp [h, combine]
        ring
    change y i - side i y = (∑ j, u j * C.enc j i (combine a c j)
      (causalOutput side (causalInverse side y))) + z i
    rw [hy]
    linarith only [hyi, hside]
  rw [← he]
  exact hy

def cutAverageEnergy (C : MacFeedbackCode K n M) (N : ℝ) (S : Finset (Fin K))
    (u : Fin K → ℝ) (c : SideMessage M S) : ℝ≥0∞ :=
  (Fintype.card (CutMessage M S) : ℝ≥0∞)⁻¹ *
    ∑ a : CutMessage M S, ∫⁻ z, ENNReal.ofReal
      (∑ i, (weightedInput C u (combine a c) z i)^2) ∂awgnNoise n N

def cutAverageError (C : MacFeedbackCode K n M) (N : ℝ) (S : Finset (Fin K))
    (c : SideMessage M S) : ℝ≥0∞ :=
  (Fintype.card (CutMessage M S) : ℝ≥0∞)⁻¹ *
    ∑ a : CutMessage M S, awgnNoise n N
      {z | ∃ j : S, C.dec j (C.output (combine a c) z) ≠ a j}

/-- For each fixed tuple outside the cut, subtract the portion of their inputs not used
by the predictor. The decoder recovers the original outputs by a causal inverse. -/
theorem fixed_u_code_converse (C : MacFeedbackCode K n M) {N E : ℝ}
    (hN : 0 < N) (hE : 0 ≤ E) (hM : ∀ j, 1 ≤ M j)
    (S : Finset (Fin K)) (u : Fin K → ℝ) (hu : ∀ j ∈ S, u j = 1)
    (c : SideMessage M S)
    (henergy : cutAverageEnergy C N S u c ≤ ENNReal.ofReal ((n : ℝ)*E)) :
    (1-(cutAverageError C N S c).toReal)*Real.log (Fintype.card (CutMessage M S)) ≤
      (n : ℝ)*(1/2*Real.log (1+E/N))+1 := by
  let dec : (Fin n → ℝ) → CutMessage M S := fun y j =>
    C.dec j (causalOutput (sideDrift C S u c) y)
  have hdec : Measurable dec := measurable_pi_iff.mpr fun j =>
    (C.measurable_dec j).comp (measurable_causalOutput (sideDrift_measurable C S u c))
  have hcard : 1 ≤ Fintype.card (CutMessage M S) := by
    simp only [CutMessage, Fintype.card_pi, Fintype.card_fin]
    exact Finset.one_le_prod fun j _ => hM j
  have henergy' : (Fintype.card (CutMessage M S) : ℝ≥0∞)⁻¹ *
      ∑ a : CutMessage M S, ∫⁻ z, ENNReal.ofReal
        (∑ i, (reducedDrift C S u c a i (causalOutput (reducedDrift C S u c a) z))^2)
          ∂awgnNoise n N ≤ ENNReal.ofReal ((n : ℝ)*E) := by
    dsimp only [reducedDrift]
    simp only [recovered_output C S u hu]
    exact henergy
  have h := causal_awgn_feedback_code_converse hN hE hcard (reducedDrift C S u c)
    (reducedDrift_causal C S u c) (reducedDrift_measurable C S u c) dec hdec henergy'
  dsimp only at h
  have he (a : CutMessage M S) :
      {z | dec (causalOutput (reducedDrift C S u c a) z) ≠ a} =
        {z | ∃ j : S, C.dec j (C.output (combine a c) z) ≠ a j} := by
    ext z
    simp only [Set.mem_ofPred_eq, ne_eq, funext_iff, not_forall, dec, recovered_output C S u hu]
  simp only [he] at h
  exact h

private def average {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card ι

private theorem average_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem average_const {ι : Type*} [Fintype ι] [Nonempty ι] (a : ℝ) :
    average (fun _ : ι => a) = a := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [average, h, mul_comm]

private theorem average_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

private theorem average_sub {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  simp [average, Finset.sum_sub_distrib, sub_div]

private theorem average_mul_left {ι : Type*} [Fintype ι] (r : ℝ) (f : ι → ℝ) :
    average (fun x => r * f x) = r * average f := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem average_mul_right {ι : Type*} [Fintype ι] (r : ℝ) (f : ι → ℝ) :
    average (fun x => f x * r) = average f * r := by
  simpa only [mul_comm _ r] using average_mul_left r f

private theorem average_div {ι : Type*} [Fintype ι] (r : ℝ) (f : ι → ℝ) :
    average (fun x => f x / r) = average f / r := by
  simpa only [div_eq_mul_inv] using average_mul_right r⁻¹ f

private theorem average_toReal {ι : Type*} [Fintype ι] {f : ι → ℝ≥0∞}
    (h : ∀ x, f x ≠ ⊤) :
    ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ x, f x).toReal = average (fun x => (f x).toReal) := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ => h x)]
  exact mul_comm _ _

private theorem average_cut (S : Finset (Fin K)) (f : ((j : Fin K) → Fin (M j)) → ℝ) :
    average (fun c : SideMessage M S => average (fun a : CutMessage M S => f (combine a c))) =
      average f := by
  let eqv := Equiv.piEquivPiSubtypeProd (fun j : Fin K => j ∈ S) (fun j => Fin (M j))
  have he (c : SideMessage M S) (a : CutMessage M S) : eqv.symm (a,c) = combine a c := rfl
  unfold average
  rw [← Finset.sum_div, div_div, Fintype.card_congr eqv, Fintype.card_prod, Nat.cast_mul, mul_comm]
  congr 1
  simp only [← he]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun p => f (eqv.symm p))).symm.trans (eqv.symm.sum_comp f)

private theorem weighted_measurable (C : MacFeedbackCode K n M) (u : Fin K → ℝ)
    (m : (j : Fin K) → Fin (M j)) (i : Fin n) :
    Measurable (fun z => weightedInput C u m z i) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((C.measurable_enc j i (m j)).comp
    (measurable_causalOutput (fun t => Finset.measurable_sum _ fun l _ =>
      C.measurable_enc l t (m l)))).const_mul _

private theorem weighted_energies_ne_top (C : MacFeedbackCode K n M) (N P : ℝ)
    (hpow : C.SatisfiesPower N P) (u : Fin K → ℝ) (m : (j : Fin K) → Fin (M j)) :
    ∫⁻ z, ENNReal.ofReal (∑ i, (weightedInput C u m z i)^2) ∂awgnNoise n N ≠ ⊤ := by
  have hsingle (j : Fin K) :
      ∫⁻ z, ENNReal.ofReal (∑ i, (C.input j m z i)^2) ∂awgnNoise n N < ⊤ := by
    by_contra! h
    have htop : ∑ m' : ((j : Fin K) → Fin (M j)), ∫⁻ z,
        ENNReal.ofReal (∑ i, (C.input j m' z i)^2) ∂awgnNoise n N = ⊤ :=
      top_unique (h.trans (Finset.single_le_sum (f := fun m' => ∫⁻ z,
        ENNReal.ofReal (∑ i, (C.input j m' z i)^2) ∂awgnNoise n N)
        (fun _ _ => bot_le) (Finset.mem_univ m)))
    have hP := hpow j
    unfold MacFeedbackCode.expectedEnergy at hP
    rw [htop, ENNReal.mul_top] at hP
    · exact ENNReal.ofReal_lt_top.not_ge hP
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hins (j : Fin K) (i : Fin n) : Integrable (fun z => (C.input j m z i)^2) (awgnNoise n N) :=
    integrable_sq_of_lintegral_sum_sq_lt_top
      (fun t => (C.measurable_enc j t (m j)).comp
        (measurable_causalOutput (fun t => Finset.measurable_sum _ fun l _ =>
          C.measurable_enc l t (m l)))) (hsingle j) i
  have hW (i : Fin n) : Integrable (fun z => (weightedInput C u m z i)^2) (awgnNoise n N) := by
    refine (integrable_finsetSum Finset.univ (fun j _ => (hins j i).const_mul
      (∑ j, (u j)^2))).mono' ((weighted_measurable C u m i).pow_const 2).aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (weightedInput C u m z i))]
    simp only [← Finset.mul_sum, weightedInput]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun j => C.input j m z i)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum Finset.univ (fun i _ => hW i))
    (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

private theorem finite_err_lt_top (C : MacFeedbackCode K n M) (N : ℝ)
    (m : (j : Fin K) → Fin (M j)) : C.errorProb N m ≠ ⊤ :=
  (measure_lt_top (awgnNoise n N) _).ne

private theorem log_energy_tangent {N E V : ℝ} (hN : 0 < N) (hE : 0 ≤ E) (hV : 0 < V) :
    Real.log (1+E/N) ≤ Real.log (V/N)+(N+E-V)/V := by
  have he : 0 < N+E := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos he hV)
  rw [Real.log_div he.ne' hV.ne'] at h
  have e : 1+E/N = (N+E)/N := by field_simp
  rw [e, Real.log_div he.ne' hN.ne', Real.log_div hV.ne' hN.ne']
  have ee : (N+E-V)/V = (N+E)/V-1 := by field_simp
  rw [ee]
  linarith

set_option maxHeartbeats 1000000 in
/-- The single-cut finite-blocklength bound after averaging over the side information.
The freely chosen tangent variance makes the RHS affine in the common block energy. -/
theorem fixed_u_averaged_converse (C : MacFeedbackCode K n M) {N P V : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hV : 0 < V) (hM : ∀ j, 1 ≤ M j)
    (hpow : C.SatisfiesPower N P) (S : Finset (Fin K)) (u : Fin K → ℝ)
    (hu : ∀ j ∈ S, u j = 1) :
    (1-(C.avgErrorProb N).toReal)*Real.log (Fintype.card (CutMessage M S)) ≤
      (n : ℝ)/2*Real.log (V/N) +
      ((n : ℝ)*(N-V) +
        average (fun m => ∫ z, (∑ i, (weightedInput C u m z i)^2) ∂awgnNoise n N)) / (2*V) + 1 := by
  letI : ∀ j, Nonempty (Fin (M j)) := fun j => ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hM j)⟩⟩
  let E : SideMessage M S → ℝ := fun c => (cutAverageEnergy C N S u c).toReal / (n:ℝ)
  let err : SideMessage M S → ℝ := fun c => (cutAverageError C N S c).toReal
  let L := Real.log (Fintype.card (CutMessage M S) : ℝ)
  have hnR : 0 < (n : ℝ) := by positivity
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := CutMessage M S))
  have hstep (c : SideMessage M S) :
      (1-err c)*L ≤ (n : ℝ)/2 * (Real.log (V/N)+(N+E c-V)/V) + 1 := by
    have htop : cutAverageEnergy C N S u c ≠ ⊤ := by
      unfold cutAverageEnergy
      have hpos : 0 < Fintype.card (CutMessage M S) := Fintype.card_pos
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hpos.ne'))
        (ENNReal.sum_ne_top.mpr (fun a _ => weighted_energies_ne_top C N P hpow u (combine a c)))
    have hp : cutAverageEnergy C N S u c ≤ ENNReal.ofReal ((n : ℝ)*E c) := by
      dsimp [E]
      rw [mul_div_cancel₀ _ hnR.ne', ENNReal.ofReal_toReal htop]
    have h := fixed_u_code_converse C hN (show 0 ≤ E c by positivity) hM S u hu c hp
    have ht := mul_le_mul_of_nonneg_left (log_energy_tangent hN (show 0 ≤ E c by positivity) hV)
      (show 0 ≤ (n : ℝ)/2 by positivity)
    change (1-err c)*L ≤ _ at h
    linarith only [h, ht]
  have herr : average err ≤ (C.avgErrorProb N).toReal := by
    have herror (c : SideMessage M S) : err c ≤
        average (fun a : CutMessage M S => (C.errorProb N (combine a c)).toReal) := by
      unfold err cutAverageError
      rw [average_toReal (fun _ => (measure_lt_top (awgnNoise n N) _).ne)]
      apply average_mono
      intro a
      apply ENNReal.toReal_mono (finite_err_lt_top C N (combine a c))
      apply measure_mono
      rintro z ⟨j, hj⟩
      exact ⟨j, by simpa [combine, j.2] using hj⟩
    refine (average_mono herror).trans ?_
    rw [average_cut S (fun m => (C.errorProb N m).toReal)]
    unfold MacFeedbackCode.avgErrorProb
    simpa only [Fintype.card_pi, Fintype.card_fin] using
      (average_toReal (finite_err_lt_top C N)).symm.le
  have henergy :
      average E =
        average (fun m => ∫ z, (∑ i, (weightedInput C u m z i)^2) ∂awgnNoise n N) / (n:ℝ) := by
    unfold E
    rw [average_div]
    apply congrArg (fun r : ℝ => r / (n:ℝ))
    have he (c : SideMessage M S) : (cutAverageEnergy C N S u c).toReal =
        average (fun a : CutMessage M S => ∫ z, (∑ i,
          (weightedInput C u (combine a c) z i)^2) ∂awgnNoise n N) := by
      unfold cutAverageEnergy
      rw [average_toReal (fun a => weighted_energies_ne_top C N P hpow u (combine a c))]
      apply congrArg average
      funext a
      exact integral_sum_sq_eq_toReal_lintegral (weighted_measurable C u (combine a c))
    simp only [he]
    exact average_cut S (fun m => ∫ z, (∑ i, (weightedInput C u m z i)^2) ∂awgnNoise n N)
  have hh := average_mono hstep
  simp only [average_mul_left, average_mul_right, average_add, average_sub, average_div, average_const] at hh
  rw [henergy] at hh
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)*V*(n:ℝ) by positivity)
  have he' := mul_le_mul_of_nonneg_right (sub_le_sub_left herr 1) hL
  change (1-(C.avgErrorProb N).toReal)*L ≤ _
  refine he'.trans ?_
  apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)*V*(n:ℝ) by positivity)).1
  field_simp [hnR.ne', hV.ne'] at hh' ⊢
  linarith only [hh']

private theorem average_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι → ℝ) :
    average (fun m => ∑ j, f j m) = ∑ j, average (f j) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

private def blockEnergy (C : MacFeedbackCode K n M) (N : ℝ) (u : Fin K → ℝ) : ℝ :=
  average (fun m => ∫ z, (∑ t, (weightedInput C u m z t)^2) ∂awgnNoise n N)

private theorem blockEnergy_integrable (C : MacFeedbackCode K n M) (N P : ℝ)
    (hpow : C.SatisfiesPower N P) (u : Fin K → ℝ) (m : (j : Fin K) → Fin (M j)) :
    Integrable (fun z => ∑ i, (weightedInput C u m z i)^2) (awgnNoise n N) :=
  integrable_finsetSum _ fun t _ =>
    integrable_sq_of_lintegral_sum_sq_lt_top (weighted_measurable C u m)
      (lt_top_iff_ne_top.mpr (weighted_energies_ne_top C N P hpow u m)) t

private def indicatorUser (j : Fin K) (i : Fin K) : ℝ := if i=j then 1 else 0

@[simp] private theorem weightedInput_indicator (C : MacFeedbackCode K n M)
    (j : Fin K) (m : (i : Fin K) → Fin (M i)) (z : Fin n → ℝ) (t : Fin n) :
    weightedInput C (indicatorUser j) m z t = C.input j m z t := by
  simp [weightedInput, indicatorUser, Finset.sum_ite_eq']

private theorem blockEnergy_user_le (C : MacFeedbackCode K n M) {N P : ℝ}
    (hpow : C.SatisfiesPower N P) (hP : 0 ≤ P) (j : Fin K) :
    blockEnergy C N (indicatorUser j) ≤ (n : ℝ)*P := by
  have hp := ENNReal.toReal_le_of_le_ofReal (show 0 ≤ (n : ℝ)*P by positivity) (hpow j)
  unfold MacFeedbackCode.expectedEnergy at hp
  have hfinite (m : (i : Fin K) → Fin (M i)) :
      ∫⁻ z, ENNReal.ofReal (∑ i, (C.input j m z i)^2) ∂awgnNoise n N ≠ ⊤ := by
    simpa only [weightedInput_indicator] using weighted_energies_ne_top C N P hpow (indicatorUser j) m
  have happ := average_toReal hfinite
  simp only [Fintype.card_fin, Fintype.card_pi] at happ
  rw [happ] at hp
  unfold blockEnergy
  have hi (m : (i : Fin K) → Fin (M i)) :
      (∫⁻ z, ENNReal.ofReal (∑ i, (C.input j m z i)^2) ∂awgnNoise n N).toReal =
        ∫ z, (∑ t, (weightedInput C (indicatorUser j) m z t)^2) ∂awgnNoise n N := by
    simpa only [weightedInput_indicator] using
      integral_sum_sq_eq_toReal_lintegral (weighted_measurable C (indicatorUser j) m)
  simpa only [hi] using hp

private theorem diagonalize {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ℝ) (u : κ → ι → ℝ)
    (h : ∀ j l, j ≠ l → ∑ k, c k*u k j*u k l = 0) (x : ι → ℝ) :
    ∑ k, c k*(∑ j, u k j*x j)^2 =
      ∑ j, (∑ k, c k*u k j*u k j)*x j^2 := by
  have he (i j : ι) : ∑ k, c k*(u k i*x i*(u k j*x j)) =
      (∑ k, c k*u k i*u k j)*x i*x j := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ k, ∑ j, ∑ l, c k*(u k j*x j*(u k l*x l)) := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j, ∑ l, (∑ k, c k*u k j*u k l)*x j*x l := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => he j l
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [mul_assoc, ← pow_two]
      · intro l _ hl
        rw [h j l hl.symm, zero_mul, zero_mul]

private theorem blockEnergy_diagonalize {d : ℕ} (C : MacFeedbackCode K n M) (N P : ℝ)
    (hpow : C.SatisfiesPower N P) (c : Fin d → ℝ) (u : Fin d → Fin K → ℝ)
    (h : ∀ j l, j ≠ l → ∑ k, c k*u k j*u k l = 0) :
    ∑ k, c k*blockEnergy C N (u k) =
      ∑ j, (∑ k, c k*u k j*u k j)*blockEnergy C N (indicatorUser j) := by
  unfold blockEnergy
  simp_rw [← average_mul_left, ← average_sum]
  apply congrArg average
  funext m
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun k _ =>
      (blockEnergy_integrable C N P hpow (u k) m).const_mul _),
    ← integral_finsetSum Finset.univ (fun j _ =>
      (blockEnergy_integrable C N P hpow (indicatorUser j) m).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [weightedInput_indicator, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k t => c k*(weightedInput C (u k) m z t)^2),
    Finset.sum_comm (f := fun j t => (∑ k, c k*u k j*u k j)*(C.input j m z t)^2)]
  exact Finset.sum_congr rfl fun t _ => diagonalize c u h (fun j => C.input j m z t)

/-- A supporting hyperplane certified by nonnegative cut weights and a diagonal weighted
predictor matrix. Its power term uses the actual energies of the feedback code. -/
structure TangentCertificate (K d : ℕ) (N P : ℝ) where
  sets : Fin d → Finset (Fin K)
  reg : Fin d → Fin K → ℝ
  mult : Fin d → ℝ
  variance : Fin d → ℝ
  reg_eq : ∀ k j, j ∈ sets k → reg k j = 1
  mult_nn : ∀ k, 0 ≤ mult k
  variance_ge : ∀ k, N ≤ variance k
  diagonal : ∀ j l, j ≠ l → ∑ k, (mult k/variance k)*reg k j*reg k l = 0
  balance : (∑ k, (mult k/variance k)*(N-variance k)) +
    P*(∑ j, ∑ k, (mult k/variance k)*reg k j*reg k j) ≤ 0

def TangentCertificate.functional {d : ℕ} {N P : ℝ} (T : TangentCertificate K d N P)
    (R : Fin K → ℝ) : ℝ :=
  ∑ k, T.mult k * ∑ j ∈ T.sets k, R j

def TangentCertificate.bound {d : ℕ} {N P : ℝ} (T : TangentCertificate K d N P) : ℝ :=
  ∑ k, T.mult k * (1/2*log2 (T.variance k/N))

private theorem TangentCertificate.finite {d : ℕ} {N P : ℝ} (T : TangentCertificate K d N P)
    (hn : 0 < n) (hN : 0 < N) (hP : 0 ≤ P) (hM : ∀ j, 1 ≤ M j)
    (C : MacFeedbackCode K n M) (hpow : C.SatisfiesPower N P) :
    (1-(C.avgErrorProb N).toReal)*
      (∑ k, T.mult k * Real.log (Fintype.card (CutMessage M (T.sets k)))) ≤
      (n : ℝ) * (∑ k, T.mult k * (1/2*Real.log (T.variance k/N))) + ∑ k, T.mult k := by
  let c := fun k => T.mult k / T.variance k
  have hvar k := hN.trans_le (T.variance_ge k)
  have hdiag (j : Fin K) : 0 ≤ ∑ k, c k*T.reg k j*T.reg k j := by
    apply Finset.sum_nonneg
    intro k _
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (div_nonneg (T.mult_nn k) (hvar k).le) (sq_nonneg _)
  have hE := blockEnergy_diagonalize C N P hpow c T.reg T.diagonal
  have hU : ∑ k, c k*blockEnergy C N (T.reg k) ≤ (n : ℝ)*P*(∑ j, ∑ k, c k*T.reg k j*T.reg k j) := by
    rw [hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm ((n : ℝ)*P)]
    exact mul_le_mul_of_nonneg_left (blockEnergy_user_le C hpow hP j) (hdiag j)
  have hh : (∑ k, c k*((n : ℝ)*(N-T.variance k)+blockEnergy C N (T.reg k))) ≤ 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    have he (k : Fin d) : c k*((n : ℝ)*(N-T.variance k)) =
        n*(c k*(N-T.variance k)) := by ring
    simp only [he, ← Finset.mul_sum]
    linarith only [hU, mul_le_mul_of_nonneg_left T.balance (Nat.cast_nonneg n)]
  have hstep (k : Fin d) :=
    mul_le_mul_of_nonneg_left
      (fixed_u_averaged_converse C hn hN (hvar k) hM hpow (T.sets k) (T.reg k) (T.reg_eq k))
      (T.mult_nn k)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hstep k
  change (∑ k, T.mult k*((1-(C.avgErrorProb N).toReal)*Real.log
    (Fintype.card (CutMessage M (T.sets k))))) ≤ (∑ k, T.mult k*((n : ℝ)/2*
    Real.log (T.variance k/N)+((n : ℝ)*(N-T.variance k)+blockEnergy C N (T.reg k))/(2*T.variance k)+1)) at hsum
  have e (k : Fin d) : T.mult k*((n : ℝ)/2*Real.log (T.variance k/N) +
      ((n : ℝ)*(N-T.variance k)+blockEnergy C N (T.reg k))/(2*T.variance k)+1) =
      (n : ℝ)*(T.mult k*(1/2*Real.log (T.variance k/N))) +
      1/2*(c k*((n : ℝ)*(N-T.variance k)+blockEnergy C N (T.reg k))) + T.mult k := by
    dsimp [c]
    field_simp [(hvar k).ne']
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∀ a : ℝ, ∀ k, T.mult k*((1-(C.avgErrorProb N).toReal)*a) =
      (1-(C.avgErrorProb N).toReal)*(T.mult k*a) by intro; intros; ring] at hsum
  linarith only [hsum, hh]

theorem TangentCertificate.operational {d : ℕ} {N P : ℝ} (T : TangentCertificate K d N P)
    (hN : 0 < N) (hP : 0 ≤ P) {R : Fin K → ℝ} (hR : R ∈ closure (macFbRegion K P N)) :
    T.functional R ≤ T.bound := by
  have hclosed : IsClosed {R : Fin K → ℝ | T.functional R ≤ T.bound} := by
    apply isClosed_le _ continuous_const
    unfold TangentCertificate.functional
    fun_prop
  refine closure_minimal ?_ hclosed hR
  intro r hr
  change IsMacFbAchievable K P N false r at hr
  let Q := ∑ k, T.mult k*(1/2*Real.log (T.variance k/N))
  let c := ∑ k, T.mult k*((T.sets k).card : ℝ)
  let slack := ∑ k, T.mult k
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun k _ => by
    apply mul_nonneg (T.mult_nn k) (mul_nonneg (by norm_num) (Real.log_nonneg _))
    exact (le_div_iff₀ hN).2 (by simpa using T.variance_ge k)
  have hs : 0 ≤ slack := Finset.sum_nonneg fun k _ => T.mult_nn k
  let boundRem := max 1 slack
  have hrem : 0 < boundRem := zero_lt_one.trans_le (le_max_left _ _)
  have hw' : T.functional r / boundRem ≤ (Q / boundRem) / Real.log 2 := by
    apply rate_le_of_eventually_converse (c := c / boundRem) (div_nonneg hQ hrem.le)
    intro δ hδ hδ1
    obtain ⟨n₀, hn₀⟩ := hr.2 δ hδ
    refine Filter.eventually_atTop.mpr ⟨max 1 n₀, fun n hn => ?_⟩
    have hn₁ : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
    obtain ⟨C, _, hpow, he⟩ := hn₀ n ((le_max_right _ _).trans hn)
    let M : Fin K → ℕ := fun j => max 1 ⌊(2:ℝ)^((n:ℝ)*r j)⌋₊
    have hM j : 1 ≤ M j := le_max_left _ _
    have hconv := T.finite hn₁ hN hP hM C hpow
    have herr := ENNReal.toReal_le_of_le_ofReal hδ.le he
    have hlog (S : Finset (Fin K)) : (((n : ℝ)*(∑ j ∈ S, r j)-S.card)*Real.log 2) ≤
        Real.log (Fintype.card (CutMessage M S)) := by
      rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by
        simp only [Fintype.card_fin]; exact ne_of_gt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM i))))]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun (j : S) _ =>
        log_max_one_floor_rpow_two_ge n (r j)
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
      simpa [Finset.sum_attach, M] using hsum
    have hlogsum := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_left (hlog (T.sets k)) (T.mult_nn k)
    have hlogs_nn : 0 ≤ ∑ k, T.mult k * Real.log (Fintype.card (CutMessage M (T.sets k))) := by
      apply Finset.sum_nonneg
      intro k _
      apply mul_nonneg (T.mult_nn k) (Real.log_nonneg _)
      rw [Fintype.card_pi]
      exact_mod_cast Finset.one_le_prod (fun i _ => by simpa using hM i)
    have hrhs : (1-δ)*(((n:ℝ)* T.functional r - c)*Real.log 2) ≤ (n:ℝ)*Q+slack := by
      simp only [show ∀ k, T.mult k*(((n:ℝ)*(∑ j ∈ T.sets k, r j)-(T.sets k).card)*Real.log 2) =
        (((n:ℝ)*(T.mult k*(∑ j ∈ T.sets k, r j))-T.mult k*(T.sets k).card)*Real.log 2) by
        intro; ring, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hlogsum
      exact ((mul_le_mul_of_nonneg_left hlogsum (by linarith : 0 ≤ 1-δ)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 1-δ ≤ 1-(C.avgErrorProb N).toReal) hlogs_nn)).trans hconv
    have hlarge : slack ≤ boundRem := le_max_right _ _
    have h := hrhs.trans (add_le_add_right hlarge _)
    apply (mul_le_mul_iff_right₀ hrem).1
    convert h using 1 <;> field_simp [hrem.ne'] <;> ring
  have hw : T.functional r ≤ Q/Real.log 2 := by
    rw [div_right_comm] at hw'
    exact (div_le_div_iff_of_pos_right hrem).1 hw'
  simpa [TangentCertificate.bound, Q, log2, Finset.sum_div, mul_div_assoc] using hw

end

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
