import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventBinomialTail
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.SlopeCalculus

/-! Selected-hit probability at a shifted binomial threshold. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Probability of a displacement of at most the decoding radius. -/
noncomputable def bscHitMass (p : ℝ) (n w : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (w+1), bernoulliWeight p n j

private lemma weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n j : ℕ) :
    0 ≤ bernoulliWeight p n j := by
  have h := sub_nonneg.mpr hp'
  unfold bernoulliWeight
  positivity

private lemma weight_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) {n j : ℕ} (hj : j ≤ n) :
    0 < bernoulliWeight p n j := by
  have h := sub_pos.mpr hp'
  have hchoose : (0 : ℝ) < n.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  unfold bernoulliWeight
  positivity

lemma bernoulliWeight_le_bscHitMass {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {n w j : ℕ}
    (hj : j ≤ w) : bernoulliWeight p n j ≤ bscHitMass p n w := by
  exact Finset.single_le_sum (fun i _ => weight_nonneg hp hp' n i)
    (Finset.mem_range_succ_iff.mpr hj)

lemma bscHitMass_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (n w : ℕ) :
    0 < bscHitMass p n w :=
  (weight_pos hp hp' (Nat.zero_le n)).trans_le
    (bernoulliWeight_le_bscHitMass hp.le hp'.le (Nat.zero_le w))

private lemma weights_sum_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), bernoulliWeight p n j = 1 := by
  have h := bsc_block_hamming_weight_expectation hp hp' (fun _ : Fin n => false) (fun _ => 1)
  simpa only [mul_one, DMC.sum_one] using h.symm

lemma bscHitMass_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {n w : ℕ} (hw : w ≤ n) :
    bscHitMass p n w ≤ 1 := by
  rw [← weights_sum_one hp hp' n]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ =>
    weight_nonneg hp hp' n i

lemma bscHitMass_lt_one {p : ℝ} (hp : 0 < p) (hp' : p < 1) {n w : ℕ} (hw : w < n) :
    bscHitMass p n w < 1 := by
  have h := bscHitMass_le_one hp.le hp'.le (show w+1 ≤ n by omega)
  rw [bscHitMass, Finset.sum_range_succ] at h
  exact (lt_add_of_pos_right _ (weight_pos hp hp' (show w+1 ≤ n by omega))).trans_le h

/-- At its own empirical parameter, the observed weight is a modal binomial
weight and hence has probability at least the reciprocal number of weights. -/
theorem bernoulliWeight_empirical_ge {n w : ℕ} (hw₀ : 0 < w) (hw₁ : w < n) :
    (1 : ℝ)/((n:ℝ)+1) ≤ bernoulliWeight ((w:ℝ)/n) n w := by
  let q : ℝ := (w:ℝ)/n
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hw₀.trans hw₁)
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr hw₀) hn
  have hq' : q < 1 := (div_lt_one hn).mpr (Nat.cast_lt.mpr hw₁)
  have hqn : q*(n:ℝ) = w := div_mul_cancel₀ _ hn.ne'
  have hdiff (i : ℕ) :
      ((n:ℝ)-(i:ℝ))*q - ((i:ℝ)+1)*(1-q) =
        (w:ℝ) - ((i:ℝ)+1) + q := by nlinarith only [hqn]
  have hstep (i : ℕ) (hi : i < n) :
      (i < w → bernoulliWeight q n i ≤ bernoulliWeight q n (i+1)) ∧
      (w ≤ i → bernoulliWeight q n (i+1) ≤ bernoulliWeight q n i) := by
    have hc : 0 < ((i:ℝ)+1)*(1-q) := mul_pos (by positivity) (by linarith)
    have he := bernoulliWeight_succ_mul q hi
    constructor
    · intro hiw
      have hiw' : (i:ℝ)+1 ≤ w := by exact_mod_cast (show i+1 ≤ w by omega)
      apply (mul_le_mul_iff_right₀ hc).mp
      have hh := mul_le_mul_of_nonneg_left
        (show ((i:ℝ)+1)*(1-q) ≤ ((n:ℝ)-(i:ℝ))*q by linarith [hdiff i])
        (weight_nonneg hq.le hq'.le n i)
      nlinarith only [he, hh]
    · intro hiw
      have hiw' : (w:ℝ) ≤ i := Nat.cast_le.mpr hiw
      apply (mul_le_mul_iff_right₀ hc).mp
      have hh := mul_le_mul_of_nonneg_left
        (show ((n:ℝ)-(i:ℝ))*q ≤ ((i:ℝ)+1)*(1-q) by linarith [hdiff i])
        (weight_nonneg hq.le hq'.le n i)
      nlinarith only [he, hh]
  have hmono : MonotoneOn (bernoulliWeight q n) (Set.Iic w) := by
    apply monotoneOn_of_le_add_one Set.ordConnected_Iic
    intro i _ _ hi
    change i+1 ≤ w at hi
    exact (hstep i (by omega)).1 (by omega)
  have hanti : AntitoneOn (bernoulliWeight q n) (Set.Icc w n) := by
    apply antitoneOn_of_add_one_le Set.ordConnected_Icc
    intro i _ hi hi'
    exact (hstep i (show i+1 ≤ n from hi'.2)).2 hi.1
  have hmode (j : ℕ) (hj : j ≤ n) : bernoulliWeight q n j ≤ bernoulliWeight q n w := by
    by_cases hjw : j ≤ w
    · exact hmono hjw (Set.mem_Iic.mpr (le_rfl : w ≤ w)) hjw
    · have hwj : w ≤ j := by omega
      exact hanti ⟨le_rfl, hw₁.le⟩ ⟨hwj,hj⟩ hwj
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  calc
    1 = ∑ j ∈ Finset.range (n+1), bernoulliWeight q n j := (weights_sum_one hq.le hq'.le n).symm
    _ ≤ ∑ _j ∈ Finset.range (n+1), bernoulliWeight q n w :=
      Finset.sum_le_sum fun j hj => hmode j (Finset.mem_range_succ_iff.mp hj)
    _ = _ := by simp [q, nsmul_eq_mul, mul_comm]

/-- Exact binomial type-counting lower bound in the interior, in bits. -/
theorem bernoulliWeight_type_lower {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n w : ℕ} (hw₀ : 0 < w) (hw₁ : w < n) :
    let q := (w:ℝ)/n
    (1 : ℝ)/((n:ℝ)+1) * (2 : ℝ)^(-(n:ℝ)*binaryRelativeEntropy q p) ≤ bernoulliWeight p n w := by
  dsimp only
  let q : ℝ := (w:ℝ)/n
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hw₀.trans hw₁)
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr hw₀) hn
  have hq' : q < 1 := (div_lt_one hn).mpr (Nat.cast_lt.mpr hw₁)
  have hqn : q*(n:ℝ) = w := div_mul_cancel₀ _ hn.ne'
  have hq1 : 0 < 1-q := sub_pos.mpr hq'
  have hp1 : 0 < 1-p := sub_pos.mpr hp'
  have hchoose : (0 : ℝ) < n.choose w := Nat.cast_pos.mpr (Nat.choose_pos hw₁.le)
  have heq : bernoulliWeight q n w * (2 : ℝ)^(-(n:ℝ)*binaryRelativeEntropy q p) =
      bernoulliWeight p n w := by
    let r := (2 : ℝ)^(-(n:ℝ)*binaryRelativeEntropy q p)
    have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    change bernoulliWeight q n w * r = bernoulliWeight p n w
    apply Real.log_injOn_pos (show 0 < bernoulliWeight q n w * r from
      mul_pos (weight_pos hq hq' hw₁.le) hr) (show 0 < bernoulliWeight p n w from weight_pos hp hp' hw₁.le)
    change Real.log (bernoulliWeight q n w * r) = Real.log (bernoulliWeight p n w)
    rw [Real.log_mul (weight_pos hq hq' hw₁.le).ne' hr.ne']
    have hlog (z : ℝ) (hz : 0 < z) (hz' : 0 < 1-z) :
        Real.log (bernoulliWeight z n w) =
          Real.log (n.choose w : ℝ) + (w:ℝ)*Real.log z + ((n:ℝ)-w)*Real.log (1-z) := by
      unfold bernoulliWeight
      rw [Real.log_mul (mul_pos hchoose (pow_pos hz _)).ne' (pow_pos hz' _).ne',
        Real.log_mul hchoose.ne' (pow_pos hz _).ne', Real.log_pow, Real.log_pow, Nat.cast_sub hw₁.le]
    rw [hlog q hq hq1, hlog p hp hp1]
    have hd : binaryRelativeEntropy q p * Real.log 2 =
        q*(Real.log q-Real.log p) + (1-q)*(Real.log (1-q)-Real.log (1-p)) := by
      unfold binaryRelativeEntropy log2
      rw [Real.log_div hq.ne' hp.ne', Real.log_div hq1.ne' hp1.ne']
      field_simp [(Real.log_pos one_lt_two).ne']
    have hrlog : Real.log r = -(n:ℝ)*(binaryRelativeEntropy q p * Real.log 2) := by
      simp only [r, Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_assoc]
    rw [hrlog, hd]
    linear_combination (Real.log p - Real.log q + Real.log (1-q) - Real.log (1-p)) * hqn
  rw [← heq]
  exact mul_le_mul_of_nonneg_right (bernoulliWeight_empirical_ge hw₀ hw₁) (by positivity)

/-- The actual ensemble output divergence, averaged over codebooks. -/
noncomputable def bscCodebookMeanOutputKL {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M : ℕ) [Nonempty (Fin M)] : ℝ :=
  let W := (bsc p hp.le (by linarith)).power n
  let Q : ProbDist (Fin n → Bool) := ProbDist.uniform
  ∑ C : Fin M → Fin n → Bool, (iidDist Q M).pmf C *
    klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd Q

private lemma bscCodebookMeanOutputKL_nonneg {p : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (n M : ℕ) [Nonempty (Fin M)] :
    0 ≤ bscCodebookMeanOutputKL hp hp' n M := by
  unfold bscCodebookMeanOutputKL
  dsimp only
  apply Finset.sum_nonneg
  intro C _
  apply mul_nonneg ((iidDist _ _).nonneg C)
  apply klDivergence_nonneg
  intro _ h
  change (1 : ℝ) / (Fintype.card (Fin n → Bool) : ℝ) = 0 at h
  exact False.elim (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr
    (Fintype.card_pos (α := Fin n → Bool)).ne') h)

/-- The asymptotic normalized output divergence in the selected-hit construction
is zero. The codebook sizes can be any positive integers satisfying the half
exponential lower bound used in the manuscript. -/
theorem bsc_resolvability_div_hit_tendsto_zero {p t : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (ht : 0 < t) (ht' : t < p)
    (htail : p^2/(p^2+(1-p)^2) < t) (K : ℕ) (M : ℕ → ℕ)
    [∀ n, Nonempty (Fin (M n))]
    (hM : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ)^((n:ℝ)*(1-binaryEntropy p+log2 ((1-p)/p)*(p-t)))/2 ≤ M n) :
    Tendsto (fun n : ℕ => bscCodebookMeanOutputKL hp hp' n (M n) /
      ((n:ℝ)*bscHitMass p n (⌊(n:ℝ)*t⌋₊ - K))) atTop (𝓝 0) := by
  have hp1 : p < 1 := by linarith
  have ht1 : t < 1 := ht'.trans hp1
  obtain ⟨ρ₂,hρ₂,hρ₂',hratio⟩ := eventually_bsc_upper_ratio_lt_one hp hp1 ht ht1 htail
  let c := log2 ((1-p)/p)
  let ρ₁ := t*(1-p)/((1-t)*p)
  let C := (2+c)/(1-ρ₁) + c*ρ₁/(1-ρ₁)^2 + (2:ℝ)^(1+c)*ρ₂/((1-ρ₂)*Real.log 2)
  have hρ₁ : 0 < ρ₁ := by unfold ρ₁; apply div_pos <;> positivity
  have hρ₁' : ρ₁ < 1 := by
    apply (div_lt_one (mul_pos (sub_pos.mpr ht1) hp)).mpr
    linarith only [ht']
  have hc : 0 < c := by
    unfold c log2
    exact div_pos (Real.log_pos ((lt_div_iff₀ hp).mpr (by linarith))) (Real.log_pos one_lt_two)
  have hC : 0 ≤ C := by
    have := sub_pos.mpr hρ₁'
    have := sub_pos.mpr hρ₂'
    have := Real.log_pos one_lt_two
    unfold C
    positivity
  have hupper : ∀ᶠ n : ℕ in atTop,
      bscCodebookMeanOutputKL hp hp' n (M n) / ((n:ℝ)*bscHitMass p n (⌊(n:ℝ)*t⌋₊ - K)) ≤
        (2*C/ρ₁^K)/(n:ℝ) := by
    filter_upwards [hM, hratio, eventually_bernoulliWeight_shift_lower hp hp1 ht ht' K,
      eventually_ge_atTop (1 : ℕ)] with n hMn hrat hhit hn
    let w := ⌊(n:ℝ)*t⌋₊
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hhpos := bscHitMass_pos hp hp1 n (w-K)
    have hfloor : (w:ℝ) ≤ (n:ℝ)*t := Nat.floor_le (by positivity)
    have hfloor' : (n:ℝ)*t < (w:ℝ)+1 := Nat.lt_floor_add_one _
    have hkl : bscCodebookMeanOutputKL hp hp' n (M n) ≤ bernoulliWeight p n w * C :=
      bsc_codebook_resolvability_le_binomial_weight hp hp' ht.le ht' hMn hfloor hfloor'
        hρ₂.le hρ₂' hrat
    have hhit' : (1/2:ℝ)*ρ₁^K*bernoulliWeight p n w ≤ bscHitMass p n (w-K) :=
      hhit.trans (bernoulliWeight_le_bscHitMass hp.le hp1.le le_rfl)
    have hρK := pow_pos hρ₁ K
    apply (div_le_iff₀ (mul_pos hn' hhpos)).mpr
    calc
      _ ≤ bernoulliWeight p n w * C := hkl
      _ ≤ bscHitMass p n (w-K) * (2*C/ρ₁^K) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ hρK).mpr
        have h := mul_le_mul_of_nonneg_right hhit' (show 0 ≤ 2*C by positivity)
        nlinarith only [h]
      _ = _ := by
        change bscHitMass p n (w-K) * (2*C/ρ₁^K) =
          (2*C/ρ₁^K)/(n:ℝ)*((n:ℝ)*bscHitMass p n (w-K))
        field_simp [hn'.ne']
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg
      (bscCodebookMeanOutputKL_nonneg hp hp' n (M n))
      (mul_nonneg (Nat.cast_nonneg n)
        (bscHitMass_pos hp hp1 n (⌊(n:ℝ)*t⌋₊ - K)).le)) hupper
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2*C/ρ₁^K)


end InfoTheory.PaperProofs.PrimitiveBscRelay
