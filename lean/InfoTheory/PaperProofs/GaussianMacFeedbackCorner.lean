import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.CutSetConverse
import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.FourModeAchievability
import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.SplitAchievability
import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.SplitSlope

/-! The all-SNR supporting converse for the three-user Gaussian MAC feedback corner. -/

open Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

open InfoTheory InfoTheory.Problems.GaussianMacFeedbackLinearOptimality

noncomputable section

def cornerRate (B G : ℝ) : Fin 3 → ℝ :=
  ![log2 B, log2 G/2, log2 G/2]

private theorem cutFactor_ge_one {B G : ℝ} (hB : 1 < B) (hG : 1 < G) (l : Fin 5) :
    1 ≤ cutFactor B G l := by
  have hB' : 1 ≤ B^2 := one_le_pow₀ hB.le
  have hG' : 1 ≤ G^2 := one_le_pow₀ hG.le
  fin_cases l <;> simp [cutFactor, hB', hG', one_le_mul_of_one_le_of_one_le, hG.le]

private theorem cut_rate {B G : ℝ} (hB : 1 < B) (hG : 1 < G) (l : Fin 5) :
    ∑ j ∈ cut l, cornerRate B G j = 1/2*log2 (cutFactor B G l) := by
  have hb : B ≠ 0 := by positivity
  have hg : G ≠ 0 := by positivity
  fin_cases l <;> simp [cut, cutFactor, cornerRate, log2, Fin.sum_univ_succ,
    Finset.sum_insert, Real.log_mul, Real.log_pow, hb, hg] <;> ring

private theorem quad_diagonal {B G : ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 5 → ℝ)
    (h : ∀ j l, j ≠ l →
      ∑ k, c k * predictor B G k j * predictor B G k l = 0) :
    ∑ k, c k * quad Q (predictor B G k) =
      ∑ j, (∑ k, c k * predictor B G k j * predictor B G k j) * Q j j := by
  calc
    _ = ∑ k, ∑ j, ∑ l, c k * (predictor B G k j * predictor B G k l * Q j l) := by
      simp only [quad, Finset.mul_sum]
    _ = ∑ j, ∑ l, (∑ k, c k * predictor B G k j * predictor B G k l) * Q j l := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_eq_single_of_mem j hj
      intro l _ hl
      rw [h j l hl.symm, zero_mul]

private def cornerCertificate {B G N P q : ℝ} (hB : 1 < B) (hG : 1 < G) (hN : 0 < N) (hq : 0 ≤ q)
    (y : Fin 5 → ℝ) (hy : ∀ i, 0 ≤ y i) (hstationary : stationarity B G y)
    (hfirst : ∀ k, y k ≠ 0 → q * (predictor B G k 0)^2 = q)
    (hpower : ∀ j, P ≤ (N+q)*covariance B G j j + if j = 0 then q else 0) :
    TangentCertificate 3 5 N P where
  sets := cut
  reg := predictor B G
  mult := y
  variance i := (N+q)*cutFactor B G i
  reg_eq := predictor_on_cut
  mult_nn := hy
  variance_ge i := (le_add_of_nonneg_right hq).trans
    (le_mul_of_one_le_right (add_nonneg hN.le hq) (cutFactor_ge_one hB hG i))
  diagonal j l hjl := by
    have hNq : 0 < N+q := by positivity
    have he (k : Fin 5) : y k / ((N+q)*cutFactor B G k)*predictor B G k j*predictor B G k l =
        (N+q)⁻¹*(y k*predictor B G k j*predictor B G k l/cutFactor B G k) := by
      field_simp [hNq.ne', (cutFactor_pos hB.le hG.le k).ne']
    simp only [he, ← Finset.mul_sum, hstationary j l hjl, mul_zero]
  balance := by
    have hNq : 0 < N+q := by positivity
    let c := fun k => y k/((N+q)*cutFactor B G k)
    let diag := fun j => ∑ k, c k * predictor B G k j * predictor B G k j
    have hD (j l : Fin 3) (hjl : j ≠ l) :
        ∑ k, c k * predictor B G k j * predictor B G k l = 0 := by
      calc
        _ = (N+q)⁻¹*∑ k, y k*predictor B G k j*predictor B G k l/cutFactor B G k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by
            dsimp [c]
            field_simp [hNq.ne', (cutFactor_pos hB.le hG.le k).ne']
        _ = 0 := by rw [hstationary j l hjl, mul_zero]
    change (∑ k, c k*(N-(N+q)*cutFactor B G k)) + P*(∑ j, diag j) ≤ 0
    have e (k : Fin 5) :
        c k*(N-(N+q)*cutFactor B G k) =
          -(N+q)*(c k*quad (covariance B G) (predictor B G k)) -
            q*(c k*predictor B G k 0*predictor B G k 0) := by
      rw [← tight_cut hB hG]
      by_cases hz : y k = 0
      · simp [c, hz]
      · have hh := hfirst k hz
        have hq' : q*(c k*predictor B G k 0*predictor B G k 0) = c k*q := by
          calc
            _ = c k*(q*(predictor B G k 0)^2) := by ring
            _ = _ := by rw [hh]
        rw [hq']
        ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [quad_diagonal (covariance B G) c hD]
    change -(N+q)*(∑ j, diag j*covariance B G j j) - q*diag 0 +
      P*(∑ j, diag j) ≤ 0
    have hn (j : Fin 3) : 0 ≤ diag j := by
      apply sum_nonneg
      intro k _
      have hc : 0 ≤ c k := div_nonneg (hy k) (mul_pos hNq (cutFactor_pos hB.le hG.le k)).le
      rw [mul_assoc, ← pow_two]
      exact mul_nonneg hc (sq_nonneg _)
    have h := Finset.sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (hpower j) (hn j))
    have e' (j : Fin 3) : diag j*((N+q)*covariance B G j j+(if j = 0 then q else 0)) =
        (N+q)*(diag j*covariance B G j j) + if j = 0 then q*diag j else 0 := by
      split_ifs <;> ring
    simp only [e', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm (∑ j, diag j) P] at h
    linarith

/-- Operational supporting converse for a nonnegative stationary ray at a corner whose
diagonal powers dominate the prescribed common power. -/
theorem corner_support {B G N P : ℝ} (hB : 1 < B) (hG : 1 < G)
    (hN : 0 < N) (hP : 0 ≤ P) (hpower : ∀ j, P ≤ N*covariance B G j j)
    (y : Fin 5 → ℝ) (hy : ∀ i, 0 ≤ y i) (hstationary : stationarity B G y)
    {R : Fin 3 → ℝ} (hR : R ∈ closure (macFbRegion 3 P N)) :
    (∑ k, y k * ∑ j ∈ cut k, R j) ≤ ∑ k, y k * ∑ j ∈ cut k, cornerRate B G j := by
  have hpow : ∀ j, P ≤ (N+0)*covariance B G j j + if j = 0 then 0 else 0 := by
    simpa using hpower
  have h := (cornerCertificate hB hG hN (q := 0) le_rfl y hy hstationary
    (fun _ _ => by simp) hpow).operational hN hP hR
  change _ ≤ ∑ k, y k*(1/2*log2 ((N+0)*cutFactor B G k/N)) at h
  simp_rw [add_zero, mul_div_cancel_left₀ _ hN.ne', ← cut_rate hB hG] at h
  exact h

theorem corner_support_L {B G N P : ℝ} (hB : 1 < B) (hG : 1 < G)
    (hN : 0 < N) (hP : 0 ≤ P) (hpower : ∀ j, P ≤ N*covariance B G j j)
    {R : Fin 3 → ℝ} (hR : R ∈ closure (macFbRegion 3 P N)) :
    (∑ k, rayL B G k * ∑ j ∈ cut k, R j) ≤
      ∑ k, rayL B G k * ∑ j ∈ cut k, cornerRate B G j :=
  corner_support hB hG hN hP hpower _ (rayL_nonneg hB hG) (stationary_L hB hG) hR

theorem corner_support_U {B G N P : ℝ} (hB : 1 < B) (hG : 1 < G)
    (hN : 0 < N) (hP : 0 ≤ P) (hpower : ∀ j, P ≤ N*covariance B G j j)
    {R : Fin 3 → ℝ} (hR : R ∈ closure (macFbRegion 3 P N)) :
    (∑ k, rayU B G k * ∑ j ∈ cut k, R j) ≤
      ∑ k, rayU B G k * ∑ j ∈ cut k, cornerRate B G j :=
  corner_support hB hG hN hP hpower _ (rayU_nonneg hB hG) (stationary_U hB hG) hR


private theorem sum_weighted_cuts (y : Fin 5 → ℝ) (R : Fin 3 → ℝ) :
    (∑ k, y k * ∑ j ∈ cut k, R j) = ∑ j, weight y j * R j := by
  simp only [Finset.mul_sum, weight]
  have e (k : Fin 5) : (∑ j ∈ cut k, y k * R j) =
      ∑ j : Fin 3, (if j ∈ cut k then y k else 0) * R j := by
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [e, Finset.sum_mul]
  rw [Finset.sum_comm]

def directionalRate (slope : ℝ) (R : Fin 3 → ℝ) : ℝ :=
  R 0 + slope*(R 1+R 2)

private theorem directional_of_weighted {y : Fin 5 → ℝ} (hpos : 0 < weight y 0)
    (hsym : weight y 1 = weight y 2) {R S : Fin 3 → ℝ}
    (h : (∑ k, y k*∑ j ∈ cut k, R j) ≤ ∑ k, y k*∑ j ∈ cut k, S j) :
    directionalRate (direction y) R ≤ directionalRate (direction y) S := by
  rw [sum_weighted_cuts, sum_weighted_cuts] at h
  simp only [Fin.sum_univ_three, ← hsym] at h
  apply le_of_mul_le_mul_left ?_ hpos
  have e (T : Fin 3 → ℝ) : weight y 0*directionalRate (direction y) T =
      weight y 0*T 0 + weight y 1*T 1 + weight y 1*T 2 := by
    unfold directionalRate direction
    field_simp [hpos.ne']
    ring
  rw [e, e]
  linarith only [h]

theorem corner_support_interval {B G N P : ℝ} (hB : 1 < B) (hG : 1 < G)
    (hN : 0 < N) (hP : 0 ≤ P) (hpower : ∀ j, P ≤ N*covariance B G j j)
    {slope : ℝ} (hl : lambdaL B G ≤ slope) (hu : slope ≤ lambdaU B G)
    {R : Fin 3 → ℝ} (hR : R ∈ closure (macFbRegion 3 P N)) :
    directionalRate slope R ≤ directionalRate slope (cornerRate B G) := by
  have hLs : weight (rayL B G) 1 = weight (rayL B G) 2 := by
    rw [weight_second, weight_third]
    rfl
  have hUs : weight (rayU B G) 1 = weight (rayU B G) 2 := by
    rw [weight_second, weight_third]
    unfold rayU
    split <;> rfl
  have hL := directional_of_weighted (weight_first_L_pos hB hG) hLs
    (corner_support_L hB hG hN hP hpower hR)
  have hU := directional_of_weighted (weight_first_U_pos hB hG) hUs
    (corner_support_U hB hG hN hP hpower hR)
  change directionalRate (lambdaL B G) R ≤ _ at hL
  change directionalRate (lambdaU B G) R ≤ _ at hU
  let θ := (slope-lambdaL B G)/(lambdaU B G-lambdaL B G)
  have hd := sub_pos.mpr (lambdaL_lt_lambdaU hB hG)
  have ht : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht' : θ ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hu _)
  have he : (1-θ)*lambdaL B G + θ*lambdaU B G = slope := by
    dsimp [θ]
    field_simp [hd.ne']
    ring
  have e (T : Fin 3 → ℝ) :
      (1-θ)*directionalRate (lambdaL B G) T + θ*directionalRate (lambdaU B G) T =
        directionalRate slope T := by
    unfold directionalRate
    rw [← he]
    ring
  rw [← e R, ← e (cornerRate B G)]
  exact add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hU ht)

/-- The converse interval exists and is nondegenerate at every positive common SNR. -/
theorem all_snr_corner_converse {N P : ℝ} (hN : 0 < N) (hP : 0 < P) :
    ∃ B G : ℝ, 1 < B ∧ 1 < G ∧ power₁ B G = P/N ∧ power₂ B G = P/N ∧
      lambdaL B G < lambdaU B G ∧
      ∀ slope ∈ Set.Icc (lambdaL B G) (lambdaU B G), ∀ R ∈ closure (macFbRegion 3 P N),
        directionalRate slope R ≤ directionalRate slope (cornerRate B G) := by
  obtain ⟨⟨B,G⟩, ⟨hB,hG,h1,h2⟩, _⟩ := existsUnique_powers (div_pos hP hN) (div_pos hP hN)
  refine ⟨B,G,hB,hG,h1,h2,lambdaL_lt_lambdaU hB hG, ?_⟩
  intro slope hslope R hR
  refine corner_support_interval hB hG hN hP.le (fun j => ?_) hslope.1 hslope.2 hR
  fin_cases j <;> simp [covariance, h1, h2, mul_div_cancel₀ P hN.ne']


def splitRate (B G N q : ℝ) : Fin 3 → ℝ :=
  fun j => cornerRate B G j + if j = 0 then 1/2*log2 ((N+q)/N) else 0

/-- The lower ray supplies a converse at the split rate after adding an independent
layer of power `q` to the first diagonal power. -/
theorem split_arc_support {B G N P q : ℝ} (hB : 1 < B) (hG : 1 < G)
    (hN : 0 < N) (hP : 0 ≤ P) (hq : 0 ≤ q)
    (hpower : ∀ j, P ≤ (N+q)*covariance B G j j + if j = 0 then q else 0)
    {R : Fin 3 → ℝ} (hR : R ∈ closure (macFbRegion 3 P N)) :
    directionalRate (lambdaL B G) R ≤ directionalRate (lambdaL B G) (splitRate B G N q) := by
  let y := rayL B G
  have hL (i : Fin 5) (hi : y i ≠ 0) : (0 : Fin 3) ∈ cut i := by
    fin_cases i <;> simp [cut, y, rayL] at hi ⊢
  have hfirst (i : Fin 5) (hi : y i ≠ 0) : q * (predictor B G i 0)^2 = q := by
    rw [predictor_on_cut i 0 (hL i hi), one_pow, mul_one]
  have h := (cornerCertificate hB hG hN hq y (rayL_nonneg hB hG) (stationary_L hB hG)
    hfirst hpower).operational hN hP hR
  apply directional_of_weighted (weight_first_L_pos hB hG) (by
    rw [weight_second, weight_third]
    rfl)
  change (∑ k, y k * ∑ j ∈ cut k, R j) ≤
    ∑ k, y k * ∑ j ∈ cut k, splitRate B G N q j
  change _ ≤ ∑ k, y k*(1/2*log2 ((N+q)*cutFactor B G k/N)) at h
  refine h.trans_eq (Finset.sum_congr rfl (fun k _ => ?_))
  by_cases hk : y k = 0
  · simp [hk]
  · congr 1
    have he := hL k hk
    have hNq : 0 < (N+q)/N := by positivity
    have hlog : 1/2*log2 ((N+q)*cutFactor B G k/N) =
        1/2*log2 (cutFactor B G k) + 1/2*log2 ((N+q)/N) := by
      rw [show (N+q)*cutFactor B G k/N = cutFactor B G k*((N+q)/N) by ring]
      rw [log2, Real.log_mul (cutFactor_pos hB.le hG.le k).ne' hNq.ne']
      unfold log2
      ring
    rw [hlog]
    rw [← cut_rate hB hG]
    simp only [splitRate, Finset.sum_add_distrib, Finset.sum_ite_eq', he, ite_true]


private theorem corner_log_identity {B G : ℝ} (hB : 1 < B) (hG : 1 < G) (j : Sender) :
    2*cornerRate B G j*Real.log 2 =
      (senderDimension j : ℝ)*Real.log (senderModulus (Real.sqrt B) (Real.sqrt G) j) := by
  have hb : 0 ≤ B := by linarith
  have hg : 0 ≤ G := by linarith
  have ht : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  fin_cases j <;> simp [cornerRate, log2, senderDimension, senderModulus, Real.log_sqrt hb,
    Real.log_sqrt hg] <;> field_simp [ht] <;> ring

private theorem cornerRate_pos {B G : ℝ} (hB : 1 < B) (hG : 1 < G) (j : Sender) :
    0 < cornerRate B G j := by
  have hb := Real.log_pos hB
  have hg := Real.log_pos hG
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  fin_cases j <;> simp [cornerRate, log2] <;> positivity

/-- The deterministic four-mode codes achieve the exact unsplit corner in the closure
of the frozen linear-feedback region, including at the stationary power boundary. -/
theorem corner_mem_linearClosure {B G N P : ℝ} (hB : 1 < B) (hG : 1 < G)
    (hN : 0 < N) (hpower : ∀ j, N*covariance B G j j ≤ P) :
    cornerRate B G ∈ closure (macLinearFbRegion 3 P N) := by
  let a (k : ℕ) : ℝ := 1 - 1/((k : ℝ)+2)
  let b (k : ℕ) := 1+(B-1)*a k
  let g (k : ℕ) := 1+(G-1)*a k
  let R (k : ℕ) (j : Sender) := a k*cornerRate (b k) (g k) j
  have ha (k : ℕ) : 0 < a k ∧ a k < 1 := by
    have h0 : 0 < (k : ℝ)+2 := by positivity
    have h1 : 1/((k : ℝ)+2) < 1 := (div_lt_one h0).mpr (by linarith [k.cast_nonneg (α := ℝ)])
    exact ⟨sub_pos.mpr h1, sub_lt_self _ (by positivity)⟩
  have hb (k : ℕ) : 1 < b k ∧ b k < B := by
    constructor
    · dsimp [b]; exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hB) (ha k).1)
    · dsimp [b]
      nlinarith only [mul_pos (sub_pos.mpr hB) (sub_pos.mpr (ha k).2)]
  have hg (k : ℕ) : 1 < g k ∧ g k < G := by
    constructor
    · dsimp [g]; exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hG) (ha k).1)
    · dsimp [g]
      nlinarith only [mul_pos (sub_pos.mpr hG) (sub_pos.mpr (ha k).2)]
  have hka : Filter.Tendsto a Filter.atTop (𝓝 1) := by
    have ht : Filter.Tendsto (fun k : ℕ => (1 : ℝ)/((k : ℝ)+1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ)/((k : ℝ)+2)) Filter.atTop (𝓝 0) := by
      convert ht.comp (Filter.tendsto_add_atTop_nat 1) using 1
      funext k
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    simpa [a] using h0.const_sub 1
  have hkb : Filter.Tendsto b Filter.atTop (𝓝 B) := by
    simpa [b] using (hka.const_mul (B-1)).const_add 1
  have hkg : Filter.Tendsto g Filter.atTop (𝓝 G) := by
    simpa [g] using (hka.const_mul (G-1)).const_add 1
  have hkr : Filter.Tendsto R Filter.atTop (𝓝 (cornerRate B G)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hlB := ((Real.continuousAt_log (zero_lt_one.trans hB).ne').tendsto.comp hkb).div_const (Real.log 2)
    have hlG := ((Real.continuousAt_log (zero_lt_one.trans hG).ne').tendsto.comp hkg).div_const (Real.log 2)
    fin_cases j
    · simpa [R, cornerRate, log2] using hka.mul hlB
    · simpa [R, cornerRate, log2] using hka.mul (hlG.div_const 2)
    · simpa [R, cornerRate, log2] using hka.mul (hlG.div_const 2)
  refine mem_closure_of_tendsto hkr (Filter.Eventually.of_forall fun k => ?_)
  have hb0 : 0 ≤ b k := by linarith [(hb k).1]
  have hg0 : 0 ≤ g k := by linarith [(hg k).1]
  have eb := Real.sq_sqrt hb0
  have eg := Real.sq_sqrt hg0
  have hbs : 1 < Real.sqrt (b k) := by
    nlinarith [Real.sqrt_nonneg (b k), (hb k).1]
  have hgs : 1 < Real.sqrt (g k) := by
    nlinarith [Real.sqrt_nonneg (g k), (hg k).1]
  apply fourMode_strict_achievable hbs hgs hN
  · rw [eb,eg]
    have h1 := (power₁_lt_left (hb k).1.le (hg k).1.le (hb k).2).trans_le
      (power₁_mono_right hB.le (hg k).1.le (hg k).2.le)
    have h2 := (power₂_lt_left (hb k).1.le (hg k).1 (hb k).2).trans
      (power₂_lt_right hB.le (hg k).1.le (hg k).2)
    intro j
    have hh : covariance (b k) (g k) j j < covariance B G j j := by
      fin_cases j
      · exact h1
      · exact h2
      · exact h2
    exact (mul_lt_mul_of_pos_left hh hN).trans_le (hpower j)
  · intro j
    exact mul_nonneg (ha k).1.le (cornerRate_pos (hb k).1 (hg k).1 j).le
  · intro j
    rw [← corner_log_identity (hb k).1 (hg k).1]
    have hh := mul_lt_mul_of_pos_right (ha k).2 (cornerRate_pos (hb k).1 (hg k).1 j)
    have ht := mul_lt_mul_of_pos_right hh (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    dsimp [R]
    linarith only [ht]


private theorem linearRegion_subset_feedback (N P : ℝ) :
    macLinearFbRegion 3 P N ⊆ macFbRegion 3 P N := by
  intro R hR
  refine ⟨hR.1,?_⟩
  intro δ hδ
  obtain ⟨n₀, hn₀⟩ := hR.2 δ hδ
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨C,_,hp,he⟩ := hn₀ n hn
  exact ⟨C,fun h => Bool.noConfusion h,hp,he⟩

/-- At each positive common SNR, the linear-feedback corner attains the feedback
support function on the entire interval between the two rays. -/
theorem all_snr_corner {N P : ℝ} (hN : 0 < N) (hP : 0 < P) :
    ∃ B G : ℝ, 1 < B ∧ 1 < G ∧ power₁ B G = P/N ∧ power₂ B G = P/N ∧
      lambdaL B G < lambdaU B G ∧ cornerRate B G ∈ closure (macLinearFbRegion 3 P N) ∧
      ∀ slope ∈ Set.Icc (lambdaL B G) (lambdaU B G),
        IsGreatest ((directionalRate slope) '' closure (macFbRegion 3 P N))
          (directionalRate slope (cornerRate B G)) := by
  obtain ⟨B,G,hB,hG,h1,h2,hinterval,h⟩ := all_snr_corner_converse hN hP
  have hp (j : Fin 3) : N*covariance B G j j ≤ P := by
    fin_cases j <;> simp [covariance, h1, h2, mul_div_cancel₀ P hN.ne']
  have hmem := corner_mem_linearClosure hB hG hN hp
  refine ⟨B,G,hB,hG,h1,h2,hinterval,hmem,fun slope hs => ?_⟩
  exact ⟨⟨_, closure_mono (linearRegion_subset_feedback N P) hmem, rfl⟩,
    fun _ ⟨R,hR,he⟩ => he ▸ h slope hs R hR⟩


/-- At any admissible split power, the algebraic parameters are uniquely determined
by the two effective power budgets and give an operational upper support bound. -/
theorem all_snr_split_converse {N P q : ℝ} (hN : 0 < N) (hq : 0 < q) (hqP : q < P) :
    ∃ B G : ℝ, 1 < B ∧ 1 < G ∧ power₁ B G = (P-q)/(N+q) ∧ power₂ B G = P/(N+q) ∧
      ∀ R ∈ closure (macFbRegion 3 P N),
        directionalRate (lambdaL B G) R ≤ directionalRate (lambdaL B G) (splitRate B G N q) := by
  have hNq : 0 < N+q := by positivity
  have hP : 0 < P := hq.trans hqP
  obtain ⟨⟨B,G⟩,⟨hB,hG,h1,h2⟩,_⟩ :=
    existsUnique_powers (div_pos (sub_pos.mpr hqP) hNq) (div_pos hP hNq)
  refine ⟨B,G,hB,hG,h1,h2,fun R hR => ?_⟩
  apply split_arc_support hB hG hN hP.le hq.le _ hR
  intro j
  fin_cases j <;> simp [covariance, h1, h2, mul_div_cancel₀ _ hNq.ne']

private theorem log2_continuousAt {x : ℝ} (hx : x ≠ 0) : ContinuousAt log2 x :=
  (Real.continuousAt_log hx).div_const _

private theorem cornerRate_continuousOn {α : Type*} [TopologicalSpace α] {S : Set α}
    {B G : α → ℝ} (hB : ContinuousOn B S) (hG : ContinuousOn G S)
    (hb : ∀ x ∈ S, B x ≠ 0) (hg : ∀ x ∈ S, G x ≠ 0) :
    ContinuousOn (fun x => cornerRate (B x) (G x)) S := by
  apply continuousOn_pi.mpr
  intro j x hx
  have h₁ := (log2_continuousAt (hb x hx)).comp_continuousWithinAt (hB x hx)
  have h₂ := ((log2_continuousAt (hg x hx)).comp_continuousWithinAt (hG x hx)).div_const 2
  fin_cases j
  · exact h₁
  · exact h₂
  · exact h₂

/-- The split rate belongs to the closure of the frozen linear-feedback region
whenever the stationary diagonal powers plus the auxiliary budget fit. -/
theorem splitRate_mem_linearClosure {B G N P q : ℝ} (hB : 1 < B) (hG : 1 < G)
    (hN : 0 < N) (hq : 0 < q)
    (hp : ∀ j, (q+N)*covariance B G j j+(if j = 0 then q else 0) ≤ P) :
    splitRate B G N q ∈ closure (macLinearFbRegion 3 P N) := by
  let b (t : ℝ) := 1+(B-1)*t
  let g (t : ℝ) := 1+(G-1)*t
  let s := 1/2*Real.log ((q+N)/N)
  let R (t : ℝ) (j : Sender) := t*cornerRate (b t) (g t) j +
    (if j = 0 then (t*s)/Real.log 2 else 0)
  have hs : 0 < s := by
    dsimp [s]
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hN).2 (by linarith)))
  have hb (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 1 < b t ∧ b t < B := by
    dsimp [b]
    constructor
    · linarith [mul_pos (sub_pos.mpr hB) ht.1]
    · nlinarith only [mul_pos (sub_pos.mpr hB) (sub_pos.mpr ht.2)]
  have hg (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 1 < g t ∧ g t < G := by
    dsimp [g]
    constructor
    · linarith [mul_pos (sub_pos.mpr hG) ht.1]
    · nlinarith only [mul_pos (sub_pos.mpr hG) (sub_pos.mpr ht.2)]
  have hc : ContinuousOn R (Set.Icc 0 1) := by
    have hbc : Continuous b := by unfold b; fun_prop
    have hgc : Continuous g := by unfold g; fun_prop
    have h := cornerRate_continuousOn (S := Set.Icc 0 1) hbc.continuousOn hgc.continuousOn
      (fun t ht => by
        have h : 0 ≤ t := ht.1
        dsimp [b]
        positivity [sub_pos.mpr hB])
      (fun t ht => by
        have h : 0 ≤ t := ht.1
        dsimp [g]
        positivity [sub_pos.mpr hG])
    apply continuousOn_pi.mpr
    intro j
    have hfj := continuousOn_pi.mp h j
    apply (continuous_id.continuousOn.mul hfj).add
    by_cases hj : j = 0 <;> simp only [hj, ite_true, ite_false]
    · exact ((continuous_id.mul continuous_const).div_const _).continuousOn
    · exact continuousOn_const
  have hR1 : R 1 = splitRate B G N q := by
    have eb : b 1 = B := by dsimp [b]; ring
    have eg : g 1 = G := by dsimp [g]; ring
    funext j
    simp only [R, eb, eg, one_mul, splitRate]
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      unfold s log2
      rw [add_comm q N]
      ring
    · simp [hj]
  have hi : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one,le_rfl⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp hi
  rw [← hR1]
  refine mem_closure_of_tendsto ((hc 1 ⟨zero_le_one,le_rfl⟩).mono Set.Ioo_subset_Icc_self)
    (Filter.mem_of_superset self_mem_nhdsWithin ?_)
  intro t ht
  have hb₀ : 0 ≤ b t := by linarith [(hb t ht).1]
  have hg₀ : 0 ≤ g t := by linarith [(hg t ht).1]
  have hbs : 1 < Real.sqrt (b t) := by
    nlinarith [Real.sq_sqrt hb₀, Real.sqrt_nonneg (b t), (hb t ht).1]
  have hgs : 1 < Real.sqrt (g t) := by
    nlinarith [Real.sq_sqrt hg₀, Real.sqrt_nonneg (g t), (hg t ht).1]
  change IsMacFbAchievable 3 P N true (R t)
  refine fourMode_split_strict hbs hgs hN hq (mul_pos ht.1 hs)
    (show t*s < s from mul_lt_of_lt_one_left hs ht.2) ?_
    (fun j => t*cornerRate (b t) (g t) j) ?_ ?_
  · rw [Real.sq_sqrt hb₀,Real.sq_sqrt hg₀]
    have h₁ := (power₁_lt_left (hb t ht).1.le (hg t ht).1.le (hb t ht).2).trans_le
      (power₁_mono_right hB.le (hg t ht).1.le (hg t ht).2.le)
    have h₂ := (power₂_lt_left (hb t ht).1.le (hg t ht).1 (hb t ht).2).trans
      (power₂_lt_right hB.le (hg t ht).1.le (hg t ht).2)
    intro j
    specialize hp j
    have he : covariance (b t) (g t) j j < covariance B G j j := by
      fin_cases j
      · exact h₁
      · exact h₂
      · exact h₂
    exact (add_lt_add_left (mul_lt_mul_of_pos_left he (by positivity)) _).trans_le hp
  · exact fun j => mul_pos ht.1 (cornerRate_pos (hb t ht).1 (hg t ht).1 j)
  · intro j
    rw [← corner_log_identity (hb t ht).1 (hg t ht).1]
    have hh := mul_lt_of_lt_one_left (cornerRate_pos (hb t ht).1 (hg t ht).1 j) ht.2
    nlinarith only [mul_lt_mul_of_pos_right hh (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

/-- At every positive common SNR, linear feedback attains the unrestricted feedback
maximum for each slope from zero up to the unsplit corner's upper supporting ray. -/
theorem all_snr_continuum {N P : ℝ} (hN : 0 < N) (hP : 0 < P) :
    ∃ B G : ℝ, 1 < B ∧ 1 < G ∧ power₁ B G = P/N ∧ power₂ B G = P/N ∧
      ∀ slope ∈ Set.Icc 0 (lambdaU B G), ∃ R ∈ closure (macLinearFbRegion 3 P N),
        IsGreatest (directionalRate slope '' closure (macFbRegion 3 P N)) (directionalRate slope R) := by
  obtain ⟨B,G,hB,hG,hBpow,hGpow,_,hcorner,hupper⟩ := all_snr_corner hN hP
  obtain ⟨bg,hbg,hL,hpow,hstrict,hend⟩ := continuous_split_parameters hP hN
  let L (q : ℝ) := lambdaL (bg q).1 (bg q).2
  let R (q : ℝ) := splitRate (bg q).1 (bg q).2 N q
  have hp₀ : (0 : ℝ) ∈ Set.Ico 0 P := ⟨le_rfl,hP⟩
  have hstart : L 0 = lambdaL B G := by
    have hh := hpow 0 (Set.Ico_subset_Icc_self hp₀)
    have he : (bg 0).1 = B ∧ (bg 0).2 = G := by
      have eq := power_map_bijective.injOn (x₁ := bg 0) (x₂ := (B,G))
        (hstrict 0 hp₀) ⟨hB,hG⟩ (Prod.ext (by simpa [hBpow] using hh.2.2.1)
          (by simpa [hGpow] using hh.2.2.2))
      exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    simp [L,he.1,he.2]
  have hRc : ContinuousOn R (Set.Icc 0 P) := by
    have hb : ContinuousOn (fun q => cornerRate (bg q).1 (bg q).2) (Set.Icc 0 P) :=
      cornerRate_continuousOn hbg.fst hbg.snd
        (fun q hq => (zero_lt_one.trans_le (hpow q hq).1).ne')
        (fun q hq => (zero_lt_one.trans_le (hpow q hq).2.1).ne')
    have hl : ContinuousOn (fun q => log2 ((N+q)/N)) (Set.Icc 0 P) := by
      intro q hq
      have hq' : 0 ≤ q := hq.1
      exact (log2_continuousAt (by positivity)).comp_continuousWithinAt
        ((continuous_const.add continuous_id).div_const N).continuousWithinAt
    apply continuousOn_pi.mpr
    intro j
    apply (continuousOn_pi.mp hb j).add
    by_cases hj : j = 0
    · simpa only [R, splitRate, hj, ite_true] using hl.const_mul (1/2)
    · simpa only [R, splitRate, hj, ite_false] using
        (continuousOn_const (c := (0 : ℝ)) (s := Set.Icc (0 : ℝ) P))
  have hinterior (q : ℝ) (hq : q ∈ Set.Ioo 0 P) :
      R q ∈ closure (macLinearFbRegion 3 P N) ∧
      ∀ T ∈ closure (macFbRegion 3 P N), directionalRate (L q) T ≤ directionalRate (L q) (R q) := by
    have hq' : q ∈ Set.Icc 0 P := Set.Ioo_subset_Icc_self hq
    have ⟨hb,hg⟩ := hstrict q ⟨hq.1.le,hq.2⟩
    have ⟨_,_,e₁,e₂⟩ := hpow q hq'
    have hNq : 0 < N+q := add_pos hN hq.1
    refine ⟨splitRate_mem_linearClosure hb hg hN hq.1 ?_,?_⟩
    · intro j
      fin_cases j <;> simp [covariance,e₁,e₂, add_comm q N,mul_div_cancel₀ _ hNq.ne']
    · obtain ⟨b,g,hb',hg',e₁',e₂',h⟩ := all_snr_split_converse hN hq.1 hq.2
      have he : bg q = (b,g) := power_map_bijective.injOn ⟨hb,hg⟩ ⟨hb',hg'⟩
        (Prod.ext (e₁.trans e₁'.symm) (e₂.trans e₂'.symm))
      simpa only [L,R,he] using h
  have hclosed (q : ℝ) (hq : q ∈ Set.Icc 0 P) :
      R q ∈ closure (macLinearFbRegion 3 P N) ∧
      ∀ T ∈ closure (macFbRegion 3 P N), directionalRate (L q) T ≤ directionalRate (L q) (R q) := by
    have hq' : q ∈ closure (Set.Ioo 0 P) := by rwa [closure_Ioo hP.ne]
    have := mem_closure_iff_nhdsWithin_neBot.mp hq'
    have hr := (hRc q hq).mono Set.Ioo_subset_Icc_self
    have hl : Filter.Tendsto L (𝓝[Set.Ioo 0 P] q) (𝓝 (L q)) :=
      (hL q hq).mono Set.Ioo_subset_Icc_self
    have he : ∀ᶠ q' in 𝓝[Set.Ioo 0 P] q,
        R q' ∈ closure (macLinearFbRegion 3 P N) ∧
        ∀ T ∈ closure (macFbRegion 3 P N), directionalRate (L q') T ≤ directionalRate (L q') (R q') :=
      Filter.mem_of_superset self_mem_nhdsWithin fun q' hq' => hinterior q' hq'
    refine ⟨by simpa only [closure_closure] using mem_closure_of_tendsto hr (he.mono fun _ h => h.1),?_⟩
    intro T hT
    have hr' (j : Fin 3) := tendsto_pi_nhds.mp hr j
    have hconst (x : ℝ) : Filter.Tendsto (fun _ : ℝ => x) (𝓝[Set.Ioo 0 P] q) (𝓝 x) :=
      tendsto_const_nhds
    exact le_of_tendsto_of_tendsto
      ((hconst (T 0)).add (hl.mul (hconst (T 1+T 2))))
      ((hr' 0).add (hl.mul ((hr' 1).add (hr' 2)))) (he.mono fun _ h => h.2 T hT)
  refine ⟨B,G,hB,hG,hBpow,hGpow,?_⟩
  intro slope hs
  by_cases hl : lambdaL B G ≤ slope
  · exact ⟨cornerRate B G,hcorner,hupper slope ⟨hl,hs.2⟩⟩
  · have hEnd : L P = 0 := hend
    have hsl : slope ∈ Set.Icc (L P) (L 0) := by
      rw [hEnd,hstart]
      exact ⟨hs.1,le_of_not_ge hl⟩
    obtain ⟨q,hq,rfl⟩ := intermediate_value_Icc' hP.le hL hsl
    obtain ⟨hr,hmax⟩ := hclosed q hq
    exact ⟨R q,hr,
      ⟨⟨R q,closure_mono (linearRegion_subset_feedback N P) hr,rfl⟩,
        fun _ ⟨T,hT,hx⟩ => hx ▸ hmax T hT⟩⟩


end

run_cmd do
  for decl in #[``tight_cut, ``power_map_bijective, ``equal_power_curve, ``stationary_L, ``stationary_U,
      ``lambdaL_lt_lambdaU, ``fixed_u_code_converse, ``fixed_u_averaged_converse,
      ``corner_support_L, ``corner_support_U, ``all_snr_corner_converse, ``split_arc_support, ``all_snr_split_converse,
      ``fourModeCode_linear, ``information_tendsto, ``fourMode_stationary_energy,
      ``fourMode_strict_achievable, ``corner_mem_linearClosure, ``all_snr_corner,
      ``fourMode_base_family, ``messageCount, ``splitMessageEquiv,
      ``empiricalEnergy_memLp, ``empiricalEnergy_mean,
      ``gaussian_overlay_error_bound, ``truncate_first_user, ``fourMode_split_strict,
      ``continuous_split_parameters, ``splitRate_mem_linearClosure, ``all_snr_continuum,
      ``select_split_codebook, ``split_effective_noise, ``splitCode_decode_of_stages,
      ``splitInput_secondMoment, ``splitConditionalEnergy_mean, ``splitInput_hasGaussianLaw,
      ``splitConditionalEnergy_variance, ``gaussian_overlay_base_error, ``derandomize_gaussian_overlay] do
    let axs ← Lean.collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on nonstandard axioms: {extra}"

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
