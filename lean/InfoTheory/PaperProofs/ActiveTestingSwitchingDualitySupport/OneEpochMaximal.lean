module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.BerryEsseen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit mΩ in
theorem epochWalk_add_one (X : ℕ → Ω → ℝ) (n : ℕ) :
    epochWalk X (n+1) = epochWalk X n + X n := by
  funext ω
  exact Finset.sum_range_succ (fun k => X k ω) n

omit [IsProbabilityMeasure μ] in
theorem epochWalk_memLp (X : ℕ → Ω → ℝ) (hX : ∀ k, MemLp (X k) 2 μ)
    (n : ℕ) : MemLp (epochWalk X n) 2 μ := by
  exact memLp_finsetSum (Finset.range n) fun k _ => hX k

private theorem centered_prefix_martingale (X : ℕ → Ω → ℝ)
    (hX : ∀ k, StronglyMeasurable (X k)) (hind : iIndepFun X μ)
    (hmom : ∀ k, MemLp (X k) 2 μ) (hmean : ∀ k, (∫ ω, X k ω ∂μ) = 0) :
    Martingale (fun n => epochWalk X (n+1)) (Filtration.natural X hX) μ := by
  let G := Filtration.natural X hX
  have hAd : StronglyAdapted G (fun n => epochWalk X (n+1)) := by
    intro n
    exact Finset.stronglyMeasurable_fun_sum (Finset.range (n+1)) fun k hk =>
      (Filtration.stronglyAdapted_natural (u := X) hX k).mono
        (G.mono (Finset.mem_range_succ_iff.mp hk))
  have hI n := (epochWalk_memLp X hmom (n+1)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  apply martingale_nat hAd hI
  intro n
  rw [epochWalk_add_one X (n+1)]
  have heX := iIndepFun.condExp_natural_ae_eq_of_lt hX hind (Nat.lt_succ_self n)
  change μ[X (n+1) | G n] =ᵐ[μ] fun _ => ∫ ω, X (n+1) ω ∂μ at heX
  rw [hmean (n+1)] at heX
  have hself := condExp_of_stronglyMeasurable (G.le n) (hAd n) (hI n)
  filter_upwards [heX, condExp_add (hI n) ((hmom (n+1)).integrable (by norm_num)) (G n)]
    with ω hx hadd
  simp [Pi.add_apply, hadd, hself, hx]

private theorem square_martingale_submartingale {G : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : Martingale W G μ) (h : ∀ n, MemLp (W n) 2 μ) :
    Submartingale (fun n ω => (W n ω)^2) G μ := by
  refine ⟨fun n => (hW.stronglyMeasurable n).pow 2, ?_, fun n => (h n).integrable_sq⟩
  intro i j hij
  have hcv : ConvexOn ℝ Set.univ (fun x : ℝ => x^2) := (by decide : Even (2:ℕ)).convexOn_pow
  have hJ := hcv.map_condExp_le_univ (G.le i) (continuous_id.pow 2).lowerSemicontinuous
    (hW.integrable j) (h j).integrable_sq
  filter_upwards [hJ,hW.condExp_ae_eq hij] with ω hk he
  simpa only [Function.comp_def, he] using hk

/-- The two-sided finite maximum of a square-integrable martingale is
bounded by its terminal second moment divided by the squared threshold. -/
theorem square_martingale_absolute_crossing {G : Filtration ℕ mΩ} (W : ℕ → Ω → ℝ)
    (hW : Martingale W G μ) (hLp : ∀ n, MemLp (W n) 2 μ)
    {b : ℝ} (hb : 0 < b) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, b ≤ |W n ω|} ≤ (∫ ω, (W N ω)^2 ∂μ) / b^2 := by
  let c : ℝ≥0 := ⟨b^2,sq_nonneg _⟩
  let E := {ω | (c : ℝ) ≤ (Finset.range (N+1)).sup' Finset.nonempty_range_add_one
    (fun n => (W n ω)^2)}
  have hs : {ω | ∃ n ≤ N, b ≤ |W n ω|} ⊆ E := by
    rintro ω ⟨n,hn,hnW⟩
    apply le_trans _ (Finset.le_sup' (fun k => (W k ω)^2) (Finset.mem_range_succ_iff.mpr hn))
    change b^2 ≤ (W n ω)^2
    rw [← sq_abs (W n ω)]
    exact pow_le_pow_left₀ hb.le hnW _
  have hd := maximal_ineq (square_martingale_submartingale hW hLp)
    (fun n ω => sq_nonneg (W n ω)) (ε := c) N
  change c * μ E ≤ ENNReal.ofReal (∫ ω in E, (W N ω)^2 ∂μ) at hd
  have hu : 0 ≤ ∫ ω in E, (W N ω)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hD := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hu] at hD
  change b^2 * μ.real E ≤ ∫ ω in E, (W N ω)^2 ∂μ at hD
  have hIt : (∫ ω in E, (W N ω)^2 ∂μ) ≤ ∫ ω, (W N ω)^2 ∂μ :=
    setIntegral_le_integral (hLp N).integrable_sq (ae_of_all _ fun ω => sq_nonneg (W N ω))
  apply (measureReal_mono hs).trans
  exact (le_div_iff₀ (sq_pos_of_pos hb)).mpr (by simpa [mul_comm] using hD.trans hIt)

/-- Kolmogorov's two-sided maximal estimate, derived from independent
centered increments on the original probability space. It accommodates
nonidentical increments and specializes to the i.i.d. model. -/
theorem epoch_walk_absolute_crossing (X : ℕ → Ω → ℝ)
    (hX : ∀ k, StronglyMeasurable (X k)) (hind : iIndepFun X μ)
    (hmom : ∀ k, MemLp (X k) 2 μ) (hmean : ∀ k, (∫ ω, X k ω ∂μ) = 0)
    {b : ℝ} (hb : 0 < b) (N : ℕ) :
    μ.real {ω | ∃ n ≤ N, b ≤ |epochWalk X n ω|} ≤
      (∑ k ∈ Finset.range N, variance (X k) μ) / b^2 := by
  cases N with
  | zero =>
    suffices hE : {ω | ∃ n ≤ 0, b ≤ |epochWalk X n ω|} = ∅ by
      rw [hE]
      simp
    ext ω
    simp [epochWalk, hb.not_ge]
  | succ N =>
    have h := square_martingale_absolute_crossing (fun n => epochWalk X (n+1))
      (centered_prefix_martingale X hX hind hmom hmean) (fun n => epochWalk_memLp X hmom _)
      hb N
    have hInc : {ω | ∃ n ≤ N.succ, b ≤ |epochWalk X n ω|} ⊆
        {ω | ∃ n ≤ N, b ≤ |epochWalk X (n+1) ω|} := by
      rintro ω ⟨_ | n,hn,hw⟩
      · exfalso
        exact hb.not_ge (by simpa [epochWalk] using hw)
      · exact ⟨n,Nat.le_of_succ_le_succ hn,hw⟩
    have hW := epochWalk_memLp X hmom N.succ
    have hZero : (∫ ω, epochWalk X N.succ ω ∂μ) = 0 := by
      unfold epochWalk
      rw [integral_finsetSum]
      · simp [hmean]
      · exact fun k _ => (hmom k).integrable (by norm_num)
    have hVar : variance (epochWalk X N.succ) μ =
        ∑ k ∈ Finset.range N.succ, variance (X k) μ := by
      have hP := IndepFun.variance_sum (μ := μ) (s := Finset.range N.succ)
        (fun k _ => hmom k) (fun i _ j _ hij => hind.indepFun hij)
      have hsum : (∑ i ∈ Finset.range N.succ, X i) = epochWalk X N.succ := by
        funext ω
        simp only [epochWalk, Finset.sum_apply]
      rwa [hsum] at hP
    rw [variance_eq_integral hW.aemeasurable, hZero] at hVar
    simp only [sub_zero] at hVar
    rw [hVar] at h
    exact (measureReal_mono hInc).trans h

private theorem dyadic_window_cover (N n : ℕ) (hN : 0 < N) (hn : N ≤ n) :
    ∃ j : ℕ, 2^j*N ≤ n ∧ n ≤ 2^(j+1)*N := by
  induction n, hn using Nat.le_induction with
  | base =>
      exact ⟨0, by simp, by simp; omega⟩
  | succ n hn ih =>
      obtain ⟨j,h₁,h₂⟩ := ih
      by_cases h : n+1 ≤ 2^(j+1)*N
      · exact ⟨j,h₁.trans (Nat.le_succ n),h⟩
      · refine ⟨j+1,le_of_lt (lt_of_not_ge h),?_⟩
        have he : 2^(j+1+1)*N = 2*(2^(j+1)*N) := by rw [pow_succ']; ring
        have hpos : 0 < 2^(j+1)*N := Nat.mul_pos (by positivity) hN
        rw [he]
        omega

private theorem measureReal_union_of_geometric_bound (E : ℕ → Set Ω) {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ j, μ.real (E j) ≤ K*(1/2 : ℝ)^j) :
    μ.real (⋃ j, E j) ≤ 2*K := by
  have hs : Summable (fun j : ℕ => (1/2 : ℝ)^j) :=
    summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)
  have hp j : μ (E j) ≤ ENNReal.ofReal (K*(1/2 : ℝ)^j) := by
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr (hE j)
  have hh : μ (⋃ j, E j) ≤ ENNReal.ofReal (2*K) := by
    calc
      _ ≤ ∑' j, μ (E j) := measure_iUnion_le _
      _ ≤ ∑' j, ENNReal.ofReal (K*(1/2 : ℝ)^j) := tsum_le_tsum hp
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left K),
          tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)]
        rw [show (1 - (1/2 : ℝ))⁻¹ = 2 by norm_num, mul_comm K]
  have h2K : 0 ≤ 2*K := by positivity
  simpa only [measureReal_def, ENNReal.toReal_ofReal h2K] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

/-- Dyadic summation converts the finite Kolmogorov inequality to the
linear-boundary all-time estimate used outside the central window. -/
theorem epoch_walk_linear_boundary (W : ℕ → Ω → ℝ) {v b : ℝ} (hv : 0 ≤ v) (hb : 0 < b)
    (hmax : ∀ (t : ℕ) (a : ℝ), 0 < a →
      μ.real {ω | ∃ n ≤ t, a ≤ |W n ω|} ≤ (t : ℝ)*v/a^2)
    {N : ℕ} (hN : 0 < N) :
    μ.real {ω | ∃ t ≥ N, b*(t : ℝ) ≤ |W t ω|} ≤ 4*v/(b^2*(N:ℝ)) := by
  let E (j : ℕ) : Set Ω := {ω | ∃ n ≤ 2^(j+1)*N, b*((2^j*N:ℕ):ℝ) ≤ |W n ω|}
  let K := 2*v/(b^2*(N:ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsub : {ω | ∃ t ≥ N, b*(t : ℝ) ≤ |W t ω|} ⊆ ⋃ j, E j := by
    rintro ω ⟨n,hn,hW⟩
    obtain ⟨j,hl,hu⟩ := dyadic_window_cover N n hN hn
    apply mem_iUnion.mpr
    exact ⟨j,n,hu,(mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hb.le).trans hW⟩
  have hBd j : μ.real (E j) ≤ K*(1/2 : ℝ)^j := by
    refine (hmax (2^(j+1)*N) (b*((2^j*N:ℕ):ℝ)) (by positivity)).trans ?_
    apply le_of_eq
    have hpow : (2:ℝ)^j ≠ 0 := by positivity
    have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    dsimp [K]
    push_cast
    rw [pow_succ', div_pow, one_pow]
    field_simp [hpow,hNr,hb.ne']
  calc
    _ ≤ μ.real (⋃ j, E j) := measureReal_mono hsub
    _ ≤ 2*K := measureReal_union_of_geometric_bound E hK hBd
    _ = _ := by dsimp [K]; ring

section Window

variable (W₁ W₂ : ℕ → Ω → ℝ)

/-- The actual first entrance event into the target box, over all
nonnegative integer times, with unit drift only in the first coordinate. -/
def oneEpochHit (x₁ x₂ h : ℝ) : Set Ω :=
  {ω | ∃ t : ℕ, |x₁-(t:ℝ)+W₁ t ω| ≤ h ∧ |x₂+W₂ t ω| ≤ h}

omit mΩ in
/-- In the central time window, a hit forces either a maximal
transverse displacement or a small transverse offset at the single
deterministic left endpoint. This step is pathwise. -/
theorem one_epoch_window_hit (x₂ h Δ : ℝ) (lo hi : ℕ) :
    {ω | ∃ t : ℕ, lo ≤ t ∧ t ≤ hi ∧ |x₂+W₂ t ω| ≤ h} ⊆
      {ω | ∃ k ≤ hi-lo, Δ < |W₂ (lo+k) ω - W₂ lo ω|} ∪
        {ω | |x₂+W₂ lo ω| ≤ h+Δ} := by
  rintro ω ⟨t,hlo,hhi,ht⟩
  by_cases hD : Δ < |W₂ t ω - W₂ lo ω|
  · exact Or.inl ⟨t-lo,Nat.sub_le_sub_right hhi lo,by simpa [Nat.add_sub_of_le hlo] using hD⟩
  · apply Or.inr
    calc
      |x₂+W₂ lo ω| = |(x₂+W₂ t ω) - (W₂ t ω-W₂ lo ω)| := by ring_nf
      _ ≤ |x₂+W₂ t ω| + |W₂ t ω-W₂ lo ω| := abs_sub _ _
      _ ≤ h+Δ := add_le_add ht (le_of_not_gt hD)

omit mΩ in
/-- The negative-drift-side case requires the first noise coordinate
to cross a constant boundary early or a linear boundary late. -/
theorem one_epoch_negative_start (x₁ x₂ h m : ℝ) (N : ℕ)
    (hm : 0 ≤ m) (hx : x₁ ≤ -(m/2)) (hh : h ≤ m/4) :
    oneEpochHit W₁ W₂ x₁ x₂ h ⊆
      {ω | ∃ t ≤ N, m/4 ≤ |W₁ t ω|} ∪
        {ω | ∃ t ≥ N, (t:ℝ) ≤ |W₁ t ω|} := by
  rintro ω ⟨t,hx₁,_⟩
  have hb := (abs_le.mp hx₁).1
  have hW : (t:ℝ)+m/4 ≤ W₁ t ω := by linarith
  have hhW : (t:ℝ)+m/4 ≤ |W₁ t ω| := hW.trans (le_abs_self _)
  by_cases ht : t ≤ N
  · exact Or.inl ⟨t,ht,by linarith [show 0 ≤ (t:ℝ) by positivity]⟩
  · exact Or.inr ⟨t,le_of_lt (lt_of_not_ge ht),by linarith⟩

omit mΩ in
/-- When the first starting value is small, either the second walk
makes a displacement of order m before the cutoff or the first walk
crosses a fixed linear boundary after it. -/
theorem one_epoch_transverse_start (x₁ x₂ h m : ℝ) (N : ℕ)
    (hN : m ≤ (N:ℝ)) (hx₁ : |x₁| < m/2) (hx₂ : m ≤ |x₂|) (hh : h ≤ m/4) :
    oneEpochHit W₁ W₂ x₁ x₂ h ⊆
      {ω | ∃ t ≤ N, 3*m/4 ≤ |W₂ t ω|} ∪
        {ω | ∃ t ≥ N, (t:ℝ)/4 ≤ |W₁ t ω|} := by
  rintro ω ⟨t,h₁,h₂⟩
  by_cases ht : t ≤ N
  · have hseg : |x₂| ≤ |x₂+W₂ t ω|+|W₂ t ω| := by
      convert abs_sub (x₂+W₂ t ω) (W₂ t ω) using 1
      ring_nf
    exact Or.inl ⟨t,ht,by linarith⟩
  · have ht' := le_of_lt (lt_of_not_ge ht)
    have hlt : m ≤ (t:ℝ) := hN.trans (by exact_mod_cast ht')
    have hu := (abs_le.mp hx₁.le).2
    have hd := (abs_le.mp h₁).1
    have hW : (t:ℝ)/4 ≤ W₁ t ω := by linarith
    exact Or.inr ⟨t,ht',hW.trans (le_abs_self _)⟩

omit mΩ in
/-- Positive-start geometry of the central-window proof. Hits
before the linear-tail cutoff yet outside the window force a horizontal
excursion of size at least R/2. Later hits force a linear excursion. -/
theorem one_epoch_positive_start_window (x₁ x₂ h R : ℝ) (lo hi N : ℕ)
    (hlo : (lo:ℝ) ≤ x₁-R) (hhi : x₁+R ≤ (hi:ℝ))
    (hN : 2*x₁ ≤ (N:ℝ)) (hhR : h ≤ R/2) (hhx : h ≤ x₁/2) :
    oneEpochHit W₁ W₂ x₁ x₂ h ⊆
      ({ω | ∃ t ≤ N, R/2 ≤ |W₁ t ω|} ∪
        {ω | ∃ t ≥ N, (t:ℝ)/4 ≤ |W₁ t ω|}) ∪
      {ω | ∃ t : ℕ, lo ≤ t ∧ t ≤ hi ∧ |x₂+W₂ t ω| ≤ h} := by
  rintro ω ⟨t,h₁,h₂⟩
  by_cases hwin : lo ≤ t ∧ t ≤ hi
  · exact Or.inr ⟨t,hwin.1,hwin.2,h₂⟩
  · apply Or.inl
    by_cases ht : t ≤ N
    · apply Or.inl
      refine ⟨t,ht,?_⟩
      by_cases hl : lo ≤ t
      · have hh : hi < t := lt_of_not_ge (fun hh => hwin ⟨hl,hh⟩)
        have hh' : (hi:ℝ) ≤ (t:ℝ) := by exact_mod_cast hh.le
        exact (show R/2 ≤ W₁ t ω by linarith [(abs_le.mp h₁).1]).trans (le_abs_self _)
      · have hl' : (t:ℝ) ≤ (lo:ℝ) := by exact_mod_cast (lt_of_not_ge hl).le
        exact (show R/2 ≤ -W₁ t ω by linarith [(abs_le.mp h₁).2]).trans (neg_le_abs _)
    · apply Or.inr
      have ht' : N ≤ t := (lt_of_not_ge ht).le
      have htR : (N:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht'
      exact ⟨t,ht',(show (t:ℝ)/4 ≤ W₁ t ω by linarith only [(abs_le.mp h₁).1, hhx, hN, htR]).trans (le_abs_self _)⟩

/-- The four-event upper bound on the one-epoch hit probability in the
positive-start case under the deterministic window conditions. -/
theorem one_epoch_positive_start_bound (x₁ x₂ h R Δ : ℝ) (lo hi N : ℕ)
    (hlo : (lo:ℝ) ≤ x₁-R) (hhi : x₁+R ≤ (hi:ℝ))
    (hN : 2*x₁ ≤ (N:ℝ)) (hhR : h ≤ R/2) (hhx : h ≤ x₁/2) :
    μ.real (oneEpochHit W₁ W₂ x₁ x₂ h) ≤
      μ.real {ω | ∃ t ≤ N, R/2 ≤ |W₁ t ω|} +
      μ.real {ω | ∃ t ≥ N, (t:ℝ)/4 ≤ |W₁ t ω|} +
      μ.real {ω | ∃ k ≤ hi-lo, Δ < |W₂ (lo+k) ω-W₂ lo ω|} +
      μ.real {ω | |x₂+W₂ lo ω| ≤ h+Δ} := by
  let E₁ : Set Ω := {ω | ∃ t ≤ N, R/2 ≤ |W₁ t ω|}
  let E₂ : Set Ω := {ω | ∃ t ≥ N, (t:ℝ)/4 ≤ |W₁ t ω|}
  let E₃ : Set Ω := {ω | ∃ k ≤ hi-lo, Δ < |W₂ (lo+k) ω-W₂ lo ω|}
  let E₄ : Set Ω := {ω | |x₂+W₂ lo ω| ≤ h+Δ}
  have hs : oneEpochHit W₁ W₂ x₁ x₂ h ⊆ (E₁ ∪ E₂) ∪ (E₃ ∪ E₄) :=
    (one_epoch_positive_start_window W₁ W₂ x₁ x₂ h R lo hi N hlo hhi hN hhR hhx).trans
      (union_subset_union_right _ (one_epoch_window_hit W₂ x₂ h Δ lo hi))
  have hUnion := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  have h₁ := measureReal_union_le (μ := μ) E₁ E₂
  have h₂ := measureReal_union_le (μ := μ) E₃ E₄
  change μ.real (oneEpochHit W₁ W₂ x₁ x₂ h) ≤ μ.real E₁+μ.real E₂+μ.real E₃+μ.real E₄
  linarith only [hUnion,h₁,h₂]

/-- Finite maximum hypothesis for a centered walk with a constant
second moment per increment. -/
def EpochMaximalBound (W : ℕ → Ω → ℝ) (v : ℝ) : Prop :=
  ∀ (t : ℕ) (a : ℝ), 0 < a → μ.real {ω | ∃ n ≤ t, a ≤ |W n ω|} ≤ (t:ℝ)*v/a^2

/-- The finite maximum hypothesis obtained for independent centered
increments with common variance v. -/
theorem epoch_walk_maximal_bound (X : ℕ → Ω → ℝ)
    (hX : ∀ k, StronglyMeasurable (X k)) (hind : iIndepFun X μ)
    (hmom : ∀ k, MemLp (X k) 2 μ) (hmean : ∀ k, (∫ ω, X k ω ∂μ) = 0)
    {v : ℝ} (hvar : ∀ k, variance (X k) μ = v) :
    EpochMaximalBound (μ := μ) (epochWalk X) v := by
  intro n a ha
  simpa [hvar, nsmul_eq_mul] using epoch_walk_absolute_crossing X hX hind hmom hmean ha n

/-- Cases 2 and 3 of the pathwise floor. A common explicit upper bound
for the hit probability holds in the negative-start and transverse-start
cases, using only independent-walk maximal inequalities. -/
theorem one_epoch_side_cases_bound {v₁ v₂ m h x₁ x₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hMax₁ : EpochMaximalBound (μ := μ) W₁ v₁)
    (hMax₂ : EpochMaximalBound (μ := μ) W₂ v₂)
    {N : ℕ} (hm : 0 < m) (hN : m ≤ (N:ℝ)) (hN' : (N:ℝ) ≤ 2*m)
    (hh : h ≤ m/4)
    (hside : x₁ ≤ -(m/2) ∨ (|x₁| < m/2 ∧ m ≤ |x₂|)) :
    μ.real (oneEpochHit W₁ W₂ x₁ x₂ h) ≤ 64*(v₁+v₂)/m := by
  have hNpos : 0 < N := by exact_mod_cast hm.trans_le hN
  have hratio : (N:ℝ)/m ≤ 2 := (div_le_iff₀ hm).mpr hN'
  rcases hside with hneg | ⟨hx₁,hx₂⟩
  · have hsub := one_epoch_negative_start W₁ W₂ x₁ x₂ h m N hm.le hneg hh
    have hA := hMax₁ N (m/4) (by positivity)
    have hB := epoch_walk_linear_boundary W₁ hv₁ (by norm_num : (0:ℝ) < 1) hMax₁ hNpos
    calc
      _ ≤ μ.real {ω | ∃ t ≤ N, m/4 ≤ |W₁ t ω|} + μ.real {ω | ∃ t ≥ N, (t:ℝ) ≤ |W₁ t ω|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ (N:ℝ)*v₁/(m/4)^2 + 4*v₁/(N:ℝ) := by simpa using add_le_add hA hB
      _ ≤ 32*v₁/m + 4*v₁/m := by
        apply add_le_add _ (div_le_div_of_nonneg_left (by positivity) hm hN)
        calc
          _ = (16*v₁/m)*((N:ℝ)/m) := by field_simp [hm.ne']; ring
          _ ≤ (16*v₁/m)*2 := mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← add_div]
        exact (div_le_div_iff_of_pos_right hm).mpr (by linarith)
  · have hsub := one_epoch_transverse_start W₁ W₂ x₁ x₂ h m N hN hx₁ hx₂ hh
    have hA := hMax₂ N (3*m/4) (by positivity)
    have hB := epoch_walk_linear_boundary W₁ hv₁ (by norm_num : (0:ℝ) < 1/4) hMax₁ hNpos
    have hB' : μ.real {ω | ∃ t ≥ N, (t:ℝ)/4 ≤ |W₁ t ω|} ≤ 64*v₁/(N:ℝ) := by
      simpa only [div_eq_inv_mul, one_mul, mul_one] using
        hB.trans_eq (by ring : 4*v₁/((1/4:ℝ)^2*(N:ℝ)) = 64*v₁/(N:ℝ))
    calc
      _ ≤ μ.real {ω | ∃ t ≤ N, 3*m/4 ≤ |W₂ t ω|} + μ.real {ω | ∃ t ≥ N, (t:ℝ)/4 ≤ |W₁ t ω|} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ (N:ℝ)*v₂/(3*m/4)^2 + 64*v₁/(N:ℝ) := add_le_add hA hB'
      _ ≤ 4*v₂/m + 64*v₁/m := by
        apply add_le_add _ (div_le_div_of_nonneg_left (by positivity) hm hN)
        calc
          _ = (16*v₂/(9*m))*((N:ℝ)/m) := by field_simp [hm.ne']; ring
          _ ≤ (16*v₂/(9*m))*2 := mul_le_mul_of_nonneg_left hratio (by positivity)
          _ ≤ _ := by
            apply (le_div_iff₀ hm).mpr
            field_simp [hm.ne']
            nlinarith
      _ ≤ _ := by
        rw [← add_div]
        exact (div_le_div_iff_of_pos_right hm).mpr (by linarith)

omit mΩ in
/-- The walk after a fixed entry time has the same increment indexing
as the walk formed by dropping the observations before entry. -/
theorem epochWalk_shift (X : ℕ → Ω → ℝ) (lo k : ℕ) (ω : Ω) :
    epochWalk X (lo+k) ω - epochWalk X lo ω =
      epochWalk (fun j => X (lo+j)) k ω := by
  unfold epochWalk
  rw [Finset.sum_range_add]
  simp

/-- Applying the same finite maximum theorem to an arbitrary
deterministic window of independent centered increments. -/
theorem epoch_walk_window_maximal_bound (X : ℕ → Ω → ℝ)
    (hX : ∀ k, StronglyMeasurable (X k)) (hind : iIndepFun X μ)
    (hmom : ∀ k, MemLp (X k) 2 μ) (hmean : ∀ k, (∫ ω, X k ω ∂μ) = 0)
    {v : ℝ} (hvar : ∀ k, variance (X k) μ = v) (lo : ℕ) :
    EpochMaximalBound (μ := μ) (fun k ω => epochWalk X (lo+k) ω-epochWalk X lo ω) v := by
  have hShift : iIndepFun (fun k => X (lo+k)) μ :=
    iIndepFun.precomp (fun _ _ h => Nat.add_left_cancel h) hind
  have h := epoch_walk_maximal_bound (fun k => X (lo+k))
    (fun _ => hX _) hShift (fun _ => hmom _) (fun _ => hmean _) (fun _ => hvar _)
  intro n a ha
  simp only [epochWalk_shift]
  exact h n a ha

/-- The positive-start estimate with arbitrary admissible window
parameters. Its only small-ball input is the transverse law at the fixed
window entry, as supplied by the Berry--Esseen interval estimate. -/
theorem one_epoch_positive_quantitative {v₁ v₂ : ℝ}
    (x₁ x₂ h R Δ : ℝ) (lo hi N : ℕ)
    (hv₁ : 0 ≤ v₁) (hR : 0 < R) (hΔ : 0 < Δ)
    (hlo : (lo:ℝ) ≤ x₁-R) (hhi : x₁+R ≤ (hi:ℝ))
    (hN : 2*x₁ ≤ (N:ℝ)) (hNpos : 0 < N)
    (hhR : h ≤ R/2) (hhx : h ≤ x₁/2)
    (hMax₁ : EpochMaximalBound (μ := μ) W₁ v₁)
    (hMax₂ : EpochMaximalBound (μ := μ) (fun k ω => W₂ (lo+k) ω-W₂ lo ω) v₂)
    {p : ℝ} (hSmall : μ.real {ω | |x₂+W₂ lo ω| ≤ h+Δ} ≤ p) :
    μ.real (oneEpochHit W₁ W₂ x₁ x₂ h) ≤
      (N:ℝ)*v₁/(R/2)^2 + 64*v₁/(N:ℝ) + ((hi-lo:ℕ):ℝ)*v₂/Δ^2 + p := by
  have h₁ := hMax₁ N (R/2) (by positivity)
  have h₂raw := epoch_walk_linear_boundary W₁ hv₁ (by norm_num : (0:ℝ) < 1/4) hMax₁ hNpos
  have h₂ : μ.real {ω | ∃ t ≥ N, (t:ℝ)/4 ≤ |W₁ t ω|} ≤ 64*v₁/(N:ℝ) := by
    simpa only [div_eq_inv_mul, one_mul, mul_one] using
      h₂raw.trans_eq (by ring : 4*v₁/((1/4:ℝ)^2*(N:ℝ)) = 64*v₁/(N:ℝ))
  have h₃ := (measureReal_mono (μ := μ)
    (show {ω | ∃ k ≤ hi-lo, Δ < |W₂ (lo+k) ω-W₂ lo ω|} ⊆
        {ω | ∃ k ≤ hi-lo, Δ ≤ |W₂ (lo+k) ω-W₂ lo ω|} by
          rintro ω ⟨k,hk,ht⟩
          exact ⟨k,hk,ht.le⟩)).trans (hMax₂ (hi-lo) Δ hΔ)
  have h := one_epoch_positive_start_bound (μ := μ) W₁ W₂ x₁ x₂ h R Δ lo hi N
    hlo hhi hN hhR hhx
  linarith only [h,h₁,h₂,h₃,hSmall]

end Window

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
