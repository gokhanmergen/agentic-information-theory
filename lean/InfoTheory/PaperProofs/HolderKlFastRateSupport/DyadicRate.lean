import InfoTheory.PaperProofs.HolderKlFastRateSupport.DyadicCells

/-! # Envelope-adapted dyadic cover: the fast rate

Let `F` be a class of densities on the one-dimensional cube that is bounded by
`M`, satisfies the envelope `f ≥ c · min(x,1-x)^γ`, and has cell-wise covers with

  `log T ≤ A (h δ^(-1/β) + log (1/δ) + 1)`   on every cell `[a, a+h] ⊆ [0,1]`.

If `0 < s < β` and `2s - γ > -1`, then the minimax forward KL risk over `F` is
`O(n^(-2β/(2β+1)))`, with no logarithmic factor. The proof glues cell covers on
the dyadic boundary cells with accuracies `δ_k = n^(-β/(2β+1)) 2^(-ks)`
(`minimaxRisk_of_cellCovers`) and sums the geometric series.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk InfoTheory.PaperProofs.HolderKlRadiusThreshold

theorem succ_rpow_neg_le' {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) :
    ((n+1 : ℕ) : ℝ) ^ (-p) ≤ (n : ℝ) ^ (-p) :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.le_succ n)
    (neg_nonpos.mpr hp)

theorem half_pow_rpow_comm (k : ℕ) (r : ℝ) : ((1/2 : ℝ)^k)^r = ((1/2 : ℝ)^r)^k :=
  (Real.rpow_pow_comm (by norm_num) r k).symm

/-- Cell term of the entropy sum: `h_k δ_k^(-1/β) ≤ δ₀^(-1/β) ρ^k`. -/
theorem cell_entropy_term {β s δ₀ h : ℝ} (hβ : 0 < β) (hδ₀ : 0 < δ₀) (k : ℕ)
    (hh : h ≤ (1/2)^k) (hh0 : 0 ≤ h) :
    h * (δ₀ * ((1/2 : ℝ)^k)^s)^(-(1/β)) ≤
      δ₀^(-(1/β)) * ((1/2 : ℝ)^(1 - s/β))^k := by
  have hy : (0 : ℝ) < (1/2)^k := by positivity
  rw [Real.mul_rpow hδ₀.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le]
  have hX : 0 ≤ ((1/2 : ℝ)^k)^(s * -(1/β)) := Real.rpow_nonneg hy.le _
  calc h * (δ₀^(-(1/β)) * ((1/2 : ℝ)^k)^(s * -(1/β)))
      ≤ (1/2 : ℝ)^k * (δ₀^(-(1/β)) * ((1/2 : ℝ)^k)^(s * -(1/β))) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
    _ = δ₀^(-(1/β)) * (((1/2 : ℝ)^k)^(1:ℝ) * ((1/2 : ℝ)^k)^(s * -(1/β))) := by
        rw [Real.rpow_one]; ring
    _ = δ₀^(-(1/β)) * ((1/2 : ℝ)^(1 - s/β))^k := by
        rw [← Real.rpow_add hy, half_pow_rpow_comm]
        congr 3
        field_simp
        ring

/-- Cell term of the logarithmic sum. -/
theorem cell_log_term {s δ₀ : ℝ} (hs : 0 < s) (hδ₀ : 0 < δ₀) {k K : ℕ} (hk : k ≤ K) :
    Real.log (1 / (δ₀ * ((1/2 : ℝ)^k)^s)) ≤ Real.log (1/δ₀) + s * K * Real.log 2 := by
  have hy : (0 : ℝ) < (1/2)^k := by positivity
  rw [one_div, Real.log_inv, Real.log_mul hδ₀.ne' (Real.rpow_pos_of_pos hy _).ne',
    Real.log_rpow hy, Real.log_pow, one_div, Real.log_inv, one_div, Real.log_inv]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_left hkK (mul_nonneg hs.le hl2)]

theorem geom_sum_fin_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    ∑ k : Fin (K+1), ρ^(k : ℕ) ≤ 1 / (1 - ρ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ρ^k) (K+1), geom_sum_eq hρ1.ne]
  have h1 : 0 < 1 - ρ := by linarith
  have hne : ρ - 1 ≠ 0 := by linarith
  rw [show (ρ^(K+1) - 1) / (ρ - 1) = (1 - ρ^(K+1)) / (1 - ρ) by
    rw [div_eq_div_iff hne h1.ne']; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 (K+1)]) h1.le

set_option maxHeartbeats 1600000 in
/-- **Fast rate from an envelope and cell-wise covers.** -/
theorem minimaxRisk_dyadic {F : Set (UnitCube 1 → ℝ)} {β M c γ s A : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hsβ : s < β) (hp : -1 < 2*s - γ) (hc : 0 < c) (hA : 0 < A)
    (hM : 0 ≤ M)
    (hd : ∀ f ∈ F, IsDensity (cubeMeasure 1) f) (hB : ∀ f ∈ F, ∀ x, f x ≤ M)
    (henv : ∀ f ∈ F, ∀ x, c * boundaryDist x ^ γ ≤ f x)
    (hCE : ∀ a h δ : ℝ, 0 ≤ a → 0 < h → a + h ≤ 1 → 0 < δ → δ ≤ 1 →
      ∃ T : ℕ, 0 < T ∧ ∃ g : Fin T → UnitCube 1 → ℝ, (∀ i, Measurable (g i)) ∧
        Real.log T ≤ A * (h * δ^(-(1/β))) + A * Real.log (1/δ) + A ∧
        ∀ f ∈ F, ∃ i, ∀ x : UnitCube 1, x.1 0 ∈ Icc a (a+h) → |f x - g i x| ≤ δ) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      minimaxForwardRisk (cubeMeasure 1) F n ≤
        ENNReal.ofReal (C * (n : ℝ)^(-(2*β/(2*β+1)))) := by
  classical
  -- constants independent of n
  set q := β/(2*β+1) with hqdef
  have hq : 0 < q := by positivity
  have h2q : 2*q < 1 := by rw [hqdef, ← mul_div_assoc, div_lt_one (by linarith)]; linarith
  set ε' := 1 - 2*q with hε'def
  have hε' : 0 < ε' := by linarith
  set ρ := (1/2 : ℝ)^(1 - s/β) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (by rw [sub_pos, div_lt_one hβ]; exact hsβ)
  set M₀ : ℕ := ⌈1/s⌉₊ with hM₀def
  have hM₀ : 1 ≤ (M₀ : ℝ) * s := by
    have := Nat.le_ceil (1/s)
    rw [← hM₀def] at this
    have h1 := mul_le_mul_of_nonneg_right this hs.le
    rwa [one_div, inv_mul_cancel₀ hs.ne'] at h1
  set l2 := Real.log 2 with hl2def
  have hl2 : 0 < l2 := Real.log_pos (by norm_num)
  set a₁ := (M₀ : ℝ) * (1/l2 + 1) with ha₁def
  have ha₁ : 0 ≤ a₁ := by positivity
  set Clog := (a₁ + 1) * (1 + s*a₁*l2) with hClog
  set p := 2*s - γ with hpdef
  have hp1 : 0 < p + 1 := by linarith
  set E₀ := 4 * ((4:ℝ)^s)^2 / c with hE₀
  set C := 2*A/(1-ρ) + 2*A*Clog*(2/ε'+1)^2 + E₀ * (2/(p+1)) + 4 with hCdef
  have hρ' : 0 < 1 - ρ := by linarith
  refine ⟨C, by positivity, fun n hn => ?_⟩
  -- the sample-size dependent scales
  set N : ℕ := n+1 with hNdef
  have hN : 0 < N := Nat.succ_pos n
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNR0 : (0 : ℝ) < N := by linarith
  set δ₀ := (N : ℝ)^(-q) with hδ₀def
  have hδ₀ : 0 < δ₀ := Real.rpow_pos_of_pos hNR0 _
  have hδ₀1 : δ₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNR (by linarith)
  set K : ℕ := M₀ * (Nat.log 2 N + 1) with hKdef
  set xk : ℕ → ℝ := fun k => ((1/2 : ℝ)^k)^s with hxkdef
  have hxk0 (k : ℕ) : 0 < xk k := Real.rpow_pos_of_pos (by positivity) _
  have hxk1 (k : ℕ) : xk k ≤ 1 :=
    Real.rpow_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hs.le
  let κ := Fin (K+1) × Bool
  let δc : κ → ℝ := fun kb => δ₀ * xk kb.1
  have hδc (kb : κ) : 0 < δc kb := mul_pos hδ₀ (hxk0 _)
  have hδc1 (kb : κ) : δc kb ≤ 1 := by
    have := mul_le_mul hδ₀1 (hxk1 kb.1) (hxk0 _).le zero_le_one
    simpa using this
  have hCEk (kb : κ) := hCE (cellStart K kb.1 kb.2) (cellLen K kb.1) (δc kb)
    (cellStart_nonneg K kb.1 kb.2) (cellLen_pos K kb.1) (cellStart_add_le K kb.1 kb.2)
    (hδc kb) (hδc1 kb)
  choose T hT g hg hlogT hnetT using hCEk
  let S : κ → Set (UnitCube 1) := fun kb =>
    {x | x.1 0 ∈ Icc (cellStart K kb.1 kb.2) (cellStart K kb.1 kb.2 + cellLen K kb.1)}
  have hcoord : Measurable fun x : UnitCube 1 => x.1 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hS (kb : κ) : MeasurableSet (S kb) := hcoord measurableSet_Icc
  have hcov : ∀ x, ∃ kb, x ∈ S kb := fun x => by
    obtain ⟨k, b, hkb⟩ := dyadic_cover K (unitCube_coord_mem x)
    exact ⟨(k, b), hkb⟩
  set E := E₀ * δ₀^2 with hEdef
  let H : UnitCube 1 → ℝ := fun x => E * boundaryDist x ^ p + 4 * (δ₀ * xk K)
  obtain ⟨hwI, hwInt⟩ := boundaryDist_rpow_integral hp
  have hHI : Integrable H (cubeMeasure 1) := (hwI.const_mul E).add (integrable_const _)
  have hE0 : 0 ≤ E := by positivity
  have hHb : ∀ f ∈ F, ∀ kb, ∀ x ∈ S kb, 4 * δc kb ^ 2 ≤ H x * max (f x) (δc kb) := by
    intro f hf kb x hx
    have hEw : 0 ≤ E * boundaryDist x ^ p :=
      mul_nonneg hE0 (Real.rpow_nonneg (boundaryDist_nonneg x) _)
    by_cases hk : (kb.1 : ℕ) < K
    · have hw := le_boundary_of_mem hk hx
      rw [← boundaryDist_eq] at hw
      set w := boundaryDist x
      have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
      have hxw : xk kb.1 ≤ (4:ℝ)^s * w^s := by
        rw [← Real.mul_rpow (by norm_num) hw0.le]
        refine Real.rpow_le_rpow (by positivity) ?_ hs.le
        have : (1/2 : ℝ)^(kb.1 : ℕ) = 4 * (1/2)^((kb.1 : ℕ)+2) := by ring
        rw [this]; linarith
      have hpw : w^p * w^γ = (w^s)^2 := by
        rw [← Real.rpow_add hw0, show p + γ = s * 2 by rw [hpdef]; ring, Real.rpow_mul hw0.le]
        norm_cast
      have hfx := henv f hf x
      have hmax : f x ≤ max (f x) (δc kb) := le_max_left _ _
      calc 4 * δc kb ^ 2 = 4 * δ₀^2 * xk kb.1 ^ 2 := by ring
        _ ≤ 4 * δ₀^2 * ((4:ℝ)^s * w^s)^2 := by
            gcongr
        _ = E * w^p * (c * w^γ) := by
            have hE₀c : E₀ * c = 4 * ((4:ℝ)^s)^2 := by rw [hE₀]; field_simp
            rw [show E * w^p * (c * w^γ) = (E₀ * c) * δ₀^2 * (w^p * w^γ) by rw [hEdef]; ring,
              hE₀c, hpw]
            ring
        _ ≤ E * w^p * f x := mul_le_mul_of_nonneg_left hfx hEw
        _ ≤ E * w^p * max (f x) (δc kb) := mul_le_mul_of_nonneg_left hmax hEw
        _ ≤ H x * max (f x) (δc kb) := by
            refine mul_le_mul_of_nonneg_right ?_ ((hδc kb).le.trans (le_max_right _ _))
            have : 0 ≤ 4 * (δ₀ * xk K) := by positivity
            change E * w^p ≤ E * w^p + 4 * (δ₀ * xk K)
            linarith
    · have hkK : (kb.1 : ℕ) = K := by have := kb.1.2; omega
      have hδK : δc kb = δ₀ * xk K := by simp only [δc, hkK]
      have hmax : δc kb ≤ max (f x) (δc kb) := le_max_right _ _
      have hH4 : 4 * δc kb ≤ H x := by
        change 4 * δc kb ≤ E * boundaryDist x ^ p + 4 * (δ₀ * xk K)
        rw [hδK]; linarith
      calc 4 * δc kb ^ 2 = (4 * δc kb) * δc kb := by ring
        _ ≤ H x * max (f x) (δc kb) :=
            mul_le_mul hH4 hmax (hδc kb).le ((by positivity : (0:ℝ) ≤ 4 * δc kb).trans hH4)
  have hnet : ∀ f ∈ F, ∀ kb, ∃ i, ∀ x ∈ S kb, |f x - g kb i x| ≤ δc kb := fun f hf kb => by
    obtain ⟨i, hi⟩ := hnetT kb f hf
    exact ⟨i, fun x hx => hi x hx⟩
  have hrisk := minimaxRisk_of_cellCovers (μ := cubeMeasure 1) hM hd hB S hS hcov δc hδc T hT g hg
    hnet H hHI hHb n
  refine hrisk.trans (ENNReal.ofReal_le_ofReal ?_)
  -- entropy sum
  have hcell (kb : κ) : Real.log (T kb) ≤
      A * (δ₀^(-(1/β)) * ρ^(kb.1 : ℕ)) + A * (Real.log (1/δ₀) + s * K * l2) + A := by
    refine (hlogT kb).trans ?_
    have h1 := cell_entropy_term (s := s) hβ hδ₀ (kb.1 : ℕ) (cellLen_le K kb.1)
      (cellLen_pos K kb.1).le
    have h2 := cell_log_term (δ₀ := δ₀) hs hδ₀ (k := (kb.1 : ℕ)) (K := K) (by have := kb.1.2; omega)
    have e1 : A * (cellLen K kb.1 * δc kb ^ (-(1/β))) ≤ A * (δ₀^(-(1/β)) * ρ^(kb.1 : ℕ)) :=
      mul_le_mul_of_nonneg_left h1 hA.le
    have e2 : A * Real.log (1 / δc kb) ≤ A * (Real.log (1/δ₀) + s * K * l2) :=
      mul_le_mul_of_nonneg_left h2 hA.le
    linarith
  have hsum : (∑ kb : κ, Real.log (T kb)) ≤
      2 * (A * δ₀^(-(1/β)) * (1/(1-ρ))) +
        2 * ((K+1) * (A * (Real.log (1/δ₀) + s * K * l2) + A)) := by
    set Lc := Real.log (1/δ₀) + s * K * l2 with hLc
    set D := A * δ₀^(-(1/β)) with hD
    have hsum1 : (∑ kb : κ, Real.log (T kb)) ≤ ∑ kb : κ, (D * ρ^(kb.1 : ℕ) + (A * Lc + A)) :=
      Finset.sum_le_sum fun kb _ => by have := hcell kb; rw [hD]; linarith
    have hsum2 : (∑ kb : κ, (D * ρ^(kb.1 : ℕ) + (A * Lc + A))) =
        2 * (D * ∑ k : Fin (K+1), ρ^(k : ℕ)) + 2 * ((K+1) * (A * Lc + A)) := by
      rw [Fintype.sum_prod_type]
      have hb : ∀ k : Fin (K+1), (∑ _b : Bool, (D * ρ^(k : ℕ) + (A * Lc + A))) =
          2 * (D * ρ^(k : ℕ) + (A * Lc + A)) := fun k => by
        rw [Fintype.sum_bool]; ring
      rw [Finset.sum_congr rfl (fun k _ => hb k), ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hg := geom_sum_fin_le hρ0.le hρ1 K
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    have := mul_le_mul_of_nonneg_left hg hD0
    rw [hsum2] at hsum1
    have e : D * (1 / (1 - ρ)) = A * δ₀^(-(1/β)) * (1/(1-ρ)) := by rw [hD]
    linarith
  -- integral of H
  have hHint : (∫ x, H x ∂cubeMeasure 1) ≤ E * (2/(p+1)) + 4 * (δ₀ * xk K) := by
    change (∫ x, E * boundaryDist x ^ p + 4 * (δ₀ * xk K) ∂cubeMeasure 1) ≤ _
    rw [integral_add (hwI.const_mul E) (integrable_const _), integral_const_mul, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have := mul_le_mul_of_nonneg_left hwInt hE0
    linarith
  -- arithmetic
  have hNn : (n : ℝ) + 1 = N := by rw [hNdef]; push_cast; ring
  rw [hNn]
  have hexp : -(2*β/(2*β+1)) = -(2*q) := by rw [hqdef]; ring
  rw [hexp]
  set R := (N : ℝ)^(-(2*q)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hNR0 _
  have hRn : R ≤ (n : ℝ)^(-(2*q)) := by
    rw [hRdef, hNdef]
    exact succ_rpow_neg_le' hn (by positivity)
  -- T1
  have hT1 : δ₀^(-(1/β)) / N = R := by
    rw [hδ₀def, ← Real.rpow_mul hNR0.le, ← Real.rpow_sub_one hNR0.ne']
    congr 1
    rw [hqdef]; field_simp; ring
  -- T3
  have hT3 : δ₀^2 = R := by
    rw [hδ₀def, ← Real.rpow_natCast, ← Real.rpow_mul hNR0.le]
    congr 1; push_cast; ring
  -- T4
  have hinvN : 1 / (N : ℝ) ≤ R := by
    rw [hRdef, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  have hxK : xk K ≤ 1 / N := by
    change ((1/2 : ℝ)^K)^s ≤ 1 / N
    rw [half_pow_rpow_comm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine le_trans ?_ (half_pow_log_le hN)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    rw [hKdef]; push_cast
    have hm : (0 : ℝ) ≤ Nat.log 2 N + 1 := by positivity
    have := le_mul_of_one_le_left hm hM₀
    have e : s * ((M₀ : ℝ) * ((Nat.log 2 N : ℝ) + 1)) = (M₀ * s) * ((Nat.log 2 N : ℝ) + 1) := by ring
    push_cast
    linarith
  have hT4 : 4 * (δ₀ * xk K) ≤ 4 * R := by
    have : δ₀ * xk K ≤ R := by
      have := mul_le_mul hδ₀1 (hxK.trans hinvN) (hxk0 K).le zero_le_one
      linarith
    linarith
  -- T2
  set ℒ := Real.log N + 1 with hℒdef
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNR
  have hℒ1 : 1 ≤ ℒ := by linarith
  have hK : (K : ℝ) ≤ a₁ * ℒ := by
    rw [hKdef, ha₁def]; push_cast
    have := natLog_le_log_div hN
    have h1 : (Nat.log 2 N : ℝ) + 1 ≤ (1/l2 + 1) * ℒ := by
      have h2 : Real.log N / l2 ≤ ℒ / l2 := div_le_div_of_nonneg_right (by linarith) hl2.le
      have e : (1/l2 + 1) * ℒ = ℒ / l2 + ℒ := by ring
      linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hlogδ : Real.log (1/δ₀) ≤ Real.log N := by
    rw [hδ₀def, one_div, ← Real.rpow_neg hNR0.le, neg_neg, Real.log_rpow hNR0]
    have : q ≤ 1 := by linarith
    nlinarith
  have hK1 : (K : ℝ) + 1 ≤ (a₁ + 1) * ℒ := by nlinarith
  have hinner : Real.log (1/δ₀) + s * K * l2 + 1 ≤ (1 + s*a₁*l2) * ℒ := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hs.le hl2.le)
    nlinarith
  have hT2 : (K + 1) * (A * (Real.log (1/δ₀) + s * K * l2) + A) ≤ A * Clog * ℒ^2 := by
    have hK0 : (0 : ℝ) ≤ K + 1 := by positivity
    have hi0 : 0 ≤ Real.log (1/δ₀) + s * K * l2 + 1 := by
      have : 0 ≤ Real.log (1/δ₀) := Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith)
      positivity
    have := mul_le_mul hK1 hinner hi0 (by positivity)
    calc (K + 1) * (A * (Real.log (1/δ₀) + s * K * l2) + A)
        = A * ((K + 1) * (Real.log (1/δ₀) + s * K * l2 + 1)) := by ring
      _ ≤ A * ((a₁ + 1) * ℒ * ((1 + s*a₁*l2) * ℒ)) := mul_le_mul_of_nonneg_left this hA.le
      _ = A * Clog * ℒ^2 := by rw [hClog]; ring
  have hℒsq := logSq_le_rpow hε' hNR
  have hT2' : ℒ^2 / N ≤ (2/ε'+1)^2 * R := by
    rw [div_le_iff₀ hNR0]
    refine hℒsq.trans (le_of_eq ?_)
    rw [hRdef, mul_assoc, ← Real.rpow_add_one hNR0.ne']
    congr 2
    rw [hε'def]; ring
  -- combine
  have hsumN : (∑ kb : κ, Real.log (T kb)) / N ≤
      2*A/(1-ρ) * R + 2*A*Clog*(2/ε'+1)^2 * R := by
    rw [div_le_iff₀ hNR0]
    refine hsum.trans ?_
    have e1 : 2 * (A * δ₀^(-(1/β)) * (1/(1-ρ))) = 2*A/(1-ρ) * R * N := by
      rw [← hT1]; field_simp
    have e2 : 2 * ((K+1) * (A * (Real.log (1/δ₀) + s * K * l2) + A)) ≤
        2*A*Clog*(2/ε'+1)^2 * R * N := by
      have h1 : ℒ^2 ≤ (2/ε'+1)^2 * R * N := (div_le_iff₀ hNR0).1 hT2'
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2*A*Clog)
      calc 2 * ((K+1) * (A * (Real.log (1/δ₀) + s * K * l2) + A))
          ≤ 2 * (A * Clog * ℒ^2) := by linarith [hT2]
        _ = 2*A*Clog * ℒ^2 := by ring
        _ ≤ 2*A*Clog * ((2/ε'+1)^2 * R * N) := h2
        _ = 2*A*Clog*(2/ε'+1)^2 * R * N := by ring
    refine (add_le_add (le_of_eq e1) e2).trans (le_of_eq (by ring))
  have hEq : E * (2/(p+1)) = E₀ * (2/(p+1)) * R := by rw [hEdef, hT3]; ring
  calc (∑ kb : κ, Real.log (T kb)) / N + ∫ x, H x ∂cubeMeasure 1
      ≤ (2*A/(1-ρ) * R + 2*A*Clog*(2/ε'+1)^2 * R) + (E₀ * (2/(p+1)) * R + 4 * R) := by
        rw [← hEq]; exact add_le_add hsumN (hHint.trans (add_le_add le_rfl hT4))
    _ = C * R := by rw [hCdef]; ring
    _ ≤ C * (n : ℝ)^(-(2*q)) := mul_le_mul_of_nonneg_left hRn (by positivity)

run_cmd do
  for result in #[``cell_entropy_term, ``cell_log_term, ``geom_sum_fin_le, ``minimaxRisk_dyadic] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
