import InfoTheory.PaperProofs.HolderKlFastRateSupport.BoundaryIntegral

/-! # Dyadic boundary cells of `[0,1]` and the rate arithmetic

The cells are `[2^-(k+2), 2^-(k+1)]` for `k < K`, the end cell `[0, 2^-(K+1)]`,
and their mirror images under `t ↦ 1 - t`. Every point of `[0,1]` lies in one
of them, and on a non-terminal cell `k` the boundary distance is at least
`2^-(k+2)`. The module also collects the elementary real inequalities used to
turn the glued-cover bound into the rate `n^(-2β/(2β+1))`.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.HolderKlFastRate

open InfoTheory.PaperProofs.HolderKlLogFreeRisk InfoTheory.PaperProofs.HolderKlRadiusThreshold

/-- Outer end of the `k`-th dyadic cell. -/
noncomputable def hiC (k : ℕ) : ℝ := (1/2)^(k+1)

/-- Inner end of the `k`-th dyadic cell; the last cell reaches the boundary. -/
noncomputable def loC (K k : ℕ) : ℝ := if k < K then (1/2)^(k+2) else 0

noncomputable def cellStart (K k : ℕ) (b : Bool) : ℝ := if b then 1 - hiC k else loC K k

noncomputable def cellLen (K k : ℕ) : ℝ := hiC k - loC K k

theorem hiC_le_half (k : ℕ) : hiC k ≤ 1/2 := by
  unfold hiC
  rw [pow_succ]
  have : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem loC_nonneg (K k : ℕ) : 0 ≤ loC K k := by
  unfold loC; split_ifs <;> positivity

theorem loC_le (K k : ℕ) : loC K k ≤ (1/2)^(k+2) := by
  unfold loC; split_ifs <;> [exact le_rfl; positivity]

theorem cellLen_pos (K k : ℕ) : 0 < cellLen K k := by
  unfold cellLen hiC
  have h := loC_le K k
  have : (1/2 : ℝ)^(k+2) < (1/2)^(k+1) := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
    (by omega)
  linarith

theorem cellLen_le (K k : ℕ) : cellLen K k ≤ (1/2)^k := by
  unfold cellLen hiC
  have h := loC_nonneg K k
  have : (1/2 : ℝ)^(k+1) ≤ (1/2)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

theorem cellStart_nonneg (K k : ℕ) (b : Bool) : 0 ≤ cellStart K k b := by
  unfold cellStart
  split_ifs
  · linarith [hiC_le_half k]
  · exact loC_nonneg K k

theorem cellStart_add_le (K k : ℕ) (b : Bool) : cellStart K k b + cellLen K k ≤ 1 := by
  unfold cellStart cellLen
  split_ifs
  · linarith [loC_nonneg K k]
  · linarith [hiC_le_half k]

theorem dyadic_find (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1/2) :
    ∃ k ≤ K, loC K k ≤ u ∧ u ≤ hiC k := by
  classical
  by_cases h : u ≤ (1/2 : ℝ)^(K+1)
  · exact ⟨K, le_rfl, by simp [loC, hu0], h⟩
  push Not at h
  have hK : 1 ≤ K := by
    by_contra hK0
    have : K = 0 := by omega
    subst this
    norm_num at h
    linarith
  have hex : ∃ j : ℕ, (1/2 : ℝ)^(j+2) ≤ u := ⟨K, by
    have : (1/2 : ℝ)^(K+2) ≤ (1/2)^(K+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)
    linarith⟩
  set j := Nat.find hex with hjdef
  have hj : (1/2 : ℝ)^(j+2) ≤ u := Nat.find_spec hex
  have hjK : j < K := by
    have : j ≤ K - 1 := Nat.find_min' hex (by
      rw [show K - 1 + 2 = K + 1 by omega]; exact h.le)
    omega
  refine ⟨j, hjK.le, by rw [loC, if_pos hjK]; exact hj, ?_⟩
  unfold hiC
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · rw [h0]; norm_num; linarith
  · have hmin := Nat.find_min hex (show j - 1 < j by omega)
    push Not at hmin
    rw [show j - 1 + 2 = j + 1 by omega] at hmin
    exact hmin.le

/-- Every point of `[0,1]` lies in some dyadic cell. -/
theorem dyadic_cover (K : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin (K+1), ∃ b : Bool,
      t ∈ Icc (cellStart K k b) (cellStart K k b + cellLen K k) := by
  by_cases h : t ≤ 1/2
  · obtain ⟨k, hk, h1, h2⟩ := dyadic_find K ht.1 h
    refine ⟨⟨k, by omega⟩, false, ?_⟩
    simp only [cellStart, cellLen, Bool.false_eq_true, if_false]
    exact ⟨h1, by linarith⟩
  · push Not at h
    obtain ⟨k, hk, h1, h2⟩ := dyadic_find K (u := 1 - t) (by linarith [ht.2]) (by linarith)
    refine ⟨⟨k, by omega⟩, true, ?_⟩
    simp only [cellStart, cellLen, if_true]
    exact ⟨by linarith, by linarith⟩

/-- On a non-terminal cell the boundary distance is at least `2^-(k+2)`. -/
theorem le_boundary_of_mem {K k : ℕ} (hk : k < K) {b : Bool} {t : ℝ}
    (ht : t ∈ Icc (cellStart K k b) (cellStart K k b + cellLen K k)) :
    (1/2 : ℝ)^(k+2) ≤ min t (1 - t) := by
  have hlo : loC K k = (1/2)^(k+2) := by simp [loC, hk]
  have hq : (1/2 : ℝ)^(k+2) ≤ 1/2 := by
    have := hiC_le_half (k+1)
    unfold hiC at this
    exact this
  have hhi := hiC_le_half k
  cases b
  · simp only [cellStart, cellLen, Bool.false_eq_true, if_false] at ht
    rw [hlo] at ht
    exact le_min ht.1 (by linarith [ht.2])
  · simp only [cellStart, cellLen, if_true] at ht
    rw [hlo] at ht
    exact le_min (by linarith [ht.1]) (by linarith [ht.2])

/-- `(log N + 1)² ≤ (2/ε+1)² N^ε` for `N ≥ 1`. -/
theorem logSq_le_rpow {ε : ℝ} (hε : 0 < ε) {N : ℝ} (hN : 1 ≤ N) :
    (Real.log N + 1)^2 ≤ (2/ε + 1)^2 * N^ε := by
  have hN0 : 0 < N := by linarith
  have hl := Real.log_le_rpow_div hN0.le (half_pos hε)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h1 : 1 ≤ N^(ε/2) := Real.one_le_rpow hN (by positivity)
  have hb : Real.log N + 1 ≤ (2/ε + 1) * N^(ε/2) := by
    have : N^(ε/2) / (ε/2) = 2/ε * N^(ε/2) := by field_simp
    rw [this] at hl
    nlinarith
  have hsq : (N^(ε/2))^2 = N^ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  calc (Real.log N + 1)^2 ≤ ((2/ε + 1) * N^(ε/2))^2 :=
        pow_le_pow_left₀ (by positivity) hb 2
    _ = (2/ε + 1)^2 * N^ε := by rw [mul_pow, hsq]

/-- `Nat.log 2 N ≤ log N / log 2`. -/
theorem natLog_le_log_div {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
  have h := Nat.pow_log_le_self 2 hN.ne'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have : ((2:ℕ)^(Nat.log 2 N) : ℝ) ≤ N := by exact_mod_cast h
  have h' := Real.log_le_log (by positivity) this
  rw [Real.log_pow] at h'
  simpa using h'

/-- `N < 2^(Nat.log 2 N + 1)`, so `(1/2)^(Nat.log 2 N + 1) ≤ 1/N`. -/
theorem half_pow_log_le {N : ℕ} (hN : 0 < N) :
    (1/2 : ℝ)^(Nat.log 2 N + 1) ≤ 1 / N := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have h' : (N : ℝ) ≤ (2:ℝ)^(Nat.log 2 N + 1) := by exact_mod_cast h.le
  rw [one_div_pow, one_div_le_one_div (by positivity) (by exact_mod_cast hN)]
  exact h'

run_cmd do
  for result in #[``dyadic_cover, ``le_boundary_of_mem, ``logSq_le_rpow, ``natLog_le_log_div,
      ``half_pow_log_le, ``cellLen_pos, ``cellLen_le, ``cellStart_add_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HolderKlFastRate
