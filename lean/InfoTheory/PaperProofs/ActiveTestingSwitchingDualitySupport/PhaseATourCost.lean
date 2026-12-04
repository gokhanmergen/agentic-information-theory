module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.PhaseA
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.DirectedCycleCosts

@[expose] public section

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

/-- The stages continue in the tour order, including across their boundaries.
The first action of each stage is the last action of the preceding stage. -/
def cyclicTourAction {A : Type*} {r : ℕ} (hr : 0 < r) (v : Fin r → A) (n : ℕ) : A :=
  v ⟨n%r, Nat.mod_lt _ hr⟩

theorem cyclicTourAction_periodic {A : Type*} {r : ℕ} (hr : 0 < r) (v : Fin r → A) :
    Function.Periodic (cyclicTourAction hr v) r := by
  intro n
  unfold cyclicTourAction
  congr 1
  exact Fin.ext (Nat.add_mod_right _ _)

theorem phaseA_start_eq_previous_end {A : Type*} {r : ℕ} (hr : 0 < r)
    (v : Fin r → A) (k : ℕ) :
    cyclicTourAction hr v ((k+1)*(r-1)) = cyclicTourAction hr v (k*(r-1)+(r-1)) := by
  rw [Nat.add_mul, one_mul]

/-- The prefix of N tour edges costs at most N/r times the full tour
weight plus the weight of one extra circuit. -/
theorem periodic_cost_prefix_bound {r : ℕ} {f : ℕ → ℝ} (hr : 0 < r)
    (hp : Function.Periodic f r) (h₀ : ∀ n, 0 ≤ f n) (N : ℕ) :
    (∑ n ∈ Finset.range N, f n) ≤
      ((N : ℝ)/r+1)*(∑ n ∈ Finset.range r, f n) := by
  let W := ∑ n ∈ Finset.range r, f n
  have hW : 0 ≤ W := Finset.sum_nonneg fun n _ => h₀ n
  have hShift (q n : ℕ) : f (r*q+n) = f n := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r*(q+1)+n = (r*q+n)+r by rw [Nat.mul_succ]; omega, hp, ih]
  have hFull (q : ℕ) : (∑ n ∈ Finset.range (r*q), f n) = (q : ℝ)*W := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp_rw [hShift]
      push_cast
      change (q:ℝ)*W+W = ((q:ℝ)+1)*W
      ring
  have hBlock : (∑ n ∈ Finset.range N, f n) =
      (↑(N/r) : ℝ)*W + ∑ n ∈ Finset.range (N%r), f n := by
    conv_lhs => rw [← Nat.div_add_mod N r]
    rw [Finset.sum_range_add, hFull]
    simp_rw [hShift]
  have hRemainder : (∑ n ∈ Finset.range (N%r), f n) ≤ W := by
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.mod_lt N hr).le) (fun n _ _ => h₀ n)
  have hQuot : ((N/r : ℕ) : ℝ) ≤ (N : ℝ)/r := by
    apply (le_div_iff₀ (by exact_mod_cast hr)).mpr
    exact_mod_cast Nat.div_mul_le_self N r
  rw [hBlock]
  exact (add_le_add (mul_le_mul_of_nonneg_right hQuot hW) hRemainder).trans_eq (by ring)

/-- The actual scheduled Phase A switch charge is controlled by the
r−1 directed tour edges per stage. An interrupted last stage can only
shorten this prefix. -/
theorem phaseA_rotation_cost {A : Type*} {r : ℕ} (hr : 0 < r) (v : Fin r → A)
    (w : A → A → ℝ) (h₀ : ∀ a b, 0 ≤ w a b) (K N : ℕ)
    (hN : N ≤ (r-1)*K) :
    (∑ n ∈ Finset.range N, w (cyclicTourAction hr v n) (cyclicTourAction hr v (n+1))) ≤
      ((((r-1 : ℕ) : ℝ)/r)*K+1) *
        ∑ n ∈ Finset.range r, w (cyclicTourAction hr v n) (cyclicTourAction hr v (n+1)) := by
  let f (n : ℕ) := w (cyclicTourAction hr v n) (cyclicTourAction hr v (n+1))
  let W := ∑ n ∈ Finset.range r, f n
  have hPer : Function.Periodic f r := by
    intro n
    change w (cyclicTourAction hr v (n+r)) (cyclicTourAction hr v (n+r+1)) = _
    rw [show n+r+1 = (n+1)+r by omega, cyclicTourAction_periodic, cyclicTourAction_periodic]
  have hPos : 0 ≤ W := Finset.sum_nonneg fun n _ => h₀ _ _
  have hb := periodic_cost_prefix_bound hr hPer (fun n => h₀ _ _) N
  change _ ≤ (((↑(r-1):ℝ)/r)*K+1)*W
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ hPos)
  have h : (N:ℝ)/r ≤ ((↑(r-1):ℝ)*K)/r :=
    div_le_div_of_nonneg_right (by exact_mod_cast hN) (by positivity)
  rw [mul_div_right_comm] at h
  linarith

/-- A positive deterministic stage correction which halves at every
stage bounds the number of admitted stages logarithmically. -/
theorem phaseA_stage_count (z : ℕ → ℝ) (K : ℕ) (hK : 0 < K)
    (hMin : ∀ k < K, 1 ≤ z k) (hStep : ∀ k, k+1 < K → z (k+1) ≤ z k/2) :
    (K : ℝ) ≤ Real.log (z 0)/Real.log 2+1 := by
  have hSeq : ∀ k < K, z k ≤ z 0/(2:ℝ)^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      calc
        _ ≤ z k / 2 := hStep k hk
        _ ≤ (z 0/(2:ℝ)^k)/2 := div_le_div_of_nonneg_right (ih (Nat.lt_of_succ_lt hk)) (by norm_num)
        _ = _ := by rw [pow_succ, div_div]
  have hp : 0 < (2:ℝ)^(K-1) := by positivity
  have hk : K-1 < K := by omega
  have hb := (hMin (K-1) hk).trans (hSeq (K-1) hk)
  have hpow : (2:ℝ)^(K-1) ≤ z 0 := by
    simpa using (le_div_iff₀ hp).mp hb
  have hlog := Real.log_le_log hp hpow
  rw [Real.log_pow] at hlog
  have h₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hkt : ((K-1 : ℕ) : ℝ) ≤ Real.log (z 0)/Real.log 2 := (le_div_iff₀ h₂).mpr hlog
  push_cast [show 1 ≤ K by omega] at hkt
  linarith

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
