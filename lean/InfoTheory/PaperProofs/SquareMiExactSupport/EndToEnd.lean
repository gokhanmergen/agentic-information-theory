import InfoTheory.PaperProofs.SquareMiExactSupport.Certificate
import InfoTheory.Bridge.Mathlib
import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.Attainment
import InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-!
# From the vector certificate to the mutual-information gap

For `P` diagonal and `Q` arbitrary on `[d] × [d]`, data processing to the statistic
`X·1{X=Y}` (log-sum inequality on the off-diagonal cells) gives
`ln 2 · I(Q) ≥ -(∑ η(tᵢ) + ∑ 2tᵢ log ρᵢ + ω log((1-R)/ω))` with `tᵢ = Q(i,i)`,
`ρᵢ = √(q_X(i) q_Y(i))`, `R = ∑ ρᵢ²`, `ω = 1 - ∑ tᵢ` (`mi_lower`).  Combined with
`vector_bound` this yields the upper bound `square_mi_upper` for `d = k²`.
-/

open scoped BigOperators
open Real InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity
  InfoTheory.PaperProofs.BinaryMiExactModuli

namespace InfoTheory.PaperProofs.SquareMiExact

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Split a sum over `α × α` into the diagonal and the off-diagonal part. -/
theorem sum_diag_split (f : α × α → ℝ) :
    ∑ p, f p = ∑ i, f (i, i) + ∑ p ∈ Finset.univ.filter (fun p : α × α => p.1 ≠ p.2), f p := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : α × α => p.1 = p.2) f]
  congr 1
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

theorem negPLogP_eq {p : ℝ} (hp : 0 ≤ p) : negPLogP p = negMulLog p / log 2 := by
  unfold negPLogP log2 negMulLog
  split_ifs with h
  · have : p = 0 := le_antisymm h hp
    subst this; simp
  · ring

/-- Mutual information of a diagonal law, in nats. -/
theorem mi_diag (P : ProbDist (α × α)) (hdiag : ∀ x t, x ≠ t → P.pmf (x, t) = 0) :
    log 2 * mutualInfo P = ∑ i, negMulLog (P.pmf (i, i)) := by
  have hfst : ∀ i, P.fst.pmf i = P.pmf (i, i) := by
    intro i
    change ∑ y, P.pmf (i, y) = _
    rw [Finset.sum_eq_single i (fun y _ hy => hdiag i y (Ne.symm hy)) (by simp)]
  have hsnd : ∀ i, P.snd.pmf i = P.pmf (i, i) := by
    intro i
    change ∑ x, P.pmf (x, i) = _
    rw [Finset.sum_eq_single i (fun x _ hx => hdiag x i hx) (by simp)]
  have hjoint : shannonEntropy P = ∑ i, negPLogP (P.pmf (i, i)) := by
    unfold shannonEntropy
    rw [sum_diag_split (fun p => negPLogP (P.pmf p))]
    have : ∑ p ∈ Finset.univ.filter (fun p : α × α => p.1 ≠ p.2), negPLogP (P.pmf p) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [Finset.mem_filter] at hp
        have : P.pmf p = P.pmf (p.1, p.2) := rfl
        rw [this, hdiag _ _ hp.2]; simp [negPLogP]
    rw [this, add_zero]
  have hlog : (0 : ℝ) < log 2 := log_pos (by norm_num)
  unfold mutualInfo
  rw [hjoint]
  unfold shannonEntropy
  simp only [hfst, hsnd]
  rw [add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negPLogP_eq (P.nonneg _)]
  field_simp

/-- **Data-processing lower bound** on mutual information (nats). -/
theorem mi_lower (Q : ProbDist (α × α)) :
    -(∑ i, negMulLog (Q.pmf (i, i)) +
        ∑ i, 2 * Q.pmf (i, i) * log (√(Q.fst.pmf i * Q.snd.pmf i)) +
        (1 - ∑ i, Q.pmf (i, i)) *
          log ((1 - ∑ i, √(Q.fst.pmf i * Q.snd.pmf i) ^ 2) / (1 - ∑ i, Q.pmf (i, i)))) ≤
      log 2 * mutualInfo Q := by
  have hlog : (0 : ℝ) < log 2 := log_pos (by norm_num)
  set qx := Q.fst.pmf
  set qy := Q.snd.pmf
  have hqx : ∀ x y, Q.pmf (x, y) ≤ qx x := fun x y =>
    Finset.single_le_sum (f := fun y => Q.pmf (x, y)) (fun y _ => Q.nonneg (x, y))
      (Finset.mem_univ y)
  have hqy : ∀ x y, Q.pmf (x, y) ≤ qy y := fun x y =>
    Finset.single_le_sum (f := fun x => Q.pmf (x, y)) (fun x _ => Q.nonneg (x, y))
      (Finset.mem_univ x)
  set T : α × α → ℝ := fun p =>
    if Q.pmf p ≤ 0 then 0 else Q.pmf p * log2 (Q.pmf p / (qx p.1 * qy p.2)) with hT
  have hmi : mutualInfo Q = ∑ p, T p := by
    rw [mutualInfo_eq_klDivergence]; rfl
  set off := Finset.univ.filter (fun p : α × α => p.1 ≠ p.2)
  have hsplit := sum_diag_split T
  -- off-diagonal masses
  have hωeq : ∑ p ∈ off, Q.pmf p = 1 - ∑ i, Q.pmf (i, i) := by
    have := sum_diag_split Q.pmf; rw [Q.sum_one] at this; linarith
  have hprod1 : ∑ p : α × α, qx p.1 * qy p.2 = 1 := (Q.fst.prod Q.snd).sum_one
  have hSeq : ∑ p ∈ off, qx p.1 * qy p.2 = 1 - ∑ i, √(qx i * qy i) ^ 2 := by
    have := sum_diag_split (fun p : α × α => qx p.1 * qy p.2)
    rw [hprod1] at this
    have hs : ∀ i, √(qx i * qy i) ^ 2 = qx i * qy i := fun i =>
      sq_sqrt (mul_nonneg (Q.fst.nonneg i) (Q.snd.nonneg i))
    simp only [hs]
    linarith
  have hls := log_sum_inequality off (fun p => Q.pmf p) (fun p => qx p.1 * qy p.2)
    (fun p _ => Q.nonneg p) (fun p _ => mul_nonneg (Q.fst.nonneg _) (Q.snd.nonneg _))
    (fun p _ h => by
      rcases mul_eq_zero.mp h with h | h
      · exact le_antisymm (h ▸ hqx p.1 p.2) (Q.nonneg p)
      · exact le_antisymm (h ▸ hqy p.1 p.2) (Q.nonneg p))
  rw [hωeq, hSeq] at hls
  set ω := 1 - ∑ i, Q.pmf (i, i)
  set S := 1 - ∑ i, √(qx i * qy i) ^ 2
  -- diagonal terms
  have hdiagT : ∀ i, log 2 * T (i, i) =
      -(negMulLog (Q.pmf (i, i)) + 2 * Q.pmf (i, i) * log (√(qx i * qy i))) := by
    intro i
    simp only [hT]
    split_ifs with h
    · have h0 : Q.pmf (i, i) = 0 := le_antisymm h (Q.nonneg _)
      rw [h0]; simp
    · push Not at h
      have hx : 0 < qx i := lt_of_lt_of_le h (hqx i i)
      have hy : 0 < qy i := lt_of_lt_of_le h (hqy i i)
      rw [log_sqrt (mul_nonneg hx.le hy.le)]
      unfold log2 negMulLog
      rw [log_div h.ne' (mul_pos hx hy).ne']
      field_simp
      ring
  have hoffT : log 2 * (ω * log2 (ω / S)) = -(ω * log (S / ω)) := by
    unfold log2
    rw [← inv_div ω S, log_inv]
    field_simp
  have hsum : log 2 * mutualInfo Q =
      ∑ i, log 2 * T (i, i) + log 2 * ∑ p ∈ off, T p := by
    rw [hmi, hsplit, mul_add, Finset.mul_sum]
  rw [hsum]
  simp only [hdiagT]
  have hmono := mul_le_mul_of_nonneg_left hls hlog.le
  rw [hoffT] at hmono
  have hneg : ∑ i, -(negMulLog (Q.pmf (i, i)) + 2 * Q.pmf (i, i) * log (√(qx i * qy i))) =
      -(∑ i, negMulLog (Q.pmf (i, i)) + ∑ i, 2 * Q.pmf (i, i) * log (√(qx i * qy i))) := by
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [hneg]
  have hT' : ∑ p ∈ off, T p =
      ∑ p ∈ off, if Q.pmf p ≤ 0 then 0 else Q.pmf p * log2 (Q.pmf p / (qx p.1 * qy p.2)) := rfl
  rw [hT'] at *
  linarith

/-- Monotonicity of the block value in the radius on `[0, (k-1)/k]` (nats). -/
theorem block_mono {k δ ε : ℝ} (hk : 1 < k) (hδ : 0 ≤ δ) (hδε : δ ≤ ε)
    (hεk : ε ≤ (k - 1) / k) :
    2 * (negMulLog δ + negMulLog (1 - δ)) + 2 * δ * log (k - 1) ≤
      2 * (negMulLog ε + negMulLog (1 - ε)) + 2 * ε * log (k - 1) := by
  rcases (hδ.trans hδε).eq_or_lt with hε0 | hεp
  · have hδ0 : δ = 0 := by linarith
    subst hδ0; rw [← hε0]
  obtain ⟨h1, -, -, -, hsq⟩ := param_facts hk hεp hεk
  have g1 := gibbs hδ hεp
  have g2 := gibbs (by linarith : 0 ≤ 1 - δ) h1
  have hlog : log ε ≤ log (k - 1) + log (1 - ε) := by
    rw [← log_mul (by linarith) h1.ne']
    exact log_le_log hεp hsq
  have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ ε - δ)
  unfold negMulLog at *
  linarith

/-- **Upper bound** at square input alphabets: for diagonal `P` on `[k²]×[k²]`,
`I(P) - I(Q) ≤ 2h(ε) + 2ε log₂(k-1)` whenever `TV(P,Q) ≤ ε ≤ 1 - 1/k`. -/
theorem square_mi_upper {kn : ℕ} (hk : 2 ≤ kn) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ ((kn : ℝ) - 1) / kn) (P Q : ProbDist (Fin (kn ^ 2) × Fin (kn ^ 2)))
    (hdiag : ∀ x t, x ≠ t → P.pmf (x, t) = 0) (htv : tvDistance P Q ≤ ε) :
    mutualInfo P - mutualInfo Q ≤ 2 * binaryEntropy ε + 2 * ε * log2 ((kn : ℝ) - 1) := by
  have hlog : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have hkr : (1 : ℝ) < kn := by
    have : (2 : ℝ) ≤ kn := by exact_mod_cast hk
    linarith
  have hk1 : (0 : ℝ) < (kn : ℝ) - 1 := by linarith
  have hεk1 : ε < 1 := by
    have hk0 : (0 : ℝ) < kn := by linarith
    have : ε * kn ≤ kn - 1 := by rwa [le_div_iff₀ hk0] at h1
    nlinarith
  -- target in nats
  have htarget : log 2 * (2 * binaryEntropy ε + 2 * ε * log2 ((kn : ℝ) - 1)) =
      2 * (negMulLog ε + negMulLog (1 - ε)) + 2 * ε * log ((kn : ℝ) - 1) := by
    unfold binaryEntropy log2
    rw [negPLogP_eq h0, negPLogP_eq (by linarith)]
    field_simp
  suffices hn : log 2 * (mutualInfo P - mutualInfo Q) ≤
      2 * (negMulLog ε + negMulLog (1 - ε)) + 2 * ε * log ((kn : ℝ) - 1) by
    rw [← htarget] at hn
    exact le_of_mul_le_mul_left hn hlog
  set δ := tvDistance P Q with hδdef
  have hδ0 : 0 ≤ δ := by
    rw [hδdef]; unfold tvDistance
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rcases hδ0.eq_or_lt with hδz | hδp
  · have hPQ : P = Q := (tvDistance_eq_zero_iff P Q).mp hδz.symm
    subst hPQ
    have := block_mono hkr le_rfl h0 h1
    simp only [sub_self, mul_zero]
    have e : (0 : ℝ) = 2 * (negMulLog 0 + negMulLog (1 - 0)) + 2 * 0 * log ((kn : ℝ) - 1) := by
      simp
    linarith
  -- the decomposition
  set p : Fin (kn ^ 2) → ℝ := fun i => P.pmf (i, i)
  set t : Fin (kn ^ 2) → ℝ := fun i => Q.pmf (i, i)
  set c : Fin (kn ^ 2) → ℝ := fun i => min (p i) (t i)
  set a : Fin (kn ^ 2) → ℝ := fun i => p i - c i
  set b : Fin (kn ^ 2) → ℝ := fun i => t i - c i
  set ρ : Fin (kn ^ 2) → ℝ := fun i => √(Q.fst.pmf i * Q.snd.pmf i)
  set ω : ℝ := 1 - ∑ i, t i
  have hqx : ∀ i, t i ≤ Q.fst.pmf i := fun i =>
    Finset.single_le_sum (f := fun y => Q.pmf (i, y)) (fun y _ => Q.nonneg (i, y))
      (Finset.mem_univ i)
  have hqy : ∀ i, t i ≤ Q.snd.pmf i := fun i =>
    Finset.single_le_sum (f := fun x => Q.pmf (x, i)) (fun x _ => Q.nonneg (x, i))
      (Finset.mem_univ i)
  have hpsum : ∑ i, p i = 1 := by
    have := sum_diag_split P.pmf
    rw [P.sum_one] at this
    have hz : ∑ q ∈ Finset.univ.filter (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => q.1 ≠ q.2),
        P.pmf q = 0 := Finset.sum_eq_zero fun q hq => by
      rw [Finset.mem_filter] at hq
      exact hdiag q.1 q.2 hq.2
    linarith
  have hcsum : ∑ i, c i = 1 - δ := by
    have := tvDistance_eq_one_sub_sum_min P Q
    rw [sum_diag_split (fun q => min (P.pmf q) (Q.pmf q))] at this
    have hz : ∑ q ∈ Finset.univ.filter (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => q.1 ≠ q.2),
        min (P.pmf q) (Q.pmf q) = 0 := Finset.sum_eq_zero fun q hq => by
      rw [Finset.mem_filter] at hq
      have : P.pmf q = 0 := hdiag q.1 q.2 hq.2
      rw [this]; exact min_eq_left (Q.nonneg q)
    rw [hz, add_zero] at this
    rw [← hδdef] at this
    change ∑ i, min (P.pmf (i, i)) (Q.pmf (i, i)) = 1 - δ
    linarith
  have htsum_le : ∑ i, t i ≤ 1 := by
    have := sum_diag_split Q.pmf
    rw [Q.sum_one] at this
    have : 0 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => q.1 ≠ q.2),
        Q.pmf q := Finset.sum_nonneg fun q _ => Q.nonneg q
    linarith
  -- off-diagonal product mass equals 1 - R and is positive when ω > 0
  have hprod1 : ∑ q : Fin (kn ^ 2) × Fin (kn ^ 2), Q.fst.pmf q.1 * Q.snd.pmf q.2 = 1 :=
    (Q.fst.prod Q.snd).sum_one
  have hρsq : ∀ i, ρ i ^ 2 = Q.fst.pmf i * Q.snd.pmf i := fun i =>
    sq_sqrt (mul_nonneg (Q.fst.nonneg i) (Q.snd.nonneg i))
  have hRoff : 1 - ∑ i, ρ i ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => q.1 ≠ q.2),
        Q.fst.pmf q.1 * Q.snd.pmf q.2 := by
    have := sum_diag_split (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => Q.fst.pmf q.1 * Q.snd.pmf q.2)
    rw [hprod1] at this
    simp only [hρsq]
    linarith
  have hR : ∑ i, ρ i ^ 2 ≤ 1 := by
    have : 0 ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => q.1 ≠ q.2),
        Q.fst.pmf q.1 * Q.snd.pmf q.2 :=
      Finset.sum_nonneg fun q _ => mul_nonneg (Q.fst.nonneg _) (Q.snd.nonneg _)
    linarith
  have hRω : 0 < ω → ∑ i, ρ i ^ 2 < 1 := by
    intro hω
    have hoff := sum_diag_split Q.pmf
    rw [Q.sum_one] at hoff
    have hpos : 0 < ∑ q ∈ Finset.univ.filter (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => q.1 ≠ q.2),
        Q.pmf q := by
      change 0 < 1 - ∑ i, Q.pmf (i, i) at hω
      linarith
    obtain ⟨q, hq, hqpos⟩ : ∃ q ∈ Finset.univ.filter
        (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => q.1 ≠ q.2), (0 : ℝ) < Q.pmf q := by
      by_contra hne
      push Not at hne
      have := Finset.sum_nonpos hne
      linarith
    have hx : 0 < Q.fst.pmf q.1 := lt_of_lt_of_le hqpos
      (Finset.single_le_sum (f := fun y => Q.pmf (q.1, y)) (fun y _ => Q.nonneg (q.1, y))
        (Finset.mem_univ q.2))
    have hy : 0 < Q.snd.pmf q.2 := lt_of_lt_of_le hqpos
      (Finset.single_le_sum (f := fun x => Q.pmf (x, q.2)) (fun x _ => Q.nonneg (x, q.2))
        (Finset.mem_univ q.1))
    have : 0 < ∑ q ∈ Finset.univ.filter (fun q : Fin (kn ^ 2) × Fin (kn ^ 2) => q.1 ≠ q.2),
        Q.fst.pmf q.1 * Q.snd.pmf q.2 :=
      lt_of_lt_of_le (mul_pos hx hy)
        (Finset.single_le_sum (f := fun q : Fin (kn ^ 2) × Fin (kn ^ 2) =>
          Q.fst.pmf q.1 * Q.snd.pmf q.2)
          (fun q _ => mul_nonneg (Q.fst.nonneg _) (Q.snd.nonneg _)) hq)
    linarith
  have hρsum : ∑ i, ρ i ≤ 1 := by
    have hle : ∀ i, ρ i ≤ (Q.fst.pmf i + Q.snd.pmf i) / 2 := by
      intro i
      apply sqrt_le_iff.mpr
      refine ⟨by linarith [Q.fst.nonneg i, Q.snd.nonneg i], ?_⟩
      nlinarith [sq_nonneg (Q.fst.pmf i - Q.snd.pmf i)]
    calc ∑ i, ρ i ≤ ∑ i, (Q.fst.pmf i + Q.snd.pmf i) / 2 := Finset.sum_le_sum fun i _ => hle i
      _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Q.fst.sum_one, Q.snd.sum_one]; norm_num
  have hvec := vector_bound hk (by simp) hδp (le_trans htv h1) c a b ρ
    (fun i => le_min (P.nonneg _) (Q.nonneg _))
    (fun i => sub_nonneg.mpr (min_le_left _ _)) (fun i => sub_nonneg.mpr (min_le_right _ _))
    (fun i => sqrt_nonneg _)
    (fun i => by
      rcases le_total (p i) (t i) with h | h
      · left; simp only [a, c, min_eq_left h, sub_self]
      · right; simp only [b, c, min_eq_right h, sub_self])
    (fun i hi => by
      have ht : 0 < t i := by simpa [c, b] using hi
      exact sqrt_pos.mpr (mul_pos (lt_of_lt_of_le ht (hqx i)) (lt_of_lt_of_le ht (hqy i))))
    hcsum (by simp only [a, Finset.sum_sub_distrib]; rw [hpsum, hcsum]; ring)
    (by simp only [b, Finset.sum_sub_distrib]; rw [hcsum]; ring)
    (by linarith) hρsum hR hRω
  have hca : ∀ i, c i + a i = p i := fun i => by simp only [a]; ring
  have hcb : ∀ i, c i + b i = t i := fun i => by simp only [b]; ring
  simp only [hca, hcb] at hvec
  have hP := mi_diag P hdiag
  have hQ := mi_lower Q
  have hmono := block_mono hkr hδp.le htv h1
  rw [mul_sub]
  change _ ≤ _ at hQ
  have e1 : log 2 * mutualInfo P = ∑ i, negMulLog (p i) := hP
  linarith

/-- **Exact MI modulus at square input alphabets.**  For `d = k²`, `k ≥ 2`, and
`0 ≤ ε ≤ 1 - 1/k`, `M_d(ε) = 2h(ε) + 2ε log₂(k-1)` (bits). -/
theorem square_mi_modulus {kn : ℕ} (hk : 2 ≤ kn) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ ((kn : ℝ) - 1) / kn) :
    miModulus (kn ^ 2) ε = 2 * binaryEntropy ε + 2 * ε * log2 ((kn : ℝ) - 1) := by
  have hkn2 : 2 ≤ kn ^ 2 := le_trans hk (Nat.le_self_pow (by norm_num) kn)
  apply le_antisymm
  · obtain ⟨P, Q, ht, hd, hI⟩ := mi_modulus_attained (d := kn ^ 2) (by omega) h0
    rw [← hI]
    exact square_mi_upper hk h0 h1 P Q hd ht
  · have hk0 : (0 : ℝ) < kn := by
      have : (2 : ℝ) ≤ kn := by exact_mod_cast hk
      linarith
    have hε1 : ε ≤ 1 := by
      have : ((kn : ℝ) - 1) / kn ≤ 1 := by rw [div_le_one hk0]; linarith
      linarith
    have hm : 1 ≤ kn ^ 2 - kn := by
      have : kn * 2 ≤ kn * kn := Nat.mul_le_mul_left kn hk
      rw [pow_two]; omega
    obtain ⟨P, Q, hcard, ht, hI⟩ := theorem2_block (k := kn) (m := kn ^ 2 - kn) hk hm h0 hε1
    have hsum : kn + (kn ^ 2 - kn) = kn ^ 2 := by
      have : kn ≤ kn ^ 2 := Nat.le_self_pow (by norm_num) kn
      omega
    have hval : ε * log2 (((kn : ℝ) - 1) * ((kn ^ 2 - kn : ℕ) : ℝ) / kn) =
        2 * ε * log2 ((kn : ℝ) - 1) := by
      have hle : kn ≤ kn ^ 2 := Nat.le_self_pow (by norm_num) kn
      rw [Nat.cast_sub hle]
      push_cast
      have : ((kn : ℝ) - 1) * ((kn : ℝ) ^ 2 - kn) / kn = ((kn : ℝ) - 1) ^ 2 := by
        field_simp
      rw [this]
      unfold log2
      rw [Real.log_pow]; push_cast; ring
    rw [hval] at hI
    rw [← hI]
    refine (le_abs_self _).trans (le_miModulus hkn2 ?_)
    exact ⟨_, _, inferInstance, inferInstance, P, Q, by rw [min_self, hcard, hsum], ht.le, rfl⟩

end InfoTheory.PaperProofs.SquareMiExact
