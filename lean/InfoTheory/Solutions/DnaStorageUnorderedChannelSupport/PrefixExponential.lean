import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.UniformRowDomination
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.PrefixDeletionCover
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.ShuffledRowConverse

/-!
# Exponential prefix restriction from a deletion output cover
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

/-- Size of the empirical list at prefix length `k`. -/
noncomputable def prefixCoverSamples (C η : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (Real.exp ((k : ℝ) * (C + 2 * η) * Real.log 2))

set_option maxHeartbeats 800000 in
/-- A common prefix law bounds the restricted rows and discards exponentially
small mass at scale (ML). The sample-count condition pays for the cover. -/
theorem exists_exponential_prefix_restriction (d : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)
    {η ξ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ (c : ℝ) (k₀ L₀ : ℕ), 0 < c ∧ ∀ M L k : ℕ, 0 < M → k₀ ≤ k → k ≤ L → L₀ ≤ L →
      (prefixCoverSamples (binaryDeletionCapacity d) η k : ℝ) ≤ ξ / (4 * Real.log 2) * M →
      ∃ Q : ProbDist (Fin M → Trace k), ∀ x : Fin M → Fin k → Bool,
        ∃ G : (Fin M → Trace k) → ℝ,
          (∀ y, 0 ≤ G y ∧ G y ≤ (shuffledDeletionRows d hd₀.le hd₁.le x).pmf y ∧
            G y ≤ Real.exp (ξ * ((M * L : ℕ) : ℝ)) * Q.pmf y) ∧
          (∑ y, ((shuffledDeletionRows d hd₀.le hd₁.le x).pmf y - G y)) ≤
            Real.exp (-c * ((M * L : ℕ) : ℝ)) := by
  classical
  let C := binaryDeletionCapacity d
  let ell := Real.log 2
  have hell : 0 < ell := Real.log_pos (by norm_num)
  obtain ⟨a, k₀, ha, hrows⟩ := exists_uniform_deletionRow_restriction d hd₀ hd₁ hη
  let α := min a (η * ell / 2)
  have hα : 0 < α := lt_min ha (by positivity)
  let s := α / ((1 + η) * ell)
  have hs : 0 < s := div_pos hα (by positivity)
  have hsid : s * ((1 + η) * ell) = α := div_mul_cancel₀ _ (by positivity)
  let D := (1 + s) * (5 * Real.exp (s * ell))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge ((1 + s + D) / (s * ξ / 4))
  refine ⟨s * ξ / 2, k₀, L₀, by positivity, fun M L k hM hk hkL hL hJsmall => ?_⟩
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let N : ℝ := ((M * L : ℕ) : ℝ)
  let J := prefixCoverSamples C η k
  let T := Real.exp ((k : ℝ) * (C + η) * ell)
  let u := Real.exp (-(η * ell * k))
  have hu : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hJ : 0 < J := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hJ' : Real.exp ((k : ℝ) * (C + 2 * η) * ell) ≤ (J : ℝ) := Nat.le_ceil _
  obtain ⟨Qk, hkRows⟩ := hrows k hk
  choose G hG hGdom hGmass using hkRows
  obtain ⟨V, hV, hcover⟩ := deletion_empirical_cover d hd₀.le hd₁.le k Qk G
    (Real.exp_pos _).le hu hu1 (fun x y => ⟨(hG x y).1, (hG x y).2, hGdom x y⟩) hGmass hJ
  let B := Real.exp ((1 + η) * ell * (k : ℝ) + ell)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hVeq : (u / (2 : ℝ) ^ (k + 1))⁻¹ = B := by
    dsimp [u, B]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), ← Real.exp_sub, ← Real.exp_neg]
    push_cast
    congr 1
    ring
  let w := 5 * Real.exp (-α * k)
  have hw : Real.sqrt (T / J) + 2 * Real.exp (-a * k) + 2 * u ≤ w := by
    have hsqrt : Real.sqrt (T / J) ≤ Real.exp (-(η * ell / 2) * k) := by
      apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Real.exp_pos _).le
        (Real.exp_pos _) hJ')).trans_eq
      rw [← Real.exp_sub, Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1
      ring
    have h1 : Real.exp (-(η * ell / 2) * (k : ℝ)) ≤ Real.exp (-α * k) := by
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))
    have h2 : Real.exp (-a * (k : ℝ)) ≤ Real.exp (-α * k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))
    have h3 : u ≤ Real.exp (-α * k) := by
      apply Real.exp_le_exp.mpr
      have hα' : α ≤ η * ell / 2 := min_le_right _ _
      have hh := mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg k)
      nlinarith [mul_nonneg (mul_nonneg hη.le hell.le) (Nat.cast_nonneg k)]
    dsimp [w]
    linarith
  let Q := uniformProductMixture V M
  refine ⟨Q, fun x => ?_⟩
  let W := deletionDMC d hd₀.le hd₁.le k
  let ρ := (ProbDist.uniform : ProbDist (Fin M)).map x
  let P := (W.joint ρ).snd
  let rows (j : Fin M) : ProbDist (Trace k) := ⟨W.trans (x j), W.nonneg _, W.sum_one _⟩
  have hP (y : Trace k) : P.pmf y = (M : ℝ)⁻¹ * ∑ j, (rows j).pmf y := by
    change (∑ t, ρ.pmf t * W.trans t y) = _
    rw [← Bridge.sum_pmf_mul_comp (ProbDist.uniform : ProbDist (Fin M)) x (fun t => W.trans t y)]
    change (∑ j : Fin M, _ * W.trans (x j) y) = _
    simp only [ProbDist.uniform, Fintype.card_fin, one_div, ← Finset.mul_sum, rows]
  obtain ⟨i, hi⟩ := hcover ρ
  have hfloor : 0 < u / (2 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨A, hA, hAdom, hAloss⟩ := shuffledPrefix_restriction hM rows P hP V i
    (Real.exp_pos (ξ * N)) hB hs (fun y => hfloor.trans_le (hV i y))
    (fun y => (prefixCover_likelihood_le P (V i) hfloor (hV i) y).trans_eq hVeq)
    (hi.trans hw)
  have hrow (y : Fin M → Trace k) :=
    shuffledDeletionRows_pmf d hd₀.le hd₁.le x y
  refine ⟨A, fun y => ⟨(hA y).1, ?_, hAdom y⟩, ?_⟩
  · rw [hrow]
    exact (hA y).2
  simp_rw [hrow]
  apply hAloss.trans
  have hmoment : ((1 + s) * B ^ s) * w = D := by
    dsimp [B, w, D]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    rw [show (1 + s) * Real.exp (((1 + η) * ell * ↑k + ell) * s) *
      (5 * Real.exp (-α * ↑k)) = (1 + s) * 5 *
        (Real.exp (((1 + η) * ell * ↑k + ell) * s) * Real.exp (-α * ↑k)) by ring,
      ← Real.exp_add]
    have he : ((1 + η) * ell * (k : ℝ) + ell) * s + -α * k = s * ell := by
      linear_combination (k : ℝ) * hsid
    rw [he]
    ring
  have hcard : (Fintype.card (Fin J → Fin k → Bool) : ℝ) = Real.exp ((k : ℝ) * J * ell) := by
    rw [card_prefixCover_indices]
    push_cast
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    push_cast
    congr 1
    ring
  have hM' : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hscale : ((1 + s + D) * (M : ℝ)) ≤ (s * ξ / 4) * N := by
    have hL' : (L₀ : ℝ) ≤ L := by exact_mod_cast hL
    have hh := (div_le_iff₀ (by positivity : 0 < s * ξ / 4)).mp (hL₀.trans hL')
    have hmul := mul_le_mul_of_nonneg_right hh hM'
    dsimp [N]
    push_cast
    nlinarith
  have hJbound : (k : ℝ) * J * ell ≤ ξ * N / 4 := by
    have hh := mul_le_mul_of_nonneg_right hJsmall (show 0 ≤ (k : ℝ) * ell by positivity)
    have hke : (k : ℝ) ≤ L := by exact_mod_cast hkL
    have he : ξ / (4 * ell) * (M : ℝ) * ((k : ℝ) * ell) = ξ * (M : ℝ) * k / 4 := by field_simp
    rw [he] at hh
    dsimp [N]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hke (show 0 ≤ (ξ * M) / 4 by positivity)]
  rw [hmoment, hcard]
  have hpow : (1 + D) ^ M ≤ Real.exp (D * (M : ℝ)) := by
    simpa only [mul_comm D (M : ℝ), Real.exp_nat_mul] using
      pow_le_pow_left₀ (by linarith : 0 ≤ 1 + D)
        (by simpa only [add_comm] using Real.add_one_le_exp D) M
  calc
    _ ≤ Real.exp (M : ℝ) * (Real.exp M * Real.exp ((k : ℝ) * J * ell) / Real.exp (ξ * N)) ^ s *
        Real.exp (D * (M : ℝ)) := by
      apply mul_le_mul_of_nonneg_left hpow
      positivity
    _ = Real.exp ((1 + s + D) * (M : ℝ) + s * ((k : ℝ) * J * ell) - s * ξ * N) := by
      rw [← Real.exp_add, ← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hJbound hs.le])

run_cmd do
  for decl in [``prefixCoverSamples, ``exists_exponential_prefix_restriction] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
