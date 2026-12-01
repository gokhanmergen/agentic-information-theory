import InfoTheory.Problems.EssentialAverageMutualInformation
import InfoTheory.Known.Certificates.EssentialAverageMutualInformation
import InfoTheory.Bridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Formal Disproof of Abu-Mostafa's Conjecture (`EssentialAverageMutualInformation.Statement`)

Abu-Mostafa's conjecture (Cover–Gopinath 1987, §3.17) asks whether
`a(N, M) = (M - 1) / (N - 1)` for all `2 ≤ M ≤ N`. While `a(N, 2) = 1 / (N - 1)` holds for binary
targets, the conjecture is **false** already at the smallest open case `(N, M) = (4, 3)`, where
the conjectured value is `2 / 3`.

We exhibit an explicit symmetric rational joint distribution `P₀` on `Fin 4 × Fin 3` proportional to
the integer matrix (`B = 2 ^ 60`):

```
  s = 0 : (0,       1,  1 )
  s = 1 : (7 * B,   0,  60)
  s = 2 : (7 * B,   60, 0 )
  s = 3 : (B,       30, 30)
```

For this distribution, `I(S; C) > 0` and every quantizer `f : Fin 4 → Fin 3` satisfies
`I(f(S); C) / I(S; C) ≤ 0.6555 < 2 / 3`. Therefore `essentialAvgMI 4 3 < 2 / 3`, refuting
`InfoTheory.Problems.EssentialAverageMutualInformation.Statement`.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.EssentialAverageMutualInformation

open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.EssentialAverageMutualInformation
open InfoTheory.Known.Certificates.EssentialAverageMutualInformation

private lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q
  simp only [ProbDist.mk.injEq]
  exact funext h

/-! ### Cancellation-free scaled KL representation of mutual information -/

/-- Nonnegative KL summand `p ln(p / q) - p + q` (equal to `q` when `p ≤ 0`). -/
noncomputable def klTerm (p q : ℝ) : ℝ :=
  if p ≤ 0 then q else p * Real.log (p / q) - p + q

lemma klTerm_zero (q : ℝ) : klTerm 0 q = q := by
  simp [klTerm]

lemma klTerm_nonneg {p q : ℝ} (hq : 0 < q) : 0 ≤ klTerm p q := by
  unfold klTerm
  split_ifs with h
  · exact hq.le
  · push Not at h
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq h)
    rw [Real.log_div hq.ne' h.ne', ← neg_sub (Real.log p) (Real.log q),
      ← Real.log_div h.ne' hq.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog h.le
    have hsimp : p * (q / p - 1) = q - p := by field_simp
    linarith

lemma klTerm_le_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : klTerm p q ≤ (p - q) ^ 2 / q := by
  unfold klTerm
  split_ifs with h
  · have hp0 : p = 0 := le_antisymm h hp
    subst hp0
    have : ((0 : ℝ) - q) ^ 2 / q = q := by field_simp; ring
    linarith
  · push Not at h
    have hlog := Real.log_le_sub_one_of_pos (div_pos h hq)
    have hmul := mul_le_mul_of_nonneg_left hlog h.le
    have hsimp : p * (p / q - 1) - p + q = (p - q) ^ 2 / q := by field_simp; ring
    linarith

/-- Scaled mutual information as a sum of nonnegative `klTerm`s. -/
theorem mutualInfo_eq_sum_klTerm {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) {S : ℝ} (hS : 0 < S) :
    S * Real.log 2 * mutualInfo P =
      ∑ ab : α × β, klTerm (S * P.pmf ab) (S * P.fst.pmf ab.1 * P.snd.pmf ab.2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [mutualInfo_eq_klDivergence, klDivergence]
  have hsumP : ∑ ab : α × β, S * P.pmf ab = S := by
    rw [← Finset.mul_sum, P.sum_one, mul_one]
  have hsumQ : ∑ ab : α × β, S * P.fst.pmf ab.1 * P.snd.pmf ab.2 = S := by
    have hprod := (P.fst.prod P.snd).sum_one
    have h1 : ∑ ab : α × β, S * P.fst.pmf ab.1 * P.snd.pmf ab.2 =
        S * ∑ ab : α × β, (P.fst.prod P.snd).pmf ab := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      simp [ProbDist.prod, mul_assoc]
    rw [h1, hprod, mul_one]
  have hzero : ∑ ab : α × β, (S * P.fst.pmf ab.1 * P.snd.pmf ab.2 - S * P.pmf ab) = 0 := by
    rw [Finset.sum_sub_distrib, hsumQ, hsumP, sub_self]
  calc S * Real.log 2 *
        ∑ ab : α × β,
          (if P.pmf ab ≤ 0 then 0 else P.pmf ab * log2 (P.pmf ab / (P.fst.prod P.snd).pmf ab))
      = (∑ ab : α × β, S * Real.log 2 *
          if P.pmf ab ≤ 0 then 0 else P.pmf ab * log2 (P.pmf ab / (P.fst.prod P.snd).pmf ab)) +
        ∑ ab : α × β, (S * P.fst.pmf ab.1 * P.snd.pmf ab.2 - S * P.pmf ab) := by
          rw [Finset.mul_sum, hzero, add_zero]
    _ = ∑ ab : α × β,
          ((S * Real.log 2 *
            if P.pmf ab ≤ 0 then 0 else P.pmf ab * log2 (P.pmf ab / (P.fst.prod P.snd).pmf ab)) +
            (S * P.fst.pmf ab.1 * P.snd.pmf ab.2 - S * P.pmf ab)) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ ab : α × β, klTerm (S * P.pmf ab) (S * P.fst.pmf ab.1 * P.snd.pmf ab.2) := by
          refine Finset.sum_congr rfl fun ab _ => ?_
          unfold klTerm log2 ProbDist.prod
          by_cases hp : P.pmf ab ≤ 0
          · have hSp : S * P.pmf ab ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS.le hp
            have hp0 : P.pmf ab = 0 := le_antisymm hp (P.nonneg ab)
            simp [hp0]
          · push Not at hp
            have hSp : ¬ (S * P.pmf ab ≤ 0) := not_le.mpr (mul_pos hS hp)
            have hp' : ¬ (P.pmf ab ≤ 0) := not_le.mpr hp
            simp only [hp', hSp, ↓reduceIte]
            have hdiv : S * P.pmf ab / (S * P.fst.pmf ab.1 * P.snd.pmf ab.2) =
                P.pmf ab / (P.fst.pmf ab.1 * P.snd.pmf ab.2) := by
              rw [mul_assoc]
              exact mul_div_mul_left (P.pmf ab) (P.fst.pmf ab.1 * P.snd.pmf ab.2) hS.ne'
            rw [hdiv]
            field_simp [hlog2]
            ring

/-! ### Elementary rational bounds for `Real.log` via `artanh` -/

/-- Two-term `artanh` series `2 (u + u³ / 3)`. -/
noncomputable def artanh3 (u : ℝ) : ℝ := 2 * (u + u ^ 3 / 3)

private lemma hasDerivAt_log_artanh {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < 1 - u := by linarith
  have hfn : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds u]
      (fun x => Real.log (1 + x) - Real.log (1 - x)) := by
    have hopen1 : IsOpen {x : ℝ | 0 < 1 + x} :=
      isOpen_lt continuous_const (continuous_const.add continuous_id)
    have hopen2 : IsOpen {x : ℝ | 0 < 1 - x} :=
      isOpen_lt continuous_const (continuous_const.sub continuous_id)
    filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨h1, h2⟩] with x hx
    exact Real.log_div hx.1.ne' hx.2.ne'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfn
  have d1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u := by
    simpa [one_div] using ((hasDerivAt_id u).const_add 1).log h1.ne'
  have d2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - u)) u := by
    simpa [neg_div, one_div] using ((hasDerivAt_id u).const_sub 1).log h2.ne'
  have hsub := d1.sub d2
  have hval : 1 / (1 + u) - -1 / (1 - u) = 2 / (1 - u ^ 2) := by
    have hden : 1 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [h1.ne', h2.ne', hden]
    ring
  rwa [hval] at hsub

lemma artanh3_le_log {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    artanh3 u ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - artanh3 x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (2 * x ^ 4 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 := hasDerivAt_log_artanh (u := x) (by linarith [hx.1]) (by linarith [hx.2])
    have h2 : HasDerivAt artanh3 (2 * (1 + x ^ 2)) x := by
      unfold artanh3
      have ha : HasDerivAt (fun y : ℝ => y + y ^ 3 / 3) (1 + x ^ 2) x := by
        have hp := (hasDerivAt_pow 3 x).div_const 3
        have hsum := (hasDerivAt_id x).add hp
        have hv : (1 : ℝ) + (3 : ℕ) * x ^ (3 - 1) / 3 = 1 + x ^ 2 := by
          norm_num
        rwa [hv] at hsum
      exact ha.const_mul 2
    have hsub := h1.sub h2
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hv : 2 / (1 - x ^ 2) - 2 * (1 + x ^ 2) = 2 * x ^ 4 / (1 - x ^ 2) := by
      field_simp [hden]; ring
    rwa [hv] at hsub
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      positivity
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  dsimp only [f] at h0
  have hf0 : Real.log ((1 + (0 : ℝ)) / (1 - 0)) - artanh3 0 = 0 := by
    unfold artanh3; norm_num
  linarith

lemma log_le_artanh3 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.log ((1 + u) / (1 - u)) ≤ artanh3 u + 8 / 15 * u ^ 5 := by
  let g : ℝ → ℝ := fun x => artanh3 x + 8 / 15 * x ^ 5 - Real.log ((1 + x) / (1 - x))
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (2 * x ^ 4 * (1 - 4 * x ^ 2) / (3 * (1 - x ^ 2))) x := by
    intro x hx
    have h1 := hasDerivAt_log_artanh (u := x) (by linarith [hx.1]) (by linarith [hx.2])
    have h2 : HasDerivAt (fun y : ℝ => artanh3 y + 8 / 15 * y ^ 5)
        (2 * (1 + x ^ 2) + 8 / 3 * x ^ 4) x := by
      have ha : HasDerivAt artanh3 (2 * (1 + x ^ 2)) x := by
        unfold artanh3
        have h' := ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).const_mul 2
        have hv : 2 * (1 + (3 : ℕ) * x ^ (3 - 1) / 3) = 2 * (1 + x ^ 2) := by
          norm_num
        rwa [hv] at h'
      have hb : HasDerivAt (fun y : ℝ => 8 / 15 * y ^ 5) (8 / 3 * x ^ 4) x := by
        have h' := (hasDerivAt_pow 5 x).const_mul (8 / 15 : ℝ)
        have hv : (8 / 15 : ℝ) * ((5 : ℕ) * x ^ (5 - 1)) = 8 / 3 * x ^ 4 := by norm_num; ring
        rwa [hv] at h'
      exact ha.add hb
    have hsub := h2.sub h1
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hv : 2 * (1 + x ^ 2) + 8 / 3 * x ^ 4 - 2 / (1 - x ^ 2) =
        2 * x ^ 4 * (1 - 4 * x ^ 2) / (3 * (1 - x ^ 2)) := by
      field_simp [hden]; ring
    rwa [hv] at hsub
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hnum : 0 ≤ 1 - 4 * x ^ 2 := by nlinarith [hx'.1, hx'.2]
      positivity
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  dsimp only [g] at h0
  have hg0 : artanh3 0 + 8 / 15 * (0 : ℝ) ^ 5 - Real.log ((1 + 0) / (1 - 0)) = 0 := by
    unfold artanh3; norm_num
  linarith

lemma log_ge_of_y {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    artanh3 ((y - 1) / (y + 1)) ≤ Real.log y := by
  have hypos : 0 < y + 1 := by linarith
  set u := (y - 1) / (y + 1)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hypos.le
  have hu1 : u ≤ 1 / 2 := by
    rw [div_le_iff₀ hypos]; linarith
  have heq : (1 + u) / (1 - u) = y := by
    simp only [u]; field_simp [hypos.ne']; ring
  have h := artanh3_le_log hu0 hu1
  rwa [heq] at h

lemma log_le_of_y {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    Real.log y ≤ artanh3 ((y - 1) / (y + 1)) + 8 / 15 * ((y - 1) / (y + 1)) ^ 5 := by
  have hypos : 0 < y + 1 := by linarith
  set u := (y - 1) / (y + 1)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hypos.le
  have hu1 : u ≤ 1 / 2 := by
    rw [div_le_iff₀ hypos]; linarith
  have heq : (1 + u) / (1 - u) = y := by
    simp only [u]; field_simp [hypos.ne']; ring
  have h := log_le_artanh3 hu0 hu1
  rwa [heq] at h

/-- Lower-bound certificate for `klTerm p q` with `e ≥ 0`. -/
lemma klTerm_ge_cert_nonneg {p q y bound : ℝ} {e : ℕ}
    (hp : 0 < p) (hy1 : 1 ≤ y) (hy2 : y ≤ 2)
    (hr : (2 : ℝ) ^ e * y ≤ p / q)
    (hb : bound ≤ p * (artanh3 ((y - 1) / (y + 1)) + (e : ℝ) * 0.6931471803) - p + q) :
    bound ≤ klTerm p q := by
  have hypos : 0 < y := by linarith
  have h2e : 0 < (2 : ℝ) ^ e := by positivity
  have hlog : Real.log ((2 : ℝ) ^ e * y) ≤ Real.log (p / q) :=
    Real.log_le_log (mul_pos h2e hypos) hr
  rw [Real.log_mul h2e.ne' hypos.ne', Real.log_pow] at hlog
  have hly := log_ge_of_y hy1 hy2
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have he : (e : ℝ) * 0.6931471803 ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg e)
  have hlog_ge : artanh3 ((y - 1) / (y + 1)) + (e : ℝ) * 0.6931471803 ≤ Real.log (p / q) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_ge hp.le
  unfold klTerm
  rw [ite_eq_right (not_le.mpr hp)]
  linarith

/-- Upper-bound certificate for `klTerm p q` with `e ≥ 0`. -/
lemma klTerm_le_cert_nonneg {p q y bound : ℝ} {e : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hy1 : 1 ≤ y) (hy2 : y ≤ 2)
    (hr : p / q ≤ (2 : ℝ) ^ e * y)
    (hb : p * (artanh3 ((y - 1) / (y + 1)) + 8 / 15 * ((y - 1) / (y + 1)) ^ 5 +
      (e : ℝ) * 0.6931471808) - p + q ≤ bound) :
    klTerm p q ≤ bound := by
  have hypos : 0 < y := by linarith
  have h2e : 0 < (2 : ℝ) ^ e := by positivity
  have hlog : Real.log (p / q) ≤ Real.log ((2 : ℝ) ^ e * y) :=
    Real.log_le_log (div_pos hp hq) hr
  rw [Real.log_mul h2e.ne' hypos.ne', Real.log_pow] at hlog
  have hly := log_le_of_y hy1 hy2
  have hl2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have he : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg e)
  have hlog_le : Real.log (p / q) ≤
      artanh3 ((y - 1) / (y + 1)) + 8 / 15 * ((y - 1) / (y + 1)) ^ 5 + (e : ℝ) * 0.6931471808 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le hp.le
  unfold klTerm
  rw [ite_eq_right (not_le.mpr hp)]
  linarith

/-- Upper-bound certificate for `klTerm p q` with negative exponent `-e` (`y / 2^e`). -/
lemma klTerm_le_cert_neg {p q y bound : ℝ} {e : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hy1 : 1 ≤ y) (hy2 : y ≤ 2)
    (hr : p / q ≤ y / (2 : ℝ) ^ e)
    (hb : p * (artanh3 ((y - 1) / (y + 1)) + 8 / 15 * ((y - 1) / (y + 1)) ^ 5 -
      (e : ℝ) * 0.6931471803) - p + q ≤ bound) :
    klTerm p q ≤ bound := by
  have hypos : 0 < y := by linarith
  have h2e : 0 < (2 : ℝ) ^ e := by positivity
  have hlog : Real.log (p / q) ≤ Real.log (y / (2 : ℝ) ^ e) :=
    Real.log_le_log (div_pos hp hq) hr
  rw [Real.log_div hypos.ne' h2e.ne', Real.log_pow] at hlog
  have hly := log_le_of_y hy1 hy2
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have he : (e : ℝ) * 0.6931471803 ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg e)
  have hlog_le : Real.log (p / q) ≤
      artanh3 ((y - 1) / (y + 1)) + 8 / 15 * ((y - 1) / (y + 1)) ^ 5 - (e : ℝ) * 0.6931471803 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le hp.le
  unfold klTerm
  rw [ite_eq_right (not_le.mpr hp)]
  linarith

/-! ### The explicit `4 × 3` counterexample -/

/-- Scale factor `B = 2^60 = 1152921504606846976`. -/
def B : ℝ := 1152921504606846976

/-- Total unnormalized mass `S₀ = 15 * 2^60 + 182`. -/
def S0 : ℝ := 15 * B + 182

/-- Unnormalized `4 × 3` count matrix. -/
def M0 : Fin 4 → Fin 3 → ℝ :=
  ![ ![0, 1, 1],
     ![7 * B, 0, 60],
     ![7 * B, 60, 0],
     ![B, 30, 30] ]

lemma S0_pos : (0 : ℝ) < S0 := by unfold S0 B; norm_num

/-- The counterexample joint distribution `P₀` on `Fin 4 × Fin 3`. -/
noncomputable def P0 : ProbDist (Fin 4 × Fin 3) where
  pmf := fun sc => M0 sc.1 sc.2 / S0
  nonneg := by
    rintro ⟨s, c⟩
    have hS : 0 ≤ S0 := S0_pos.le
    fin_cases s <;> fin_cases c <;> simp [M0, B] <;> positivity
  sum_one := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    simp only [M0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    unfold S0 B
    norm_num

/-! ### Pigeonhole + symmetry reduction from all `Fin 4 → Fin 3` to four pair-merges -/

def m01 : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def m02 : Fin 4 → Fin 3 := ![0, 1, 0, 2]
def m03 : Fin 4 → Fin 3 := ![0, 1, 2, 0]
def m12 : Fin 4 → Fin 3 := ![0, 1, 1, 2]
def m13 : Fin 4 → Fin 3 := ![0, 1, 2, 1]
def m23 : Fin 4 → Fin 3 := ![0, 1, 2, 2]

/-- Row-swap involution `1 ↔ 2` on `Fin 4`. -/
def swapRow : Fin 4 → Fin 4 := ![0, 2, 1, 3]

/-- Column-swap involution `1 ↔ 2` on `Fin 3`. -/
def swapCol : Fin 3 → Fin 3 := ![0, 2, 1]

lemma swapRow_invol (s : Fin 4) : swapRow (swapRow s) = s := by
  fin_cases s <;> rfl

lemma swapCol_invol (c : Fin 3) : swapCol (swapCol c) = c := by
  fin_cases c <;> rfl

lemma P0_symm_map : P0.map (fun sc => (swapRow sc.1, swapCol sc.2)) = P0 := by
  classical
  refine probDist_ext fun ⟨s, c⟩ => ?_
  simp only [ProbDist.map]
  have hinv : ∀ x : Fin 4 × Fin 3,
      (swapRow x.1, swapCol x.2) = (s, c) ↔ x = (swapRow s, swapCol c) := by
    rintro ⟨s', c'⟩
    constructor
    · intro heq
      have h1' := congrArg Prod.fst heq
      have h2' := congrArg Prod.snd heq
      exact Prod.ext (by simpa [swapRow_invol] using congrArg swapRow h1')
        (by simpa [swapCol_invol] using congrArg swapCol h2')
    · intro h
      cases h
      exact Prod.ext (swapRow_invol s) (swapCol_invol c)
  simp only [hinv, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  fin_cases s <;> fin_cases c <;> simp [P0, M0, swapRow, swapCol]

lemma mutualInfo_swapCol {N : ℕ} (Q : ProbDist (Fin N × Fin 3)) :
    mutualInfo (Q.map (fun sc => (sc.1, swapCol sc.2))) = mutualInfo Q := by
  have h1 : Q.map (fun sc => (sc.1, swapCol sc.2)) =
      ((Q.map Prod.swap).map (fun cs => (swapCol cs.1, cs.2))).map Prod.swap := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [h1, mutualInfo_swap, mutualInfo_map_fst_eq_of_leftInverse _ swapCol swapCol swapCol_invol,
    mutualInfo_swap]

lemma quantizedInfo_P0_comp_swapRow (f : Fin 4 → Fin 3) :
    quantizedInfo P0 (fun s => f (swapRow s)) = quantizedInfo P0 f := by
  unfold quantizedInfo
  have h1 : P0.map (fun sc => (f (swapRow sc.1), sc.2)) =
      ((P0.map (fun sc => (swapRow sc.1, swapCol sc.2))).map
        (fun sc => (f sc.1, sc.2))).map (fun sc => (sc.1, swapCol sc.2)) := by
    rw [map_comp_eq, map_comp_eq]
    congr 1; funext ⟨s, c⟩
    simp [swapCol_invol]
  rw [h1, P0_symm_map, mutualInfo_swapCol]

lemma quantizedInfo_m02_eq_m01 : quantizedInfo P0 m02 = quantizedInfo P0 m01 := by
  have hcomp : m02 = fun s => m01 (swapRow s) := by
    funext s; fin_cases s <;> rfl
  rw [hcomp, quantizedInfo_P0_comp_swapRow]

lemma quantizedInfo_m23_eq_m13 : quantizedInfo P0 m23 = quantizedInfo P0 m13 := by
  have hcomp : m23 = fun s => swapCol (m13 (swapRow s)) := by
    funext s; fin_cases s <;> rfl
  rw [hcomp, quantizedInfo_P0_comp_swapRow (fun s => swapCol (m13 s))]
  unfold quantizedInfo
  have h1 : P0.map (fun sc => (swapCol (m13 sc.1), sc.2)) =
      (P0.map (fun sc => (m13 sc.1, sc.2))).map (fun sc => (swapCol sc.1, sc.2)) := by
    rw [map_comp_eq]; rfl
  rw [h1]
  exact mutualInfo_map_fst_eq_of_leftInverse _ swapCol swapCol swapCol_invol

lemma quantizedInfo_le_of_factor {f m : Fin 4 → Fin 3} (g : Fin 3 → Fin 3)
    (hfg : ∀ s, f s = g (m s)) : quantizedInfo P0 f ≤ quantizedInfo P0 m := by
  unfold quantizedInfo
  have hmap : P0.map (fun sc => (f sc.1, sc.2)) =
      (P0.map (fun sc => (m sc.1, sc.2))).map (fun sc => (g sc.1, sc.2)) := by
    rw [map_comp_eq]
    congr 1; funext ⟨s, c⟩; simp [hfg]
  rw [hmap]
  exact mutualInfo_map_fst_le _ g

/-- Every quantizer `f : Fin 4 → Fin 3` merges at least one pair, so by symmetry and data
    processing its information is bounded by one of the four merges `m01, m03, m12, m13`. -/
lemma quantizedInfo_P0_le_four (f : Fin 4 → Fin 3) :
    quantizedInfo P0 f ≤ quantizedInfo P0 m01 ∨
    quantizedInfo P0 f ≤ quantizedInfo P0 m03 ∨
    quantizedInfo P0 f ≤ quantizedInfo P0 m12 ∨
    quantizedInfo P0 f ≤ quantizedInfo P0 m13 := by
  have hpig : f 0 = f 1 ∨ f 0 = f 2 ∨ f 0 = f 3 ∨ f 1 = f 2 ∨ f 1 = f 3 ∨ f 2 = f 3 := by
    generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
  rcases hpig with h | h | h | h | h | h
  · left
    exact quantizedInfo_le_of_factor ![f 0, f 2, f 3] (fun s => by fin_cases s <;> simp [m01, h])
  · left
    rw [← quantizedInfo_m02_eq_m01]
    exact quantizedInfo_le_of_factor ![f 0, f 1, f 3] (fun s => by fin_cases s <;> simp [m02, h])
  · right; left
    exact quantizedInfo_le_of_factor ![f 0, f 1, f 2] (fun s => by fin_cases s <;> simp [m03, h])
  · right; right; left
    exact quantizedInfo_le_of_factor ![f 0, f 1, f 3] (fun s => by fin_cases s <;> simp [m12, h])
  · right; right; right
    exact quantizedInfo_le_of_factor ![f 0, f 1, f 2] (fun s => by fin_cases s <;> simp [m13, h])
  · right; right; right
    rw [← quantizedInfo_m23_eq_m13]
    exact quantizedInfo_le_of_factor ![f 0, f 1, f 2] (fun s => by fin_cases s <;> simp [m23, h])

/-! ### Explicit evaluation and certified bounds for `P₀` and its four merges -/

lemma S0_mul_P0_pmf (s : Fin 4) (c : Fin 3) : S0 * P0.pmf (s, c) = M0 s c := by
  simp only [P0]
  field_simp [S0_pos.ne']

lemma P0_fst_pmf (s : Fin 4) : P0.fst.pmf s = (∑ c : Fin 3, M0 s c) / S0 := by
  simp only [ProbDist.fst, P0, Finset.sum_div]

lemma P0_snd_pmf (c : Fin 3) : P0.snd.pmf c = (∑ s : Fin 4, M0 s c) / S0 := by
  simp only [ProbDist.snd, P0, Finset.sum_div]

/-- Lower bound: `217463 / 1000 ≤ S₀ * ln 2 * I(P₀)`. -/
theorem P0_mutualInfo_lower : (217463 / 1000 : ℝ) ≤ S0 * Real.log 2 * mutualInfo P0 := by
  have m30 : M0 3 0 = B := rfl
  have m31 : M0 3 1 = 30 := rfl
  have m32 : M0 3 2 = 30 := rfl
  rw [mutualInfo_eq_sum_klTerm P0 S0_pos]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [S0_mul_P0_pmf, P0_fst_pmf, P0_snd_pmf, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [m30, m31, m32]
  simp only [M0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h00 : (1999 / 1000 : ℝ) ≤ klTerm 0 (S0 * ((0 + 1 + 1) / S0) * ((0 + 7 * B + 7 * B + B) / S0)) := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  have h01 : (9523 / 250 : ℝ) ≤ klTerm 1 (S0 * ((0 + 1 + 1) / S0) * ((1 + 0 + 60 + 30) / S0)) := by
    refine klTerm_ge_cert_nonneg (e := 56) (y := 659 / 500) ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h02 : (9523 / 250 : ℝ) ≤ klTerm 1 (S0 * ((0 + 1 + 1) / S0) * ((1 + 60 + 0 + 30) / S0)) := by
    refine klTerm_ge_cert_nonneg (e := 56) (y := 659 / 500) ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h10 : (0 : ℝ) ≤ klTerm (7 * B) (S0 * ((7 * B + 0 + 60) / S0) * ((0 + 7 * B + 7 * B + B) / S0)) := by
    refine klTerm_nonneg ?_; norm_num [S0, B]
  have h11 : (21233 / 500 : ℝ) ≤ klTerm 0 (S0 * ((7 * B + 0 + 60) / S0) * ((1 + 0 + 60 + 30) / S0)) := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  have h12 : (3163 / 1000 : ℝ) ≤ klTerm 60 (S0 * ((7 * B + 0 + 60) / S0) * ((1 + 60 + 0 + 30) / S0)) := by
    refine klTerm_ge_cert_nonneg (e := 0) (y := 353 / 250) ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h20 : (0 : ℝ) ≤ klTerm (7 * B) (S0 * ((7 * B + 60 + 0) / S0) * ((0 + 7 * B + 7 * B + B) / S0)) := by
    refine klTerm_nonneg ?_; norm_num [S0, B]
  have h21 : (3163 / 1000 : ℝ) ≤ klTerm 60 (S0 * ((7 * B + 60 + 0) / S0) * ((1 + 0 + 60 + 30) / S0)) := by
    refine klTerm_ge_cert_nonneg (e := 0) (y := 353 / 250) ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h22 : (21233 / 500 : ℝ) ≤ klTerm 0 (S0 * ((7 * B + 60 + 0) / S0) * ((1 + 60 + 0 + 30) / S0)) := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  have h30 : (0 : ℝ) ≤ klTerm B (S0 * ((B + 30 + 30) / S0) * ((0 + 7 * B + 7 * B + B) / S0)) := by
    refine klTerm_nonneg ?_; norm_num [S0, B]
  have h31 : (24011 / 1000 : ℝ) ≤ klTerm 30 (S0 * ((B + 30 + 30) / S0) * ((1 + 0 + 60 + 30) / S0)) := by
    refine klTerm_ge_cert_nonneg (e := 2) (y := 309 / 250) ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h32 : (24011 / 1000 : ℝ) ≤ klTerm 30 (S0 * ((B + 30 + 30) / S0) * ((1 + 60 + 0 + 30) / S0)) := by
    refine klTerm_ge_cert_nonneg (e := 2) (y := 309 / 250) ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  linarith

lemma P0_mutualInfo_pos : 0 < mutualInfo P0 := by
  have h := P0_mutualInfo_lower
  have hpos : 0 < S0 * Real.log 2 := mul_pos S0_pos (Real.log_pos one_lt_two)
  nlinarith

/-- Helper to evaluate the pushforward `Q = P₀.map (f × id)` as a `3 × 3` matrix `A / S₀`. -/
lemma scaled_quantizedInfo_eq (f : Fin 4 → Fin 3) (A : Fin 3 → Fin 3 → ℝ)
    (hA : ∀ y c, (P0.map (fun sc => (f sc.1, sc.2))).pmf (y, c) = A y c / S0) :
    S0 * Real.log 2 * quantizedInfo P0 f =
      ∑ y : Fin 3, ∑ c : Fin 3,
        klTerm (A y c) (S0 * ((∑ c' : Fin 3, A y c') / S0) * ((∑ y' : Fin 3, A y' c) / S0)) := by
  unfold quantizedInfo
  set Q := P0.map (fun sc => (f sc.1, sc.2))
  rw [mutualInfo_eq_sum_klTerm Q S0_pos, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
  have hp : S0 * Q.pmf (y, c) = A y c := by rw [hA]; field_simp [S0_pos.ne']
  have hfst : Q.fst.pmf y = (∑ c' : Fin 3, A y c') / S0 := by
    simp only [ProbDist.fst, hA, Finset.sum_div]
  have hsnd : Q.snd.pmf c = (∑ y' : Fin 3, A y' c) / S0 := by
    simp only [ProbDist.snd, hA, Finset.sum_div]
  rw [hp, hfst, hsnd]

/-- Helper for col-0 upper bound `klTerm p q ≤ 1 / 1000`. -/
lemma klTerm_col0_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hsq : (p - q) ^ 2 / q ≤ 1 / 1000) :
    klTerm p q ≤ 1 / 1000 :=
  (klTerm_le_sq hp hq).trans hsq

/-- Upper bound for merge `m01`: `S₀ * ln 2 * I(m01) ≤ 135059 / 1000`. -/
theorem Q01_upper : S0 * Real.log 2 * quantizedInfo P0 m01 ≤ 135059 / 1000 := by
  let A : Fin 3 → Fin 3 → ℝ :=
    ![ ![7 * B, 1, 61],
       ![7 * B, 60, 0],
       ![B, 30, 30] ]
  have hA : ∀ y c, (P0.map (fun sc => (m01 sc.1, sc.2))).pmf (y, c) = A y c / S0 := by
    intro y c
    simp only [ProbDist.map, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases y <;> fin_cases c <;> (simp [P0, M0, m01, A]; try ring)
  rw [scaled_quantizedInfo_eq m01 A hA]
  simp only [Fin.sum_univ_three, A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h00 : klTerm (7 * B) (S0 * ((7 * B + 1 + 61) / S0) * ((7 * B + 7 * B + B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h01 : klTerm 1 (S0 * ((7 * B + 1 + 61) / S0) * ((1 + 60 + 30) / S0)) ≤ 37719 / 1000 := by
    refine klTerm_le_cert_neg (e := 6) (y := 377 / 250) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h02 : klTerm 61 (S0 * ((7 * B + 1 + 61) / S0) * ((61 + 0 + 30) / S0)) ≤ 717 / 200 := by
    refine klTerm_le_cert_nonneg (e := 0) (y := 1437 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h10 : klTerm (7 * B) (S0 * ((7 * B + 60 + 0) / S0) * ((7 * B + 7 * B + B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h11 : klTerm 60 (S0 * ((7 * B + 60 + 0) / S0) * ((1 + 60 + 30) / S0)) ≤ 3211 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 0) (y := 1413 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h12 : klTerm 0 (S0 * ((7 * B + 60 + 0) / S0) * ((61 + 0 + 30) / S0)) ≤ 42467 / 1000 := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  have h20 : klTerm B (S0 * ((B + 30 + 30) / S0) * ((7 * B + 7 * B + B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h21 : klTerm 30 (S0 * ((B + 30 + 30) / S0) * ((1 + 60 + 30) / S0)) ≤ 24037 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 2) (y := 1237 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h22 : klTerm 30 (S0 * ((B + 30 + 30) / S0) * ((61 + 0 + 30) / S0)) ≤ 24037 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 2) (y := 1237 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  linarith

/-- Upper bound for merge `m03`: `S₀ * ln 2 * I(m03) ≤ 142653 / 1000`. -/
theorem Q03_upper : S0 * Real.log 2 * quantizedInfo P0 m03 ≤ 142653 / 1000 := by
  let A : Fin 3 → Fin 3 → ℝ :=
    ![ ![B, 31, 31],
       ![7 * B, 0, 60],
       ![7 * B, 60, 0] ]
  have hA : ∀ y c, (P0.map (fun sc => (m03 sc.1, sc.2))).pmf (y, c) = A y c / S0 := by
    intro y c
    simp only [ProbDist.map, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases y <;> fin_cases c <;> simp [P0, M0, m03, A] <;> ring
  rw [scaled_quantizedInfo_eq m03 A hA]
  simp only [Fin.sum_univ_three, A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h00 : klTerm B (S0 * ((B + 31 + 31) / S0) * ((B + 7 * B + 7 * B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h01 : klTerm 31 (S0 * ((B + 31 + 31) / S0) * ((31 + 0 + 60) / S0)) ≤ 25647 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 2) (y := 639 / 500) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h02 : klTerm 31 (S0 * ((B + 31 + 31) / S0) * ((31 + 60 + 0) / S0)) ≤ 25647 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 2) (y := 639 / 500) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h10 : klTerm (7 * B) (S0 * ((7 * B + 0 + 60) / S0) * ((B + 7 * B + 7 * B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h11 : klTerm 0 (S0 * ((7 * B + 0 + 60) / S0) * ((31 + 0 + 60) / S0)) ≤ 42467 / 1000 := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  have h12 : klTerm 60 (S0 * ((7 * B + 0 + 60) / S0) * ((31 + 60 + 0) / S0)) ≤ 3211 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 0) (y := 1413 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h20 : klTerm (7 * B) (S0 * ((7 * B + 60 + 0) / S0) * ((B + 7 * B + 7 * B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h21 : klTerm 60 (S0 * ((7 * B + 60 + 0) / S0) * ((31 + 0 + 60) / S0)) ≤ 3211 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 0) (y := 1413 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h22 : klTerm 0 (S0 * ((7 * B + 60 + 0) / S0) * ((31 + 60 + 0) / S0)) ≤ 42467 / 1000 := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  linarith

/-- Upper bound for merge `m12`: `S₀ * ln 2 * I(m12) ≤ 67221 / 500`. -/
theorem Q12_upper : S0 * Real.log 2 * quantizedInfo P0 m12 ≤ 67221 / 500 := by
  let A : Fin 3 → Fin 3 → ℝ :=
    ![ ![0, 1, 1],
       ![14 * B, 60, 60],
       ![B, 30, 30] ]
  have hA : ∀ y c, (P0.map (fun sc => (m12 sc.1, sc.2))).pmf (y, c) = A y c / S0 := by
    intro y c
    simp only [ProbDist.map, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases y <;> fin_cases c <;> (simp [P0, M0, m12, A]; try ring)
  rw [scaled_quantizedInfo_eq m12 A hA]
  simp only [Fin.sum_univ_three, A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h00 : klTerm 0 (S0 * ((0 + 1 + 1) / S0) * ((0 + 14 * B + B) / S0)) ≤ 2 := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  have h01 : klTerm 1 (S0 * ((0 + 1 + 1) / S0) * ((1 + 60 + 30) / S0)) ≤ 19047 / 500 := by
    refine klTerm_le_cert_nonneg (e := 56) (y := 1319 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h02 : klTerm 1 (S0 * ((0 + 1 + 1) / S0) * ((1 + 60 + 30) / S0)) ≤ 19047 / 500 := by
    refine klTerm_le_cert_nonneg (e := 56) (y := 1319 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h10 : klTerm (14 * B) (S0 * ((14 * B + 60 + 60) / S0) * ((0 + 14 * B + B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h11 : klTerm 60 (S0 * ((14 * B + 60 + 60) / S0) * ((1 + 60 + 30) / S0)) ≤ 4089 / 1000 := by
    refine klTerm_le_cert_neg (e := 1) (y := 1413 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h12 : klTerm 60 (S0 * ((14 * B + 60 + 60) / S0) * ((1 + 60 + 30) / S0)) ≤ 4089 / 1000 := by
    refine klTerm_le_cert_neg (e := 1) (y := 1413 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h20 : klTerm B (S0 * ((B + 30 + 30) / S0) * ((0 + 14 * B + B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h21 : klTerm 30 (S0 * ((B + 30 + 30) / S0) * ((1 + 60 + 30) / S0)) ≤ 24037 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 2) (y := 1237 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h22 : klTerm 30 (S0 * ((B + 30 + 30) / S0) * ((1 + 60 + 30) / S0)) ≤ 24037 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 2) (y := 1237 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  linarith

/-- Upper bound for merge `m13`: `S₀ * ln 2 * I(m13) ≤ 71077 / 500`. -/
theorem Q13_upper : S0 * Real.log 2 * quantizedInfo P0 m13 ≤ 71077 / 500 := by
  let A : Fin 3 → Fin 3 → ℝ :=
    ![ ![0, 1, 1],
       ![8 * B, 30, 90],
       ![7 * B, 60, 0] ]
  have hA : ∀ y c, (P0.map (fun sc => (m13 sc.1, sc.2))).pmf (y, c) = A y c / S0 := by
    intro y c
    simp only [ProbDist.map, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases y <;> fin_cases c <;> simp [P0, M0, m13, A] <;> ring
  rw [scaled_quantizedInfo_eq m13 A hA]
  simp only [Fin.sum_univ_three, A, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h00 : klTerm 0 (S0 * ((0 + 1 + 1) / S0) * ((0 + 8 * B + 7 * B) / S0)) ≤ 2 := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  have h01 : klTerm 1 (S0 * ((0 + 1 + 1) / S0) * ((1 + 30 + 60) / S0)) ≤ 19047 / 500 := by
    refine klTerm_le_cert_nonneg (e := 56) (y := 1319 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h02 : klTerm 1 (S0 * ((0 + 1 + 1) / S0) * ((1 + 90 + 0) / S0)) ≤ 19047 / 500 := by
    refine klTerm_le_cert_nonneg (e := 56) (y := 1319 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h10 : klTerm (8 * B) (S0 * ((8 * B + 30 + 90) / S0) * ((0 + 8 * B + 7 * B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h11 : klTerm 30 (S0 * ((8 * B + 30 + 90) / S0) * ((1 + 30 + 60) / S0)) ≤ 103 / 25 := by
    refine klTerm_le_cert_neg (e := 1) (y := 1237 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h12 : klTerm 90 (S0 * ((8 * B + 30 + 90) / S0) * ((1 + 90 + 0) / S0)) ≤ 7083 / 500 := by
    refine klTerm_le_cert_nonneg (e := 0) (y := 371 / 200) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h20 : klTerm (7 * B) (S0 * ((7 * B + 60 + 0) / S0) * ((0 + 8 * B + 7 * B) / S0)) ≤ 1 / 1000 := by
    refine klTerm_col0_le ?_ ?_ ?_ <;> norm_num [S0, B]
  have h21 : klTerm 60 (S0 * ((7 * B + 60 + 0) / S0) * ((1 + 30 + 60) / S0)) ≤ 3211 / 1000 := by
    refine klTerm_le_cert_nonneg (e := 0) (y := 1413 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [artanh3, S0, B]
  have h22 : klTerm 0 (S0 * ((7 * B + 60 + 0) / S0) * ((1 + 90 + 0) / S0)) ≤ 42467 / 1000 := by
    rw [klTerm_zero]; simp only [S0, B]; norm_num
  linarith

/-! ### Main Disproof -/

/-- Every quantizer of `P₀` keeps strictly less than `2 / 3` of `I(P₀)`. -/
theorem P0_bestQuantizerRatio_lt : bestQuantizerRatio P0 < 2 / 3 := by
  have hpos : 0 < S0 * Real.log 2 := mul_pos S0_pos (Real.log_pos one_lt_two)
  have hIpos : 0 < mutualInfo P0 := P0_mutualInfo_pos
  have hIlo : (217463 / 1000 : ℝ) ≤ S0 * Real.log 2 * mutualInfo P0 := P0_mutualInfo_lower
  have hall : ∀ f : Fin 4 → Fin 3, S0 * Real.log 2 * quantizedInfo P0 f ≤ 142653 / 1000 := by
    intro f
    rcases quantizedInfo_P0_le_four f with h | h | h | h
    · exact (mul_le_mul_of_nonneg_left h hpos.le).trans (Q01_upper.trans (by norm_num))
    · exact (mul_le_mul_of_nonneg_left h hpos.le).trans Q03_upper
    · exact (mul_le_mul_of_nonneg_left h hpos.le).trans (Q12_upper.trans (by norm_num))
    · exact (mul_le_mul_of_nonneg_left h hpos.le).trans (Q13_upper.trans (by norm_num))
  have hsup : ⨆ f : Fin 4 → Fin 3, quantizedInfo P0 f ≤ (142653 / 1000) / (S0 * Real.log 2) := by
    refine ciSup_le fun f => ?_
    rw [le_div_iff₀ hpos, mul_comm]
    exact hall f
  rw [bestQuantizerRatio, div_lt_iff₀ hIpos]
  have h1 : S0 * Real.log 2 * (⨆ f : Fin 4 → Fin 3, quantizedInfo P0 f) ≤ 142653 / 1000 := by
    have := mul_le_mul_of_nonneg_left hsup hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have h2 : S0 * Real.log 2 * (⨆ f : Fin 4 → Fin 3, quantizedInfo P0 f) <
      S0 * Real.log 2 * ((2 / 3 : ℝ) * mutualInfo P0) := by
    have : S0 * Real.log 2 * ((2 / 3 : ℝ) * mutualInfo P0) =
        (2 / 3 : ℝ) * (S0 * Real.log 2 * mutualInfo P0) := by ring
    linarith
  exact lt_of_mul_lt_mul_left h2 hpos.le

/-- `a(4, 3) < 2 / 3`. -/
theorem essentialAvgMI_four_three_lt : essentialAvgMI 4 3 < 2 / 3 :=
  (essentialAvgMI_le_bestQuantizerRatio (by norm_num) P0 P0_mutualInfo_pos).trans_lt
    P0_bestQuantizerRatio_lt

/-- **Disproof of Abu-Mostafa's Conjecture (`EssentialAverageMutualInformation.Statement`).** -/
theorem disproof : ¬ InfoTheory.Problems.EssentialAverageMutualInformation.Statement := by
  intro hstmt
  have h43 := hstmt 4 3 (by norm_num) (by norm_num)
  have hlt := essentialAvgMI_four_three_lt
  norm_num at h43
  linarith

end InfoTheory.Solutions.EssentialAverageMutualInformation
