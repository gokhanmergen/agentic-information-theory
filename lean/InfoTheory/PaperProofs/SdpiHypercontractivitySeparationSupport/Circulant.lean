import InfoTheory.Problems.SdpiKlVsChisqEquality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The four-state circulant separation

Adapted from Gemini 4 Neon's circulant proof in
`attempts/sdpi-kl-vs-chisq-equality/code/lean/SdpiKlVsChisqEquality_circulant.lean`.

We disprove `InfoTheory.Problems.SdpiKlVsChisqEquality.Statement` using the explicit,
strictly positive, symmetric 4 × 4 circulant channel
`W = circ(23/56, 12/56, 9/56, 12/56)` on `Fin 4` with uniform input `Q_X = Q_Y = U_4`:

1. **Detailed balance & spectral contraction**: `W = W*` has eigenvalues `(1, 1/4, 1/4, 1/7)`
   and satisfies `sdpiChiSqAt U_4 W = sdpiChiSqAt U_4 W* = 1/16`.
2. **Global two-sided KL/χ² SDPI equality**: `sdpiKLAt U_4 W = sdpiKLAt U_4 W* = 1/16`,
   proved analytically via the `ℤ₄` parity chain-rule decomposition of `D(P ‖ U_4)` and
   `D(PW ‖ U_4)`, elementary second-derivative inequalities for binary relative entropy
   `g(u) = ((1 + u) ln(1 + u) + (1 - u) ln(1 - u)) / 2`, the Padé bound
   `ln(1 + u) ≥ 2u / (2 + u)`, and a degree-5 Bernstein certificate with strictly positive
   integer coefficients on `[0, 1]`.
3. **Failure of Nair's hypercontractivity ribbon inequality at `(p, q) = (5/4, 5)`**:
   the self-dual pair `(5/4, 5)` satisfies `1 < 5/4 ≤ 5` and `(p - 1)/(q - 1) = 1/16`,
   yet the explicit strictly positive rational witness induced by `f = (7^4, 5^4, 4^4, 5^4)`
   violates `inNairRibbon (W.joint U_4) (5/4) 5` via a four-line Gibbs argument and the
   exact integer inequality `64 ∑ (56 (Wf)_y)^5 > 56^5 · 24081^4`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.SdpiKlVsChisqEquality

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

noncomputable section

/-! ### Section 1: Explicit Counterexample Channel and Uniform Distribution -/

/-- Uniform distribution `U_4` on `Fin 4`. -/
def U4 : ProbDist (Fin 4) where
  pmf := fun _ => (1 : ℝ) / 4
  nonneg := fun _ => by norm_num
  sum_one := by
    rw [Fin.sum_univ_four]
    norm_num

/-- Strictly positive symmetric circulant channel `W = circ(23/56, 12/56, 9/56, 12/56)`. -/
def Wcirc : DMC (Fin 4) (Fin 4) where
  trans := fun x y =>
    if x = y then (23 : ℝ) / 56
    else if x + 2 = y then (9 : ℝ) / 56
    else (12 : ℝ) / 56
  nonneg := fun x y => by
    split_ifs <;> norm_num
  sum_one := fun x => by
    fin_cases x <;> rw [Fin.sum_univ_four] <;> norm_num

theorem U4_pos (x : Fin 4) : 0 < U4.pmf x := by
  simp only [U4]; norm_num

theorem Wcirc_pos (x y : Fin 4) : 0 < Wcirc.trans x y := by
  fin_cases x <;> fin_cases y <;> simp only [Wcirc] <;> norm_num

theorem Wcirc_symm (x y : Fin 4) : Wcirc.trans x y = Wcirc.trans y x := by
  fin_cases x <;> fin_cases y <;> simp only [Wcirc] <;> norm_num

theorem Wcirc_detailed_balance (x y : Fin 4) :
    U4.pmf x * Wcirc.trans x y = U4.pmf y * Wcirc.trans y x := by
  simp only [U4]
  rw [Wcirc_symm]

private lemma Wcirc_joint_U4_fst_pmf (x : Fin 4) :
    (Wcirc.joint U4).fst.pmf x = 1 / 4 := by
  simp only [ProbDist.fst, DMC.joint, U4]
  rw [← Finset.mul_sum, Wcirc.sum_one, mul_one]

private lemma Wcirc_joint_U4_snd_pmf (y : Fin 4) :
    (Wcirc.joint U4).snd.pmf y = 1 / 4 := by
  simp only [ProbDist.snd, DMC.joint, U4]
  fin_cases y <;> rw [Fin.sum_univ_four] <;> simp only [Wcirc] <;> norm_num

private lemma absCont_U4 (P : ProbDist (Fin 4)) : AbsCont P U4 := by
  intro x hx
  exfalso
  exact ne_of_gt (U4_pos x) hx

private lemma absCont_joint_U4 (Q : ProbDist (Fin 4 × Fin 4)) :
    AbsCont Q (Wcirc.joint U4) := by
  intro xy hxy
  exfalso
  have hpos : 0 < (Wcirc.joint U4).pmf xy :=
    mul_pos (U4_pos xy.1) (Wcirc_pos xy.1 xy.2)
  exact ne_of_gt hpos hxy

private lemma pushforward_pmf_explicit (P : ProbDist (Fin 4)) :
    (Wcirc.joint P).snd.pmf 0 = (23 * P.pmf 0 + 12 * P.pmf 1 + 9 * P.pmf 2 + 12 * P.pmf 3) / 56 ∧
    (Wcirc.joint P).snd.pmf 1 = (12 * P.pmf 0 + 23 * P.pmf 1 + 12 * P.pmf 2 + 9 * P.pmf 3) / 56 ∧
    (Wcirc.joint P).snd.pmf 2 = (9 * P.pmf 0 + 12 * P.pmf 1 + 23 * P.pmf 2 + 12 * P.pmf 3) / 56 ∧
    (Wcirc.joint P).snd.pmf 3 = (12 * P.pmf 0 + 9 * P.pmf 1 + 12 * P.pmf 2 + 23 * P.pmf 3) / 56 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [ProbDist.snd, DMC.joint, Fin.sum_univ_four, Wcirc]
    norm_num
    ring

/-! ### Section 2: Exact `χ²` Contraction Constant `sdpiChiSqAt U4 Wcirc = 1/16` -/

private lemma chiSq_U4_eq (P : ProbDist (Fin 4)) :
    chiSqDivergence P U4 =
      4 * ((P.pmf 0 - 1 / 4) ^ 2 + (P.pmf 1 - 1 / 4) ^ 2 +
           (P.pmf 2 - 1 / 4) ^ 2 + (P.pmf 3 - 1 / 4) ^ 2) := by
  unfold chiSqDivergence
  rw [Fin.sum_univ_four]
  simp only [U4]
  norm_num
  ring

private lemma chiSq_pushforward_U4_eq (P : ProbDist (Fin 4)) :
    chiSqDivergence (Wcirc.joint P).snd (Wcirc.joint U4).snd =
      4 * (((Wcirc.joint P).snd.pmf 0 - 1 / 4) ^ 2 + ((Wcirc.joint P).snd.pmf 1 - 1 / 4) ^ 2 +
           ((Wcirc.joint P).snd.pmf 2 - 1 / 4) ^ 2 + ((Wcirc.joint P).snd.pmf 3 - 1 / 4) ^ 2) := by
  unfold chiSqDivergence
  rw [Fin.sum_univ_four]
  simp only [Wcirc_joint_U4_snd_pmf]
  norm_num
  ring

private lemma chiSq_contraction (P : ProbDist (Fin 4)) :
    chiSqDivergence (Wcirc.joint P).snd (Wcirc.joint U4).snd ≤
      (1 / 16 : ℝ) * chiSqDivergence P U4 := by
  rw [chiSq_pushforward_U4_eq, chiSq_U4_eq]
  obtain ⟨h0, h1, h2, h3⟩ := pushforward_pmf_explicit P
  rw [h0, h1, h2, h3]
  have hsum : P.pmf 0 + P.pmf 1 + P.pmf 2 + P.pmf 3 = 1 := by
    simpa [Fin.sum_univ_four] using P.sum_one
  nlinarith [sq_nonneg ((P.pmf 0 + P.pmf 2) - (P.pmf 1 + P.pmf 3))]

private def PchiWit : ProbDist (Fin 4) where
  pmf := fun i => if i = 0 then (1 : ℝ) / 2 else if i = 2 then 0 else 1 / 4
  nonneg := fun i => by fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_four]; norm_num

private lemma chiSq_wit_pos : chiSqDivergence PchiWit U4 = 1 / 2 := by
  rw [chiSq_U4_eq]
  simp only [PchiWit]
  norm_num

private lemma chiSq_wit_out :
    chiSqDivergence (Wcirc.joint PchiWit).snd (Wcirc.joint U4).snd = 1 / 32 := by
  rw [chiSq_pushforward_U4_eq]
  obtain ⟨h0, h1, h2, h3⟩ := pushforward_pmf_explicit PchiWit
  rw [h0, h1, h2, h3]
  simp only [PchiWit]
  norm_num

theorem sdpiChiSqAt_Wcirc : sdpiChiSqAt U4 Wcirc = 1 / 16 := by
  unfold sdpiChiSqAt
  have hmem : (1 / 16 : ℝ) ∈ { r : ℝ | ∃ P : ProbDist (Fin 4),
      AbsCont P U4 ∧ chiSqDivergence P U4 > 0 ∧
      r = chiSqDivergence (Wcirc.joint P).snd (Wcirc.joint U4).snd / chiSqDivergence P U4 } := by
    refine ⟨PchiWit, absCont_U4 PchiWit, ?_, ?_⟩
    · rw [chiSq_wit_pos]; norm_num
    · rw [chiSq_wit_out, chiSq_wit_pos]; norm_num
  have hub : ∀ r ∈ { r : ℝ | ∃ P : ProbDist (Fin 4),
      AbsCont P U4 ∧ chiSqDivergence P U4 > 0 ∧
      r = chiSqDivergence (Wcirc.joint P).snd (Wcirc.joint U4).snd / chiSqDivergence P U4 },
      r ≤ 1 / 16 := by
    rintro r ⟨P, _, hpos, rfl⟩
    rw [div_le_iff₀ hpos]
    linarith [chiSq_contraction P]
  exact le_antisymm (csSup_le ⟨1 / 16, hmem⟩ hub) (le_csSup ⟨1 / 16, hub⟩ hmem)

/-! ### Section 3: Elementary Calculus Helpers for Binary Relative Entropy `g` -/

/-- Natural-log KL divergence `D_nat(P ‖ Q) = (ln 2) · D_KL(P ‖ Q)`. -/
def klNat {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / Q.pmf a)

private lemma log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private lemma klDivergence_eq_klNat_div {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klDivergence P Q = klNat P Q / Real.log 2 := by
  unfold klDivergence klNat log2
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs
  · simp
  · ring

private lemma klNat_eq_sum_mul_log {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klNat P Q = ∑ a : α, P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
  unfold klNat
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs with h
  · have h0 : P.pmf a = 0 := le_antisymm h (P.nonneg a)
    simp [h0]
  · rfl

/-- Symmetric binary relative entropy in nats:
    `g(u) = ((1 + u) ln(1 + u) + (1 - u) ln(1 - u)) / 2` on `[-1, 1]`. -/
def gFun (u : ℝ) : ℝ :=
  ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2

private lemma gFun_zero : gFun 0 = 0 := by
  simp [gFun]

private lemma gFun_neg (u : ℝ) : gFun (-u) = gFun u := by
  unfold gFun
  ring_nf

private lemma continuous_gFun : Continuous gFun := by
  unfold gFun
  have h1 : Continuous (fun u : ℝ => (1 + u) * Real.log (1 + u)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h2 : Continuous (fun u : ℝ => (1 - u) * Real.log (1 - u)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (h1.add h2).div_const 2

/-- Derivative of `gFun`: `g'(u) = (ln(1 + u) - ln(1 - u)) / 2` for `u ∈ (-1, 1)`. -/
private def gFun' (u : ℝ) : ℝ :=
  (Real.log (1 + u) - Real.log (1 - u)) / 2

private lemma gFun'_zero : gFun' 0 = 0 := by
  simp [gFun']

private lemma hasDerivAt_gFun {u : ℝ} (hlo : -1 < u) (hhi : u < 1) :
    HasDerivAt gFun (gFun' u) u := by
  have hp : 1 + u ≠ 0 := by linarith
  have hm : 1 - u ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t)) (Real.log (1 + u) + 1) u := by
    have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
    have hb : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hp).comp u ha
    have hm1 := ha.mul hb
    convert hm1 using 1
    field_simp [hp]
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - u) + 1)) u := by
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := (hasDerivAt_id u).const_sub 1
    have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hm).comp u ha
    have hm2 := ha.mul hb
    convert hm2 using 1
    field_simp [hm]
    ring
  have h3 : HasDerivAt gFun (((Real.log (1 + u) + 1) + -(Real.log (1 - u) + 1)) / 2) u :=
    (h1.add h2).div_const 2
  convert h3 using 1
  unfold gFun'
  ring

private lemma hasDerivAt_gFun' {u : ℝ} (hlo : -1 < u) (hhi : u < 1) :
    HasDerivAt gFun' (1 / (1 - u ^ 2)) u := by
  have hp : 1 + u ≠ 0 := by linarith
  have hm : 1 - u ≠ 0 := by linarith
  have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + u)⁻¹ * 1) u :=
    (Real.hasDerivAt_log hp).comp u ((hasDerivAt_id u).const_add 1)
  have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - u)⁻¹ * (-1)) u :=
    (Real.hasDerivAt_log hm).comp u ((hasDerivAt_id u).const_sub 1)
  have h3 : HasDerivAt gFun' (((1 + u)⁻¹ * 1 - (1 - u)⁻¹ * (-1)) / 2) u :=
    (h1.sub h2).div_const 2
  convert h3 using 1
  field_simp [hp, hm, hsq]
  ring

/-- If `f` is continuous on `[0, b]`, `f' = deriv f` on `[0, b)`, `f'' ≥ 0` on `[0, b)`,
    and `f(0) = f'(0) = 0`, then `f(x) ≥ 0` on `[0, b]`. -/
private lemma nonneg_of_deriv2_nonneg_Icc {b : ℝ} (f f' : ℝ → ℝ)
    (hb : 0 < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf_deriv : ∀ x ∈ Set.Ico 0 b, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.Ico 0 b, ∃ d, HasDerivAt f' d x ∧ 0 ≤ d)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) :
    ∀ x ∈ Set.Icc 0 b, 0 ≤ f x := by
  have hf'_cont : ContinuousOn f' (Set.Ico 0 b) := by
    intro x hx
    obtain ⟨d, hd, _⟩ := hf'_deriv x hx
    exact hd.continuousAt.continuousWithinAt
  have hf'_diff : DifferentiableOn ℝ f' (interior (Set.Ico 0 b)) := by
    rw [interior_Ico]
    intro x hx
    obtain ⟨d, hd, _⟩ := hf'_deriv x ⟨le_of_lt hx.1, hx.2⟩
    exact hd.differentiableAt.differentiableWithinAt
  have hf'_dnonneg : ∀ x ∈ interior (Set.Ico 0 b), 0 ≤ deriv f' x := by
    rw [interior_Ico]
    intro x hx
    obtain ⟨d, hd, hd0⟩ := hf'_deriv x ⟨le_of_lt hx.1, hx.2⟩
    rw [hd.deriv]
    exact hd0
  have hf'_mono : MonotoneOn f' (Set.Ico 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 b) hf'_cont hf'_diff hf'_dnonneg
  have hf'_nonneg : ∀ x ∈ Set.Ico 0 b, 0 ≤ f' x := by
    intro x hx
    rw [← hf'0]
    exact hf'_mono ⟨le_rfl, hb⟩ hx hx.1
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 b)) := by
    rw [interior_Icc]
    intro x hx
    exact (hf_deriv x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
  have hf_dnonneg : ∀ x ∈ interior (Set.Icc 0 b), 0 ≤ deriv f x := by
    rw [interior_Icc]
    intro x hx
    rw [(hf_deriv x ⟨le_of_lt hx.1, hx.2⟩).deriv]
    exact hf'_nonneg x ⟨le_of_lt hx.1, hx.2⟩
  have hf_mono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hf_cont hf_diff hf_dnonneg
  intro x hx
  rw [← hf0]
  exact hf_mono ⟨le_rfl, le_of_lt hb⟩ hx hx.1

/-- `g(u) ≥ u^2 / 2` for `u ∈ [0, 1]`. -/
private lemma gFun_ge_half_sq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    u ^ 2 / 2 ≤ gFun u := by
  let f : ℝ → ℝ := fun t => gFun t - t ^ 2 / 2
  let f' : ℝ → ℝ := fun t => gFun' t - t
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_gFun.sub ((continuous_pow 2).div_const 2)).continuousOn
  have h := nonneg_of_deriv2_nonneg_Icc f f' (by norm_num) hcont
    (fun t ht => by
      have hdg := hasDerivAt_gFun (by linarith [ht.1]) ht.2
      have hdp : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact hdg.sub hdp)
    (fun t ht => by
      refine ⟨1 / (1 - t ^ 2) - 1, (hasDerivAt_gFun' (by linarith [ht.1]) ht.2).sub (hasDerivAt_id t), ?_⟩
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [sub_nonneg, le_div_iff₀ hden]
      nlinarith [ht.1, ht.2])
    (by simp [f, gFun_zero]) (by simp [f', gFun'_zero]) u ⟨h0, h1⟩
  dsimp only [f] at h
  linarith

/-- `g(u) ≤ u^2 / 2 + u^4 / 4` for `u ∈ [0, 1/2]`. -/
private lemma gFun_le_quad_quartic {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    gFun u ≤ u ^ 2 / 2 + u ^ 4 / 4 := by
  let f : ℝ → ℝ := fun t => t ^ 2 / 2 + t ^ 4 / 4 - gFun t
  let f' : ℝ → ℝ := fun t => t + t ^ 3 - gFun' t
  have hcont : ContinuousOn f (Set.Icc 0 (1 / 2)) :=
    ((((continuous_pow 2).div_const 2).add ((continuous_pow 4).div_const 4)).sub
      continuous_gFun).continuousOn
  have h := nonneg_of_deriv2_nonneg_Icc f f' (by norm_num) hcont
    (fun t ht => by
      have hdg := hasDerivAt_gFun (u := t) (by linarith [ht.1]) (by linarith [ht.2])
      have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have hd2 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
        convert (hasDerivAt_pow 4 t).div_const 4 using 1; ring
      exact (hd1.add hd2).sub hdg)
    (fun t ht => by
      have hdg' := hasDerivAt_gFun' (u := t) (by linarith [ht.1]) (by linarith [ht.2])
      have hd : HasDerivAt (fun x : ℝ => x + x ^ 3) (1 + 3 * t ^ 2) t := by
        have h' : HasDerivAt (fun x : ℝ => x + x ^ 3) (1 + 3 * t ^ (3 - 1)) t :=
          (hasDerivAt_id t).add (hasDerivAt_pow 3 t)
        convert h' using 1
      refine ⟨1 + 3 * t ^ 2 - 1 / (1 - t ^ 2), hd.sub hdg', ?_⟩
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [sub_nonneg, div_le_iff₀ hden]
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      have hprod : 0 ≤ t ^ 2 * (2 - 3 * t ^ 2) := mul_nonneg (sq_nonneg t) (by linarith)
      linarith)
    (by simp [f, gFun_zero]) (by simp [f', gFun'_zero]) u ⟨h0, h1⟩
  dsimp only [f] at h
  linarith

/-- Scaling contraction: `g(c * z) ≤ c^2 * g(z)` for `c ∈ [0, 1]` and `z ∈ [0, 1]`. -/
private lemma gFun_mul_le_sq {c z : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    gFun (c * z) ≤ c ^ 2 * gFun z := by
  let f : ℝ → ℝ := fun t => c ^ 2 * gFun t - gFun (c * t)
  let f' : ℝ → ℝ := fun t => c ^ 2 * gFun' t - c * gFun' (c * t)
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_const.mul continuous_gFun).sub
      (continuous_gFun.comp (continuous_const.mul continuous_id))).continuousOn
  have h := nonneg_of_deriv2_nonneg_Icc f f' (by norm_num) hcont
    (fun t ht => by
      have hct1 : c * t < 1 := by nlinarith [hc0, hc1, ht.1, ht.2]
      have hct0 : -1 < c * t := by nlinarith [hc0, ht.1]
      have hd1 := (hasDerivAt_gFun (by linarith [ht.1]) ht.2).const_mul (c ^ 2)
      have hd2 : HasDerivAt (fun x : ℝ => gFun (c * x)) (c * gFun' (c * t)) t := by
        have hm : HasDerivAt (fun x : ℝ => c * x) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have hc' : HasDerivAt (fun x : ℝ => gFun (c * x)) (gFun' (c * t) * c) t :=
          (hasDerivAt_gFun hct0 hct1).comp t hm
        convert hc' using 1; ring
      exact hd1.sub hd2)
    (fun t ht => by
      have hct1 : c * t < 1 := by nlinarith [hc0, hc1, ht.1, ht.2]
      have hct0 : -1 < c * t := by nlinarith [hc0, ht.1]
      have hd1 := (hasDerivAt_gFun' (by linarith [ht.1]) ht.2).const_mul (c ^ 2)
      have hd2 : HasDerivAt (fun x : ℝ => c * gFun' (c * x)) (c ^ 2 * (1 / (1 - (c * t) ^ 2))) t := by
        have hm : HasDerivAt (fun x : ℝ => c * x) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have hc' : HasDerivAt (fun x : ℝ => c * gFun' (c * x))
            (c * (1 / (1 - (c * t) ^ 2) * c)) t :=
          ((hasDerivAt_gFun' hct0 hct1).comp t hm).const_mul c
        convert hc' using 1; ring
      refine ⟨c ^ 2 * (1 / (1 - t ^ 2)) - c ^ 2 * (1 / (1 - (c * t) ^ 2)), hd1.sub hd2, ?_⟩
      have hd_a : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hc2 : c ^ 2 ≤ 1 := by nlinarith
      have hcmp : 1 - t ^ 2 ≤ 1 - (c * t) ^ 2 := by
        have : c ^ 2 * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg t)
        linarith [show (c * t) ^ 2 = c ^ 2 * t ^ 2 by ring]
      have hinv : 1 / (1 - (c * t) ^ 2) ≤ 1 / (1 - t ^ 2) :=
        one_div_le_one_div_of_le hd_a hcmp
      nlinarith [sq_nonneg c])
    (by simp [f, gFun_zero]) (by simp [f', gFun'_zero]) z ⟨hz0, hz1⟩
  dsimp only [f] at h
  linarith

/-- Higher-order scaling bound: `g(c * y) / c - (c / 2) * y^2 ≤ c^3 * (g(y) - y^2 / 2)`
    for `c ∈ (0, 1]` and `y ∈ [0, 1]`. -/
private lemma gFun_div_sub_sq_le {c y : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    gFun (c * y) / c - (c / 2) * y ^ 2 ≤ c ^ 3 * (gFun y - y ^ 2 / 2) := by
  have hcne : c ≠ 0 := ne_of_gt hc0
  let f : ℝ → ℝ := fun t => c ^ 3 * (gFun t - t ^ 2 / 2) - (gFun (c * t) / c - (c / 2) * t ^ 2)
  let f' : ℝ → ℝ := fun t => c ^ 3 * (gFun' t - t) - (gFun' (c * t) - c * t)
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_const.mul (continuous_gFun.sub ((continuous_pow 2).div_const 2))).sub
      (((continuous_gFun.comp (continuous_const.mul continuous_id)).div_const c).sub
        (continuous_const.mul (continuous_pow 2)))).continuousOn
  have h := nonneg_of_deriv2_nonneg_Icc f f' (by norm_num) hcont
    (fun t ht => by
      have hct1 : c * t < 1 := by nlinarith [hc0, hc1, ht.1, ht.2]
      have hct0 : -1 < c * t := by nlinarith [hc0, ht.1]
      have hd1 : HasDerivAt (fun x : ℝ => c ^ 3 * (gFun x - x ^ 2 / 2))
          (c ^ 3 * (gFun' t - t)) t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        exact ((hasDerivAt_gFun (by linarith [ht.1]) ht.2).sub hp).const_mul (c ^ 3)
      have hd2 : HasDerivAt (fun x : ℝ => gFun (c * x) / c - (c / 2) * x ^ 2)
          (gFun' (c * t) - c * t) t := by
        have hm : HasDerivAt (fun x : ℝ => c * x) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have hg : HasDerivAt (fun x : ℝ => gFun (c * x) / c) (gFun' (c * t)) t := by
          have hc' : HasDerivAt (fun x : ℝ => gFun (c * x) / c) (gFun' (c * t) * c / c) t :=
            ((hasDerivAt_gFun hct0 hct1).comp t hm).div_const c
          convert hc' using 1
          field_simp [hcne]
        have hp : HasDerivAt (fun x : ℝ => (c / 2) * x ^ 2) (c * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul (c / 2) using 1; ring
        exact hg.sub hp
      exact hd1.sub hd2)
    (fun t ht => by
      have hct1 : c * t < 1 := by nlinarith [hc0, hc1, ht.1, ht.2]
      have hct0 : -1 < c * t := by nlinarith [hc0, ht.1]
      have hd1 : HasDerivAt (fun x : ℝ => c ^ 3 * (gFun' x - x))
          (c ^ 3 * (1 / (1 - t ^ 2) - 1)) t :=
        ((hasDerivAt_gFun' (by linarith [ht.1]) ht.2).sub (hasDerivAt_id t)).const_mul (c ^ 3)
      have hd2 : HasDerivAt (fun x : ℝ => gFun' (c * x) - c * x)
          (c * (1 / (1 - (c * t) ^ 2)) - c) t := by
        have hm : HasDerivAt (fun x : ℝ => c * x) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have hg : HasDerivAt (fun x : ℝ => gFun' (c * x)) (c * (1 / (1 - (c * t) ^ 2))) t := by
          have hc' : HasDerivAt (fun x : ℝ => gFun' (c * x)) (1 / (1 - (c * t) ^ 2) * c) t :=
            (hasDerivAt_gFun' hct0 hct1).comp t hm
          convert hc' using 1; ring
        exact hg.sub hm
      refine ⟨c ^ 3 * (1 / (1 - t ^ 2) - 1) - (c * (1 / (1 - (c * t) ^ 2)) - c), hd1.sub hd2, ?_⟩
      have hd_a : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hd_b : 0 < 1 - (c * t) ^ 2 := by nlinarith [hct0, hct1]
      have hd_b' : 1 - c ^ 2 * t ^ 2 ≠ 0 := by
        have : 1 - c ^ 2 * t ^ 2 = 1 - (c * t) ^ 2 := by ring
        linarith
      have hident : c ^ 3 * (1 / (1 - t ^ 2) - 1) - (c * (1 / (1 - (c * t) ^ 2)) - c) =
          c ^ 3 * t ^ 4 * (1 - c ^ 2) / ((1 - t ^ 2) * (1 - (c * t) ^ 2)) := by
        field_simp [ne_of_gt hd_a, ne_of_gt hd_b, hd_b']
        ring
      rw [hident]
      apply div_nonneg
      · have : 0 ≤ 1 - c ^ 2 := by nlinarith [hc0, hc1]
        positivity
      · exact le_of_lt (mul_pos hd_a hd_b))
    (by simp [f, gFun_zero]) (by simp [f', gFun'_zero]) y ⟨hy0, hy1⟩
  dsimp only [f] at h
  linarith

/-- Logarithmic lower bound on binary relative entropy:
    `-(3/2) ln(1 - y^2 / 3) ≤ g(y)` for `y ∈ [0, 1]`. -/
private lemma neg_three_halves_log_le_gFun {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -(3 / 2 : ℝ) * Real.log (1 - y ^ 2 / 3) ≤ gFun y := by
  let f : ℝ → ℝ := fun t => gFun t + (3 / 2 : ℝ) * Real.log (1 - t ^ 2 / 3)
  let f' : ℝ → ℝ := fun t => gFun' t - t / (1 - t ^ 2 / 3)
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    have hpoly : Continuous (fun x : ℝ => 1 - x ^ 2 / 3) :=
      continuous_const.sub ((continuous_pow 2).div_const 3)
    have hlogc : ContinuousOn (fun t : ℝ => Real.log (1 - t ^ 2 / 3)) (Set.Icc 0 1) := by
      intro t ht
      have hpos : 1 - t ^ 2 / 3 ≠ 0 := by nlinarith [ht.1, ht.2]
      exact (ContinuousAt.log (hpoly.continuousAt (x := t)) hpos).continuousWithinAt
    exact continuous_gFun.continuousOn.add (continuousOn_const.mul hlogc)
  have h := nonneg_of_deriv2_nonneg_Icc f f' (by norm_num) hcont
    (fun t ht => by
      have hpos : 1 - t ^ 2 / 3 ≠ 0 := by nlinarith [ht.1, ht.2]
      have h1 := hasDerivAt_gFun (by linarith [ht.1]) ht.2
      have h2 : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * Real.log (1 - x ^ 2 / 3))
          (-(t / (1 - t ^ 2 / 3))) t := by
        have ha : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 3) (-(2 * t / 3)) t := by
          have h' : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 3) (-(2 * t ^ (2 - 1) / 3)) t :=
            ((hasDerivAt_pow 2 t).div_const 3).const_sub 1
          convert h' using 1; ring
        have hb : HasDerivAt (fun x : ℝ => (3 / 2 : ℝ) * Real.log (1 - x ^ 2 / 3))
            ((3 / 2 : ℝ) * ((1 - t ^ 2 / 3)⁻¹ * (-(2 * t / 3)))) t :=
          ((Real.hasDerivAt_log hpos).comp t ha).const_mul (3 / 2 : ℝ)
        convert hb using 1
        field_simp [hpos]
      have hsum : HasDerivAt f (gFun' t + -(t / (1 - t ^ 2 / 3))) t := h1.add h2
      convert hsum using 1)
    (fun t ht => by
      have hpos : 0 < 1 - t ^ 2 / 3 := by nlinarith [ht.1, ht.2]
      have hpos1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1 := hasDerivAt_gFun' (by linarith [ht.1]) ht.2
      have h2 : HasDerivAt (fun x : ℝ => x / (1 - x ^ 2 / 3))
          ((1 + t ^ 2 / 3) / (1 - t ^ 2 / 3) ^ 2) t := by
        have ha : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 3) (-(2 * t / 3)) t := by
          have h' : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 3) (-(2 * t ^ (2 - 1) / 3)) t :=
            ((hasDerivAt_pow 2 t).div_const 3).const_sub 1
          convert h' using 1; ring
        have hd' : HasDerivAt (fun x : ℝ => x / (1 - x ^ 2 / 3))
            ((1 * (1 - t ^ 2 / 3) - t * (-(2 * t / 3))) / (1 - t ^ 2 / 3) ^ 2) t :=
          (hasDerivAt_id t).div ha (ne_of_gt hpos)
        convert hd' using 1
        field_simp [ne_of_gt hpos]
        ring
      have hpos3 : 3 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      refine ⟨1 / (1 - t ^ 2) - (1 + t ^ 2 / 3) / (1 - t ^ 2 / 3) ^ 2, h1.sub h2, ?_⟩
      have hident : 1 / (1 - t ^ 2) - (1 + t ^ 2 / 3) / (1 - t ^ 2 / 3) ^ 2 =
          (4 / 9 : ℝ) * t ^ 4 / ((1 - t ^ 2) * (1 - t ^ 2 / 3) ^ 2) := by
        field_simp [ne_of_gt hpos1, ne_of_gt hpos, hpos3]
        ring
      rw [hident]
      positivity)
    (by simp [f, gFun_zero]) (by simp [f', gFun'_zero]) y ⟨hy0, hy1⟩
  dsimp only [f] at h
  linarith

/-- Padé lower bound: `2u / (2 + u) ≤ ln(1 + u)` for all `u ≥ 0`. -/
private lemma pade_log_lower {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  let ψ : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt ψ (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 2 + t := by linarith
    have ha : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log (ne_of_gt h1)).comp t ((hasDerivAt_id t).const_add 1)
    have hb : HasDerivAt (fun x : ℝ => 2 * x / (2 + x)) (4 / (2 + t) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hden : HasDerivAt (fun x : ℝ => 2 + x) 1 t := (hasDerivAt_id t).const_add 2
      convert hnum.div hden (ne_of_gt h2) using 1
      field_simp [ne_of_gt h2]
      ring
    convert ha.sub hb using 1
    field_simp [ne_of_gt h1, ne_of_gt h2]
    ring
  have hcont : ContinuousOn ψ (Set.Ici 0) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ψ (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro t ht
    have ht' : t ∈ Set.Ici (0 : ℝ) := le_of_lt (Set.mem_Ioi.mp ht)
    exact (hderiv t ht').differentiableAt.differentiableWithinAt
  have hdnonneg : ∀ t ∈ interior (Set.Ici 0), 0 ≤ deriv ψ t := by
    rw [interior_Ici]
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have ht' : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht0
    rw [(hderiv t ht').deriv]
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 2 + t := by linarith
    positivity
  have hmono : MonotoneOn ψ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hdnonneg
  have h0 : ψ 0 = 0 := by simp [ψ]
  have hle : ψ 0 ≤ ψ u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  rw [h0] at hle
  linarith

/-- One-line concavity bound via `Real.log_le_sub_one_of_pos`:
    `(α + 1/2) t + (3/2) ln(1 - t/3) ≤ 3α - (3/2) ln(1 + 2α)` for `α ≥ 0, t ∈ [0, 1]`. -/
private lemma h_concave_bound {α t : ℝ} (hα : 0 ≤ α) (ht1 : t ≤ 1) :
    (α + 1 / 2) * t + (3 / 2) * Real.log (1 - t / 3) ≤
      3 * α - (3 / 2) * Real.log (1 + 2 * α) := by
  have h1 : 0 < 1 - t / 3 := by linarith
  have h2 : 0 < 1 + 2 * α := by linarith
  have hlog : Real.log ((1 - t / 3) * (1 + 2 * α)) ≤ (1 - t / 3) * (1 + 2 * α) - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos h1 h2)
  rw [Real.log_mul (ne_of_gt h1) (ne_of_gt h2)] at hlog
  linarith

/-- Term (I) upper bound:
    `g(x/7) - (1/16) g(x) ≤ -((1/16 - 1/49)/2 * x^2 + (1/16 - 1/2401)/12 * x^4)` for `x ∈ [0, 1]`. -/
private lemma termI_upper_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    gFun (x / 7) - (1 / 16 : ℝ) * gFun x ≤
      -(((1 / 16 - 1 / 49) / 2) * x ^ 2 + ((1 / 16 - 1 / 2401) / 12) * x ^ 4) := by
  let c2 : ℝ := (1 / 16 - 1 / 49) / 2
  let c4 : ℝ := (1 / 16 - 1 / 2401) / 12
  let f : ℝ → ℝ := fun t => (1 / 16 : ℝ) * gFun t - gFun (t / 7) - (c2 * t ^ 2 + c4 * t ^ 4)
  let f' : ℝ → ℝ := fun t => (1 / 16 : ℝ) * gFun' t - (1 / 7 : ℝ) * gFun' (t / 7) -
    (2 * c2 * t + 4 * c4 * t ^ 3)
  have hcont : ContinuousOn f (Set.Icc 0 1) :=
    (((continuous_const.mul continuous_gFun).sub
      (continuous_gFun.comp (continuous_id.div_const 7))).sub
      ((continuous_const.mul (continuous_pow 2)).add
        (continuous_const.mul (continuous_pow 4)))).continuousOn
  have h := nonneg_of_deriv2_nonneg_Icc f f' (by norm_num) hcont
    (fun t ht => by
      have ht7_lo : -1 < t / 7 := by linarith [ht.1]
      have ht7_hi : t / 7 < 1 := by linarith [ht.2]
      have hd1 := (hasDerivAt_gFun (by linarith [ht.1]) ht.2).const_mul (1 / 16 : ℝ)
      have hd2 : HasDerivAt (fun u : ℝ => gFun (u / 7)) ((1 / 7 : ℝ) * gFun' (t / 7)) t := by
        have hm : HasDerivAt (fun u : ℝ => u / 7) (1 / 7 : ℝ) t := by
          simpa using (hasDerivAt_id t).div_const 7
        have houter : HasDerivAt gFun (gFun' (t / 7)) (t / 7) := hasDerivAt_gFun ht7_lo ht7_hi
        have hc' := houter.comp t hm
        change HasDerivAt (fun u : ℝ => gFun (u / 7)) (gFun' (t / 7) * (1 / 7)) t at hc'
        convert hc' using 1; ring
      have hd3 : HasDerivAt (fun u : ℝ => c2 * u ^ 2 + c4 * u ^ 4)
          (2 * c2 * t + 4 * c4 * t ^ 3) t := by
        have ha : HasDerivAt (fun u : ℝ => c2 * u ^ 2) (2 * c2 * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul c2 using 1; ring
        have hb : HasDerivAt (fun u : ℝ => c4 * u ^ 4) (4 * c4 * t ^ 3) t := by
          convert (hasDerivAt_pow 4 t).const_mul c4 using 1; ring
        exact ha.add hb
      exact (hd1.sub hd2).sub hd3)
    (fun t ht => by
      have ht7_lo : -1 < t / 7 := by linarith [ht.1]
      have ht7_hi : t / 7 < 1 := by linarith [ht.2]
      have hd1 := (hasDerivAt_gFun' (by linarith [ht.1]) ht.2).const_mul (1 / 16 : ℝ)
      have hd2 : HasDerivAt (fun u : ℝ => (1 / 7 : ℝ) * gFun' (u / 7))
          ((1 / 49 : ℝ) * (1 / (1 - (t / 7) ^ 2))) t := by
        have hm : HasDerivAt (fun u : ℝ => u / 7) (1 / 7 : ℝ) t := by
          simpa using (hasDerivAt_id t).div_const 7
        have hc' : HasDerivAt (fun u : ℝ => (1 / 7 : ℝ) * gFun' (u / 7))
            ((1 / 7 : ℝ) * (1 / (1 - (t / 7) ^ 2) * (1 / 7))) t :=
          ((hasDerivAt_gFun' ht7_lo ht7_hi).comp t hm).const_mul (1 / 7 : ℝ)
        convert hc' using 1; ring
      have hd3 : HasDerivAt (fun u : ℝ => 2 * c2 * u + 4 * c4 * u ^ 3)
          (2 * c2 + 12 * c4 * t ^ 2) t := by
        have ha : HasDerivAt (fun u : ℝ => 2 * c2 * u) (2 * c2) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * c2)
        have hb : HasDerivAt (fun u : ℝ => 4 * c4 * u ^ 3) (12 * c4 * t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).const_mul (4 * c4) using 1; ring
        exact ha.add hb
      refine ⟨(1 / 16 : ℝ) * (1 / (1 - t ^ 2)) - (1 / 49 : ℝ) * (1 / (1 - (t / 7) ^ 2)) -
        (2 * c2 + 12 * c4 * t ^ 2), (hd1.sub hd2).sub hd3, ?_⟩
      have hda : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hdb : 0 < 1 - (t / 7) ^ 2 := by nlinarith [ht.1, ht.2]
      have h49 : 49 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hident : (1 / 16 : ℝ) * (1 / (1 - t ^ 2)) - (1 / 49 : ℝ) * (1 / (1 - (t / 7) ^ 2)) -
          (2 * c2 + 12 * c4 * t ^ 2) =
          t ^ 4 * ((1 / 16 : ℝ) / (1 - t ^ 2) - (1 / 117649 : ℝ) / (1 - (t / 7) ^ 2)) := by
        dsimp only [c2, c4]
        have hrew : 1 - (t / 7) ^ 2 = (49 - t ^ 2) / 49 := by ring
        rw [hrew]
        field_simp [ne_of_gt hda, h49]
        ring
      rw [hident]
      apply mul_nonneg (by positivity)
      rw [sub_nonneg]
      have hcmp : 1 - t ^ 2 ≤ 1 - (t / 7) ^ 2 := by nlinarith [sq_nonneg t]
      calc (1 / 117649 : ℝ) / (1 - (t / 7) ^ 2)
          ≤ (1 / 16 : ℝ) / (1 - (t / 7) ^ 2) :=
            div_le_div_of_nonneg_right (by norm_num) (le_of_lt hdb)
        _ ≤ (1 / 16 : ℝ) / (1 - t ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hda hcmp)
    (by simp [f, gFun_zero]) (by simp [f', gFun'_zero]) x ⟨hx0, hx1⟩
  dsimp only [f, c2, c4] at h
  linarith

/-! ### Section 4: Parity Chain-Rule Decomposition and Degree-5 Bernstein Certificate -/

/-- Two-term entropy splitting identity:
    if `a = s * (1 + y) / 2` and `b = s * (1 - y) / 2` with `a, b, s ≥ 0`, then
    `a ln(4a) + b ln(4b) = s ln(2s) + s g(y)`. -/
private lemma two_term_parity_split {a b s y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (ha_eq : a = s * (1 + y) / 2) (hb_eq : b = s * (1 - y) / 2) :
    a * Real.log (4 * a) + b * Real.log (4 * b) = s * Real.log (2 * s) + s * gFun y := by
  rcases hs.eq_or_lt with rfl | hspos
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2]
  · have hterm_a : a * Real.log (4 * a) = a * Real.log (2 * s) + a * Real.log (1 + y) := by
      rcases ha.eq_or_lt with ha0 | hapos
      · simp [← ha0]
      · have hypos : 0 < 1 + y := by nlinarith
        have h4a : 4 * a = (2 * s) * (1 + y) := by linarith
        rw [h4a, Real.log_mul (by linarith) (ne_of_gt hypos)]
        ring
    have hterm_b : b * Real.log (4 * b) = b * Real.log (2 * s) + b * Real.log (1 - y) := by
      rcases hb.eq_or_lt with hb0 | hbpos
      · simp [← hb0]
      · have hypos : 0 < 1 - y := by nlinarith
        have h4b : 4 * b = (2 * s) * (1 - y) := by linarith
        rw [h4b, Real.log_mul (by linarith) (ne_of_gt hypos)]
        ring
    rw [hterm_a, hterm_b]
    unfold gFun
    rw [ha_eq, hb_eq]
    ring

/-- Conditional channel contraction factor `c(u) = 7(1 + u) / (4(7 + u))`. -/
def cFun (u : ℝ) : ℝ := 7 * (1 + u) / (4 * (7 + u))

/-- Combined parity-decomposed excess `F(x, y, z) = (I) + (II) + (III)`. -/
def parityExcess (x y z : ℝ) : ℝ :=
  (gFun (x / 7) - (1 / 16 : ℝ) * gFun x) +
  ((1 + x / 7) / 2 * gFun (cFun x * y) - (1 / 16 : ℝ) * ((1 + x) / 2) * gFun y) +
  ((1 - x / 7) / 2 * gFun (cFun (-x) * z) - (1 / 16 : ℝ) * ((1 - x) / 2) * gFun z)

private lemma parityExcess_neg (x y z : ℝ) :
    parityExcess (-x) z y = parityExcess x y z := by
  unfold parityExcess
  have h1 : gFun (-x / 7) = gFun (x / 7) := by
    rw [show -x / 7 = -(x / 7) by ring, gFun_neg]
  rw [h1, gFun_neg, neg_neg]
  ring

/-- Term (III) is nonpositive for all `x ∈ [0, 1]` and `z ∈ [-1, 1]`. -/
theorem termIII_nonpos {x z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    (1 - x / 7) / 2 * gFun (cFun (-x) * z) - (1 / 16 : ℝ) * ((1 - x) / 2) * gFun z ≤ 0 := by
  have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨hz0, hz1⟩
  have hgz : gFun z = gFun |z| := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, gFun_neg]
  have hgcz : gFun (cFun (-x) * z) = gFun (cFun (-x) * |z|) := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, gFun_neg]
  rw [hgz, hgcz]
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · simp [cFun, gFun_zero]
  · have hc0 : 0 < cFun (-x) := by
      unfold cFun
      apply div_pos <;> linarith
    have hc14 : cFun (-x) ≤ 1 / 4 := by
      unfold cFun
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hc1 : cFun (-x) ≤ 1 := by linarith
    have hscale : gFun (cFun (-x) * |z|) ≤ (cFun (-x)) ^ 2 * gFun |z| :=
      gFun_mul_le_sq (le_of_lt hc0) hc1 (abs_nonneg z) hz_abs
    have hgnonneg : 0 ≤ gFun |z| := by
      have := gFun_ge_half_sq (abs_nonneg z) hz_abs
      nlinarith [sq_nonneg |z|]
    have hfactor : (1 - x / 7) / 2 * (cFun (-x)) ^ 2 ≤ (1 / 16 : ℝ) * ((1 - x) / 2) := by
      unfold cFun
      have hne : 7 + -x ≠ 0 := by linarith
      have hne2 : 7 - x ≠ 0 := by linarith
      have hident : (1 - x / 7) / 2 * (7 * (1 + -x) / (4 * (7 + -x))) ^ 2 =
          ((1 - x) / 2) * (7 * (1 - x) / (16 * (7 - x))) := by
        field_simp [hne, hne2]
        ring
      rw [hident]
      have hfrac : 7 * (1 - x) / (16 * (7 - x)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      nlinarith [hxlt]
    have hmul : (1 - x / 7) / 2 * gFun (cFun (-x) * |z|) ≤
        (1 - x / 7) / 2 * ((cFun (-x)) ^ 2 * gFun |z|) :=
      mul_le_mul_of_nonneg_left hscale (by linarith)
    nlinarith

/-- Term (II) rational envelope (Lemma 2 of the paper) for `x ∈ [0, 1]` and `y ∈ [-1, 1]`. -/
theorem termII_envelope {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : -1 ≤ y) (hy1 : y ≤ 1) :
    (1 + x / 7) / 2 * gFun (cFun x * y) - (1 / 16 : ℝ) * ((1 + x) / 2) * gFun y ≤
      3 * (1 / 4 : ℝ) * (1 + x) * (cFun x - 1 / 4) ^ 2 /
        (4 * (1 / 4 + cFun x - 2 * (cFun x) ^ 3)) := by
  have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨hy0, hy1⟩
  have hgy : gFun y = gFun |y| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, gFun_neg]
  have hgcy : gFun (cFun x * y) = gFun (cFun x * |y|) := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, gFun_neg]
  rw [hgy, hgcy]
  set c := cFun x
  have hden : 0 < 7 + x := by linarith
  have hc_ge : (1 / 4 : ℝ) ≤ c := by
    show 1 / 4 ≤ 7 * (1 + x) / (4 * (7 + x))
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hc_le : c ≤ 7 / 16 := by
    show 7 * (1 + x) / (4 * (7 + x)) ≤ 7 / 16
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hc_pos : 0 < c := by linarith
  have hc_le1 : c ≤ 1 := by linarith
  have hc3_lt : c ^ 3 < 1 / 4 := by
    have : c ^ 3 ≤ (7 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hc_pos) hc_le 3
    linarith [show (7 / 16 : ℝ) ^ 3 < 1 / 4 by norm_num]
  set B0 : ℝ := 1 / 4 - c ^ 3
  have hB0_pos : 0 < B0 := sub_pos.mpr hc3_lt
  set A : ℝ := (c - 1 / 4) / 2
  have hA_nonneg : 0 ≤ A := by dsimp only [A]; linarith
  set α : ℝ := A / B0
  have hα_nonneg : 0 ≤ α := div_nonneg hA_nonneg (le_of_lt hB0_pos)
  set t : ℝ := |y| ^ 2
  have ht1 : t ≤ 1 := by nlinarith [abs_nonneg y, hy_abs]
  -- Step 1: `g(c|y|)/c - (1/4) g(|y|) ≤ B0 * ((α + 1/2) t + (3/2) log(1 - t/3))`
  have hstep1 : gFun (c * |y|) / c - (1 / 4 : ℝ) * gFun |y| ≤
      B0 * ((α + 1 / 2) * t + (3 / 2) * Real.log (1 - t / 3)) := by
    have hdiv := gFun_div_sub_sq_le hc_pos hc_le1 (abs_nonneg y) hy_abs
    have hlog := neg_three_halves_log_le_gFun (abs_nonneg y) hy_abs
    have hB0α : B0 * α = A := mul_div_cancel₀ A (ne_of_gt hB0_pos)
    have hcomb : gFun (c * |y|) / c - (1 / 4 : ℝ) * gFun |y| ≤
        A * t - B0 * (gFun |y| - t / 2) := by
      dsimp only [A, B0, t]
      linarith
    have hlog_sub : -(3 / 2 : ℝ) * Real.log (1 - t / 3) - t / 2 ≤ gFun |y| - t / 2 := by
      dsimp only [t]; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_sub (le_of_lt hB0_pos)
    calc gFun (c * |y|) / c - (1 / 4 : ℝ) * gFun |y|
        ≤ A * t - B0 * (gFun |y| - t / 2) := hcomb
      _ ≤ A * t - B0 * (-(3 / 2 : ℝ) * Real.log (1 - t / 3) - t / 2) := by linarith
      _ = B0 * ((α + 1 / 2) * t + (3 / 2) * Real.log (1 - t / 3)) := by
          rw [show A * t = B0 * α * t by rw [hB0α]]
          ring
  -- Step 2: Concavity bound + Padé bound gives `≤ B0 * (3 α^2 / (1 + α))`
  have hstep2 : (α + 1 / 2) * t + (3 / 2) * Real.log (1 - t / 3) ≤
      3 * α ^ 2 / (1 + α) := by
    have hc_bd := h_concave_bound hα_nonneg ht1
    have hpade := pade_log_lower (show 0 ≤ 2 * α by linarith)
    have hpade' : 2 * α / (1 + α) ≤ Real.log (1 + 2 * α) := by
      convert hpade using 1
      field_simp [show 1 + α ≠ 0 by linarith, show 2 + 2 * α ≠ 0 by linarith]
    have halg : 3 * α - (3 / 2) * (2 * α / (1 + α)) = 3 * α ^ 2 / (1 + α) := by
      field_simp [show 1 + α ≠ 0 by linarith]
      ring
    linarith
  -- Step 3: Simplify `B0 * (3 α^2 / (1 + α)) = 3 (c - 1/4)^2 / (2 (1/4 + c - 2 c^3))`
  have hdenom_pos : 0 < 1 / 4 + c - 2 * c ^ 3 := by linarith
  have hstep3 : B0 * (3 * α ^ 2 / (1 + α)) =
      3 * (c - 1 / 4) ^ 2 / (2 * (1 / 4 + c - 2 * c ^ 3)) := by
    have hBA_pos : 0 < B0 + A := by linarith
    have h1 : B0 * (3 * (A / B0) ^ 2 / (1 + A / B0)) = 3 * A ^ 2 / (B0 + A) := by
      have h1a : 1 + A / B0 = (B0 + A) / B0 := by
        field_simp [ne_of_gt hB0_pos]
      rw [h1a]
      field_simp [ne_of_gt hB0_pos, ne_of_gt hBA_pos]
    change B0 * (3 * (A / B0) ^ 2 / (1 + A / B0)) = _
    rw [h1]
    dsimp only [A, B0]
    have hBA_eq : 1 / 4 - c ^ 3 + (c - 1 / 4) / 2 = (1 / 4 + c - 2 * c ^ 3) / 2 := by ring
    rw [hBA_eq]
    field_simp [ne_of_gt hdenom_pos]
  have hphi : gFun (c * |y|) / c - (1 / 4 : ℝ) * gFun |y| ≤
      3 * (c - 1 / 4) ^ 2 / (2 * (1 / 4 + c - 2 * c ^ 3)) := by
    calc gFun (c * |y|) / c - (1 / 4 : ℝ) * gFun |y|
        ≤ B0 * ((α + 1 / 2) * t + (3 / 2) * Real.log (1 - t / 3)) := hstep1
      _ ≤ B0 * (3 * α ^ 2 / (1 + α)) :=
          mul_le_mul_of_nonneg_left hstep2 (le_of_lt hB0_pos)
      _ = 3 * (c - 1 / 4) ^ 2 / (2 * (1 / 4 + c - 2 * c ^ 3)) := hstep3
  -- Step 4: Multiply by `(1 + x) / 8` and use `(1 + x / 7) / 2 = ((1 + x) / 8) / c`
  have hcoeff : (1 + x / 7) / 2 * gFun (c * |y|) - (1 / 16 : ℝ) * ((1 + x) / 2) * gFun |y| =
      ((1 + x) / 8) * (gFun (c * |y|) / c - (1 / 4 : ℝ) * gFun |y|) := by
    have hrel : (1 + x / 7) / 2 = ((1 + x) / 8) / c := by
      have hc_def : c = 7 * (1 + x) / (4 * (7 + x)) := rfl
      rw [hc_def]
      field_simp [ne_of_gt hden, show 1 + x ≠ 0 by linarith]
      ring
    rw [hrel]
    ring
  rw [hcoeff]
  calc ((1 + x) / 8) * (gFun (c * |y|) / c - (1 / 4 : ℝ) * gFun |y|)
      ≤ ((1 + x) / 8) * (3 * (c - 1 / 4) ^ 2 / (2 * (1 / 4 + c - 2 * c ^ 3))) :=
        mul_le_mul_of_nonneg_left hphi (by linarith)
    _ = 3 * (1 / 4 : ℝ) * (1 + x) * (c - 1 / 4) ^ 2 / (4 * (1 / 4 + c - 2 * c ^ 3)) := by
        field_simp [ne_of_gt hdenom_pos]
        ring

/-- Global nonpositivity of `parityExcess` on `[0, 1] × [-1, 1] × [-1, 1]`
    via the exact degree-5 positive Bernstein certificate. -/
theorem parityExcess_nonpos_of_nonneg {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : -1 ≤ y) (hy1 : y ≤ 1) (hz0 : -1 ≤ z) (hz1 : z ≤ 1) :
    parityExcess x y z ≤ 0 := by
  unfold parityExcess
  have hI := termI_upper_bound hx0 hx1
  have hII := termII_envelope hx0 hx1 hy0 hy1
  have hIII := termIII_nonpos hx0 hx1 hz0 hz1
  set H : ℝ := (1 + x / 7) ^ 3 * (1 / 4 + cFun x - 2 * (cFun x) ^ 3)
  set R : ℝ := (1 / 16 - 1 / 49) / 2 + (1 / 16 - 1 / 2401) / 12 * x ^ 2
  have hden7 : 0 < 7 + x := by linarith
  have hH_bern : 10976 * H =
      5145 * (1 - x) ^ 3 + 19110 * x * (1 - x) ^ 2 +
      22764 * x ^ 2 * (1 - x) + 8520 * x ^ 3 := by
    dsimp only [H, cFun]
    field_simp [ne_of_gt hden7]
    ring
  have hH_pos : 0 < H := by
    have h1mx : 0 ≤ 1 - x := by linarith
    have hsum_pos : 0 < 5145 * (1 - x) ^ 3 + 8520 * x ^ 3 := by
      rcases hx0.eq_or_lt with rfl | hxpos
      · norm_num
      · have : 0 ≤ 5145 * (1 - x) ^ 3 := by positivity
        have : 0 < 8520 * x ^ 3 := by positivity
        linarith
    have hmid : 0 ≤ 19110 * x * (1 - x) ^ 2 + 22764 * x ^ 2 * (1 - x) := by positivity
    linarith
  have hII_rat :
      3 * (1 / 4 : ℝ) * (1 + x) * (cFun x - 1 / 4) ^ 2 /
        (4 * (1 / 4 + cFun x - 2 * (cFun x) ^ 3)) =
      (3 * (1 / 4 : ℝ) ^ 3 * (6 / 7) ^ 2 * (1 + x) * (1 + x / 7) / (4 * H)) * x ^ 2 := by
    dsimp only [H, cFun]
    have h1 : 1 / 4 + 7 * (1 + x) / (4 * (7 + x)) - 2 * (7 * (1 + x) / (4 * (7 + x))) ^ 3 ≠ 0 := by
      intro hz
      have : H = 0 := by dsimp only [H, cFun]; rw [hz, mul_zero]
      linarith
    field_simp [ne_of_gt hden7, h1, ne_of_gt hH_pos]
    ring
  have hP_bern :
      (421654016 / 9 : ℝ) * (4 * R * H - 3 * (1 / 4 : ℝ) ^ 3 * (6 / 7) ^ 2 * (1 + x) * (1 + x / 7)) =
      235298 * (1 - x) ^ 5 + 653072 * x * (1 - x) ^ 4 + 475741 * x ^ 2 * (1 - x) ^ 3 +
      86142 * x ^ 3 * (1 - x) ^ 2 + 179004 * x ^ 4 * (1 - x) + 126184 * x ^ 5 := by
    dsimp only [R, H, cFun]
    field_simp [ne_of_gt hden7]
    ring
  have hpoly_nonneg :
      0 ≤ 4 * R * H - 3 * (1 / 4 : ℝ) ^ 3 * (6 / 7) ^ 2 * (1 + x) * (1 + x / 7) := by
    have h1mx : 0 ≤ 1 - x := by linarith
    have hrhs : 0 ≤ 235298 * (1 - x) ^ 5 + 653072 * x * (1 - x) ^ 4 +
        475741 * x ^ 2 * (1 - x) ^ 3 + 86142 * x ^ 3 * (1 - x) ^ 2 +
        179004 * x ^ 4 * (1 - x) + 126184 * x ^ 5 := by positivity
    linarith
  have hcomb :
      -(R * x ^ 2) + (3 * (1 / 4 : ℝ) ^ 3 * (6 / 7) ^ 2 * (1 + x) * (1 + x / 7) / (4 * H)) * x ^ 2 ≤ 0 := by
    have hfrac : 3 * (1 / 4 : ℝ) ^ 3 * (6 / 7) ^ 2 * (1 + x) * (1 + x / 7) / (4 * H) ≤ R := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    nlinarith [sq_nonneg x]
  have hI' : gFun (x / 7) - (1 / 16 : ℝ) * gFun x ≤ -(R * x ^ 2) := by
    dsimp only [R]
    linarith
  linarith

/-- Lemma 1: the exact parity decomposition, including zero parity mass and
the boundary points of the simplex. Allowing x < 0 yields the same identity
with the roles of the parities interchanged. -/
theorem parity_decomposition (P : ProbDist (Fin 4)) :
    let m := P.pmf 0 + P.pmf 2
    let x := 2 * m - 1
    let y := if m = 0 then 0 else (P.pmf 0 - P.pmf 2) / m
    let z := if 1 - m = 0 then 0 else (P.pmf 1 - P.pmf 3) / (1 - m)
    klNat (Wcirc.joint P).snd (Wcirc.joint U4).snd - (1 / 16 : ℝ) * klNat P U4 =
      parityExcess x y z ∧
      -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ z ∧ z ≤ 1 := by
  dsimp only
  set p0 := P.pmf 0
  set p1 := P.pmf 1
  set p2 := P.pmf 2
  set p3 := P.pmf 3
  have hp0 : 0 ≤ p0 := P.nonneg 0
  have hp1 : 0 ≤ p1 := P.nonneg 1
  have hp2 : 0 ≤ p2 := P.nonneg 2
  have hp3 : 0 ≤ p3 := P.nonneg 3
  have hsum : p0 + p1 + p2 + p3 = 1 := by
    simpa [Fin.sum_univ_four] using P.sum_one
  set s := p0 + p2
  set x := 2 * s - 1
  have hx0 : -1 ≤ x := by dsimp only [x, s]; linarith
  have hx1 : x ≤ 1 := by dsimp only [x, s]; linarith
  set y : ℝ := if s = 0 then 0 else (p0 - p2) / s
  set z : ℝ := if 1 - s = 0 then 0 else (p1 - p3) / (1 - s)
  have hy0 : -1 ≤ y := by
    dsimp only [y]; split_ifs with hs
    · norm_num
    · have hspos : 0 < s := lt_of_le_of_ne (by dsimp only [s]; linarith) (Ne.symm hs)
      rw [le_div_iff₀ hspos]; dsimp only [s]; linarith
  have hy1 : y ≤ 1 := by
    dsimp only [y]; split_ifs with hs
    · norm_num
    · have hspos : 0 < s := lt_of_le_of_ne (by dsimp only [s]; linarith) (Ne.symm hs)
      rw [div_le_iff₀ hspos]; dsimp only [s]; linarith
  have hz0 : -1 ≤ z := by
    dsimp only [z]; split_ifs with hs
    · norm_num
    · have hspos : 0 < 1 - s := lt_of_le_of_ne (by dsimp only [s]; linarith) (Ne.symm hs)
      rw [le_div_iff₀ hspos]; dsimp only [s]; linarith
  have hz1 : z ≤ 1 := by
    dsimp only [z]; split_ifs with hs
    · norm_num
    · have hspos : 0 < 1 - s := lt_of_le_of_ne (by dsimp only [s]; linarith) (Ne.symm hs)
      rw [div_le_iff₀ hspos]; dsimp only [s]; linarith
  have hp0_eq : p0 = ((1 + x) / 2) * (1 + y) / 2 := by
    dsimp only [y, x, s]; split_ifs with hs
    · have : p0 = 0 := by linarith
      linarith
    · field_simp [hs]; ring
  have hp2_eq : p2 = ((1 + x) / 2) * (1 - y) / 2 := by
    dsimp only [y, x, s]; split_ifs with hs
    · have : p2 = 0 := by linarith
      linarith
    · field_simp [hs]; ring
  have hp1_eq : p1 = ((1 - x) / 2) * (1 + z) / 2 := by
    have h1ms : 1 - s = p1 + p3 := by dsimp only [s]; linarith
    have h1mx : (1 - x) / 2 = 1 - s := by dsimp only [x]; ring
    rw [h1mx]
    dsimp only [z]; split_ifs with hs
    · have : p1 = 0 := by linarith
      linarith
    · field_simp [hs]; linarith
  have hp3_eq : p3 = ((1 - x) / 2) * (1 - z) / 2 := by
    have h1ms : 1 - s = p1 + p3 := by dsimp only [s]; linarith
    have h1mx : (1 - x) / 2 = 1 - s := by dsimp only [x]; ring
    rw [h1mx]
    dsimp only [z]; split_ifs with hs
    · have : p3 = 0 := by linarith
      linarith
    · field_simp [hs]; linarith
  have hP_decomp : klNat P U4 = gFun x + (1 + x) / 2 * gFun y + (1 - x) / 2 * gFun z := by
    rw [klNat_eq_sum_mul_log, Fin.sum_univ_four]
    simp only [U4]
    have hdiv : ∀ r : ℝ, r / (1 / 4 : ℝ) = 4 * r := fun r => by ring
    simp_rw [hdiv]
    have h1 := two_term_parity_split hp0 hp2 (by linarith : 0 ≤ (1 + x) / 2) hp0_eq hp2_eq
    have h2 := two_term_parity_split hp1 hp3 (by linarith : 0 ≤ (1 - x) / 2) hp1_eq hp3_eq
    have h2s1 : 2 * ((1 + x) / 2) = 1 + x := by ring
    have h2s2 : 2 * ((1 - x) / 2) = 1 - x := by ring
    rw [h2s1] at h1
    rw [h2s2] at h2
    have hgx : gFun x = ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x) := by
      unfold gFun; ring
    change p0 * Real.log (4 * p0) + p1 * Real.log (4 * p1) +
      p2 * Real.log (4 * p2) + p3 * Real.log (4 * p3) = _
    linarith
  -- Output distribution `q = (Wcirc.joint P).snd`
  set q := (Wcirc.joint P).snd
  obtain ⟨hq0, hq1, hq2, hq3⟩ := pushforward_pmf_explicit P
  have hp02_sum : p0 + p2 = (1 + x) / 2 := by dsimp only [x, s]; ring
  have hp13_sum : p1 + p3 = (1 - x) / 2 := by dsimp only [x, s]; linarith
  have hp02_diff : p0 - p2 = ((1 + x) / 2) * y := by linarith [hp0_eq, hp2_eq]
  have hp13_diff : p1 - p3 = ((1 - x) / 2) * z := by linarith [hp1_eq, hp3_eq]
  have hq0_eq : q.pmf 0 = ((1 + x / 7) / 2) * (1 + cFun x * y) / 2 := by
    rw [hq0]; dsimp only [cFun]
    have h7 : 7 + x ≠ 0 := by linarith
    change (23 * p0 + 12 * p1 + 9 * p2 + 12 * p3) / 56 = _
    have hlin : (23 * p0 + 12 * p1 + 9 * p2 + 12 * p3) / 56 =
        (16 * (p0 + p2) + 7 * (p0 - p2) + 12 * (p1 + p3)) / 56 := by ring
    rw [hlin, hp02_sum, hp02_diff, hp13_sum]
    field_simp [h7]
    ring
  have hq2_eq : q.pmf 2 = ((1 + x / 7) / 2) * (1 - cFun x * y) / 2 := by
    rw [hq2]; dsimp only [cFun]
    have h7 : 7 + x ≠ 0 := by linarith
    change (9 * p0 + 12 * p1 + 23 * p2 + 12 * p3) / 56 = _
    have hlin : (9 * p0 + 12 * p1 + 23 * p2 + 12 * p3) / 56 =
        (16 * (p0 + p2) - 7 * (p0 - p2) + 12 * (p1 + p3)) / 56 := by ring
    rw [hlin, hp02_sum, hp02_diff, hp13_sum]
    field_simp [h7]
    ring
  have hq1_eq : q.pmf 1 = ((1 - x / 7) / 2) * (1 + cFun (-x) * z) / 2 := by
    rw [hq1]; dsimp only [cFun]
    have h7 : 7 + -x ≠ 0 := by linarith
    change (12 * p0 + 23 * p1 + 12 * p2 + 9 * p3) / 56 = _
    have hlin : (12 * p0 + 23 * p1 + 12 * p2 + 9 * p3) / 56 =
        (12 * (p0 + p2) + 16 * (p1 + p3) + 7 * (p1 - p3)) / 56 := by ring
    rw [hlin, hp02_sum, hp13_sum, hp13_diff]
    field_simp [h7]
    ring
  have hq3_eq : q.pmf 3 = ((1 - x / 7) / 2) * (1 - cFun (-x) * z) / 2 := by
    rw [hq3]; dsimp only [cFun]
    have h7 : 7 + -x ≠ 0 := by linarith
    change (12 * p0 + 9 * p1 + 12 * p2 + 23 * p3) / 56 = _
    have hlin : (12 * p0 + 9 * p1 + 12 * p2 + 23 * p3) / 56 =
        (12 * (p0 + p2) + 16 * (p1 + p3) - 7 * (p1 - p3)) / 56 := by ring
    rw [hlin, hp02_sum, hp13_sum, hp13_diff]
    field_simp [h7]
    ring
  have hQ_decomp :
      klNat q (Wcirc.joint U4).snd =
        gFun (x / 7) + (1 + x / 7) / 2 * gFun (cFun x * y) +
          (1 - x / 7) / 2 * gFun (cFun (-x) * z) := by
    rw [klNat_eq_sum_mul_log, Fin.sum_univ_four]
    simp only [Wcirc_joint_U4_snd_pmf]
    have hdiv : ∀ r : ℝ, r / (1 / 4 : ℝ) = 4 * r := fun r => by ring
    simp_rw [hdiv]
    have h1 := two_term_parity_split (q.nonneg 0) (q.nonneg 2) (by linarith : 0 ≤ (1 + x / 7) / 2) hq0_eq hq2_eq
    have h2 := two_term_parity_split (q.nonneg 1) (q.nonneg 3) (by linarith : 0 ≤ (1 - x / 7) / 2) hq1_eq hq3_eq
    have h2s1 : 2 * ((1 + x / 7) / 2) = 1 + x / 7 := by ring
    have h2s2 : 2 * ((1 - x / 7) / 2) = 1 - x / 7 := by ring
    rw [h2s1] at h1
    rw [h2s2] at h2
    have hgx7 : gFun (x / 7) =
        ((1 + x / 7) / 2) * Real.log (1 + x / 7) + ((1 - x / 7) / 2) * Real.log (1 - x / 7) := by
      unfold gFun; ring
    linarith
  have hexcess : klNat q (Wcirc.joint U4).snd - (1 / 16 : ℝ) * klNat P U4 = parityExcess x y z := by
    rw [hQ_decomp, hP_decomp]
    unfold parityExcess
    ring
  exact ⟨hexcess, hx0, hx1, hy0, hy1, hz0, hz1⟩

/-- Global KL contraction with sharp constant 1/16. -/
theorem klNat_contraction (P : ProbDist (Fin 4)) :
    klNat (Wcirc.joint P).snd (Wcirc.joint U4).snd ≤ (1 / 16 : ℝ) * klNat P U4 := by
  obtain ⟨hexcess, hx0, hx1, hy0, hy1, hz0, hz1⟩ := parity_decomposition P
  let m := P.pmf 0 + P.pmf 2
  let x := 2 * m - 1
  let y := if m = 0 then 0 else (P.pmf 0 - P.pmf 2) / m
  let z := if 1 - m = 0 then 0 else (P.pmf 1 - P.pmf 3) / (1 - m)
  have hle0 : parityExcess x y z ≤ 0 := by
    rcases le_total 0 x with hx_nn | hx_np
    · exact parityExcess_nonpos_of_nonneg hx_nn hx1 hy0 hy1 hz0 hz1
    · rw [← parityExcess_neg]
      exact parityExcess_nonpos_of_nonneg (by linarith) (by linarith) hz0 hz1 hy0 hy1
  linarith

private lemma klDivergence_contraction (P : ProbDist (Fin 4)) :
    klDivergence (Wcirc.joint P).snd (Wcirc.joint U4).snd ≤ (1 / 16 : ℝ) * klDivergence P U4 := by
  rw [klDivergence_eq_klNat_div, klDivergence_eq_klNat_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (klNat_contraction P) (le_of_lt log_two_pos)

/-! ### Section 5: Exact KL Contraction Constant `sdpiKLAt U4 Wcirc = 1/16` -/

/-- Perturbed distribution `P_ε = ((1 + ε)/4, 1/4, (1 - ε)/4, 1/4)` for `ε ∈ [0, 1]`. -/
private def Peps (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : ProbDist (Fin 4) where
  pmf := fun i => if i = 0 then (1 + ε) / 4 else if i = 2 then (1 - ε) / 4 else 1 / 4
  nonneg := fun i => by fin_cases i <;> simp <;> linarith
  sum_one := by rw [Fin.sum_univ_four]; norm_num; ring

private lemma klNat_Peps (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    klNat (Peps ε h0 h1) U4 = gFun ε / 2 := by
  rw [klNat_eq_sum_mul_log, Fin.sum_univ_four]
  simp only [Peps, U4, gFun]
  norm_num
  have h1a : (1 + ε) / 4 / (1 / 4 : ℝ) = 1 + ε := by ring
  have h2a : (1 - ε) / 4 / (1 / 4 : ℝ) = 1 - ε := by ring
  rw [h1a, h2a]
  ring

private lemma klNat_Peps_out (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    klNat (Wcirc.joint (Peps ε h0 h1)).snd (Wcirc.joint U4).snd = gFun (ε / 4) / 2 := by
  obtain ⟨h0', h1', h2', h3'⟩ := pushforward_pmf_explicit (Peps ε h0 h1)
  have hq0 : (Wcirc.joint (Peps ε h0 h1)).snd.pmf 0 = (1 + ε / 4) / 4 := by
    rw [h0']; simp only [Peps]; norm_num; ring
  have hq1 : (Wcirc.joint (Peps ε h0 h1)).snd.pmf 1 = 1 / 4 := by
    rw [h1']; simp only [Peps]; norm_num; ring
  have hq2 : (Wcirc.joint (Peps ε h0 h1)).snd.pmf 2 = (1 - ε / 4) / 4 := by
    rw [h2']; simp only [Peps]; norm_num; ring
  have hq3 : (Wcirc.joint (Peps ε h0 h1)).snd.pmf 3 = 1 / 4 := by
    rw [h3']; simp only [Peps]; norm_num; ring
  rw [klNat_eq_sum_mul_log, Fin.sum_univ_four, hq0, hq1, hq2, hq3]
  simp only [Wcirc_joint_U4_snd_pmf, gFun]
  have h1a : (1 + ε / 4) / 4 / (1 / 4 : ℝ) = 1 + ε / 4 := by ring
  have h2a : (1 - ε / 4) / 4 / (1 / 4 : ℝ) = 1 - ε / 4 := by ring
  have h3a : (1 / 4 : ℝ) / (1 / 4 : ℝ) = 1 := by norm_num
  rw [h1a, h2a, h3a, Real.log_one]
  ring

theorem sdpiKLAt_Wcirc : sdpiKLAt U4 Wcirc = 1 / 16 := by
  unfold sdpiKLAt
  set S : Set ℝ := { r : ℝ | ∃ P : ProbDist (Fin 4),
    AbsCont P U4 ∧ klDivergence P U4 > 0 ∧
    r = klDivergence (Wcirc.joint P).snd (Wcirc.joint U4).snd / klDivergence P U4 }
  have hub : ∀ r ∈ S, r ≤ 1 / 16 := by
    rintro r ⟨P, _, hpos, rfl⟩
    rw [div_le_iff₀ hpos]
    linarith [klDivergence_contraction P]
  have hmem_eps : ∀ ε : ℝ, (h0 : 0 < ε) → (h1 : ε ≤ 1 / 2) →
      gFun (ε / 4) / gFun ε ∈ S := by
    intro ε h0 h1
    have h0' : 0 ≤ ε := le_of_lt h0
    have h1' : ε ≤ 1 := by linarith
    have hg_pos : 0 < gFun ε := lt_of_lt_of_le (by positivity) (gFun_ge_half_sq h0' h1')
    refine ⟨Peps ε h0' h1', absCont_U4 _, ?_, ?_⟩
    · rw [klDivergence_eq_klNat_div, klNat_Peps]
      exact div_pos (by linarith) log_two_pos
    · rw [klDivergence_eq_klNat_div, klDivergence_eq_klNat_div, klNat_Peps, klNat_Peps_out]
      field_simp [ne_of_gt log_two_pos, ne_of_gt hg_pos]
  have hne : S.Nonempty := ⟨gFun ((1 / 2) / 4) / gFun (1 / 2), hmem_eps (1 / 2) (by norm_num) le_rfl⟩
  have hle : sSup S ≤ 1 / 16 := csSup_le hne hub
  have hge : 1 / 16 ≤ sSup S := by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := 1 / 16 - sSup S
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set ε : ℝ := min (1 / 2) (16 * δ)
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ 16 * δ := min_le_right _ _
    have hmem := hmem_eps ε hε0 hε1
    have hratio_le : gFun (ε / 4) / gFun ε ≤ sSup S := le_csSup ⟨1 / 16, hub⟩ hmem
    have hg_lo : (ε / 4) ^ 2 / 2 ≤ gFun (ε / 4) :=
      gFun_ge_half_sq (by linarith) (by linarith)
    have hg_hi : gFun ε ≤ ε ^ 2 / 2 + ε ^ 4 / 4 :=
      gFun_le_quad_quartic (le_of_lt hε0) hε1
    have hg_pos : 0 < gFun ε :=
      lt_of_lt_of_le (by positivity) (gFun_ge_half_sq (le_of_lt hε0) (by linarith))
    have h1 : (ε / 4) ^ 2 / 2 ≤ sSup S * gFun ε :=
      le_trans hg_lo ((div_le_iff₀ hg_pos).mp hratio_le)
    have h2 : sSup S * gFun ε ≤ (1 / 16 - δ) * (ε ^ 2 / 2 + ε ^ 4 / 4) := by
      have hsSup_eq : sSup S = 1 / 16 - δ := by dsimp only [δ]; ring
      rw [hsSup_eq] at h1 ⊢
      rcases le_or_gt 0 (1 / 16 - δ) with hnn | hneg
      · exact mul_le_mul_of_nonneg_left hg_hi hnn
      · have : (1 / 16 - δ) * gFun ε < 0 := mul_neg_of_neg_of_pos hneg hg_pos
        have : 0 < (ε / 4) ^ 2 / 2 := by positivity
        linarith
    have hε_sq : ε ^ 2 < 32 * δ := by
      have : ε ^ 2 ≤ (1 / 2) * (16 * δ) := by nlinarith
      linarith
    have hε_sq_pos : 0 < ε ^ 2 := by positivity
    have hmul_contra : ε ^ 2 * ε ^ 2 < ε ^ 2 * (32 * δ) :=
      mul_lt_mul_of_pos_left hε_sq hε_sq_pos
    have hδ_quart : 0 < δ * ε ^ 4 := mul_pos hδ (pow_pos hε0 4)
    nlinarith
  exact le_antisymm hle hge

/-! ### Section 6: Exact Integer Violation of Nair's Hypercontractivity Ribbon at `(5/4, 5)` -/

/-- Positive integer base vector `a = (7, 5, 4, 5)` so `f = a^4 = (2401, 625, 256, 625)`. -/
private def aVec : Fin 4 → ℝ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 5

private def fVec (x : Fin 4) : ℝ := (aVec x) ^ 4

private def gVec (y : Fin 4) : ℝ := ∑ x : Fin 4, Wcirc.trans x y * fVec x

private lemma aVec_pos (x : Fin 4) : 0 < aVec x := by
  fin_cases x <;> simp only [aVec] <;> norm_num

private lemma fVec_pos (x : Fin 4) : 0 < fVec x := pow_pos (aVec_pos x) 4

theorem gVec_vals :
    gVec 0 = 72527 / 56 ∧ gVec 1 = 51884 / 56 ∧ gVec 2 = 42497 / 56 ∧ gVec 3 = 51884 / 56 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [gVec, Fin.sum_univ_four, Wcirc, fVec, aVec]
    norm_num

private lemma gVec_pos (y : Fin 4) : 0 < gVec y := by
  obtain ⟨h0, h1, h2, h3⟩ := gVec_vals
  fin_cases y
  · change 0 < gVec 0; rw [h0]; norm_num
  · change 0 < gVec 1; rw [h1]; norm_num
  · change 0 < gVec 2; rw [h2]; norm_num
  · change 0 < gVec 3; rw [h3]; norm_num

private def Zval : ℝ := (1 / 4 : ℝ) * ∑ y : Fin 4, (gVec y) ^ 5

private lemma Zval_pos : 0 < Zval := by
  unfold Zval
  have hsum : 0 < ∑ y : Fin 4, (gVec y) ^ 5 :=
    Finset.sum_pos (fun y _ => pow_pos (gVec_pos y) 5) Finset.univ_nonempty
  linarith

/-- Explicit strictly positive rational joint distribution `Q'_{XY}(x, y) ∝ P_{XY}(x, y) f(x) g(y)^4`. -/
def Qwit : ProbDist (Fin 4 × Fin 4) where
  pmf := fun xy => (Wcirc.joint U4).pmf xy * fVec xy.1 * (gVec xy.2) ^ 4 / Zval
  nonneg := fun xy => by
    have h1 : 0 ≤ (Wcirc.joint U4).pmf xy := (Wcirc.joint U4).nonneg xy
    have h2 : 0 ≤ fVec xy.1 := le_of_lt (fVec_pos xy.1)
    have h3 : 0 ≤ (gVec xy.2) ^ 4 := by positivity
    exact div_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (le_of_lt Zval_pos)
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp only [DMC.joint, U4]
    have hstep : ∀ y : Fin 4,
        ∑ x : Fin 4, (1 / 4 : ℝ) * Wcirc.trans x y * fVec x * (gVec y) ^ 4 / Zval =
        ((1 / 4 : ℝ) * (gVec y) ^ 5) / Zval := by
      intro y
      rw [← Finset.sum_div, ← Finset.sum_mul]
      have hfactor : ∑ x : Fin 4, (1 / 4 : ℝ) * Wcirc.trans x y * fVec x =
          (1 / 4 : ℝ) * gVec y := by
        unfold gVec
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      rw [hfactor]
      ring
    simp_rw [hstep, ← Finset.sum_div, ← Finset.mul_sum]
    exact div_self (ne_of_gt Zval_pos)

theorem Qwit_pos (xy : Fin 4 × Fin 4) : 0 < Qwit.pmf xy := by
  simp only [Qwit, DMC.joint]
  have h1 : 0 < U4.pmf xy.1 * Wcirc.trans xy.1 xy.2 := mul_pos (U4_pos xy.1) (Wcirc_pos xy.1 xy.2)
  have h2 : 0 < fVec xy.1 := fVec_pos xy.1
  have h3 : 0 < (gVec xy.2) ^ 4 := pow_pos (gVec_pos xy.2) 4
  exact div_pos (mul_pos (mul_pos h1 h2) h3) Zval_pos

private lemma Qwit_fst_pos (x : Fin 4) : 0 < Qwit.fst.pmf x :=
  Finset.sum_pos (fun y _ => Qwit_pos (x, y)) Finset.univ_nonempty

private lemma Qwit_snd_pmf (y : Fin 4) :
    Qwit.snd.pmf y = (1 / 4 : ℝ) * (gVec y) ^ 5 / Zval := by
  simp only [ProbDist.snd, Qwit, DMC.joint, U4]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  have hfactor : ∑ x : Fin 4, (1 / 4 : ℝ) * Wcirc.trans x y * fVec x =
      (1 / 4 : ℝ) * gVec y := by
    unfold gVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => by ring)
  rw [hfactor]
  ring

/-- The manuscript's normalized tilted law strictly violates the Nair bound.
This is the same law Q'(x,y) proportional to P(x,y) f(x) (Wf)(y)^4. -/
theorem witness_violates_nats :
    klNat Qwit (Wcirc.joint U4) <
      (4 / 5 : ℝ) * klNat Qwit.fst (Wcirc.joint U4).fst +
      (4 / 5 : ℝ) * klNat Qwit.snd (Wcirc.joint U4).snd := by
  -- Step 1: Exact identity `D_nat(Q' ‖ P) - (4/5) D_nat(Q'_Y ‖ U_4) = 4 E_{Q'_X}[ln a] - (1/5) ln Z`
  have hStep1 :
      klNat Qwit (Wcirc.joint U4) - (4 / 5 : ℝ) * klNat Qwit.snd (Wcirc.joint U4).snd =
      4 * (∑ x : Fin 4, Qwit.fst.pmf x * Real.log (aVec x)) - (1 / 5 : ℝ) * Real.log Zval := by
    rw [klNat_eq_sum_mul_log, klNat_eq_sum_mul_log]
    have hsum_snd :
        ∑ y : Fin 4, Qwit.snd.pmf y * Real.log (Qwit.snd.pmf y / (Wcirc.joint U4).snd.pmf y) =
        ∑ xy : Fin 4 × Fin 4, Qwit.pmf xy * Real.log (Qwit.snd.pmf xy.2 / (Wcirc.joint U4).snd.pmf xy.2) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      dsimp only
      rw [← Finset.sum_mul]
      rfl
    rw [hsum_snd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ xy : Fin 4 × Fin 4,
        Qwit.pmf xy * Real.log (Qwit.pmf xy / (Wcirc.joint U4).pmf xy) -
        (4 / 5 : ℝ) * (Qwit.pmf xy * Real.log (Qwit.snd.pmf xy.2 / (Wcirc.joint U4).snd.pmf xy.2)) =
        Qwit.pmf xy * (4 * Real.log (aVec xy.1) - (1 / 5 : ℝ) * Real.log Zval) := by
      intro xy
      have hPpos : 0 < (Wcirc.joint U4).pmf xy :=
        mul_pos (U4_pos xy.1) (Wcirc_pos xy.1 xy.2)
      have hratio1 : Qwit.pmf xy / (Wcirc.joint U4).pmf xy =
          fVec xy.1 * (gVec xy.2) ^ 4 / Zval := by
        simp only [Qwit]
        field_simp [ne_of_gt hPpos, ne_of_gt Zval_pos]
      have hratio2 : Qwit.snd.pmf xy.2 / (Wcirc.joint U4).snd.pmf xy.2 =
          (gVec xy.2) ^ 5 / Zval := by
        rw [Qwit_snd_pmf, Wcirc_joint_U4_snd_pmf]
        field_simp [ne_of_gt Zval_pos]
      rw [hratio1, hratio2]
      have hfne : fVec xy.1 ≠ 0 := ne_of_gt (fVec_pos xy.1)
      have hgne : gVec xy.2 ≠ 0 := ne_of_gt (gVec_pos xy.2)
      have hZne : Zval ≠ 0 := ne_of_gt Zval_pos
      rw [Real.log_div (mul_ne_zero hfne (pow_ne_zero 4 hgne)) hZne,
          Real.log_mul hfne (pow_ne_zero 4 hgne),
          Real.log_div (pow_ne_zero 5 hgne) hZne,
          Real.log_pow, Real.log_pow]
      have hflog : Real.log (fVec xy.1) = 4 * Real.log (aVec xy.1) := by
        unfold fVec
        rw [Real.log_pow]
        norm_num
      rw [hflog]
      push_cast
      ring
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib]
    have hA : ∑ xy : Fin 4 × Fin 4, Qwit.pmf xy * (4 * Real.log (aVec xy.1)) =
        4 * ∑ x : Fin 4, Qwit.fst.pmf x * Real.log (aVec x) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [ProbDist.fst]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    have hB : ∑ xy : Fin 4 × Fin 4, Qwit.pmf xy * ((1 / 5 : ℝ) * Real.log Zval) =
        (1 / 5 : ℝ) * Real.log Zval := by
      rw [← Finset.sum_mul, Qwit.sum_one, one_mul]
    rw [hA, hB]
  -- Step 2: Gibbs inequality `D_nat(Q'_X ‖ R_X) ≥ 0` for `R_X(x) = a_x^5 / S_a`
  set Sa : ℝ := ∑ x : Fin 4, (aVec x) ^ 5
  have hSa_val : Sa = 24081 := by
    dsimp only [Sa]
    rw [Fin.sum_univ_four]
    simp only [aVec]
    norm_num
  have hSa_pos : 0 < Sa := by linarith
  have hGibbs :
      0 ≤ klNat Qwit.fst (Wcirc.joint U4).fst + Real.log (Sa / 4) -
        5 * (∑ x : Fin 4, Qwit.fst.pmf x * Real.log (aVec x)) := by
    have hterm : ∀ x : Fin 4,
        Qwit.fst.pmf x - (aVec x) ^ 5 / Sa ≤
          Qwit.fst.pmf x * Real.log (Qwit.fst.pmf x / ((aVec x) ^ 5 / Sa)) := by
      intro x
      have hqx : 0 < Qwit.fst.pmf x := Qwit_fst_pos x
      have hrx : 0 < (aVec x) ^ 5 / Sa := div_pos (pow_pos (aVec_pos x) 5) hSa_pos
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hqx hrx)
      rw [inv_div] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hqx)
      have hsimp : Qwit.fst.pmf x * (1 - (aVec x) ^ 5 / Sa / Qwit.fst.pmf x) =
          Qwit.fst.pmf x - (aVec x) ^ 5 / Sa := by
        field_simp [ne_of_gt hqx]
      linarith
    have hsum_gibbs :
        0 ≤ ∑ x : Fin 4, Qwit.fst.pmf x * Real.log (Qwit.fst.pmf x / ((aVec x) ^ 5 / Sa)) := by
      have hle := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
      rw [Finset.sum_sub_distrib, Qwit.fst.sum_one, ← Finset.sum_div,
          div_self (ne_of_gt hSa_pos), sub_self] at hle
      exact hle
    have hdecomp :
        ∑ x : Fin 4, Qwit.fst.pmf x * Real.log (Qwit.fst.pmf x / ((aVec x) ^ 5 / Sa)) =
        klNat Qwit.fst (Wcirc.joint U4).fst + Real.log (Sa / 4) -
          5 * (∑ x : Fin 4, Qwit.fst.pmf x * Real.log (aVec x)) := by
      rw [klNat_eq_sum_mul_log]
      have hpt : ∀ x : Fin 4,
          Qwit.fst.pmf x * Real.log (Qwit.fst.pmf x / ((aVec x) ^ 5 / Sa)) =
          Qwit.fst.pmf x * Real.log (Qwit.fst.pmf x / (Wcirc.joint U4).fst.pmf x) +
          Qwit.fst.pmf x * Real.log (Sa / 4) -
          5 * (Qwit.fst.pmf x * Real.log (aVec x)) := by
        intro x
        rw [Wcirc_joint_U4_fst_pmf]
        have hqx : 0 < Qwit.fst.pmf x := Qwit_fst_pos x
        have hax : 0 < aVec x := aVec_pos x
        have hrew : Qwit.fst.pmf x / ((aVec x) ^ 5 / Sa) =
            (Qwit.fst.pmf x / (1 / 4 : ℝ)) * (Sa / 4) / (aVec x) ^ 5 := by
          field_simp [ne_of_gt hSa_pos, ne_of_gt hax]
        rw [hrew,
            Real.log_div (mul_ne_zero (by positivity) (by positivity)) (pow_ne_zero 5 (ne_of_gt hax)),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow]
        push_cast
        ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Finset.sum_mul, Qwit.fst.sum_one, one_mul]
    linarith
  -- Step 3: Exact integer inequality `(24081 / 4)^4 < Zval`
  have hint : (Sa / 4) ^ 4 < Zval := by
    rw [hSa_val]
    unfold Zval
    rw [Fin.sum_univ_four]
    obtain ⟨h0, h1, h2, h3⟩ := gVec_vals
    rw [h0, h1, h2, h3]
    norm_num
  have hlog_lt : Real.log ((Sa / 4) ^ 4) < Real.log Zval :=
    Real.log_lt_log (by positivity) hint
  rw [Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  linarith

/-- The strict inequality expressed in the manuscript's bit normalization. -/
theorem witness_violates_bits :
    klDivergence Qwit (Wcirc.joint U4) <
      (4 / 5 : ℝ) * klDivergence Qwit.fst (Wcirc.joint U4).fst +
      (4 / 5 : ℝ) * klDivergence Qwit.snd (Wcirc.joint U4).snd := by
  simp only [klDivergence_eq_klNat_div, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right witness_violates_nats log_two_pos

theorem not_inNairRibbon_Wcirc : ¬ inNairRibbon (Wcirc.joint U4) (5 / 4) 5 := by
  rintro ⟨_, _, h⟩
  have hw := h Qwit (absCont_joint_U4 Qwit)
  have h1 : (1 / (5 / 4 : ℝ)) = 4 / 5 := by norm_num
  have h2 : (1 - 1 / (5 : ℝ)) = 4 / 5 := by norm_num
  rw [h1, h2] at hw
  exact (not_le_of_gt witness_violates_bits) hw

/-! ### Section 7: Final disproof -/

/-- Formal disproof of `InfoTheory.Problems.SdpiKlVsChisqEquality.Statement`:
    the strictly positive symmetric circulant channel `W = circ(23/56, 12/56, 9/56, 12/56)`
    at uniform input `U_4` satisfies two-sided KL/χ² SDPI equality (`1/16`) yet violates
    Nair's hypercontractivity ribbon inequality at the self-dual Bonami–Beckner point
    `(p, q) = (5/4, 5)`. -/
theorem circulant_disproof : ¬ InfoTheory.Problems.SdpiKlVsChisqEquality.Statement := by
  intro hStmt
  have hRibbon :=
    hStmt 4 4 U4 U4 Wcirc Wcirc
      (by norm_num) (by norm_num)
      U4_pos U4_pos
      Wcirc_detailed_balance
      (by rw [sdpiKLAt_Wcirc, sdpiChiSqAt_Wcirc])
      (by rw [sdpiKLAt_Wcirc, sdpiChiSqAt_Wcirc])
      (5 / 4) 5
      (by norm_num) (by norm_num)
      (by rw [sdpiChiSqAt_Wcirc]; norm_num)
  exact not_inNairRibbon_Wcirc hRibbon

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
