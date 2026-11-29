import InfoTheory.Problems.IntrinsicVsSecretKeyGap
import InfoTheory.Bridge
import InfoTheory.Known
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Bipartite classical bound information exists: a formal proof

`InfoTheory.Solutions.IntrinsicVsSecretKeyGap.proof` proves
`InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement`. The witness is the
Pauwels–Gisin–Renner source (arXiv:2607.25838v2), with `X, Y ∈ Fin 2` and `Z ∈ Fin 3`. Its
slices, in units of 1/36, are `M₀ = [[5,2],[2,0]]`, `M₁ = [[0,2],[2,5]]` and
`M_⊥ = [[5,4],[4,5]]`. For this source we prove `I(X; Y ↓ Z) ≥ 1/(5832 ln 2) > 0` and
`S(X; Y ‖ Z) = 0`.

The modules below were developed separately in
`attempts/intrinsic-vs-secret-key-gap/lean/IVSK/`.

1. **Basic.** The homogeneous column functional
   `colEnt v = Σ negPLogP (v a) − negPLogP (Σ v a)`. It satisfies
   `condEntropy P = Σ_b colEnt (P(·, b))`.
2. **Witness.** The source is a latent bit `L` with `P(L = 1 | x, y) = (x + y)/2`. Eve sees `L`
   through BEC(1/2). A virtual eavesdropper `J` sees `L` through BSC(1/5), and every slice of
   `P_{XYJ}` has rank one.
3. **Intrinsic.** For every channel `Z → Z̄`, `TV(Q, Q_{X|Z̄} Q_{Y|Z̄} Q_{Z̄}) ≥ 1/108`
   (2×2 slice identity). Pinsker then gives `I(X; Y | Z̄) ≥ 1/(5832 ln 2)`.
4. **Convex.** `h(1/5 + 3q/5) − ½ h(q)` is convex. So BEC(1/2) is less noisy than BSC(1/5),
   in column form.
5. **LessNoisy.** The single-letter comparison `H(U | Z) ≤ H(U | J)`, for unnormalized
   `P_{U,XY}`.
6. **Hybrid.** Tensorization by replacing `Zᵢ` with `Jᵢ` one coordinate at a time:
   `H(K | Zⁿ, T) ≤ H(K | Jⁿ, T)`.
7. **Rectangle.** Each public-discussion transcript event is a rectangle `A(x, r_A) ∧ B(y, r_B)`.
8. **ZeroRate.** Under `J`, the joint law of `(K_A, K_B)` given `(Jⁿ, T)` is a product. So
   `H(K_A | Jⁿ, T) = H(K_A | K_B, Jⁿ, T) ≤ H(K_A | K_B) ≤ 1 + ε log₂ kK` (Fano). With the
   secrecy condition this gives `log₂ kK ≤ nε + 1 + ε log₂ kK`, hence every achievable rate is
   `0`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## Module `Basic` -/

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open InfoTheory InfoTheory.Bridge

section ColEnt

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Unnormalized conditional entropy of a column `v` (homogeneous of degree one). -/
noncomputable def colEnt (v : α → ℝ) : ℝ :=
  ∑ a, negPLogP (v a) - negPLogP (∑ a, v a)

lemma ivsk_negPLogP_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = a * negPLogP b + b * negPLogP a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [negPLogP]
  rcases hb.eq_or_lt with rfl | hb'
  · simp [negPLogP]
  have hab : 0 < a * b := mul_pos ha' hb'
  simp only [negPLogP, not_le.mpr hab, not_le.mpr ha', not_le.mpr hb', ite_false]
  unfold log2
  rw [Real.log_mul ha'.ne' hb'.ne']
  ring

lemma colEnt_smul {t : ℝ} (ht : 0 ≤ t) (v : α → ℝ) (hv : ∀ a, 0 ≤ v a) :
    colEnt (fun a => t * v a) = t * colEnt v := by
  unfold colEnt
  rw [← Finset.mul_sum, ivsk_negPLogP_mul ht (Finset.sum_nonneg fun a _ => hv a)]
  simp_rw [ivsk_negPLogP_mul ht (hv _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma colEnt_zero : colEnt (fun _ : α => (0 : ℝ)) = 0 := by
  simp [colEnt, negPLogP]

lemma colEnt_congr {v w : α → ℝ} (h : ∀ a, v a = w a) : colEnt v = colEnt w := by
  rw [show v = w from funext h]

/-- `H(A | B) = Σ_b colEnt (P(·, b))`. -/
theorem ivsk_condEntropy_eq (P : ProbDist (α × β)) :
    condEntropy P = ∑ b, colEnt (fun a => P.pmf (a, b)) := by
  unfold condEntropy shannonEntropy colEnt
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  rfl

theorem ivsk_condEntropy_congr {P Q : ProbDist (α × β)} (h : ∀ x, P.pmf x = Q.pmf x) :
    condEntropy P = condEntropy Q := by
  simp only [ivsk_condEntropy_eq, h]

open Classical in
lemma ivsk_map_pmf (f : α → β) (P : ProbDist α) (b : β) :
    (P.map f).pmf b = ∑ a, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map
  rfl

/-- Pushforwards agree when the underlying laws and maps correspond along an equivalence. -/
lemma ivsk_map_pmf_equiv (e : α ≃ β) (P : ProbDist α) (Q : ProbDist β)
    (hPQ : ∀ a, P.pmf a = Q.pmf (e a)) (f : α → γ) (g : β → γ) (hfg : ∀ a, f a = g (e a))
    (c : γ) : (P.map f).pmf c = (Q.map g).pmf c := by
  classical
  rw [ivsk_map_pmf, ivsk_map_pmf, ← (Equiv.sum_comp e _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hfg a, hPQ a]

/-- Summing a product of channel transitions over all output words gives `1`. -/
lemma ivsk_sum_prod_trans {S O : Type*} [Fintype S] [Fintype O] {n : ℕ}
    (W : Fin n → DMC S O) (s : Fin n → S) :
    ∑ o : Fin n → O, ∏ i, (W i).trans (s i) (o i) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [DMC.sum_one]

lemma ivsk_sum_ite_eq_mul {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) (c : ℝ) :
    (∑ i, if p i then f i * c else 0) = (∑ i, if p i then f i else 0) * c := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

end ColEnt

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Module `Witness` -/

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open InfoTheory InfoTheory.Bridge

/-- `P(L = 1 | x, y) = (x + y)/2`. -/
noncomputable def ivskPL (s : Fin 2 × Fin 2) : ℝ := ((s.1.val : ℝ) + (s.2.val : ℝ)) / 2

lemma ivskPL_nonneg (s : Fin 2 × Fin 2) : 0 ≤ ivskPL s := by
  unfold ivskPL; positivity

lemma ivskPL_le_one (s : Fin 2 × Fin 2) : ivskPL s ≤ 1 := by
  unfold ivskPL
  have h1 : (s.1.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp s.1.isLt
  have h2 : (s.2.val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp s.2.isLt
  linarith

/-- `p_XY(x, y) = 5/18` on the diagonal, `4/18` off it. -/
noncomputable def ivskPXY (s : Fin 2 × Fin 2) : ℝ := if s.1 = s.2 then 5 / 18 else 4 / 18

lemma ivskPXY_nonneg (s : Fin 2 × Fin 2) : 0 ≤ ivskPXY s := by
  unfold ivskPXY; split_ifs <;> norm_num

/-- Eve's channel: `L` through an erasure channel with erasure probability `1/2`. -/
noncomputable def ivskWZ : DMC (Fin 2 × Fin 2) (Fin 3) where
  trans s := ![(1 - ivskPL s) / 2, ivskPL s / 2, 1 / 2]
  nonneg s a := by
    have h0 := ivskPL_nonneg s
    have h1 := ivskPL_le_one s
    fin_cases a <;> simp <;> linarith
  sum_one s := by simp [Fin.sum_univ_three]; ring

/-- The virtual eavesdropper's channel: `L` through a BSC(1/5) (output `2` unused). -/
noncomputable def ivskWJ : DMC (Fin 2 × Fin 2) (Fin 3) where
  trans s := ![4 / 5 * (1 - ivskPL s) + 1 / 5 * ivskPL s,
    1 / 5 * (1 - ivskPL s) + 4 / 5 * ivskPL s, 0]
  nonneg s a := by
    have h0 := ivskPL_nonneg s
    have h1 := ivskPL_le_one s
    fin_cases a <;> simp <;> linarith
  sum_one s := by simp [Fin.sum_univ_three]; ring

lemma ivskPXY_sum : ∑ s, ivskPXY s = 1 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, ivskPXY]; norm_num

/-- The witness source `P_{XYZ}`. -/
noncomputable def ivskP : ProbDist (Fin 2 × Fin 2 × Fin 3) where
  pmf t := ivskPXY (t.1, t.2.1) * ivskWZ.trans (t.1, t.2.1) t.2.2
  nonneg t := mul_nonneg (ivskPXY_nonneg _) (ivskWZ.nonneg _ _)
  sum_one := by
    have h := ivskPXY_sum
    rw [Fintype.sum_prod_type] at h
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← Finset.mul_sum, ivskWZ.sum_one, mul_one]

/-- `X` weights of the rank-one slices of `P_{XYJ}`. -/
noncomputable def ivskAlpha (x : Fin 2) (j : Fin 3) : ℝ :=
  ![![2 / 18, 1 / 18], ![1 / 18, 2 / 18], ![0, 0]] j x

/-- `Y` weights of the rank-one slices of `P_{XYJ}`. -/
noncomputable def ivskBeta (y : Fin 2) (j : Fin 3) : ℝ :=
  ![![2, 1], ![1, 2], ![0, 0]] j y

lemma ivskAlpha_nonneg (x : Fin 2) (j : Fin 3) : 0 ≤ ivskAlpha x j := by
  fin_cases x <;> fin_cases j <;> simp [ivskAlpha] <;> norm_num

lemma ivskBeta_nonneg (y : Fin 2) (j : Fin 3) : 0 ≤ ivskBeta y j := by
  fin_cases y <;> fin_cases j <;> simp [ivskBeta]

/-- Under the virtual eavesdropper, `X ⊥ Y | J`: every slice of `P_{XYJ}` has rank one. -/
lemma ivsk_rank_one (s : Fin 2 × Fin 2) (j : Fin 3) :
    ivskPXY s * ivskWJ.trans s j = ivskAlpha s.1 j * ivskBeta s.2 j := by
  obtain ⟨x, y⟩ := s
  fin_cases x <;> fin_cases y <;> fin_cases j <;>
    simp [ivskPXY, ivskWJ, ivskPL, ivskAlpha, ivskBeta] <;> norm_num

/-- The four rows of `Σ_z P(x, y, z) w_z`, used for the intrinsic-information bound. -/
lemma ivskP_mix (x y : Fin 2) (w : Fin 3 → ℝ) :
    ∑ z, ivskP.pmf (x, y, z) * w z =
      if x = 0 ∧ y = 0 then 5 / 36 * w 0 + 5 / 36 * w 2
      else if x = 1 ∧ y = 1 then 5 / 36 * w 1 + 5 / 36 * w 2
      else 1 / 18 * w 0 + 1 / 18 * w 1 + 1 / 9 * w 2 := by
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_three, ivskP, ivskPXY, ivskWZ, ivskPL] <;> ring

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Module `Intrinsic` -/

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open InfoTheory InfoTheory.Bridge

section Marginals

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma ivsk_map_z (Q : ProbDist (α × β × γ)) (c : γ) :
    (Q.map (fun t : α × β × γ => t.2.2)).pmf c = ∑ a', ∑ b', Q.pmf (a', b', c) := by
  rw [ivsk_map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ h => if_neg h) (fun h => absurd (Finset.mem_univ c) h),
    if_pos rfl]

lemma ivsk_map_xz (Q : ProbDist (α × β × γ)) (a : α) (c : γ) :
    (Q.map (fun t : α × β × γ => (t.1, t.2.2))).pmf (a, c) = ∑ b', Q.pmf (a, b', c) := by
  rw [ivsk_map_pmf, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single c, if_pos rfl]
    · intro c' _ h; exact if_neg (by simp [h])
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro a' _ h
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => if_neg (by simp [h])
  · intro h; exact absurd (Finset.mem_univ a) h

lemma ivsk_map_yz (Q : ProbDist (α × β × γ)) (b : β) (c : γ) :
    (Q.map (fun t : α × β × γ => (t.2.1, t.2.2))).pmf (b, c) = ∑ a', Q.pmf (a', b, c) := by
  rw [ivsk_map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c, if_pos rfl]
    · intro c' _ h; exact if_neg (by simp [h])
    · intro h; exact absurd (Finset.mem_univ c) h
  · intro b' _ h
    exact Finset.sum_eq_zero fun c' _ => if_neg (by simp [h])
  · intro h; exact absurd (Finset.mem_univ b) h

/-- `if m = 0 then 0 else r c / m`, kept opaque so that `simp` leaves it alone. -/
noncomputable def ivskCI (m r c : ℝ) : ℝ := if m = 0 then 0 else r * c / m

lemma ivsk_condIndep_pmf (Q : ProbDist (α × β × γ)) (a : α) (b : β) (c : γ) :
    (condIndepDist Q).pmf (a, b, c) =
      ivskCI (∑ a', ∑ b', Q.pmf (a', b', c)) (∑ b', Q.pmf (a, b', c))
        (∑ a', Q.pmf (a', b, c)) := by
  rw [← ivsk_map_z, ← ivsk_map_xz, ← ivsk_map_yz]
  rfl

end Marginals

/-- One slice of the processed PGR source: `Σ |N − N_{x+}N_{+y}/m| ≥ (s − |t|)/18`. -/
lemma ivsk_slice_real (w0 w1 w2 n00 n01 n10 n11 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1)
    (h2 : 0 ≤ w2) (e00 : n00 = 5 / 36 * w0 + 5 / 36 * w2)
    (e01 : n01 = 1 / 18 * w0 + 1 / 18 * w1 + 1 / 9 * w2)
    (e10 : n10 = 1 / 18 * w0 + 1 / 18 * w1 + 1 / 9 * w2)
    (e11 : n11 = 5 / 36 * w1 + 5 / 36 * w2) :
    ((w0 + w1) / 2 + w2 - |5 / 6 * (w0 - w1)|) / 18 ≤
      |n00 - ivskCI (n00 + n01 + (n10 + n11)) (n00 + n01) (n00 + n10)| +
        |n01 - ivskCI (n00 + n01 + (n10 + n11)) (n00 + n01) (n01 + n11)| +
      (|n10 - ivskCI (n00 + n01 + (n10 + n11)) (n10 + n11) (n00 + n10)| +
        |n11 - ivskCI (n00 + n01 + (n10 + n11)) (n10 + n11) (n01 + n11)|) := by
  set s := (w0 + w1) / 2 + w2 with hs
  set t := 5 / 6 * (w0 - w1) with ht
  set m := n00 + n01 + (n10 + n11) with hm
  have hms : m = s / 2 := by rw [hm, hs, e00, e01, e10, e11]; ring
  have habs : 0 ≤ |n00 - ivskCI m (n00 + n01) (n00 + n10)| +
        |n01 - ivskCI m (n00 + n01) (n01 + n11)| +
      (|n10 - ivskCI m (n10 + n11) (n00 + n10)| +
        |n11 - ivskCI m (n10 + n11) (n01 + n11)|) := by positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rcases hs0.eq_or_lt with hs00 | hspos
  · have : (s - |t|) / 18 ≤ 0 := by rw [← hs00]; have := abs_nonneg t; linarith
    linarith
  have hmpos : 0 < m := by rw [hms]; linarith
  have hmne : m ≠ 0 := hmpos.ne'
  set d := n00 * n11 - n01 * n10 with hd
  have hdet : d = (s ^ 2 - t ^ 2) / 144 := by rw [hd, hs, ht, e00, e01, e10, e11]; ring
  have hmsum : m = n00 + n01 + n10 + n11 := by rw [hm]; ring
  simp only [ivskCI, if_neg hmne]
  have k00 : n00 - (n00 + n01) * (n00 + n10) / m = d / m := by
    rw [hmsum] at hmne ⊢; field_simp; rw [hd]; ring
  have k01 : n01 - (n00 + n01) * (n01 + n11) / m = -(d / m) := by
    rw [hmsum] at hmne ⊢; field_simp; rw [hd]; ring
  have k10 : n10 - (n10 + n11) * (n00 + n10) / m = -(d / m) := by
    rw [hmsum] at hmne ⊢; field_simp; rw [hd]; ring
  have k11 : n11 - (n10 + n11) * (n01 + n11) / m = d / m := by
    rw [hmsum] at hmne ⊢; field_simp; rw [hd]; ring
  rw [k00, k01, k10, k11, abs_neg, abs_div, abs_of_pos hmpos, hdet, hms]
  -- goal: (s - |t|)/18 ≤ 4 * (|(s²-t²)/144| / (s/2))
  have key : s * (s - |t|) ≤ |s ^ 2 - t ^ 2| := by
    have hta : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hat := abs_nonneg t
    rcases le_or_gt |t| s with hle | hlt
    · have h1 : s * (s - |t|) ≤ s ^ 2 - t ^ 2 := by
        rw [hta]; nlinarith [mul_nonneg hat (sub_nonneg.2 hle)]
      exact le_trans h1 (le_abs_self _)
    · have : s * (s - |t|) < 0 := mul_neg_of_pos_of_neg hspos (by linarith)
      linarith [abs_nonneg (s ^ 2 - t ^ 2)]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 144)]
  have hfin : (s - |t|) / 18 ≤ |s ^ 2 - t ^ 2| / (18 * s) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  calc (s - |t|) / 18 ≤ |s ^ 2 - t ^ 2| / (18 * s) := hfin
    _ = _ := by field_simp; ring

/-- `TV(Q, Q_{X|Z̄} Q_{Y|Z̄} Q_{Z̄}) ≥ 1/108` for every processing `Z → Z̄` of the PGR source. -/
theorem ivsk_tv_bound {kZb : ℕ} (W : DMC (Fin 3) (Fin kZb))
    (Q : ProbDist (Fin 2 × Fin 2 × Fin kZb))
    (hQ : ∀ x y k, Q.pmf (x, y, k) = ∑ z, ivskP.pmf (x, y, z) * W.trans z k) :
    1 / 108 ≤ tvDistance Q (condIndepDist Q) := by
  unfold tvDistance
  have hslice : ∀ k : Fin kZb,
      ((W.trans 0 k + W.trans 1 k) / 2 + W.trans 2 k -
          |5 / 6 * (W.trans 0 k - W.trans 1 k)|) / 18 ≤
        ∑ x : Fin 2, ∑ y : Fin 2, |Q.pmf (x, y, k) - (condIndepDist Q).pmf (x, y, k)| := by
    intro k
    simp only [ivsk_condIndep_pmf, Fin.sum_univ_two]
    have m00 := hQ 0 0 k
    have m01 := hQ 0 1 k
    have m10 := hQ 1 0 k
    have m11 := hQ 1 1 k
    rw [ivskP_mix] at m00 m01 m10 m11
    simp at m00 m01 m10 m11
    exact ivsk_slice_real _ _ _ _ _ _ _ (W.nonneg _ _) (W.nonneg _ _) (W.nonneg _ _)
      (by rw [m00]) (by rw [m01]; ring) (by rw [m10]; ring) (by rw [m11])
  have hreorg : ∑ t : Fin 2 × Fin 2 × Fin kZb, |Q.pmf t - (condIndepDist Q).pmf t| =
      ∑ k : Fin kZb, ∑ x : Fin 2, ∑ y : Fin 2,
        |Q.pmf (x, y, k) - (condIndepDist Q).pmf (x, y, k)| := by
    calc ∑ t : Fin 2 × Fin 2 × Fin kZb, |Q.pmf t - (condIndepDist Q).pmf t|
        = ∑ x : Fin 2, ∑ y : Fin 2, ∑ k : Fin kZb,
            |Q.pmf (x, y, k) - (condIndepDist Q).pmf (x, y, k)| := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin 2, ∑ k : Fin kZb, ∑ y : Fin 2,
            |Q.pmf (x, y, k) - (condIndepDist Q).pmf (x, y, k)| := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hsum_s : ∑ k : Fin kZb, ((W.trans 0 k + W.trans 1 k) / 2 + W.trans 2 k) = 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, W.sum_one]; norm_num
  have hsum_t : ∑ k : Fin kZb, |5 / 6 * (W.trans 0 k - W.trans 1 k)| ≤ 5 / 3 := by
    calc ∑ k : Fin kZb, |5 / 6 * (W.trans 0 k - W.trans 1 k)|
        ≤ ∑ k : Fin kZb, 5 / 6 * (W.trans 0 k + W.trans 1 k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)]
          have h0 := W.nonneg 0 k
          have h1 := W.nonneg 1 k
          have : |W.trans 0 k - W.trans 1 k| ≤ W.trans 0 k + W.trans 1 k :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
      _ = 5 / 3 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, W.sum_one, W.sum_one]; norm_num
  rw [hreorg]
  have h1 := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin kZb))) => hslice k)
  have h2 : ∑ k : Fin kZb, ((W.trans 0 k + W.trans 1 k) / 2 + W.trans 2 k -
        |5 / 6 * (W.trans 0 k - W.trans 1 k)|) / 18 =
      (∑ k : Fin kZb, ((W.trans 0 k + W.trans 1 k) / 2 + W.trans 2 k) -
        ∑ k : Fin kZb, |5 / 6 * (W.trans 0 k - W.trans 1 k)|) / 18 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
  linarith

/-- Every processing `Z → Z̄` of the PGR source leaves `I(X; Y | Z̄) ≥ 1/(5832 ln 2)`. -/
theorem ivsk_cmi_bound {kZb : ℕ} (W : DMC (Fin 3) (Fin kZb))
    (Q : ProbDist (Fin 2 × Fin 2 × Fin kZb))
    (hQ : ∀ x y k, Q.pmf (x, y, k) = ∑ z, ivskP.pmf (x, y, z) * W.trans z k) :
    1 / (5832 * Real.log 2) ≤ condMutualInfo Q := by
  rw [condMutualInfo_eq_klDivergence]
  have hp := pinsker_inequality Q (condIndepDist Q) (absCont_condIndepDist Q)
  have htv := ivsk_tv_bound W Q hQ
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : (1 / 108 : ℝ) ^ 2 ≤ (tvDistance Q (condIndepDist Q)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) htv 2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- A one-output channel, used only to show that the infimum is over a nonempty set. -/
def ivskConstChannel : DMC (Fin 3) (Fin 1) where
  trans _ _ := 1
  nonneg _ _ := zero_le_one
  sum_one _ := by simp

/-- **Positive intrinsic information** for the PGR source:
    `I(X; Y ↓ Z) ≥ 1/(5832 ln 2) > 0`. -/
theorem ivsk_intrinsicInfo_ge : 1 / (5832 * Real.log 2) ≤ intrinsicInfo ivskP := by
  unfold intrinsicInfo
  apply le_csInf
  · exact ⟨_, 1, ivskConstChannel, rfl⟩
  · rintro r ⟨kZb, W, hr⟩
    dsimp only at hr
    rw [hr]
    exact ivsk_cmi_bound W _ (fun x y k => rfl)

theorem ivsk_intrinsicInfo_pos : 0 < intrinsicInfo ivskP :=
  lt_of_lt_of_le (by have := Real.log_pos one_lt_two; positivity) ivsk_intrinsicInfo_ge

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Module `Convex` -/

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open InfoTheory InfoTheory.Bridge

/-- `φ` in nats. -/
noncomputable def ivskPhiNat (q : ℝ) : ℝ :=
  Real.binEntropy (1 / 5 + 3 / 5 * q) - 1 / 2 * Real.binEntropy q

lemma ivsk_curv_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ 3 / 5 * (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) -
      1 / 2 * (-1 / (1 - q) - 1 / q) := by
  set r := 1 / 5 + 3 / 5 * q with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : 0 < 1 - r := by rw [hr]; linarith
  have hq1' : 0 < 1 - q := by linarith
  have e1 : 3 / 5 * (-(3 / 5) / (1 - r) - 3 / 5 / r) = -(9 / 25) / ((1 - r) * r) := by
    field_simp; ring
  have e2 : 1 / 2 * (-1 / (1 - q) - 1 / q) = -(1 / 2) / ((1 - q) * q) := by
    field_simp; ring
  rw [e1, e2]
  have key : 9 / 25 / ((1 - r) * r) ≤ 1 / 2 / ((1 - q) * q) := by
    rw [div_le_div_iff₀ (mul_pos hr1 hr0) (mul_pos hq1' hq0)]
    have : (1 - r) * r = 4 / 25 + 9 / 25 * (q * (1 - q)) := by rw [hr]; ring
    rw [this]
    nlinarith [sq_nonneg (q - 1 / 2), mul_pos hq0 hq1']
  have h3 : -(9 / 25) / ((1 - r) * r) = -(9 / 25 / ((1 - r) * r)) := by ring
  have h4 : -(1 / 2) / ((1 - q) * q) = -(1 / 2 / ((1 - q) * q)) := by ring
  rw [h3, h4]
  linarith

theorem ivskPhiNat_convexOn : ConvexOn ℝ (Set.Icc 0 1) ivskPhiNat := by
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun q => 3 / 5 * (Real.log (1 - (1 / 5 + 3 / 5 * q)) - Real.log (1 / 5 + 3 / 5 * q)) -
      1 / 2 * (Real.log (1 - q) - Real.log q))
    (f'' := fun q => 3 / 5 * (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) -
      1 / 2 * (-1 / (1 - q) - 1 / q)) ?_ ?_ ?_ ?_
  · exact Continuous.continuousOn (by unfold ivskPhiNat; fun_prop)
  · intro q hq
    rw [hint] at hq ⊢
    obtain ⟨hq0, hq1⟩ := hq
    have hr0 : (1 / 5 + 3 / 5 * q : ℝ) ≠ 0 := by linarith
    have hr1 : (1 / 5 + 3 / 5 * q : ℝ) ≠ 1 := by linarith
    have ha : HasDerivAt (fun q : ℝ => 1 / 5 + 3 / 5 * q) (3 / 5) q := by
      simpa using ((hasDerivAt_id q).const_mul (3 / 5 : ℝ)).const_add (1 / 5 : ℝ)
    have h1 := (Real.hasDerivAt_binEntropy hr0 hr1).comp q ha
    have h2 := (Real.hasDerivAt_binEntropy hq0.ne' hq1.ne).const_mul (1 / 2 : ℝ)
    have h3 : HasDerivAt ivskPhiNat
        ((Real.log (1 - (1 / 5 + 3 / 5 * q)) - Real.log (1 / 5 + 3 / 5 * q)) * (3 / 5) -
          1 / 2 * (Real.log (1 - q) - Real.log q)) q := h1.sub h2
    exact (h3.congr_deriv (by ring)).hasDerivWithinAt
  · intro q hq
    rw [hint] at hq ⊢
    obtain ⟨hq0, hq1⟩ := hq
    have hr0 : (1 / 5 + 3 / 5 * q : ℝ) ≠ 0 := by linarith
    have hr1 : (1 - (1 / 5 + 3 / 5 * q) : ℝ) ≠ 0 := by linarith
    have ha : HasDerivAt (fun q : ℝ => 1 / 5 + 3 / 5 * q) (3 / 5) q := by
      simpa using ((hasDerivAt_id q).const_mul (3 / 5 : ℝ)).const_add (1 / 5 : ℝ)
    have hb : HasDerivAt (fun q : ℝ => 1 - (1 / 5 + 3 / 5 * q)) (-(3 / 5)) q := by
      simpa using ha.const_sub 1
    have hc : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by
      simpa using (hasDerivAt_id q).const_sub 1
    have d1 := (hb.log hr1).sub (ha.log hr0)
    have d2 := (hc.log (by linarith : (1 - q : ℝ) ≠ 0)).sub ((hasDerivAt_id' q).log hq0.ne')
    have d3 : HasDerivAt (fun q => 3 / 5 * (Real.log (1 - (1 / 5 + 3 / 5 * q)) -
          Real.log (1 / 5 + 3 / 5 * q)) - 1 / 2 * (Real.log (1 - q) - Real.log q))
        (3 / 5 * (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) -
          1 / 2 * (-1 / (1 - q) - 1 / q)) q :=
      (d1.const_mul (3 / 5 : ℝ)).sub (d2.const_mul (1 / 2 : ℝ))
    exact d3.hasDerivWithinAt
  · intro q hq
    rw [hint] at hq
    exact ivsk_curv_nonneg hq.1 hq.2

/-- `φ` in bits. -/
noncomputable def ivskPhi (q : ℝ) : ℝ := binaryEntropy (1 / 5 + 3 / 5 * q) - 1 / 2 * binaryEntropy q

theorem ivskPhi_convexOn : ConvexOn ℝ (Set.Icc 0 1) ivskPhi := by
  have hl : 0 ≤ 1 / Real.log 2 := by have := Real.log_pos one_lt_two; positivity
  refine (ivskPhiNat_convexOn.smul hl).congr ?_
  intro q hq
  obtain ⟨hq0, hq1⟩ := hq
  simp only [ivskPhi, ivskPhiNat, smul_eq_mul]
  rw [Known.binaryEntropy_eq_binEntropy (by linarith) (by linarith),
    Known.binaryEntropy_eq_binEntropy hq0 hq1]
  ring

/-- The perspective `Φ(x, y) = ψ(⅘x + ⅕y, ⅕x + ⅘y) − ½ ψ(x, y)` of `φ`, where
    `ψ(x, y) = negPLogP x + negPLogP y − negPLogP (x + y)`. -/
noncomputable def ivskBigPhi (x y : ℝ) : ℝ :=
  negPLogP (4 / 5 * x + 1 / 5 * y) + negPLogP (1 / 5 * x + 4 / 5 * y) - negPLogP (x + y) -
    1 / 2 * (negPLogP x + negPLogP y - negPLogP (x + y))

lemma ivsk_psi_homog {s q : ℝ} (hs : 0 ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    negPLogP (s * q) + negPLogP (s * (1 - q)) - negPLogP s = s * binaryEntropy q := by
  rw [ivsk_negPLogP_mul hs hq0, ivsk_negPLogP_mul hs (by linarith), binaryEntropy]
  ring

lemma ivsk_bigPhi_homog {s q : ℝ} (hs : 0 ≤ s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ivskBigPhi (s * q) (s * (1 - q)) = s * ivskPhi q := by
  have e1 : 4 / 5 * (s * q) + 1 / 5 * (s * (1 - q)) = s * (1 / 5 + 3 / 5 * q) := by ring
  have e2 : 1 / 5 * (s * q) + 4 / 5 * (s * (1 - q)) = s * (1 - (1 / 5 + 3 / 5 * q)) := by ring
  have e3 : s * q + s * (1 - q) = s := by ring
  have hJ := ivsk_psi_homog hs (q := 1 / 5 + 3 / 5 * q) (by linarith) (by linarith)
  have hL := ivsk_psi_homog hs hq0 hq1
  unfold ivskBigPhi ivskPhi
  rw [e1, e2, e3]
  linarith

lemma ivsk_bigPhi_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x + y) :
    ivskBigPhi x y = (x + y) * ivskPhi (x / (x + y)) := by
  have h1 : (x + y) * (x / (x + y)) = x := by field_simp
  have h2 : (x + y) * (1 - x / (x + y)) = y := by field_simp; ring
  have h := ivsk_bigPhi_homog hs.le (q := x / (x + y)) (by positivity)
    (by rw [div_le_one hs]; linarith)
  rw [h1, h2] at h
  exact h

lemma ivsk_bigPhi_zero : ivskBigPhi 0 0 = 0 := by simp [ivskBigPhi, negPLogP]

/-- Two-point subadditivity of the perspective of a convex function. -/
lemma ivsk_bigPhi_add {xa ya xb yb : ℝ} (hxa : 0 ≤ xa) (hya : 0 ≤ ya) (hxb : 0 ≤ xb)
    (hyb : 0 ≤ yb) :
    ivskBigPhi (xa + xb) (ya + yb) ≤ ivskBigPhi xa ya + ivskBigPhi xb yb := by
  rcases (add_nonneg hxa hya).eq_or_lt with ha | ha
  · have : xa = 0 := by linarith
    have : ya = 0 := by linarith
    subst xa ya
    simp [ivsk_bigPhi_zero]
  rcases (add_nonneg hxb hyb).eq_or_lt with hb | hb
  · have : xb = 0 := by linarith
    have : yb = 0 := by linarith
    subst xb yb
    simp [ivsk_bigPhi_zero]
  set sa := xa + ya with hsa
  set sb := xb + yb with hsb
  have hS : 0 < sa + sb := by linarith
  have hsum : xa + xb + (ya + yb) = sa + sb := by rw [hsa, hsb]; ring
  rw [ivsk_bigPhi_eq hxa hya ha, ivsk_bigPhi_eq hxb hyb hb,
    ivsk_bigPhi_eq (add_nonneg hxa hxb) (add_nonneg hya hyb) (by linarith), hsum]
  have hqa : xa / sa ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hxa ha.le, by rw [div_le_one ha]; linarith⟩
  have hqb : xb / sb ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hxb hb.le, by rw [div_le_one hb]; linarith⟩
  have hla : (0 : ℝ) ≤ sa / (sa + sb) := div_nonneg ha.le hS.le
  have hlb : (0 : ℝ) ≤ sb / (sa + sb) := div_nonneg hb.le hS.le
  have hlab : sa / (sa + sb) + sb / (sa + sb) = 1 := by rw [← add_div, div_self hS.ne']
  have hconv := ivskPhi_convexOn.2 hqa hqb hla hlb hlab
  have hsa0 : sa ≠ 0 := ha.ne'
  have hsb0 : sb ≠ 0 := hb.ne'
  have hS0 : sa + sb ≠ 0 := hS.ne'
  have hmix : (sa / (sa + sb)) • (xa / sa) + (sb / (sa + sb)) • (xb / sb) =
      (xa + xb) / (sa + sb) := by
    simp only [smul_eq_mul]; field_simp
  rw [hmix] at hconv
  simp only [smul_eq_mul] at hconv
  have e : ∀ t, (sa + sb) * (t / (sa + sb)) = t := fun t => by field_simp
  calc (sa + sb) * ivskPhi ((xa + xb) / (sa + sb))
      ≤ (sa + sb) * (sa / (sa + sb) * ivskPhi (xa / sa) + sb / (sa + sb) * ivskPhi (xb / sb)) :=
        mul_le_mul_of_nonneg_left hconv hS.le
    _ = sa * ivskPhi (xa / sa) + sb * ivskPhi (xb / sb) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, e, e]

lemma ivsk_bigPhi_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) :
    ivskBigPhi (∑ i ∈ s, x i) (∑ i ∈ s, y i) ≤ ∑ i ∈ s, ivskBigPhi (x i) (y i) := by
  classical
  refine Finset.induction_on s (by simp [ivsk_bigPhi_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
  calc _ ≤ ivskBigPhi (x a) (y a) + ivskBigPhi (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
        ivsk_bigPhi_add (hx a) (hy a) (Finset.sum_nonneg fun i _ => hx i)
          (Finset.sum_nonneg fun i _ => hy i)
    _ ≤ _ := by linarith

/-- **BEC(1/2) is less noisy than BSC(1/5)**, in column form: for nonnegative columns
    `v₀ = P(·, L = 0)` and `v₁ = P(·, L = 1)`, `H(U | Z) ≤ H(U | J)`. -/
theorem ivsk_bec_bsc {K : Type*} [Fintype K] (v0 v1 : K → ℝ) (h0 : ∀ k, 0 ≤ v0 k)
    (h1 : ∀ k, 0 ≤ v1 k) :
    1 / 2 * (colEnt v0 + colEnt v1 + colEnt (fun k => v0 k + v1 k)) ≤
      colEnt (fun k => 4 / 5 * v0 k + 1 / 5 * v1 k) +
        colEnt (fun k => 1 / 5 * v0 k + 4 / 5 * v1 k) := by
  have hsub := ivsk_bigPhi_sum Finset.univ v0 v1 h0 h1
  have e1 : ∑ k, (4 / 5 * v0 k + 1 / 5 * v1 k) = 4 / 5 * ∑ k, v0 k + 1 / 5 * ∑ k, v1 k := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have e2 : ∑ k, (1 / 5 * v0 k + 4 / 5 * v1 k) = 1 / 5 * ∑ k, v0 k + 4 / 5 * ∑ k, v1 k := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have e3 : ∑ k, (v0 k + v1 k) = ∑ k, v0 k + ∑ k, v1 k := Finset.sum_add_distrib
  unfold colEnt
  rw [e1, e2, e3]
  unfold ivskBigPhi at hsub
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsub
  linarith

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Module `LessNoisy` -/

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open InfoTheory InfoTheory.Bridge

theorem ivsk_less_noisy {K : Type*} [Fintype K] (P : K → Fin 2 × Fin 2 → ℝ)
    (hP : ∀ k s, 0 ≤ P k s) :
    ∑ a : Fin 3, colEnt (fun k => ∑ s, P k s * ivskWZ.trans s a) ≤
      ∑ a : Fin 3, colEnt (fun k => ∑ s, P k s * ivskWJ.trans s a) := by
  have hv0 : ∀ k, 0 ≤ ∑ s, P k s * (1 - ivskPL s) := fun k =>
    Finset.sum_nonneg fun s _ => mul_nonneg (hP k s) (by linarith [ivskPL_le_one s])
  have hv1 : ∀ k, 0 ≤ ∑ s, P k s * ivskPL s := fun k =>
    Finset.sum_nonneg fun s _ => mul_nonneg (hP k s) (ivskPL_nonneg s)
  have hv01 : ∀ k, 0 ≤ ∑ s, P k s * (1 - ivskPL s) + ∑ s, P k s * ivskPL s :=
    fun k => add_nonneg (hv0 k) (hv1 k)
  have z0 : ∀ k, ∑ s, P k s * ivskWZ.trans s 0 = 1 / 2 * ∑ s, P k s * (1 - ivskPL s) :=
    fun k => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [ivskWZ]; ring
  have z1 : ∀ k, ∑ s, P k s * ivskWZ.trans s 1 = 1 / 2 * ∑ s, P k s * ivskPL s :=
    fun k => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [ivskWZ]; ring
  have z2 : ∀ k, ∑ s, P k s * ivskWZ.trans s 2 =
      1 / 2 * (∑ s, P k s * (1 - ivskPL s) + ∑ s, P k s * ivskPL s) := fun k => by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [ivskWZ]; ring
  have j0 : ∀ k, ∑ s, P k s * ivskWJ.trans s 0 =
      4 / 5 * ∑ s, P k s * (1 - ivskPL s) + 1 / 5 * ∑ s, P k s * ivskPL s := fun k => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [ivskWJ]; ring
  have j1 : ∀ k, ∑ s, P k s * ivskWJ.trans s 1 =
      1 / 5 * ∑ s, P k s * (1 - ivskPL s) + 4 / 5 * ∑ s, P k s * ivskPL s := fun k => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [ivskWJ]; ring
  have j2 : ∀ k : K, ∑ s, P k s * ivskWJ.trans s 2 = 0 := fun k => by
    simp [ivskWJ]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, colEnt_congr z0, colEnt_congr z1, colEnt_congr z2,
    colEnt_congr j0, colEnt_congr j1, colEnt_congr j2, colEnt_zero,
    colEnt_smul (by norm_num) _ hv0, colEnt_smul (by norm_num) _ hv1,
    colEnt_smul (by norm_num) _ hv01]
  have := ivsk_bec_bsc _ _ hv0 hv1
  linarith

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Module `Hybrid` -/

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open InfoTheory InfoTheory.Bridge

section Hybrid

open Classical

variable {Ω S O K F : Type*} [Fintype Ω] [Fintype S] [Fintype O] [Fintype K] [Fintype F]

/-- The world law with coordinate `i` observed through `W (c i)`. -/
noncomputable def ivskWorld {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S)
    (W : Bool → DMC S O) (c : Fin n → Bool) : ProbDist (Ω × (Fin n → O)) where
  pmf p := μ.pmf p.1 * ∏ i, (W (c i)).trans (src p.1 i) (p.2 i)
  nonneg p := mul_nonneg (μ.nonneg _) (Finset.prod_nonneg fun i _ => (W _).nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc ∑ ω, ∑ o : Fin n → O, μ.pmf ω * ∏ i, (W (c i)).trans (src ω i) (o i)
        = ∑ ω, μ.pmf ω * 1 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum, ivsk_sum_prod_trans (fun i => W (c i)) (src ω)]
      _ = 1 := by simp [μ.sum_one]

/-- Summing out the observations leaves the world law. -/
lemma ivskWorld_sum_fst {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (c : Fin n → Bool) (g : Ω → ℝ) :
    ∑ p, g p.1 * (ivskWorld μ src W c).pmf p = ∑ ω, g ω * μ.pmf ω := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  show ∑ o : Fin n → O, g ω * (μ.pmf ω * ∏ i, (W (c i)).trans (src ω i) (o i)) = _
  rw [← Finset.mul_sum, ← Finset.mul_sum, ivsk_sum_prod_trans (fun i => W (c i)) (src ω),
    mul_one]

/-- `H(κ | O, φ)` under `ivskWorld`. -/
noncomputable def ivskHC {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F) (c : Fin n → Bool) : ℝ :=
  condEntropy ((ivskWorld μ src W c).map (fun p => (κ p.1, (p.2, φ p.1))))

/-- pmf of `(u, O, v)` under `ivskWorld`. -/
lemma ivskWorld_map_pmf {A B : Type*} [Fintype A] [Fintype B] {n : ℕ} (μ : ProbDist Ω)
    (src : Ω → Fin n → S) (W : Bool → DMC S O) (c : Fin n → Bool) (u : Ω → A) (v : Ω → B)
    (a : A) (o : Fin n → O) (b : B) :
    ((ivskWorld μ src W c).map (fun p => (u p.1, (p.2, v p.1)))).pmf (a, (o, b)) =
      ∑ ω, if u ω = a ∧ v ω = b then μ.pmf ω * ∏ i, (W (c i)).trans (src ω i) (o i) else 0 := by
  rw [ivsk_map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single o]
  · by_cases h : u ω = a ∧ v ω = b
    · rw [if_pos (by simp [h.1, h.2]), if_pos h]; rfl
    · rw [if_neg (by simpa using h), if_neg h]
  · intro o' _ h
    exact if_neg (by simp [h])
  · intro h; exact absurd (Finset.mem_univ o) h

/-- The column of `(κ, O, φ)` at `(o, f)`. -/
noncomputable def ivskCol {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F) (c : Fin n → Bool) (o : Fin n → O) (f : F) (k : K) : ℝ :=
  ∑ ω, if κ ω = k ∧ φ ω = f then μ.pmf ω * ∏ i, (W (c i)).trans (src ω i) (o i) else 0

lemma ivskHC_eq {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F) (c : Fin n → Bool) :
    ivskHC μ src W κ φ c = ∑ o, ∑ f, colEnt (ivskCol μ src W κ φ c o f) := by
  unfold ivskHC
  rw [ivsk_condEntropy_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun f _ => colEnt_congr fun k => ?_
  rw [ivskWorld_map_pmf]
  rfl

lemma ivsk_sum_fiber {S' : Type*} [Fintype S'] (p : Ω → Prop) [DecidablePred p] (g : Ω → S')
    (X : Ω → ℝ) (w : S' → ℝ) :
    ∑ s, (∑ ω, if p ω ∧ g ω = s then X ω else 0) * w s = ∑ ω, if p ω then X ω * w (g ω) else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : p ω
  · rw [if_pos hp, Finset.sum_eq_single (g ω)]
    · rw [if_pos ⟨hp, rfl⟩]
    · intro s _ hs
      rw [if_neg (fun h => hs h.2.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hp]
    exact Finset.sum_eq_zero fun s _ => by rw [if_neg (fun h => hp h.1), zero_mul]

/-- The unnormalized column `P(k, s)` seen by coordinate `i` once the other coordinates
    (`o'`) and the public value (`f`) are fixed. -/
noncomputable def ivskPf {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F) (c : Fin (m + 1) → Bool) (i : Fin (m + 1))
    (o' : Fin m → O) (f : F) (k : K) (s : S) : ℝ :=
  ∑ ω, if (κ ω = k ∧ φ ω = f) ∧ src ω i = s then
    μ.pmf ω * ∏ j : Fin m, (W (c (i.succAbove j))).trans (src ω (i.succAbove j)) (o' j) else 0

lemma ivskPf_nonneg {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F) (c : Fin (m + 1) → Bool) (i : Fin (m + 1))
    (o' : Fin m → O) (f : F) (k : K) (s : S) : 0 ≤ ivskPf μ src W κ φ c i o' f k s :=
  Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact mul_nonneg (μ.nonneg _) (Finset.prod_nonneg fun j _ => (W _).nonneg _ _)
    · exact le_rfl

lemma ivskCol_insertNth {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F) (c : Fin (m + 1) → Bool) (i : Fin (m + 1))
    (a : O) (o' : Fin m → O) (f : F) :
    ivskCol μ src W κ φ c (Fin.insertNth i a o') f =
      fun k => ∑ s, ivskPf μ src W κ φ c i o' f k s * (W (c i)).trans s a := by
  funext k
  unfold ivskCol ivskPf
  rw [ivsk_sum_fiber (fun ω => κ ω = k ∧ φ ω = f) (fun ω => src ω i)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : κ ω = k ∧ φ ω = f
  · rw [if_pos h, if_pos h, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  · rw [if_neg h, if_neg h]

/-- One hybrid step: switching coordinate `i` from `W false` to `W true` can only lower
    `H(κ | O, φ)`. -/
theorem ivskHC_step {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F)
    (hLN : ∀ P : K → S → ℝ, (∀ k s, 0 ≤ P k s) →
      ∑ a, colEnt (fun k => ∑ s, P k s * (W true).trans s a) ≤
        ∑ a, colEnt (fun k => ∑ s, P k s * (W false).trans s a))
    (c c' : Fin (m + 1) → Bool) (i : Fin (m + 1)) (hc : c i = false) (hc' : c' i = true)
    (hcc : ∀ j, j ≠ i → c j = c' j) :
    ivskHC μ src W κ φ c' ≤ ivskHC μ src W κ φ c := by
  rw [ivskHC_eq, ivskHC_eq, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset _))
    (t := (Finset.univ : Finset F))]
  refine Finset.sum_le_sum fun f _ => ?_
  have hre : ∀ g : (Fin (m + 1) → O) → ℝ,
      ∑ o, g o = ∑ o' : Fin m → O, ∑ a : O, g (Fin.insertNth i a o') := by
    intro g
    rw [← (Fin.insertNthEquiv (fun _ => O) i).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hre, hre]
  refine Finset.sum_le_sum fun o' _ => ?_
  have hPf : ∀ k s, ivskPf μ src W κ φ c' i o' f k s = ivskPf μ src W κ φ c i o' f k s := by
    intro k s
    unfold ivskPf
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ∀ j : Fin m, c' (i.succAbove j) = c (i.succAbove j) :=
      fun j => (hcc _ (Fin.succAbove_ne i j)).symm
    simp only [this]
  simp only [ivskCol_insertNth, hPf, hc, hc']
  exact hLN _ (ivskPf_nonneg μ src W κ φ c i o' f)

/-- **Hybrid tensorization.** All-`true` observations leave at most the conditional entropy
    left by all-`false` observations. -/
theorem ivskHC_mono {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F)
    (hLN : ∀ P : K → S → ℝ, (∀ k s, 0 ≤ P k s) →
      ∑ a, colEnt (fun k => ∑ s, P k s * (W true).trans s a) ≤
        ∑ a, colEnt (fun k => ∑ s, P k s * (W false).trans s a)) :
    ivskHC μ src W κ φ (fun _ => true) ≤ ivskHC μ src W κ φ (fun _ => false) := by
  cases n with
  | zero =>
    have : (fun _ : Fin 0 => true) = (fun _ => false) := funext fun i => Fin.elim0 i
    rw [this]
  | succ m =>
    let cc : ℕ → Fin (m + 1) → Bool := fun k j => decide (j.val < k)
    have hall : ∀ k, ivskHC μ src W κ φ (cc k) ≤ ivskHC μ src W κ φ (cc 0) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine le_trans ?_ ih
        by_cases hk : k < m + 1
        · refine ivskHC_step μ src W κ φ hLN (cc k) (cc (k + 1)) ⟨k, hk⟩ ?_ ?_ ?_
          · simp [cc]
          · simp [cc]
          · intro j hj
            have : j.val ≠ k := fun h => hj (Fin.ext h)
            show decide (j.val < k) = decide (j.val < k + 1)
            rw [decide_eq_decide]
            constructor <;> intro <;> omega
        · have : cc (k + 1) = cc k := by
            funext j
            have := j.isLt
            show decide (j.val < k + 1) = decide (j.val < k)
            rw [decide_eq_decide]
            constructor <;> intro <;> omega
          rw [this]
    have h1 : cc (m + 1) = fun _ => true := by funext j; exact decide_eq_true j.isLt
    have h0 : cc 0 = fun _ => false := by funext j; exact decide_eq_false (Nat.not_lt_zero _)
    have := hall (m + 1)
    rwa [h1, h0] at this

end Hybrid

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Module `Rectangle` -/

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open InfoTheory InfoTheory.Bridge

theorem ivsk_transcript_rect {α β : Type*} {kRA kRB kM : ℕ}
    (aliceMsg : (t : ℕ) → α → Fin kRA → (Fin t → Fin kM) → Fin kM)
    (bobMsg : (t : ℕ) → β → Fin kRB → (Fin t → Fin kM) → Fin kM) :
    ∀ (t : ℕ) (f : Fin t → Fin kM), ∃ (A : α → Fin kRA → Prop) (B : β → Fin kRB → Prop),
      ∀ x y ra rb, publicDiscussionTranscript aliceMsg bobMsg x y ra rb t = f ↔
        A x ra ∧ B y rb := by
  intro t
  induction t with
  | zero =>
    intro f
    exact ⟨fun _ _ => True, fun _ _ => True, fun x y ra rb =>
      ⟨fun _ => ⟨trivial, trivial⟩, fun _ => funext fun i => Fin.elim0 i⟩⟩
  | succ t ih =>
    intro f
    let f' : Fin t → Fin kM := fun i => f (Fin.castSucc i)
    obtain ⟨A, B, hAB⟩ := ih f'
    refine ⟨fun x ra => A x ra ∧ (t % 2 = 0 → aliceMsg t x ra f' = f (Fin.last t)),
      fun y rb => B y rb ∧ (¬ t % 2 = 0 → bobMsg t y rb f' = f (Fin.last t)), ?_⟩
    intro x y ra rb
    set prev := publicDiscussionTranscript aliceMsg bobMsg x y ra rb t with hprev_def
    have hunfold : publicDiscussionTranscript aliceMsg bobMsg x y ra rb (t + 1) =
        fun i => if h : i.1 < t then prev ⟨i.1, h⟩ else
          (if t % 2 = 0 then aliceMsg t x ra prev else bobMsg t y rb prev) := rfl
    have hstep : publicDiscussionTranscript aliceMsg bobMsg x y ra rb (t + 1) = f ↔
        prev = f' ∧
          (if t % 2 = 0 then aliceMsg t x ra f' else bobMsg t y rb f') = f (Fin.last t) := by
      rw [hunfold]
      constructor
      · intro h
        have hp : prev = f' := by
          funext i
          have := congrFun h (Fin.castSucc i)
          show prev i = f (Fin.castSucc i)
          simpa using this
        refine ⟨hp, ?_⟩
        have := congrFun h (Fin.last t)
        simp only [Fin.val_last, lt_irrefl, dite_false] at this
        rw [← hp]
        exact this
      · rintro ⟨hp, hnext⟩
        funext i
        by_cases hi : i.1 < t
        · rw [dif_pos hi, hp]
          exact congrArg f (Fin.ext rfl)
        · rw [dif_neg hi, hp, hnext]
          congr 1
          exact Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    rw [hstep, hAB]
    by_cases ht : t % 2 = 0
    · simp only [ht, if_true, not_true_eq_false, false_implies, and_true, true_implies]
      tauto
    · simp only [ht, if_false, false_implies, and_true, not_false_eq_true, true_implies]
      tauto

/-- Product-form columns: `Σ_{k'} colEnt (a · b k') = colEnt (a · Σ_{k'} b k')`. -/
theorem ivsk_colEnt_product {K K' : Type*} [Fintype K] [Fintype K'] (a : K → ℝ) (b : K' → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k', 0 ≤ b k') :
    ∑ k', colEnt (fun k => a k * b k') = colEnt (fun k => ∑ k', a k * b k') := by
  have h1 : ∀ k', colEnt (fun k => a k * b k') = b k' * colEnt a := fun k' => by
    rw [← colEnt_smul (hb k') a ha]
    exact colEnt_congr fun k => mul_comm _ _
  simp only [h1]
  rw [← Finset.sum_mul, ← colEnt_smul (Finset.sum_nonneg fun k' _ => hb k') a ha]
  exact colEnt_congr fun k => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Module `ZeroRate` -/

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

open InfoTheory InfoTheory.Bridge

/-! ### Generic pmf bookkeeping -/

section Generic

variable {α K C : Type*} [Fintype α] [Fintype K] [Fintype C]

lemma ivsk_estErr_map [DecidableEq K] (P : ProbDist α) (u v : α → K) :
    estErrorProb (P.map (fun a => (u a, v a))) id =
      ∑ a, if v a ≠ u a then P.pmf a else 0 := by
  classical
  unfold estErrorProb
  simp only [ivsk_map_pmf]
  trans ∑ ab : K × K, ∑ a, if (u a, v a) = ab ∧ v a ≠ u a then P.pmf a else 0
  · refine Finset.sum_congr rfl fun ab _ => ?_
    split_ifs with hab
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; subst h1; exact h2 ⟨rfl, hab⟩
      · exfalso; exact h1 h2.1
      · rfl
    · symm
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h
      · exfalso; obtain ⟨h1, h2⟩ := h; subst h1; exact hab h2
      · rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (u a, v a)]
    · split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.2 h2
      · exact absurd ⟨rfl, h2⟩ h1
      · rfl
    · intro ab _ hne
      split_ifs with h
      · exact absurd h.1.symm hne
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

end Generic

section WorldGeneric

variable {Ω S O K K' F : Type*} [Fintype Ω] [Fintype S] [Fintype O] [Fintype K] [Fintype K']
  [Fintype F]

lemma ivskWorld_sum_ite {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (c : Fin n → Bool) (q : Ω → Prop) [DecidablePred q] :
    ∑ p, (if q p.1 then (ivskWorld μ src W c).pmf p else 0) =
      ∑ ω, if q ω then μ.pmf ω else 0 := by
  have h := ivskWorld_sum_fst μ src W c (fun ω => if q ω then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  exact h

/-- Marginalizing the second key out of the column. -/
lemma ivskCol_marg {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (κ' : Ω → K') (φ : Ω → F) (c : Fin n → Bool) (o : Fin n → O) (f : F) (k : K) :
    ivskCol μ src W κ φ c o f k =
      ∑ k', ((ivskWorld μ src W c).map
        (fun p => (κ p.1, (p.2, (φ p.1, κ' p.1))))).pmf (k, (o, (f, k'))) := by
  classical
  rw [Finset.sum_congr rfl fun k' _ =>
    ivskWorld_map_pmf μ src W c κ (fun ω => (φ ω, κ' ω)) k o (f, k')]
  unfold ivskCol
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (κ' ω)]
  · split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; refine ⟨h1.1, ?_⟩; simp [h1.2]
    · exfalso; apply h1; refine ⟨h2.1, ?_⟩
      have := h2.2; simp only [Prod.mk.injEq] at this; exact this.1
    · rfl
  · intro k'' _ hne
    split_ifs with h
    · exfalso; apply hne
      have := h.2; simp only [Prod.mk.injEq] at this; exact this.2.symm
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end WorldGeneric

/-! ### The protocol world -/

/-- i.i.d. law of `(Xⁿ, Yⁿ)`. -/
noncomputable def ivskIid (n : ℕ) : ProbDist (Fin n → Fin 2 × Fin 2) where
  pmf s := ∏ i, ivskPXY (s i)
  nonneg s := Finset.prod_nonneg fun i _ => ivskPXY_nonneg _
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => ivskPXY_sum

/-- `W true = W_Z`, `W false = W_J`. -/
noncomputable def ivskW : Bool → DMC (Fin 2 × Fin 2) (Fin 3) := fun b => cond b ivskWZ ivskWJ

/-- `(Fin n → X × Y × Z) × R_A × R_B ≃ ((Fin n → X × Y) × R_A × R_B) × (Fin n → Z)`. -/
def ivskSplit (n kRA kRB : ℕ) :
    (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB ≃
      ((Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) × (Fin n → Fin 3) where
  toFun w := ((fun i => ((w.1 i).1, (w.1 i).2.1), w.2.1, w.2.2), fun i => (w.1 i).2.2)
  invFun p := ((fun i => ((p.1.1 i).1, (p.1.1 i).2, p.2 i)), p.1.2.1, p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y)`. -/
def ivskPair (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) where
  toFun p := fun i => (p.1 i, p.2 i)
  invFun s := (fun i => (s i).1, fun i => (s i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A condition that splits into an `A`-part and a `B`-part, with product mass. -/
lemma ivsk_ite_rect {c PA PB : Prop} {ic : Decidable c} {ia : Decidable PA} {ib : Decidable PB}
    (hc : c ↔ PA ∧ PB) {X a b : ℝ} (hX : X = a * b) :
    (if c then X else 0) = (if PA then a else 0) * (if PB then b else 0) := by
  by_cases hA : PA <;> by_cases hB : PB <;> simp [hA, hB, hc, hX]

lemma ivsk_sum_rect {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → C → ℝ) (b : B → D → ℝ) :
    ∑ x : A, ∑ y : B, ∑ u : C, ∑ v : D, a x u * b y v =
      (∑ x, ∑ u, a x u) * (∑ y, ∑ v, b y v) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]

section Protocol

variable {n r kK kM kRA kRB : ℕ} (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB))
  (aliceMsg : (t : ℕ) → (Fin n → Fin 2) → Fin kRA → (Fin t → Fin kM) → Fin kM)
  (bobMsg : (t : ℕ) → (Fin n → Fin 2) → Fin kRB → (Fin t → Fin kM) → Fin kM)
  (keyA : (Fin n → Fin 2) → Fin kRA → (Fin r → Fin kM) → Fin kK)
  (keyB : (Fin n → Fin 2) → Fin kRB → (Fin r → Fin kM) → Fin kK)

/-- The world law `μ` of `(Xⁿ Yⁿ, R_A, R_B)`. -/
noncomputable def ivskMu : ProbDist ((Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) :=
  (ivskIid n).prod (Pa.prod Pb)

/-- The transcript as a function of the world. -/
def ivskTr (r : ℕ) (ω : (Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) : Fin r → Fin kM :=
  publicDiscussionTranscript aliceMsg bobMsg (fun i => (ω.1 i).1) (fun i => (ω.1 i).2)
    ω.2.1 ω.2.2 r

/-- Alice's key as a function of the world. -/
def ivskKA (ω : (Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) : Fin kK :=
  keyA (fun i => (ω.1 i).1) ω.2.1 (ivskTr aliceMsg bobMsg r ω)

/-- Bob's key as a function of the world. -/
def ivskKB (ω : (Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) : Fin kK :=
  keyB (fun i => (ω.1 i).2) ω.2.2 (ivskTr aliceMsg bobMsg r ω)

/-- Core's `fullDist` for the PGR source. -/
noncomputable def ivskFull (n kRA kRB : ℕ) (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB)) :
    ProbDist ((Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) :=
  (sourcePower ivskP n).prod (Pa.prod Pb)

/-- Core's `transOf`. -/
def ivskTrW (r : ℕ) (w : (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) : Fin r → Fin kM :=
  publicDiscussionTranscript aliceMsg bobMsg (fun i => (w.1 i).1) (fun i => (w.1 i).2.1)
    w.2.1 w.2.2 r

/-- Core's `kAOf`. -/
def ivskKAW (w : (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) : Fin kK :=
  keyA (fun i => (w.1 i).1) w.2.1 (ivskTrW aliceMsg bobMsg r w)

/-- Core's `kBOf`. -/
def ivskKBW (w : (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) : Fin kK :=
  keyB (fun i => (w.1 i).2.1) w.2.2 (ivskTrW aliceMsg bobMsg r w)

lemma ivskFull_pmf (w : (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) :
    (ivskFull n kRA kRB Pa Pb).pmf w =
      (ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => true)).pmf
        (ivskSplit n kRA kRB w) := by
  show (∏ i, ivskPXY ((w.1 i).1, (w.1 i).2.1) * ivskWZ.trans ((w.1 i).1, (w.1 i).2.1)
      (w.1 i).2.2) * (Pa.pmf w.2.1 * Pb.pmf w.2.2) =
    (∏ i, ivskPXY ((w.1 i).1, (w.1 i).2.1)) * (Pa.pmf w.2.1 * Pb.pmf w.2.2) *
      ∏ i, ivskWZ.trans ((w.1 i).1, (w.1 i).2.1) (w.1 i).2.2
  rw [Finset.prod_mul_distrib]
  ring

/-- **Transport.** The Core secrecy term is `H(κ_A | Zⁿ, T)` of the all-`Z` world. -/
lemma ivsk_transport_sec :
    condEntropy ((ivskFull n kRA kRB Pa Pb).map (fun w =>
      (ivskKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, ivskTrW aliceMsg bobMsg r w)))) =
    ivskHC (ivskMu Pa Pb) (fun ω => ω.1) ivskW (ivskKA aliceMsg bobMsg keyA)
      (ivskTr aliceMsg bobMsg r) (fun _ => true) := by
  unfold ivskHC
  exact ivsk_condEntropy_congr fun x =>
    ivsk_map_pmf_equiv (ivskSplit n kRA kRB) _ _ (ivskFull_pmf Pa Pb)
      (fun w => (ivskKAW aliceMsg bobMsg keyA w,
        (fun i => (w.1 i).2.2, ivskTrW aliceMsg bobMsg r w)))
      (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, ivskTr aliceMsg bobMsg r p.1)))
      (fun w => rfl) x

/-- **Transport** of the error probability. -/
lemma ivsk_transport_err :
    (∑ w, if ivskKAW aliceMsg bobMsg keyA w ≠ ivskKBW aliceMsg bobMsg keyB w then
      (ivskFull n kRA kRB Pa Pb).pmf w else 0) =
    ∑ ω, if ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω then
      (ivskMu Pa Pb).pmf ω else 0 := by
  refine Eq.trans ?_ (Eq.trans ((ivskSplit n kRA kRB).sum_comp (fun p =>
    if ivskKB aliceMsg bobMsg keyB p.1 ≠ ivskKA aliceMsg bobMsg keyA p.1 then
      (ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => true)).pmf p else 0))
    (ivskWorld_sum_ite (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => true)
      (fun ω => ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω)))
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : ivskKAW aliceMsg bobMsg keyA w = ivskKBW aliceMsg bobMsg keyB w
  · have h' : ¬ (ivskKAW aliceMsg bobMsg keyA w ≠ ivskKBW aliceMsg bobMsg keyB w) :=
      not_not.mpr h
    have h'' : ¬ (ivskKB aliceMsg bobMsg keyB (ivskSplit n kRA kRB w).1 ≠
        ivskKA aliceMsg bobMsg keyA (ivskSplit n kRA kRB w).1) := not_not.mpr h.symm
    rw [if_neg h', if_neg h'']
  · have h' : ivskKAW aliceMsg bobMsg keyA w ≠ ivskKBW aliceMsg bobMsg keyB w := h
    have h'' : ivskKB aliceMsg bobMsg keyB (ivskSplit n kRA kRB w).1 ≠
        ivskKA aliceMsg bobMsg keyA (ivskSplit n kRA kRB w).1 := fun hh => h hh.symm
    rw [if_pos h', if_pos h'', ivskFull_pmf Pa Pb w]

/-- **Exact factorization under the virtual eavesdropper.** Given `Jⁿ = o` and `T = f`, the
    joint mass of `(K_A, K_B)` is a product `g_A(k) g_B(k')`. -/
lemma ivsk_factor (o : Fin n → Fin 3) (f : Fin r → Fin kM) :
    ∃ gA gB : Fin kK → ℝ, (∀ k, 0 ≤ gA k) ∧ (∀ k', 0 ≤ gB k') ∧ ∀ k k',
      ((ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => false)).map
        (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, (ivskTr aliceMsg bobMsg r p.1,
          ivskKB aliceMsg bobMsg keyB p.1))))).pmf (k, (o, (f, k'))) = gA k * gB k' := by
  classical
  obtain ⟨A, B, hAB⟩ := ivsk_transcript_rect aliceMsg bobMsg r f
  refine ⟨fun k => ∑ x : Fin n → Fin 2, ∑ ra : Fin kRA,
      if A x ra ∧ keyA x ra f = k then (∏ i, ivskAlpha (x i) (o i)) * Pa.pmf ra else 0,
    fun k' => ∑ y : Fin n → Fin 2, ∑ rb : Fin kRB,
      if B y rb ∧ keyB y rb f = k' then (∏ i, ivskBeta (y i) (o i)) * Pb.pmf rb else 0,
    ?_, ?_, ?_⟩
  · intro k
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ra _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => ivskAlpha_nonneg _ _) (Pa.nonneg _)
    · exact le_rfl
  · intro k'
    refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun rb _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => ivskBeta_nonneg _ _) (Pb.nonneg _)
    · exact le_rfl
  · intro k k'
    refine Eq.trans (ivskWorld_map_pmf _ _ _ _ (ivskKA aliceMsg bobMsg keyA)
      (fun ω => (ivskTr aliceMsg bobMsg r ω, ivskKB aliceMsg bobMsg keyB ω)) k o (f, k')) ?_
    beta_reduce
    rw [← ivsk_sum_rect]
    simp only [Fintype.sum_prod_type]
    refine Eq.trans ((ivskPair n).sum_comp _).symm ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => ?_
    have hiff : (keyA x ra (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r) = k ∧
        (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r,
          keyB y rb (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r)) = (f, k')) ↔
        (A x ra ∧ keyA x ra f = k) ∧ (B y rb ∧ keyB y rb f = k') := by
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hab := (hAB x y ra rb).1 h2
        rw [h2] at h1 h3
        exact ⟨⟨hab.1, h1⟩, ⟨hab.2, h3⟩⟩
      · rintro ⟨⟨hA, h1⟩, ⟨hB, h3⟩⟩
        have h2 := (hAB x y ra rb).2 ⟨hA, hB⟩
        rw [h2]
        exact ⟨h1, rfl, h3⟩
    have hmass : (∏ i, ivskPXY (x i, y i)) * (Pa.pmf ra * Pb.pmf rb) *
        ∏ i, ivskWJ.trans (x i, y i) (o i) =
        ((∏ i, ivskAlpha (x i) (o i)) * Pa.pmf ra) * ((∏ i, ivskBeta (y i) (o i)) * Pb.pmf rb) := by
      have hr1 : ∀ i, ivskPXY (x i, y i) * ivskWJ.trans (x i, y i) (o i) =
          ivskAlpha (x i) (o i) * ivskBeta (y i) (o i) := fun i => ivsk_rank_one _ _
      calc (∏ i, ivskPXY (x i, y i)) * (Pa.pmf ra * Pb.pmf rb) *
            ∏ i, ivskWJ.trans (x i, y i) (o i)
          = (∏ i, (ivskPXY (x i, y i) * ivskWJ.trans (x i, y i) (o i))) *
              (Pa.pmf ra * Pb.pmf rb) := by rw [Finset.prod_mul_distrib]; ring
        _ = _ := by simp only [hr1, Finset.prod_mul_distrib]; ring
    exact ivsk_ite_rect hiff hmass

/-- **Conditional independence given `(Jⁿ, T)`:** `H(K_A | Jⁿ, T) = H(K_A | Jⁿ, T, K_B)`. -/
lemma ivsk_CI :
    ivskHC (ivskMu Pa Pb) (fun ω => ω.1) ivskW (ivskKA aliceMsg bobMsg keyA)
      (ivskTr aliceMsg bobMsg r) (fun _ => false) =
    condEntropy ((ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => false)).map
      (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, (ivskTr aliceMsg bobMsg r p.1,
        ivskKB aliceMsg bobMsg keyB p.1))))) := by
  rw [ivskHC_eq, ivsk_condEntropy_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  obtain ⟨gA, gB, hA, hB, hfac⟩ := ivsk_factor Pa Pb aliceMsg bobMsg keyA keyB o f
  have hL : ivskCol (ivskMu Pa Pb) (fun ω => ω.1) ivskW (ivskKA aliceMsg bobMsg keyA)
      (ivskTr aliceMsg bobMsg r) (fun _ => false) o f = fun k => ∑ k', gA k * gB k' := by
    funext k
    rw [ivskCol_marg _ _ _ _ (ivskKB aliceMsg bobMsg keyB)]
    exact Finset.sum_congr rfl fun k' _ => hfac k k'
  rw [hL]
  simp only [hfac]
  exact (ivsk_colEnt_product gA gB hA hB).symm

/-- **Conditioning and Fano:** `H(K_A | Jⁿ, T, K_B) ≤ H(K_A | K_B) ≤ 1 + P_e log₂ kK`. -/
lemma ivsk_fano (hkK : 0 < kK) :
    condEntropy ((ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => false)).map
      (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, (ivskTr aliceMsg bobMsg r p.1,
        ivskKB aliceMsg bobMsg keyB p.1))))) ≤
    1 + (∑ ω, if ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω then
      (ivskMu Pa Pb).pmf ω else 0) * log2 (kK : ℝ) := by
  set Wd := ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => false) with hWd
  have h1 := condEntropy_le_map_right (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1,
    (p.2, (ivskTr aliceMsg bobMsg r p.1, ivskKB aliceMsg bobMsg keyB p.1)))))
    (fun c => c.2.2)
  rw [map_comp_eq] at h1
  have h2 : Wd.map ((Prod.map id (fun c : (Fin n → Fin 3) × (Fin r → Fin kM) × Fin kK => c.2.2)) ∘
      (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, (ivskTr aliceMsg bobMsg r p.1,
        ivskKB aliceMsg bobMsg keyB p.1))))) =
      Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1)) := rfl
  rw [h2] at h1
  have : Nonempty (Fin kK) := ⟨⟨0, hkK⟩⟩
  have h3 := fano_inequality_card
    (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1))) id
  rw [Fintype.card_fin] at h3
  have e1 : estErrorProb
      (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1))) id =
      ∑ ω, if ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω then
        (ivskMu Pa Pb).pmf ω else 0 := by
    rw [ivsk_estErr_map]
    exact ivskWorld_sum_ite _ _ _ _
      (fun ω => ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω)
  have hpe0 := estErrorProb_nonneg
    (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1))) id
  have hpe1 := estErrorProb_le_one
    (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1))) id
  have hb := Known.binaryEntropy_le_one hpe0 hpe1
  rw [e1] at h3 hb
  linarith

/-- **The converse inequality** for one protocol of Core's `secretKeyCapacity`: error `≤ ε`
    and secrecy gap `≤ nε` force `log₂ kK ≤ nε + 1 + ε log₂ kK`. -/
theorem ivsk_converse (hkK : 0 < kK) (ε : ℝ)
    (herr : (∑ w, if ivskKAW aliceMsg bobMsg keyA w ≠ ivskKBW aliceMsg bobMsg keyB w then
      (ivskFull n kRA kRB Pa Pb).pmf w else 0) ≤ ε)
    (hsec : log2 (kK : ℝ) - condEntropy ((ivskFull n kRA kRB Pa Pb).map (fun w =>
      (ivskKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, ivskTrW aliceMsg bobMsg r w)))) ≤
      (n : ℝ) * ε) :
    log2 (kK : ℝ) ≤ (n : ℝ) * ε + 1 + ε * log2 (kK : ℝ) := by
  rw [ivsk_transport_sec] at hsec
  have hH := ivskHC_mono (ivskMu Pa Pb) (fun ω => ω.1) ivskW (ivskKA aliceMsg bobMsg keyA)
    (ivskTr aliceMsg bobMsg r) (fun P hP => ivsk_less_noisy P hP)
  rw [ivsk_CI Pa Pb aliceMsg bobMsg keyA keyB] at hH
  have hF := ivsk_fano Pa Pb aliceMsg bobMsg keyA keyB hkK
  rw [← ivsk_transport_err] at hF
  have hlog : 0 ≤ log2 (kK : ℝ) := by
    unfold log2
    have : (1 : ℝ) ≤ kK := by exact_mod_cast hkK
    exact div_nonneg (Real.log_nonneg this) (Real.log_pos one_lt_two).le
  have hpe := mul_le_mul_of_nonneg_right herr hlog
  linarith

end Protocol

/-- **Zero secret-key rate** for the PGR source: `S(X; Y ‖ Z) = 0`. -/
theorem ivsk_secretKeyCapacity_eq_zero : secretKeyCapacity ivskP = 0 := by
  refine le_antisymm ?_ (Real.sSup_nonneg fun _ hR => hR.1)
  refine Real.sSup_nonpos fun R hR => ?_
  by_contra hpos
  push_neg at hpos
  obtain ⟨_, hRall⟩ := hR
  set ε := min (R / 4) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hε2 : ε ≤ R / 4 := min_le_left _ _
  obtain ⟨N, hN⟩ := hRall ε hε0
  set n := max N (⌈8 / R⌉₊ + 1) with hn
  obtain ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, -, -, -, hrate,
    hrest⟩ := hN n (le_max_left _ _)
  have hconv := ivsk_converse Pa Pb aliceMsg bobMsg keyA keyB hkK ε hrest.1 hrest.2
  have hnge : ((⌈8 / R⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
  have hceil : 8 / R ≤ (⌈8 / R⌉₊ : ℝ) := Nat.le_ceil _
  push_cast at hnge
  have hn_pos : (0 : ℝ) < n := by
    have : 0 ≤ 8 / R := by positivity
    linarith
  have hnR : 8 < (n : ℝ) * R := by
    have h8 : 8 / R < (n : ℝ) := by linarith
    rw [div_lt_iff₀ hpos] at h8
    linarith
  have hL : (n : ℝ) * (R - ε) ≤ log2 (kK : ℝ) := by
    have := hrate
    rw [ge_iff_le, le_div_iff₀ hn_pos] at this
    linarith
  have hL0 : 0 ≤ log2 (kK : ℝ) := by
    have : 0 ≤ (n : ℝ) * (R - ε) := mul_nonneg hn_pos.le (by linarith)
    linarith
  have p1 : 0 ≤ (1 / 2 - ε) * log2 (kK : ℝ) := mul_nonneg (by linarith) hL0
  have p2 : 0 ≤ (R / 4 - ε) * (n : ℝ) := mul_nonneg (by linarith) hn_pos.le
  nlinarith

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap

namespace InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-- **Bipartite classical bound information exists**: the PGR source has
    `I(X; Y ↓ Z) > 0` and `S(X; Y ‖ Z) = 0`. -/
theorem proof : InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement :=
  ⟨2, 2, 3, ivskP, by norm_num, by norm_num, by norm_num, ivsk_intrinsicInfo_pos,
    ivsk_secretKeyCapacity_eq_zero⟩

end InfoTheory.Solutions.IntrinsicVsSecretKeyGap
