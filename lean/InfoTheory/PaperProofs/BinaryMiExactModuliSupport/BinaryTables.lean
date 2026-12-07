import InfoTheory.PaperProofs.BinaryMiExactModuliSupport.FiniteAlphabet
import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Sharpness

/-! Homogeneous binary mutual information and fixed-diagonal minimization. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MutualInformationSharpContinuity

namespace InfoTheory.PaperProofs.BinaryMiExactModuli

/-- The entropy summand in nats, extended by the real logarithm. -/
noncomputable def entropyNat (x : ℝ) : ℝ := -(x * Real.log x)

/-- The homogeneous binary mutual information in nats. -/
noncomputable def tableInfoNat (x a b y : ℝ) : ℝ :=
  entropyNat (x + a) + entropyNat (b + y) + entropyNat (x + b) + entropyNat (a + y) -
    entropyNat x - entropyNat a - entropyNat b - entropyNat y - entropyNat (x + a + b + y)

theorem entropyNat_eq {x : ℝ} (hx : 0 ≤ x) : entropyNat x = Real.log 2 * negPLogP x := by
  rcases eq_or_lt_of_le hx with rfl | hp
  · simp [entropyNat, nplp_zero]
  · rw [negPLogP, ite_eq_right hp.not_ge, log2, entropyNat]
    field_simp [Real.log_pos (show (1 : ℝ) < 2 by norm_num) |>.ne']

theorem tableInfoNat_eq {x a b y : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    tableInfoNat x a b y = Real.log 2 * J (tab2 x a b y) := by
  unfold tableInfoNat J columnEntropy Gu rows
  simp_rw [Fin.sum_univ_two]
  simp [tab2]
  rw [entropyNat_eq hx, entropyNat_eq ha, entropyNat_eq hb, entropyNat_eq hy,
    entropyNat_eq (add_nonneg hx ha), entropyNat_eq (add_nonneg hb hy),
    entropyNat_eq (add_nonneg hx hb), entropyNat_eq (add_nonneg ha hy),
    entropyNat_eq (add_nonneg (add_nonneg (add_nonneg hx ha) hb) hy)]
  rw [show x + a + b + y = (x + a) + (b + y) by ring]
  ring

theorem tab2_eta (R : Fin 2 × Fin 2 → ℝ) :
    tab2 (R (0, 0)) (R (0, 1)) (R (1, 0)) (R (1, 1)) = R := by
  funext a
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [tab2]

theorem tab2_smul (c x a b y : ℝ) :
    tab2 (c * x) (c * a) (c * b) (c * y) = fun i => c * tab2 x a b y i := by
  funext i
  unfold tab2
  split_ifs <;> rfl

theorem normalized_tab2 (x a b y : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hm : 0 < x + a + b + y) :
    ∃ P : ProbDist (Fin 2 × Fin 2),
      P.pmf = tab2 ((x + a + b + y)⁻¹ * x) ((x + a + b + y)⁻¹ * a)
        ((x + a + b + y)⁻¹ * b) ((x + a + b + y)⁻¹ * y) ∧
      tableInfoNat x a b y = Real.log 2 * ((x + a + b + y) * mutualInfo P) := by
  let m := x + a + b + y
  have hm' : 0 < m := hm
  have hprod (r : ℝ) (hr : 0 ≤ r) : 0 ≤ m⁻¹ * r := mul_nonneg (inv_nonneg.mpr hm'.le) hr
  have hsum : m⁻¹ * x + m⁻¹ * a + m⁻¹ * b + m⁻¹ * y = 1 := by
    dsimp [m]
    field_simp [hm.ne']
  let P := tabDist _ _ _ _ (hprod _ hx) (hprod _ ha) (hprod _ hb) (hprod _ hy) hsum
  refine ⟨P, rfl, ?_⟩
  rw [tableInfoNat_eq hx ha hb hy, mi_eq_block]
  change _ = _ * (m * J (tab2 (m⁻¹ * x) (m⁻¹ * a) (m⁻¹ * b) (m⁻¹ * y)))
  rw [tab2_smul, block_smul (inv_nonneg.mpr hm'.le) _ (fun i => by
    unfold tab2; split_ifs <;> assumption), ← mul_assoc m, mul_inv_cancel₀ hm'.ne', one_mul]

theorem tableInfoNat_nonneg {x a b y : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    0 ≤ tableInfoNat x a b y := by
  by_cases hm : 0 < x + a + b + y
  · obtain ⟨P, _, he⟩ := normalized_tab2 x a b y hx ha hb hy hm
    rw [he]
    exact mul_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg hm.le (mutualInfo_nonneg P))
  · have hx' : x = 0 := by linarith
    have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', ha', hb', hy', tableInfoNat, entropyNat]

theorem tableInfoNat_independent {x a b y : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hdet : x * y = a * b) : tableInfoNat x a b y = 0 := by
  by_cases hm : 0 < x + a + b + y
  · obtain ⟨P, hP, he⟩ := normalized_tab2 x a b y hx ha hb hy hm
    let m := x + a + b + y
    have hm' : 0 < m := hm
    have hP' : P.pmf = tab2 (m⁻¹ * x) (m⁻¹ * a) (m⁻¹ * b) (m⁻¹ * y) := hP
    have hI : mutualInfo P = 0 := by
      apply (mutualInfo_eq_zero_iff_indep P).2
      apply probDist_ext
      intro i
      rcases i with ⟨i,j⟩
      change P.pmf (i,j) = (∑ j, P.pmf (i,j)) * (∑ i, P.pmf (i,j))
      fin_cases i <;> fin_cases j <;>
        simp [hP', Fin.sum_univ_two, tab2] <;>
        dsimp [m] <;> field_simp [hm.ne'] <;>
        (first | linear_combination hdet | linear_combination -hdet)
    rw [he, hI, mul_zero, mul_zero]
  · have hx' : x = 0 := by linarith
    have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', ha', hb', hy', tableInfoNat, entropyNat]

theorem tableInfoNat_swap_off (x a b y : ℝ) : tableInfoNat x a b y = tableInfoNat x b a y := by
  unfold tableInfoNat
  rw [show x + a + b + y = x + b + a + y by ring]
  ring

theorem tableInfoNat_swap_diag (x a b y : ℝ) : tableInfoNat x a b y = tableInfoNat y a b x := by
  unfold tableInfoNat
  rw [show y + a + b + x = x + a + b + y by ring,
    add_comm y a, add_comm y b, add_comm x a, add_comm x b]
  ring

theorem hasDerivAt_entropyNat {x : ℝ} (hx : 0 < x) :
    HasDerivAt entropyNat (-Real.log x - 1) x := by
  unfold entropyNat
  convert (Real.hasDerivAt_mul_log hx.ne').neg using 1
  ring

@[fun_prop] theorem continuous_entropyNat : Continuous entropyNat := Real.continuous_mul_log.neg

theorem continuous_tableInfoNat_path {x a b y : ℝ → ℝ}
    (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hy : Continuous y) :
    Continuous (fun s => tableInfoNat (x s) (a s) (b s) (y s)) := by
  unfold tableInfoNat
  fun_prop

/-- Derivative of the homogeneous mutual information along a differentiable
path of positive binary tables. -/
theorem hasDerivAt_tableInfoNat_path {x a b y : ℝ → ℝ} {s X A B Y : ℝ}
    (hx : HasDerivAt x X s) (ha : HasDerivAt a A s) (hb : HasDerivAt b B s)
    (hy : HasDerivAt y Y s) (hx' : 0 < x s) (ha' : 0 < a s) (hb' : 0 < b s) (hy' : 0 < y s) :
    HasDerivAt (fun s => tableInfoNat (x s) (a s) (b s) (y s))
      ((Real.log (x s) + Real.log (x s + a s + b s + y s) -
          Real.log (x s + a s) - Real.log (x s + b s)) * X +
        (Real.log (a s) + Real.log (x s + a s + b s + y s) -
          Real.log (x s + a s) - Real.log (a s + y s)) * A +
        (Real.log (b s) + Real.log (x s + a s + b s + y s) -
          Real.log (b s + y s) - Real.log (x s + b s)) * B +
        (Real.log (y s) + Real.log (x s + a s + b s + y s) -
          Real.log (b s + y s) - Real.log (a s + y s)) * Y) s := by
  have hc {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D s) (hf' : 0 < f s) :=
    (hasDerivAt_entropyNat hf').comp s hf
  have h := ((((((((hc (hx.add ha) (add_pos hx' ha')).add
    (hc (hb.add hy) (add_pos hb' hy'))).add
      (hc (hx.add hb) (add_pos hx' hb'))).add
      (hc (ha.add hy) (add_pos ha' hy'))).sub (hc hx hx')).sub (hc ha ha')).sub
      (hc hb hb')).sub (hc hy hy')).sub
        (hc (((hx.add ha).add hb).add hy) (add_pos (add_pos (add_pos hx' ha') hb') hy'))
  convert h using 1
  · funext t
    simp only [tableInfoNat, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  · simp only [Pi.add_apply]
    ring

/-- At fixed diagonal and fixed total off-diagonal mass, the symmetric
off-diagonal entries minimize mutual information when the determinant
cannot change sign. -/
theorem tableInfoNat_symmetrize {x a b y : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hdet : ((a + b) / 2) ^ 2 ≤ x * y) :
    tableInfoNat x ((a + b) / 2) ((a + b) / 2) y ≤ tableInfoNat x a b y := by
  wlog hab : b ≤ a generalizing a b
  · rw [add_comm a b, tableInfoNat_swap_off x a b y]
    exact this hb ha (by rwa [add_comm b a]) (le_of_not_ge hab)
  let e := a + b
  have he : 0 ≤ e := add_nonneg ha hb
  rcases eq_or_lt_of_le he with hz | he0
  · have ha0 : a = 0 := by dsimp [e] at hz; linarith
    have hb0 : b = 0 := by dsimp [e] at hz; linarith
    simp [ha0, hb0]
  have hx' : 0 < x := by
    refine lt_of_le_of_ne hx fun h => ?_
    simp [← h] at hdet
    nlinarith [show 0 < ((a + b) / 2) ^ 2 by positivity]
  have hy' : 0 < y := by
    refine lt_of_le_of_ne hy fun h => ?_
    simp [← h] at hdet
    nlinarith [show 0 < ((a + b) / 2) ^ 2 by positivity]
  let f (s : ℝ) := tableInfoNat x s (e - s) y
  let f' (s : ℝ) := Real.log s + Real.log (x + (e - s)) + Real.log (e - s + y) -
    Real.log (e - s) - Real.log (x + s) - Real.log (s + y)
  have hc : Continuous f := continuous_tableInfoNat_path continuous_const continuous_id
    (continuous_const.sub continuous_id) continuous_const
  have hm : MonotoneOn f (Set.Icc (e / 2) e) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn (f' := f')
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hs1 : 0 < e - s := by linarith [hs.2]
      have hh := hasDerivAt_tableInfoNat_path (hasDerivAt_const s x) (hasDerivAt_id s)
        ((hasDerivAt_const s e).sub (hasDerivAt_id s)) (hasDerivAt_const s y) hx' hs0 hs1 hy'
      convert hh.hasDerivWithinAt using 1 <;> (simp only [f, f', id, Pi.sub_apply] <;> ring)
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hs1 : 0 < e - s := by linarith [hs.2]
      dsimp only [f']
      have hx1 : 0 < x + s := by positivity
      have hx2 : 0 < x + (e - s) := by positivity
      have hy1 : 0 < s + y := by positivity
      have hy2 : 0 < e - s + y := by positivity
      have hd : s * (e - s) ≤ x * y := by nlinarith [sq_nonneg (s - e / 2)]
      have hfactor : 0 ≤ (s - (e - s)) * (x * y - s * (e - s)) :=
        mul_nonneg (by linarith [hs.1]) (sub_nonneg.mpr hd)
      have hratio : (e - s) * (x + s) * (s + y) ≤ s * (x + (e - s)) * (e - s + y) := by
        linarith only [hfactor, show s * (x + (e - s)) * (e - s + y) -
          (e - s) * (x + s) * (s + y) = (s - (e - s)) * (x * y - s * (e - s)) by ring]
      have hlog := Real.log_le_log (by positivity) hratio
      simp only [Real.log_mul (mul_ne_zero hs1.ne' hx1.ne') hy1.ne',
        Real.log_mul hs1.ne' hx1.ne', Real.log_mul (mul_ne_zero hs0.ne' hx2.ne') hy2.ne',
        Real.log_mul hs0.ne' hx2.ne'] at hlog
      linarith
  have hleft : e / 2 ∈ Set.Icc (e / 2) e := ⟨le_rfl, by linarith⟩
  have hright : a ∈ Set.Icc (e / 2) e := by dsimp [e]; constructor <;> linarith
  simpa only [f, show e - e / 2 = e / 2 by ring, show e - a = b by dsimp [e]; ring] using
    hm hleft hright hright.1

end InfoTheory.PaperProofs.BinaryMiExactModuli
