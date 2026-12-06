import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Transport
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.TwoSpins
import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Correlation

/-! A matching Hamming lower bound for independent fair correlated pairs. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational
open Set

namespace InfoTheory.PaperProofs.ShearerGibbsStability

abbrev SpinPairs (m : ℕ) := Fin m → Bool × Bool

/-- Independent repetitions of the fair correlated binary pair. -/
noncomputable def pairedSource (m : ℕ) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ProbDist (SpinPairs m) :=
  iidDist ((spinChannel t ht).joint (ProbDist.uniform (α := Bool))) m

/-- Hamming distance normalized by the number of individual spin sites. -/
noncomputable def pairedDistance {m : ℕ} (x y : SpinPairs m) : ℝ :=
  (∑ j, (mismatch (x j).1 (y j).1 + mismatch (x j).2 (y j).2)) / (2 * m)

private def spinValue (b : Bool) : ℝ := if b then 1 else -1

private theorem mean_sub {S : Type*} [Fintype S] (P : ProbDist S) (f g : S → ℝ) :
    mean P (fun z => f z - g z) = mean P f - mean P g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

private theorem mean_additive {S : Type*} [Fintype S] (P : ProbDist S) (f g : S → ℝ) :
    mean P (fun z => f z + g z) = mean P f + mean P g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_scale {S : Type*} [Fintype S] (P : ProbDist S) (a : ℝ) (f : S → ℝ) :
    mean P (fun z => a * f z) = a * mean P f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mean_sum {S T : Type*} [Fintype S] [Fintype T] (P : ProbDist S)
    (f : S → T → ℝ) :
    mean P (fun z => ∑ j, f z j) = ∑ j, mean P (fun z => f z j) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

private theorem mean_conditional {S U : Type*} [Fintype S] [Fintype U]
    (J : ProbDist (S × U)) (f : S → ℝ) :
    mean J.snd (fun u => mean (conditionalRow J u) f) = mean J.fst f := by
  unfold mean
  simp_rw [Finset.mul_sum, ← mul_assoc, conditionalRow_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rfl

private theorem spin_mean_range (P : ProbDist Bool) : |mean P spinValue| ≤ 1 := by
  have hs : P.pmf true + P.pmf false = 1 := by simpa using P.sum_one
  simp only [mean, Fintype.sum_bool, spinValue, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
  exact abs_le.mpr ⟨by linarith [P.nonneg true, P.nonneg false],
    by linarith [P.nonneg true, P.nonneg false]⟩

private theorem spin_mean_tv (P : ProbDist Bool) :
    tvDistance P ProbDist.uniform = |mean P spinValue| / 2 := by
  have hs : P.pmf true + P.pmf false = 1 := by simpa using P.sum_one
  have htrue : P.pmf true - 1 / 2 = (P.pmf true - P.pmf false) / 2 := by linarith
  have hfalse : P.pmf false - 1 / 2 = -((P.pmf true - P.pmf false) / 2) := by linarith
  have hQ (b : Bool) : (ProbDist.uniform (α := Bool)).pmf b = 1 / 2 := rfl
  simp only [tvDistance, hQ, Fintype.sum_bool, htrue, hfalse, abs_neg, mean, spinValue,
    ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, ← sub_eq_add_neg, abs_div]
  norm_num
  ring_nf

private theorem spin_mean_sq (P : ProbDist Bool) :
    (mean P spinValue) ^ 2 ≤ 2 * Real.log 2 * klDivergence P ProbDist.uniform := by
  have h := pinsker_inequality P ProbDist.uniform (absCont_uniform P)
  rw [spin_mean_tv, div_pow, sq_abs] at h
  linarith

private theorem spin_conditional_sq {S U : Type*} [Fintype S] [Fintype U]
    (J : ProbDist (S × U)) (f : S → Bool) (hf : J.fst.map f = ProbDist.uniform) :
    mean J.snd (fun u => (mean (conditionalRow J u) (spinValue ∘ f)) ^ 2) ≤
      2 * Real.log 2 * mutualInfo J := by
  let K := J.map (fun p => (f p.1, p.2))
  have hs : K.snd = J.snd := by
    simp only [K, ← map_snd_eq_snd, map_comp_eq]
    rfl
  have hp : K.fst = ProbDist.uniform := by
    simp only [K, ← map_fst_eq_fst, map_comp_eq] at hf ⊢
    exact hf
  have hdp : mutualInfo K ≤ mutualInfo J := by
    rw [← mutualInfo_swap K, ← mutualInfo_swap J]
    have he : K.map Prod.swap = (J.map Prod.swap).map (Prod.map id f) := by
      simp only [K, map_comp_eq]
      rfl
    rw [he]
    exact mutualInfo_map_right_le _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hdp (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity))
  rw [← conditionalRow_kl_to_marginal, Finset.mul_sum, hs, hp]
  unfold mean
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : J.snd.pmf u = 0
  · simp [hu]
  · have hrow : conditionalRow K u = (conditionalRow J u).map f := conditionalRow_map J f u hu
    have h := spin_mean_sq (conditionalRow K u)
    rw [hrow, mean_map] at h
    have hm := mul_le_mul_of_nonneg_left h (J.snd.nonneg u)
    rw [hrow]
    change J.snd.pmf u * (mean (conditionalRow J u) (spinValue ∘ f)) ^ 2 ≤ _
    linarith only [hm]

private theorem spin_diff_le (x y : Bool) :
    |spinValue x - spinValue y| ≤ 2 * mismatch x y := by
  cases x <;> cases y <;> norm_num [spinValue, mismatch]

private theorem spin_product_diff_le (a b c d : Bool) :
    spinValue a * spinValue b - spinValue c * spinValue d ≤
      2 * (mismatch a c + mismatch b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spinValue, mismatch]

set_option maxHeartbeats 750000 in
private theorem row_pair_transport (P Q : ProbDist (Bool × Bool))
    (C : ProbDist ((Bool × Bool) × (Bool × Bool))) (hc₁ : C.fst = P) (hc₂ : C.snd = Q)
    (hq : Q = Q.fst.prod Q.snd) :
    mean P (fun z => spinValue z.1 * spinValue z.2) ≤
      (mean P.fst spinValue) * (mean P.snd spinValue) +
        4 * mean C (fun z => mismatch z.1.1 z.2.1 + mismatch z.1.2 z.2.2) := by
  let a := mean P.fst spinValue
  let b := mean P.snd spinValue
  let c := mean Q.fst spinValue
  let d := mean Q.snd spinValue
  let Δ₁ := mean C (fun z => mismatch z.1.1 z.2.1)
  let Δ₂ := mean C (fun z => mismatch z.1.2 z.2.2)
  have hmean (f : Bool × Bool → ℝ) :
      mean C (f ∘ Prod.fst) = mean P f ∧ mean C (f ∘ Prod.snd) = mean Q f := by
    rw [← mean_map, ← mean_map, map_fst_eq_fst, map_snd_eq_snd, hc₁, hc₂]
    exact ⟨rfl, rfl⟩
  have hdist (f : Bool × Bool → Bool) :
      |mean P (spinValue ∘ f) - mean Q (spinValue ∘ f)| ≤
        2 * mean C (fun z => mismatch (f z.1) (f z.2)) := by
    rw [← (hmean (spinValue ∘ f)).1, ← (hmean (spinValue ∘ f)).2, ← mean_sub, ← mean_scale]
    unfold mean
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (C.nonneg z)]
    exact mul_le_mul_of_nonneg_left (spin_diff_le (f z.1) (f z.2)) (C.nonneg z)
  have ha : |a - c| ≤ 2 * Δ₁ := by
    unfold a c Δ₁
    simpa only [← map_fst_eq_fst, mean_map] using hdist Prod.fst
  have hb : |b - d| ≤ 2 * Δ₂ := by
    unfold b d Δ₂
    simpa only [← map_snd_eq_snd, mean_map] using hdist Prod.snd
  have hprod : mean Q (fun z => spinValue z.1 * spinValue z.2) = c * d := by
    change ∑ z, Q.pmf z * (spinValue z.1 * spinValue z.2) = _
    conv_lhs => rw [hq]
    rw [Fintype.sum_prod_type]
    change (∑ x, ∑ y, (Q.fst.pmf x * Q.snd.pmf y) * (spinValue x * spinValue y)) = _
    unfold c d mean
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcouple := mean_mono C (fun z => spin_product_diff_le z.1.1 z.1.2 z.2.1 z.2.2)
  have hleft : mean C (fun z => spinValue z.1.1 * spinValue z.1.2 - spinValue z.2.1 * spinValue z.2.2) =
      mean P (fun z => spinValue z.1 * spinValue z.2) - c * d := by
    rw [mean_sub]
    let f := fun z : Bool × Bool => spinValue z.1 * spinValue z.2
    change mean C (f ∘ Prod.fst) - mean C (f ∘ Prod.snd) = mean P f - c * d
    rw [(hmean f).1, (hmean f).2, hprod]
  rw [hleft, mean_scale] at hcouple
  have ha' : |a| ≤ 1 := spin_mean_range P.fst
  have hd' : |d| ≤ 1 := spin_mean_range Q.snd
  have hδa : (c - a) * d ≤ 2 * Δ₁ := calc
    _ ≤ |(c - a) * d| := le_abs_self _
    _ = |a - c| * |d| := by rw [abs_mul, abs_sub_comm c a]
    _ ≤ |a - c| * 1 := mul_le_mul_of_nonneg_left hd' (abs_nonneg _)
    _ ≤ _ := by rwa [mul_one]
  have hδb : a * (d - b) ≤ 2 * Δ₂ := calc
    _ ≤ |a * (d - b)| := le_abs_self _
    _ = |a| * |b - d| := by rw [abs_mul, abs_sub_comm d b]
    _ ≤ 1 * |b - d| := mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
    _ ≤ _ := by rwa [one_mul]
  change _ ≤ a * b + _
  have hm : mean C (fun z => mismatch z.1.1 z.2.1 + mismatch z.1.2 z.2.2) = Δ₁ + Δ₂ := by
    simp only [mean, Δ₁, Δ₂, mul_add, Finset.sum_add_distrib]
  rw [hm] at hcouple ⊢
  nlinarith only [hcouple, hδa, hδb]

private theorem independent_pair_information {m : ℕ} {S U : Type*}
    [Fintype S] [Fintype U] (P : ProbDist S) (J : ProbDist ((Fin m → S) × U))
    (hP : J.fst = iidDist P m) :
    (∑ j : Fin m, mutualInfo (J.map (fun p => (p.1 j, p.2)))) ≤ mutualInfo J := by
  have hs (j : Fin m) : (J.map (fun p => (p.1 j, p.2))).fst = P := by
    rw [← map_fst_eq_fst, map_comp_eq]
    change J.map ((fun x => x j) ∘ Prod.fst) = P
    rw [← map_comp_eq, map_fst_eq_fst, hP]
    classical
    refine probDist_eq_of_pmf fun x => ?_
    simp only [ProbDist.map]
    have h := iidDist_sum_coord P (fun y => if y = x then (1 : ℝ) else 0) j
    simp only [mul_ite, mul_one, mul_zero] at h
    simpa using h
  have hc := condEntropy_pi_le_sum m J
  have hh : shannonEntropy J.fst = ∑ _ : Fin m, shannonEntropy P := by
    rw [hP, shannonEntropy_iidDist]
    simp
  have hm (j : Fin m) :
      mutualInfo (J.map (fun p => (p.1 j, p.2))) =
        shannonEntropy P - condEntropy (J.map (fun p => (p.1 j, p.2))) := by
    unfold mutualInfo condEntropy
    rw [hs]
    ring
  simp_rw [hm, Finset.sum_sub_distrib]
  have hMI : mutualInfo J = shannonEntropy J.fst - condEntropy J := by
    unfold mutualInfo condEntropy
    ring
  rw [hMI, hh]
  linarith only [hc]

set_option maxHeartbeats 1000000 in
/-- Any conditional product approximation of the independent pairs with
information budget `m b(t)` has the stated mean Hamming error. Product
approximants within each pair suffice for the lower bound. -/
theorem paired_transport_lower {m : ℕ} (hm : 0 < m) {U : Type*} [Fintype U]
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1)
    (J : ProbDist (SpinPairs m × U)) (hJ : J.fst = pairedSource m t ht)
    (hbudget : mutualInfo J ≤ m * binaryPairDeficit t)
    (R : U → ProbDist (SpinPairs m × SpinPairs m))
    (hRf : ∀ u, (R u).fst = conditionalRow J u)
    (hprod : ∀ u (j : Fin m), let Q := (R u).snd.map (fun x => x j); Q = Q.fst.prod Q.snd) :
    (t - 2 * Real.log 2 * binaryPairDeficit t) / 8 ≤
      mean J.snd (fun u => mean (R u) (fun z => pairedDistance z.1 z.2)) := by
  let P := (spinChannel t ht).joint (ProbDist.uniform (α := Bool))
  have hfair₁ : P.fst = ProbDist.uniform := dmc_joint_fst _ _
  have hfair₂ : P.snd = ProbDist.uniform := by
    refine probDist_eq_of_pmf fun x => ?_
    change (∑ a, (1 / 2) * spinTransition t a x) = _
    simp_rw [spinTransition_comm t _ x, ← Finset.mul_sum, spinTransition_sum, mul_one]
    rfl
  let G := fun z : Bool × Bool => spinValue z.1 * spinValue z.2
  have hpair : mean P G = t := by
    simp [mean, P, G, DMC.joint, spinChannel, spinTransition, ProbDist.uniform, spinValue,
      Fintype.sum_prod_type]
    ring
  let K := fun j : Fin m => J.map (fun p => (p.1 j, p.2))
  have hKs (j : Fin m) : (K j).snd = J.snd := by
    rw [← map_snd_eq_snd, ← map_snd_eq_snd]
    simp only [K, map_comp_eq]
    rfl
  have hKf (j : Fin m) : (K j).fst = P := by
    rw [← map_fst_eq_fst]
    simp only [K, map_comp_eq]
    change J.map ((fun x => x j) ∘ Prod.fst) = _
    rw [← map_comp_eq, map_fst_eq_fst, hJ]
    classical
    refine probDist_eq_of_pmf fun a => ?_
    simp only [pairedSource, ProbDist.map]
    have h := iidDist_sum_coord P (fun b => if b = a then (1 : ℝ) else 0) j
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single a] at h
    · simp only [ite_true] at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxa : x j = a <;> simp [hxa, P]
    · intro b _ hb
      simp [hb]
    · simp
  let Δ := fun u (j : Fin m) => mean (R u) (fun z =>
    mismatch (z.1 j).1 (z.2 j).1 + mismatch (z.1 j).2 (z.2 j).2)
  have hsite (j : Fin m) :
      t ≤ 2 * Real.log 2 * mutualInfo (K j) + 4 * mean J.snd (fun u => Δ u j) := by
    have hpoint (u : U) (hu : J.snd.pmf u ≠ 0) :
        mean (conditionalRow (K j) u) G ≤
          ((mean (conditionalRow (K j) u) (spinValue ∘ Prod.fst)) ^ 2 +
            (mean (conditionalRow (K j) u) (spinValue ∘ Prod.snd)) ^ 2) / 2 + 4 * Δ u j := by
      let C := (R u).map (fun z => (z.1 j, z.2 j))
      have hf : C.fst = conditionalRow (K j) u := by
        simp only [C, ← map_fst_eq_fst, map_comp_eq]
        change (R u).map ((fun x => x j) ∘ Prod.fst) = _
        rw [← map_comp_eq, map_fst_eq_fst, hRf]
        exact (conditionalRow_map J (fun x => x j) u hu).symm
      have hs : C.snd = (R u).snd.map (fun x => x j) := by
        simp only [C, ← map_snd_eq_snd, map_comp_eq]
        rfl
      have h := row_pair_transport _ _ C hf rfl (by rw [hs]; exact hprod u j)
      rw [show C = (R u).map (fun z => (z.1 j, z.2 j)) from rfl, mean_map] at h
      have hf₁ : mean (conditionalRow (K j) u).fst spinValue =
          mean (conditionalRow (K j) u) (spinValue ∘ Prod.fst) := by
        rw [← map_fst_eq_fst, mean_map]
      have hf₂ : mean (conditionalRow (K j) u).snd spinValue =
          mean (conditionalRow (K j) u) (spinValue ∘ Prod.snd) := by
        rw [← map_snd_eq_snd, mean_map]
      rw [hf₁, hf₂] at h
      change _ ≤ _ + 4 * Δ u j at h
      nlinarith only [h, sq_nonneg
        (mean (conditionalRow (K j) u) (spinValue ∘ Prod.fst) -
          mean (conditionalRow (K j) u) (spinValue ∘ Prod.snd))]
    have h : mean J.snd (fun u => mean (conditionalRow (K j) u) G) ≤
        mean J.snd (fun u =>
          (1 / 2) * ((mean (conditionalRow (K j) u) (spinValue ∘ Prod.fst)) ^ 2 +
            (mean (conditionalRow (K j) u) (spinValue ∘ Prod.snd)) ^ 2) + 4 * Δ u j) := by
      unfold mean
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : J.snd.pmf u = 0
      · rw [hu, zero_mul, zero_mul]
      · apply mul_le_mul_of_nonneg_left _ (J.snd.nonneg u)
        simpa only [← div_eq_mul_one_div, mul_comm (1 / 2 : ℝ), mean] using hpoint u hu
    have hmean : mean J.snd (fun u => mean (conditionalRow (K j) u) G) = t := by
      rw [← hKs j, mean_conditional, hKf, hpair]
    have h1 := spin_conditional_sq (K j) Prod.fst (by rw [hKf, map_fst_eq_fst, hfair₁])
    have h2 := spin_conditional_sq (K j) Prod.snd (by rw [hKf, map_snd_eq_snd, hfair₂])
    rw [hKs] at h1 h2
    rw [hmean, mean_additive, mean_scale, mean_additive, mean_scale] at h
    linarith only [h, h1, h2]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hsite j)
  have hinfo := independent_pair_information P J hJ
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hi := mul_le_mul_of_nonneg_left (hinfo.trans hbudget) (by positivity : 0 ≤ 2 * Real.log 2)
  have hd : (∑ j, mean J.snd (fun u => Δ u j)) =
      (2 * (m : ℝ)) * mean J.snd (fun u => mean (R u) (fun z => pairedDistance z.1 z.2)) := by
    rw [← mean_sum, ← mean_scale]
    apply congrArg (mean J.snd)
    funext u
    rw [← mean_sum, ← mean_scale]
    apply congrArg (mean (R u))
    funext z
    unfold pairedDistance
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hd] at hsum
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith only [hi, hsum]

/-- The matching square-root rate for the paired source. Its deficit in nats
per spin is `log 2 * binaryPairDeficit t / 2`. -/
theorem paired_transport_square_root {m : ℕ} (hm : 0 < m) {U : Type*} [Fintype U]
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) (1 / 4))
    (J : ProbDist (SpinPairs m × U))
    (hJ : J.fst = pairedSource m t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (hbudget : mutualInfo J ≤ m * binaryPairDeficit t)
    (R : U → ProbDist (SpinPairs m × SpinPairs m))
    (hRf : ∀ u, (R u).fst = conditionalRow J u)
    (hprod : ∀ u (j : Fin m), let Q := (R u).snd.map (fun x => x j); Q = Q.fst.prod Q.snd) :
    Real.sqrt (Real.log 2 * binaryPairDeficit t / 2) / 16 ≤
      mean J.snd (fun u => mean (R u) (fun z => pairedDistance z.1 z.2)) := by
  have hb := (binaryPairDeficit_bounds t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have h := paired_transport_lower hm t _ J hJ hbudget R hRf hprod
  have ha : Real.sqrt (Real.log 2 * binaryPairDeficit t / 2) ≤ t := by
    calc
      _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hb, sq_nonneg t])
      _ = t := Real.sqrt_sq ht.1.le
  have htail := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)
  nlinarith only [h, ha, hb, htail]

end InfoTheory.PaperProofs.ShearerGibbsStability
