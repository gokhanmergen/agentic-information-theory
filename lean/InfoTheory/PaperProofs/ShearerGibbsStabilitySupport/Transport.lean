import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.ProductLaw
import InfoTheory.Bridge.ContinuityAndShearer

/-! Finite product-reference transportation via maximal coupling and Pinsker. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.ShearerGibbsStability

variable {S T : Type*} [Fintype S] [Fintype T]

/-- Finite expectation. -/
def mean (P : ProbDist S) (f : S → ℝ) : ℝ := ∑ x, P.pmf x * f x

theorem mean_map {V : Type*} [Fintype V] (P : ProbDist S) (g : S → V) (f : V → ℝ) :
    mean (P.map g) f = mean P (f ∘ g) :=
  (sum_pmf_mul_comp P g f).symm

theorem mean_mono (P : ProbDist S) {f g : S → ℝ} (h : ∀ x, f x ≤ g x) :
    mean P f ≤ mean P g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem mean_sqrt_le (P : ProbDist S) (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) :
    mean P (fun x => Real.sqrt (f x)) ≤ Real.sqrt (mean P f) := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ P.nonneg
    (g := fun x => P.pmf x * f x) (fun x => mul_nonneg (P.nonneg x) (hf x))
  simp only [Real.sqrt_mul (P.nonneg _), ← mul_assoc, Real.mul_self_sqrt (P.nonneg _),
    P.sum_one, Real.sqrt_one, one_mul] at h
  exact h

/-- Mismatch cost for a single coordinate. -/
noncomputable def mismatch (a b : S) : ℝ := by classical exact if a = b then 0 else 1

private theorem mean_maxCoupling_mismatch (P Q : ProbDist S) :
    mean (maxCoupling P Q) (fun x => mismatch x.1 x.2) = tvDistance P Q := by
  classical
  rw [← maxCoupling_estErrorProb P Q]
  unfold mean mismatch estErrorProb
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x.1 = x.2 <;> simp [h, eq_comm]

private noncomputable def headCoupling (P : ProbDist (S × T)) (t : T) :
    ProbDist (S × S) :=
  maxCoupling (conditionalRow P t) P.fst

private noncomputable def headKernel (P : ProbDist (S × T)) : DMC (T × T) (S × S) where
  trans t s := (headCoupling P t.1).pmf s
  nonneg t s := (headCoupling P t.1).nonneg s
  sum_one t := (headCoupling P t.1).sum_one

private def interleave : ((T × T) × (S × S)) ≃ ((S × T) × (S × T)) where
  toFun z := ((z.2.1, z.1.1), (z.2.2, z.1.2))
  invFun z := ((z.1.2, z.2.2), (z.1.1, z.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Attach a maximal coupling of the head coordinates to a coupling of the tails. -/
private noncomputable def liftCoupling (P : ProbDist (S × T)) (R : ProbDist (T × T)) :
    ProbDist ((S × T) × (S × T)) :=
  ((headKernel P).joint R).map interleave

private theorem liftCoupling_pmf (P : ProbDist (S × T)) (R : ProbDist (T × T)) (x y : S × T) :
    (liftCoupling P R).pmf (x, y) = R.pmf (x.2, y.2) * (headCoupling P x.2).pmf (x.1, y.1) :=
  map_equiv_pmf _ _ _

private theorem liftCoupling_fst (P : ProbDist (S × T)) (R : ProbDist (T × T))
    (hR : R.fst = P.snd) : (liftCoupling P R).fst = P := by
  refine probDist_eq_of_pmf fun x => ?_
  change (∑ y, (liftCoupling P R).pmf (x, y)) = P.pmf x
  simp_rw [liftCoupling_pmf]
  rw [Fintype.sum_prod_type_right]
  simp_rw [← Finset.mul_sum]
  change (∑ y : T, R.pmf (x.2, y) * (headCoupling P x.2).fst.pmf x.1) = _
  rw [← Finset.sum_mul]
  change R.fst.pmf x.2 * (headCoupling P x.2).fst.pmf x.1 = _
  rw [hR, headCoupling, maxCoupling_fst]
  exact conditionalRow_mul P x.2 x.1

private theorem liftCoupling_snd (P : ProbDist (S × T)) (R : ProbDist (T × T)) :
    (liftCoupling P R).snd = P.fst.prod R.snd := by
  refine probDist_eq_of_pmf fun y => ?_
  change (∑ x, (liftCoupling P R).pmf (x, y)) = P.fst.pmf y.1 * R.snd.pmf y.2
  simp_rw [liftCoupling_pmf]
  rw [Fintype.sum_prod_type_right]
  simp_rw [← Finset.mul_sum]
  change (∑ x : T, R.pmf (x, y.2) * (headCoupling P x).snd.pmf y.1) = _
  simp_rw [headCoupling, maxCoupling_snd, ← Finset.sum_mul]
  exact mul_comm _ _

private theorem liftCoupling_mean (P : ProbDist (S × T)) (R : ProbDist (T × T))
    (d : T × T → ℝ) (hR : R.fst = P.snd) :
    mean (liftCoupling P R) (fun z => mismatch z.1.1 z.2.1 + d (z.1.2, z.2.2)) =
      (∑ t, P.snd.pmf t * tvDistance (conditionalRow P t) P.fst) + mean R d := by
  rw [liftCoupling, mean_map]
  change (∑ z : (T × T) × (S × S), R.pmf z.1 * (headCoupling P z.1.1).pmf z.2 *
    (mismatch z.2.1 z.2.2 + d z.1)) = _
  rw [Fintype.sum_prod_type]
  have hf (t : T × T) :
      (∑ s : S × S, R.pmf t * (headCoupling P t.1).pmf s *
        (mismatch s.1 s.2 + d t)) =
        R.pmf t * (tvDistance (conditionalRow P t.1) P.fst + d t) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, (headCoupling P t.1).sum_one, one_mul]
    rw [show (∑ s, (headCoupling P t.1).pmf s * mismatch s.1 s.2) =
      tvDistance (conditionalRow P t.1) P.fst from mean_maxCoupling_mismatch _ _]
    ring
  simp_rw [hf, mul_add, Finset.sum_add_distrib]
  congr 1
  change mean R ((fun t => tvDistance (conditionalRow P t) P.fst) ∘ Prod.fst) = _
  rw [← mean_map, map_fst_eq_fst, hR]
  rfl

private theorem mean_conditional_tv_le (P : ProbDist (S × T)) :
    (∑ t, P.snd.pmf t * tvDistance (conditionalRow P t) P.fst) ≤
      Real.sqrt (Real.log 2 * mutualInfo P / 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f := fun t => if P.snd.pmf t = 0 then 0
    else Real.log 2 * klDivergence (conditionalRow P t) P.fst / 2
  have hpin (t : T) (ht : P.snd.pmf t ≠ 0) :=
    pinsker_inequality (conditionalRow P t) P.fst (conditionalRow_absCont_fst P t ht)
  have hf (t : T) : 0 ≤ f t := by
    by_cases ht : P.snd.pmf t = 0
    · simp [f, ht]
    · simp only [f, ite_eq_right ht]
      linarith only [hpin t ht, sq_nonneg (tvDistance (conditionalRow P t) P.fst)]
  have hm : mean P.snd f = Real.log 2 * mutualInfo P / 2 := by
    rw [← conditionalRow_kl_to_marginal]
    unfold mean
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : P.snd.pmf t = 0
    · simp [f, ht]
    · simp only [f, ite_eq_right ht]
      ring
  rw [← hm]
  refine le_trans ?_ (mean_sqrt_le P.snd f hf)
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : P.snd.pmf t = 0
  · simp [ht]
  · apply mul_le_mul_of_nonneg_left _ (P.snd.nonneg t)
    apply (Real.le_sqrt (tvDistance_nonneg _ _) (hf t)).mpr
    simp only [f, ite_eq_right ht]
    linarith only [hpin t ht]

variable {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]

/-- Number of mismatched coordinates, as a real-valued cost. -/
noncomputable def hammingCount (x y : ∀ i, A i) : ℝ :=
  ∑ i, mismatch (x i) (y i)

/-- Hamming distance divided by the number of coordinates. -/
noncomputable def normalizedHamming (x y : ∀ i, A i) : ℝ :=
  hammingCount x y / n

private def splitHead {k : ℕ} (A : Fin (k + 1) → Type*) :
    (∀ i, A i) ≃ A 0 × (∀ i : Fin k, A i.succ) where
  toFun x := (x 0, fun i => x i.succ)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv y := by ext <;> simp

private theorem marginalProduct_split {k : ℕ} {A : Fin (k + 1) → Type*}
    [∀ i, Fintype (A i)] (P : ProbDist (∀ i, A i)) :
    (marginalProduct P).map (splitHead A) =
      (P.map (splitHead A)).fst.prod (marginalProduct (P.map (splitHead A)).snd) := by
  refine probDist_eq_of_pmf fun z => ?_
  rw [map_equiv_pmf]
  change (∏ i, (P.map (fun x => x i)).pmf (Fin.cons z.1 z.2 i)) =
    ((P.map (splitHead A)).fst).pmf z.1 *
      (∏ i : Fin k, (((P.map (splitHead A)).snd).map (fun x => x i)).pmf (z.2 i))
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq]
  rfl

private theorem totalCorrelation_split {k : ℕ} {A : Fin (k + 1) → Type*}
    [∀ i, Fintype (A i)] (P : ProbDist (∀ i, A i)) :
    totalCorrelation P =
      mutualInfo (P.map (splitHead A)) + totalCorrelation (P.map (splitHead A)).snd := by
  let Q := P.map (splitHead A)
  have hf : Q.fst = P.map (fun x => x 0) := by
    rw [← map_fst_eq_fst, map_comp_eq]
    rfl
  have ht (i : Fin k) : Q.snd.map (fun x => x i) = P.map (fun x => x i.succ) := by
    rw [← map_snd_eq_snd, map_comp_eq, map_comp_eq]
    rfl
  have he : shannonEntropy Q = shannonEntropy P := shannonEntropy_map_equiv _ _
  change totalCorrelation P = mutualInfo Q + totalCorrelation Q.snd
  unfold mutualInfo totalCorrelation
  rw [Fin.sum_univ_succ, hf, he]
  simp_rw [ht]
  ring

private theorem sqrt_join (k a b : ℝ) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt (k * b) ≤ Real.sqrt ((k + 1) * (a + b)) := by
  rw [Real.sqrt_mul hk]
  have h : 0 ≤ (Real.sqrt k * Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  nlinarith only [h, Real.sq_sqrt hk, Real.sq_sqrt ha, Real.sq_sqrt hb,
    congrArg (· * a) (Real.sq_sqrt hk), congrArg (· * b) (Real.sq_sqrt hk),
    congrArg (· * (Real.sqrt a ^ 2)) (Real.sq_sqrt hk),
    congrArg (· * (Real.sqrt b ^ 2)) (Real.sq_sqrt hk),
    congrArg (k * ·) (Real.sq_sqrt ha), congrArg (k * ·) (Real.sq_sqrt hb)]

/-- A coupling of a finite law to the product of its marginals with the
square-root Hamming cost from the product-reference transportation inequality. -/
theorem marginalProduct_coupling (P : ProbDist (∀ i, A i)) :
    ∃ J : ProbDist ((∀ i, A i) × (∀ i, A i)),
      J.fst = P ∧ J.snd = marginalProduct P ∧
        mean J (fun p => hammingCount p.1 p.2) ≤
          Real.sqrt (n * (Real.log 2 * totalCorrelation P / 2)) := by
  induction n with
  | zero =>
    have : Subsingleton (∀ i, A i) := ⟨fun x y => funext fun i => Fin.elim0 i⟩
    have eq : marginalProduct P = P := by
      apply probDist_eq_of_pmf
      intro x
      have h (Q : ProbDist (∀ i, A i)) : Q.pmf x = 1 := by
        classical
        simpa [Fintype.sum_unique, Subsingleton.elim (default : ∀ i, A i) x] using Q.sum_one
      rw [h, h]
    rw [eq]
    refine ⟨P.prod P, ?_, ?_, ?_⟩
    · refine probDist_eq_of_pmf fun x => ?_
      change (∑ y, P.pmf x * P.pmf y) = P.pmf x
      rw [← Finset.mul_sum, P.sum_one, mul_one]
    · refine probDist_eq_of_pmf fun x => ?_
      change (∑ y, P.pmf y * P.pmf x) = P.pmf x
      rw [← Finset.sum_mul, P.sum_one, one_mul]
    · simp [hammingCount, mean]
  | succ k ih =>
    let split := splitHead A
    let Q := P.map split
    obtain ⟨R, hRf, hRs, hR⟩ := ih Q.snd
    let L := liftCoupling Q R
    let E := Equiv.prodCongr split.symm split.symm
    have hf : (L.map E).fst = P := by
      rw [← map_fst_eq_fst, map_comp_eq]
      change L.map (split.symm ∘ Prod.fst) = P
      rw [← map_comp_eq, map_fst_eq_fst, liftCoupling_fst Q R hRf]
      simp only [Q, map_comp_eq, Function.comp_def, Equiv.symm_apply_apply]
      exact (map_equiv_pmf P (Equiv.refl _) ·) |> probDist_eq_of_pmf
    have hs : (L.map E).snd = marginalProduct P := by
      rw [← map_snd_eq_snd, map_comp_eq]
      change L.map (split.symm ∘ Prod.snd) = _
      rw [← map_comp_eq, map_snd_eq_snd, liftCoupling_snd, hRs, ← marginalProduct_split P]
      change ((marginalProduct P).map split).map split.symm = marginalProduct P
      rw [map_comp_eq]
      have hid : (⇑split.symm ∘ ⇑split) = id := funext split.symm_apply_apply
      rw [hid]
      exact (map_equiv_pmf (marginalProduct P) (Equiv.refl _) ·) |> probDist_eq_of_pmf
    refine ⟨L.map E, hf, hs, ?_⟩
    rw [mean_map]
    have he (z : (A 0 × (∀ i : Fin k, A i.succ)) × (A 0 × (∀ i : Fin k, A i.succ))) :
        hammingCount (E z).1 (E z).2 =
          mismatch z.1.1 z.2.1 + hammingCount z.1.2 z.2.2 := by
      unfold hammingCount
      rw [Fin.sum_univ_succ]
      simp [E, split, splitHead]
    simp_rw [Function.comp_def, he]
    rw [liftCoupling_mean Q R (fun p => hammingCount p.1 p.2) hRf, totalCorrelation_split P]
    have ht := klDivergence_nonneg Q.snd (marginalProduct Q.snd) (absCont_marginalProduct Q.snd)
    rw [← totalCorrelation_eq_kl] at ht
    have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    calc
      _ ≤ Real.sqrt (Real.log 2 * mutualInfo Q / 2) +
          Real.sqrt (k * (Real.log 2 * totalCorrelation Q.snd / 2)) :=
        add_le_add (mean_conditional_tv_le Q) hR
      _ ≤ Real.sqrt ((k + 1) * ((Real.log 2 * mutualInfo Q / 2) +
          (Real.log 2 * totalCorrelation Q.snd / 2))) :=
        sqrt_join k _ _ (Nat.cast_nonneg _) (by have := mutualInfo_nonneg Q; positivity)
          (by positivity)
      _ = _ := by push_cast; congr 1; ring

end InfoTheory.PaperProofs.ShearerGibbsStability
