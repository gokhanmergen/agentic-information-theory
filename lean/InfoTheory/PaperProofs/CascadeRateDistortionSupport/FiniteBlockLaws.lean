import InfoTheory.Bridge.ChannelCoding

/-!
# Finite product laws for deterministic cascade codes

A deterministic letterwise map pushes an iid law to the corresponding iid law.
Partitioning these coordinates into full blocks and a suffix preserves the
product law of the full blocks.
-/

open scoped BigOperators
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CascadeRateDistortion

variable {A B : Type*} [Fintype A] [Fintype B]

theorem cascade_probDist_ext {P Q : ProbDist A} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

open Classical in
/-- Indicator of a decoding mismatch, for real-valued finite expectations. -/
noncomputable def cascadeDecodeFailure {W : Type*} (actual target : W) : ℝ :=
  if actual = target then 0 else 1

/-- Finite expectation in the PMF convention of the operational region. -/
def cascadeExpectation (P : ProbDist A) (f : A → ℝ) : ℝ :=
  ∑ a, P.pmf a * f a

theorem cascadeExpectation_map (P : ProbDist A) (f : A → B) (g : B → ℝ) :
    cascadeExpectation (P.map f) g = cascadeExpectation P (g ∘ f) := by
  classical
  unfold cascadeExpectation ProbDist.map
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [ite_mul, zero_mul]
  simp [Function.comp_def]

theorem cascadeExpectation_add (P : ProbDist A) (f g : A → ℝ) :
    cascadeExpectation P (fun a => f a + g a) =
      cascadeExpectation P f + cascadeExpectation P g := by
  simp only [cascadeExpectation, mul_add, Finset.sum_add_distrib]

theorem cascadeExpectation_mul_const (P : ProbDist A) (f : A → ℝ) (c : ℝ) :
    cascadeExpectation P (fun a => f a * c) = cascadeExpectation P f * c := by
  simp only [cascadeExpectation, mul_assoc, Finset.sum_mul]

theorem cascadeExpectation_const (P : ProbDist A) (c : ℝ) :
    cascadeExpectation P (fun _ => c) = c := by
  rw [cascadeExpectation, ← Finset.sum_mul, P.sum_one, one_mul]

theorem cascadeExpectation_le (P : ProbDist A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    cascadeExpectation P f ≤ cascadeExpectation P g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

theorem cascadeExpectation_sum {ι : Type*} [Fintype ι] (P : ProbDist A) (f : ι → A → ℝ) :
    cascadeExpectation P (fun a => ∑ i, f i a) = ∑ i, cascadeExpectation P (f i) := by
  simp only [cascadeExpectation, Finset.mul_sum]
  exact Finset.sum_comm

/-- Coordinatewise deterministic maps preserve the independent product structure. -/
theorem cascade_iid_map (P : ProbDist A) (f : A → B) (k : ℕ) :
    (iidDist P k).map (fun w i => f (w i)) = iidDist (P.map f) k := by
  classical
  apply cascade_probDist_ext
  intro b
  simp only [ProbDist.map, iidDist]
  rw [Fintype.prod_sum (fun i a => if f a = b i then P.pmf a else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : ∀ i, f (a i) = b i
  · rw [if_pos (funext h)]
    simp [h]
  · rw [if_neg (fun he => h (congrFun he))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- Applying the fixed zip convention to the iid product gives the paired-word law. -/
theorem cascade_iid_unzip (P : ProbDist (A × B)) (k : ℕ) :
    (iidDist P k).map (zipEquiv A B k).symm = jointIidDist P k := by
  classical
  apply cascade_probDist_ext
  intro w
  rw [jointIidDist_pmf]
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (zipEquiv A B k w)]
  · simp
  · intro a _ ha
    exact if_neg (fun h => ha ((zipEquiv A B k).symm.injective (by simpa using h)))
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- A reindexing of the source coordinates into full blocks and a suffix. -/
def cascadeBlockIndices (k n r : ℕ) : (Fin k × Fin n) ⊕ Fin r ≃ Fin (k * n + r) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin r))).trans finSumFinEquiv

/-- Extract the full blocks from a word having r leftover symbols. -/
def cascadeGroup (k n r : ℕ) (w : Fin (k * n + r) → A) : Fin k → Fin n → A :=
  fun j i => w (cascadeBlockIndices k n r (.inl (j,i)))

private def cascadeBlockWords (k n r : ℕ) :
    (Fin (k * n + r) → A) ≃ (Fin k → Fin n → A) × (Fin r → A) where
  toFun w := (cascadeGroup k n r w, fun i => w (cascadeBlockIndices k n r (.inr i)))
  invFun w i := (Sum.elim (fun p : Fin k × Fin n => w.1 p.1 p.2) w.2)
    ((cascadeBlockIndices k n r).symm i)
  left_inv w := by
    funext i
    obtain ⟨i, rfl⟩ := (cascadeBlockIndices k n r).surjective i
    cases i <;> simp [cascadeGroup]
  right_inv w := by
    rcases w with ⟨a,b⟩
    apply Prod.ext
    · funext j i
      simp [cascadeGroup]
    · funext i
      simp

/-- Under the iid block source, the full blocks are iid with the original
length-n source law. -/
theorem cascade_group_iid (P : ProbDist A) (k n r : ℕ) :
    (iidDist P (k * n + r)).map (cascadeGroup k n r) =
      iidDist (iidDist P n) k := by
  classical
  let e : (Fin (k * n + r) → A) ≃ (Fin k → Fin n → A) × (Fin r → A) :=
    cascadeBlockWords k n r
  have hpmf (w : Fin (k * n + r) → A) :
      (iidDist P (k * n + r)).pmf w =
        (iidDist (iidDist P n) k).pmf (e w).1 * (iidDist P r).pmf (e w).2 := by
    change (∏ i, P.pmf (w i)) =
      (∏ j, ∏ i, P.pmf (w (cascadeBlockIndices k n r (.inl (j,i))))) *
        (∏ i, P.pmf (w (cascadeBlockIndices k n r (.inr i))))
    calc
      _ = ∏ x, P.pmf (w (cascadeBlockIndices k n r x)) :=
        (Fintype.prod_equiv (cascadeBlockIndices k n r) _ _ (fun _ => rfl)).symm
      _ = _ := by
        rw [Fintype.prod_sum_type]
        rw [Fintype.prod_prod_type (fun p : Fin k × Fin n =>
          P.pmf (w (cascadeBlockIndices k n r (.inl p))))]
  apply cascade_probDist_ext
  intro a
  simp only [ProbDist.map, ← show (fun w => (e w).1) = cascadeGroup k n r from rfl]
  simp_rw [hpmf]
  rw [Fintype.sum_equiv e _ (fun w =>
      if w.1 = a then (iidDist (iidDist P n) k).pmf w.1 * (iidDist P r).pmf w.2 else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [Finset.sum_ite_irrel, ← Finset.mul_sum, (iidDist P r).sum_one, mul_one,
    Finset.sum_const_zero]
  simp

/-- An identity for sums on a full word split into blocks and a suffix. -/
theorem cascade_block_sum (k n r : ℕ) (f : Fin (k * n + r) → ℝ) :
    (∑ i, f i) = (∑ j, ∑ i, f (cascadeBlockIndices k n r (.inl (j,i)))) +
      ∑ i, f (cascadeBlockIndices k n r (.inr i)) := by
  calc
    _ = ∑ x, f (cascadeBlockIndices k n r x) :=
      (Fintype.sum_equiv (cascadeBlockIndices k n r) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      rw [Fintype.sum_prod_type (fun p : Fin k × Fin n =>
        f (cascadeBlockIndices k n r (.inl p)))]

end InfoTheory.PaperProofs.CascadeRateDistortion
