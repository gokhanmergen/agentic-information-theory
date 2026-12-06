import InfoTheory.PaperProofs.HolderKlLogFreeRiskSupport.CellLower

open MeasureTheory Set
open scoped ENNReal BigOperators Function

namespace InfoTheory.PaperProofs.HolderKlLogFreeRisk

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Select one bump per cell, compensating for the mass of the added bumps
by scaling the base density. -/
noncomputable def addBumps {m : ℕ} (p : ℝ) (base : X → ℝ)
    (bump : Fin m → Bool → X → ℝ) (b : Mask m) (x : X) : ℝ :=
  (1 - (m : ℝ)*p) * base x + ∑ i, bump i (b i) x

theorem addBumps_eq_on_cell {m : ℕ} {p : ℝ} {base : X → ℝ}
    {bump : Fin m → Bool → X → ℝ} {cell : Fin m → Set X}
    (hsep : Pairwise (Disjoint on cell)) (hzero : ∀ i, EqOn base 0 (cell i))
    (hsupp : ∀ i b, Function.support (bump i b) ⊆ cell i)
    (b : Mask m) (j : Fin m) : EqOn (addBumps p base bump b) (bump j (b j)) (cell j) := by
  classical
  intro x hx
  have hz (i : Fin m) (hi : i ≠ j) : bump i (b i) x = 0 := by
    by_contra h
    exact Set.disjoint_left.mp (hsep hi) (hsupp i (b i) h) hx
  simp only [addBumps, hzero j hx, Pi.zero_apply, mul_zero, zero_add]
  exact Finset.sum_eq_single j (fun i _ hi => hz i hi) (by simp)

theorem addBumps_density {m : ℕ} {p : ℝ} {base : X → ℝ}
    {bump : Fin m → Bool → X → ℝ}
    (hbase : IsDensity μ base) (hscale : (m : ℝ)*p ≤ 1)
    (hMeas : ∀ i b, Measurable (bump i b)) (hI : ∀ i b, Integrable (bump i b) μ) (hnn : ∀ i b x, 0 ≤ bump i b x)
    (hmass : ∀ i b, (∫ x, bump i b x ∂μ) = p) (b : Mask m) :
    IsDensity μ (addBumps p base bump b) := by
  have hS := sub_nonneg.mpr hscale
  refine ⟨(hbase.measurable.const_mul _).add (Finset.measurable_sum _ fun i _ =>
    hMeas i (b i)), ?_, ?_⟩
  · exact fun x => add_nonneg (mul_nonneg hS (hbase.nonneg x))
      (Finset.sum_nonneg fun i _ => hnn i (b i) x)
  · unfold addBumps
    rw [integral_add (hbase.integrable.const_mul _)
      (integrable_finsetSum _ fun i _ => hI i (b i)), integral_const_mul, hbase.integral,
      integral_finsetSum _ (fun i _ => hI i (b i))]
    simp [hmass, nsmul_eq_mul]

variable [IsProbabilityMeasure μ]

/-- Build a finite lower-bound family from a base density that is zero on the
cells and two disjoint, equal-mass bumps supported in each cell. -/
noncomputable def cells_of_bumps {m : ℕ} {p : ℝ} {base : X → ℝ}
    (bump : Fin m → Bool → X → ℝ) (cell : Fin m → Set X)
    (hbase : IsDensity μ base) (hscale : (m : ℝ)*p ≤ 1)
    (hcm : ∀ i, MeasurableSet (cell i)) (hsep : Pairwise (Disjoint on cell))
    (hzero : ∀ i, EqOn base 0 (cell i))
    (hsupp : ∀ i b, Function.support (bump i b) ⊆ cell i)
    (hpair : ∀ i, Disjoint (Function.support (bump i false)) (Function.support (bump i true)))
    (hMeas : ∀ i b, Measurable (bump i b)) (hI : ∀ i b, Integrable (bump i b) μ)
    (hnn : ∀ i b x, 0 ≤ bump i b x) (hmass : ∀ i b, (∫ x, bump i b x ∂μ) = p) :
    DisjointCellFamily μ m (ENNReal.ofReal p) := by
  classical
  refine ⟨cell,hcm,hsep,addBumps p base bump,addBumps_density hbase hscale hMeas hI hnn hmass,
    ?_,?_,?_⟩
  · intro b j
    have h := addBumps_eq_on_cell (p := p) hsep hzero hsupp b j
    have hzeroOff : ∀ x ∉ cell j, bump j (b j) x = 0 := fun x hx =>
      Function.notMem_support.mp (fun hy => hx (hsupp j (b j) hy))
    rw [densityMeasure, withDensity_apply _ (hcm j)]
    calc
      _ = ∫⁻ x in cell j, ENNReal.ofReal (bump j (b j) x) ∂μ :=
        lintegral_congr_ae (by
          filter_upwards [ae_restrict_mem (hcm j)] with x hx
          rw [h hx])
      _ = ∫⁻ x, ENNReal.ofReal (bump j (b j) x) ∂μ := by
        rw [← lintegral_indicator (hcm j)]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ cell j
        · simp [hx]
        · simp [hx, hzeroOff x hx]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hI j (b j))
          (Filter.Eventually.of_forall (hnn j (b j))), hmass]
  · intro b j x hx
    unfold addBumps
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = j
    · subst i
      have hz (k : Bool) : bump j k x = 0 := Function.notMem_support.mp fun hh => hx (hsupp j k hh)
      rw [hz, hz]
    · rw [flip, Function.update_of_ne hi]
  · intro b j x hx
    rw [addBumps_eq_on_cell hsep hzero hsupp b j hx, addBumps_eq_on_cell hsep hzero hsupp (flip j b) j hx]
    rw [show flip j b j = !b j by simp [flip]]
    have hz : bump j false x = 0 ∨ bump j true x = 0 := by
      by_contra! h
      exact Set.disjoint_left.mp (hpair j) h.1 h.2
    cases hb : b j
    · simpa [hb] using hz
    · simpa [hb, or_comm] using hz

end InfoTheory.PaperProofs.HolderKlLogFreeRisk
