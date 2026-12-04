module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CleanupChernoff

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The event that the walk first visits the designated interval at time k. -/
def cleanupFirstVisit (X : ℕ → Ω → ℝ) (I : Set ℝ) (k : ℕ) : Set Ω :=
  {ω | epochWalk X k ω ∈ I ∧ ∀ j < k, epochWalk X j ω ∉ I}

theorem cleanupFirstVisit_disjoint (X : ℕ → Ω → ℝ) (I : Set ℝ) :
    Pairwise (Disjoint on cleanupFirstVisit X I) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro ω hj hk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hk.2 j h hj.1
  · exact hj.2 k h hk.1

theorem epochWalk_measurable (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (epochWalk X n) :=
  Finset.measurable_sum _ (fun j _ => hX j)

theorem cleanupFirstVisit_measurableSet (X : ℕ → Ω → ℝ) (I : Set ℝ)
    (hI : MeasurableSet I) (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    MeasurableSet (cleanupFirstVisit X I k) := by
  have he : cleanupFirstVisit X I k = epochWalk X k ⁻¹' I ∩
      ⋂ j : Fin k, (epochWalk X j ⁻¹' I)ᶜ := by
    ext ω
    simp [cleanupFirstVisit, Fin.forall_iff]
  rw [he]
  exact (hI.preimage (epochWalk_measurable X hX k)).inter
    (MeasurableSet.iInter fun j => (hI.preimage (epochWalk_measurable X hX j)).compl)

/-- A first visit test depends only on the prefix ending at k. Its
intersection with a future tail-block test therefore factors. -/
theorem cleanupFirstVisit_tail_factor (X : ℕ → Ω → ℝ) (I B : Set ℝ)
    (hI : MeasurableSet I) (hB : MeasurableSet B) (hX : ∀ j, Measurable (X j))
    (hInd : iIndepFun X μ) (k n : ℕ) :
    μ.real (cleanupFirstVisit X I k ∩ {ω | epochWalk (fun j => X (k+j)) n ω ∈ B}) =
      μ.real (cleanupFirstVisit X I k) *
        μ.real {ω | epochWalk (fun j => X (k+j)) n ω ∈ B} := by
  let left : Set ℕ := Iio k
  let right : Set ℕ := Ici k
  have hDisj : Disjoint left right := Set.disjoint_left.mpr fun _ hl hr =>
    (not_lt_of_ge (show k ≤ _ from hr)) (show _ < k from hl)
  let L (w : Ω) (j : left) := X j w
  let R (w : Ω) (j : right) := X j w
  let pre (z : left → ℝ) (m : ℕ) (hm : m ≤ k) :=
    ∑ j : Fin m, z ⟨j, lt_of_lt_of_le j.isLt hm⟩
  let post (z : right → ℝ) :=
    ∑ j : Fin n, z ⟨k+j, Nat.le_add_right k j⟩
  let ev : Set (left → ℝ) :=
    (fun z => pre z k le_rfl) ⁻¹' I ∩ ⋂ j : Fin k, ((fun z => pre z j j.isLt.le) ⁻¹' I)ᶜ
  have hPre (m : ℕ) (hm : m ≤ k) : Measurable (fun z => pre z m hm) :=
    Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
  have hEv : MeasurableSet ev := (hI.preimage (hPre k le_rfl)).inter
    (MeasurableSet.iInter fun j => (hI.preimage (hPre j j.isLt.le)).compl)
  have hPost : Measurable post := Finset.measurable_sum _ fun _ _ => measurable_pi_apply _
  have hL : L ⁻¹' ev = cleanupFirstVisit X I k := by
    ext ω
    simp only [ev, pre, L, cleanupFirstVisit, mem_preimage, mem_inter_iff, mem_iInter,
      mem_compl_iff, mem_setOf_eq, epochWalk, Fin.forall_iff]
    simp_rw [Fin.sum_univ_eq_sum_range (fun j => X j ω)]
  have hR : R ⁻¹' (post ⁻¹' B) =
      {ω | epochWalk (fun j => X (k+j)) n ω ∈ B} := by
    ext ω
    simp only [R, post, epochWalk, mem_preimage, mem_setOf_eq]
    rw [Fin.sum_univ_eq_sum_range (fun j => X (k+j) ω)]
  have h := (hInd.indepFun_set left right hDisj hX).measure_inter_preimage_eq_mul
    ev (post ⁻¹' B) hEv (hB.preimage hPost)
  rw [show (fun a (i : left) => X i a) = L from rfl,
    show (fun a (i : right) => X i a) = R from rfl, hL, hR] at h
  simp only [measureReal_def, h, ENNReal.toReal_mul]

/-- After first entry into a unit interval, a later visit requires a
tail-block sum of at most one. The positive-drift tail bound applies
without conditioning on any future crossing. -/
theorem cleanup_visit_pair_bound [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hInd : iIndepFun X μ)
    (t q b : ℝ) (hTail : ∀ k n : ℕ,
      μ.real {ω | epochWalk (fun j => X (k+j)) n ω ≤ 1} ≤ Real.exp (-t) * q^n)
    (k n : ℕ) :
    μ.real (cleanupFirstVisit X (Icc b (b+1)) k ∩ {ω | epochWalk X (k+n) ω ∈ Icc b (b+1)}) ≤
      μ.real (cleanupFirstVisit X (Icc b (b+1)) k) * (Real.exp (-t) * q^n) := by
  calc
    _ ≤ μ.real (cleanupFirstVisit X (Icc b (b+1)) k ∩
        {ω | epochWalk (fun j => X (k+j)) n ω ∈ Iic 1}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ω ⟨hk, hn⟩
      refine ⟨hk, ?_⟩
      change epochWalk (fun j => X (k+j)) n ω ≤ 1
      have hk' : b ≤ epochWalk X k ω := hk.1.1
      have hn' : epochWalk X (k+n) ω ≤ b+1 := hn.2
      rw [← epochWalk_shift X k n ω]
      linarith
    _ = _ * μ.real {ω | epochWalk (fun j => X (k+j)) n ω ≤ 1} :=
      cleanupFirstVisit_tail_factor X _ _ measurableSet_Icc measurableSet_Iic hX hInd k n
    _ ≤ _ := mul_le_mul_of_nonneg_left (hTail k n) measureReal_nonneg

private theorem delayedGeomSum (q : ℝ) (k N : ℕ) :
    (∑ n ∈ Finset.range N, if k ≤ n then q^(n-k) else 0) =
      ∑ n ∈ Finset.range (N-k), q^n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : k ≤ N
    · rw [if_pos h, show N+1-k = (N-k)+1 by omega, Finset.sum_range_succ]
    · rw [if_neg h, show N+1-k = N-k by omega, add_zero]

/-- The expected number of visits to a unit interval is bounded uniformly in
the interval and the observation horizon. -/
theorem cleanup_walk_occupation [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (hInd : iIndepFun X μ)
    (t q : ℝ) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hTail : ∀ k n : ℕ,
      μ.real {ω | epochWalk (fun j => X (k+j)) n ω ≤ 1} ≤ Real.exp (-t) * q^n)
    (b : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, μ.real {ω | epochWalk X n ω ∈ Icc b (b+1)} ≤
      Real.exp (-t) / (1-q) := by
  classical
  let I := Icc b (b+1)
  let F := cleanupFirstVisit X I
  let E (n : ℕ) := {ω | epochWalk X n ω ∈ I}
  let w (k n : ℕ) : ℝ := if k ≤ n then q^(n-k) else 0
  let p (k : ℕ) := μ.real (F k)
  have hCover (n : ℕ) (hn : n ∈ Finset.range N) :
      E n ⊆ ⋃ k ∈ Finset.range N, if k ≤ n then F k ∩ E n else ∅ := by
    intro ω hw
    have hExists : ∃ k, epochWalk X k ω ∈ I := ⟨n, hw⟩
    let k := Nat.find hExists
    have hk : k ≤ n := Nat.find_min' hExists hw
    have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (hk.trans_lt (Finset.mem_range.mp hn))
    have hFirst : ω ∈ F k := ⟨Nat.find_spec hExists, fun _ hj => Nat.find_min hExists hj⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkN, by simpa only [if_pos hk] using ⟨hFirst,hw⟩⟩⟩
  have hRow (n : ℕ) (hn : n ∈ Finset.range N) :
      μ.real (E n) ≤ ∑ k ∈ Finset.range N, p k * (Real.exp (-t) * w k n) := by
    refine (measureReal_mono (hCover n hn) (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    by_cases h : k ≤ n
    · rw [if_pos h, show w k n = q^(n-k) from if_pos h]
      simpa only [Nat.add_sub_of_le h] using cleanup_visit_pair_bound X hX hInd t q b hTail k (n-k)
    · simp [w, h]
  have hF : ∑ k ∈ Finset.range N, p k ≤ 1 := by
    change ∑ k ∈ Finset.range N, μ.real (F k) ≤ 1
    have hh := sum_measureReal_le_measureReal_univ (μ := μ) (s := Finset.range N)
      (t := F) (fun k _ => cleanupFirstVisit_measurableSet X I measurableSet_Icc hX k)
      (fun _ _ _ _ h => cleanupFirstVisit_disjoint X I h)
    simpa [measureReal_def] using hh
  have hCol (k : ℕ) : ∑ n ∈ Finset.range N, w k n ≤ 1/(1-q) := by
    change (∑ n ∈ Finset.range N, if k ≤ n then q^(n-k) else 0) ≤ _
    rw [delayedGeomSum, le_div_iff₀ (sub_pos.mpr hq.2), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hq.1.le _)
  change ∑ n ∈ Finset.range N, μ.real (E n) ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, p k * (Real.exp (-t) * w k n) :=
      Finset.sum_le_sum hRow
    _ = ∑ k ∈ Finset.range N, (p k * Real.exp (-t)) *
        ∑ n ∈ Finset.range N, w k n := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ k ∈ Finset.range N, p k * (Real.exp (-t)/(1-q)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [div_eq_mul_inv, ← mul_assoc]
      simpa [one_div] using mul_le_mul_of_nonneg_left (hCol k)
        (mul_nonneg (show 0 ≤ p k from measureReal_nonneg) (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      simpa using mul_le_mul_of_nonneg_right hF (div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hq.2.le))

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
