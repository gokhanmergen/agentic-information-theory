module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.CleanupChernoff
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FirstTrigger

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Chernoff estimate past a multiple of the positive entry scale
has a geometric rate independent of the entry. -/
theorem cleanup_linear_chernoff (t q : ℝ) (ht : t < 0) (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (n : ℕ) (x : ℝ),
      C * max x 0 ≤ n → Real.exp (-t*x) * q^n ≤ r^n := by
  have hLog : Real.log q < 0 := Real.log_neg hq.1 hq.2
  have hC : 0 < (-2*t)/(-Real.log q) := div_pos (by linarith) (by linarith)
  let r := Real.exp (Real.log q/2)
  refine ⟨(-2*t)/(-Real.log q),hC,r,⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith)⟩,?_⟩
  intro n x hn
  rw [div_mul_eq_mul_div] at hn
  have hh := (div_le_iff₀ (show 0 < -Real.log q by linarith)).mp hn
  have hxx : -t*x ≤ -t*max x 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have hSq : q^n = Real.exp ((n:ℝ)*Real.log q) := by
    rw [Real.exp_nat_mul, Real.exp_log hq.1]
  rw [hSq, show r^n = Real.exp ((n:ℝ)*(Real.log q/2)) by exact (Real.exp_nat_mul _ _).symm,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hh,hxx]

/-- At the cap or the first cycle boundary at which every coordinate
has been cleared, stop. Here each positive-drift walk records the
negative of the coordinate increment. -/
def cleanupCycleExit {ι : Type*} (X : ι → ℕ → Ω → ℝ) (x : ι → ℝ) (cap : ℕ) : Ω → ℕ :=
  CausalTrace.firstTrigger (fun _ => 0) (fun _ => cap) (fun _ => Nat.zero_le cap)
    (fun n => {ω | ∀ j, x j ≤ epochWalk (X j) n ω})

theorem cleanupCycleExit_le {ι : Type*} (X : ι → ℕ → Ω → ℝ) (x : ι → ℝ) (cap : ℕ) (ω : Ω) :
    cleanupCycleExit X x cap ω ≤ cap :=
  CausalTrace.firstTrigger_le_stop _ _ _ _ _

theorem cleanupCycleExit_survives {ι : Type*} (X : ι → ℕ → Ω → ℝ)
    (x : ι → ℝ) (cap n : ℕ) :
    {ω | n < cleanupCycleExit X x cap ω} ⊆
      ⋃ j : ι, {ω | epochWalk (X j) n ω ≤ x j} := by
  classical
  intro ω h
  have hn := CausalTrace.firstTrigger_before (fun _ => 0) (fun _ => cap)
    (fun _ => Nat.zero_le cap) (fun n => {ω | ∀ j, x j ≤ epochWalk (X j) n ω})
    ω (Nat.zero_le n) h
  have hf : ¬∀ j, x j ≤ epochWalk (X j) n ω := hn.2
  obtain ⟨j,hj⟩ := not_forall.mp hf
  exact mem_iUnion.mpr ⟨j,(lt_of_not_ge hj).le⟩

/-- The capped core cleanup duration has a tail bounded by a sum of
geometric tails after a linear entry-dependent deterministic cutoff.
Independence between coordinates of a cycle is unnecessary. -/
theorem cleanup_cycle_tail [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    (X : ι → ℕ → Ω → ℝ) (hX : ∀ j n, Measurable (X j n))
    (hInd : ∀ j, iIndepFun (X j) μ)
    (hIdent : ∀ j n, IdentDistrib (X j n) (X j 0) μ μ)
    (hExp : ∀ j, 0 ∈ interior (integrableExpSet (X j 0) μ))
    (hMean : ∀ j, 0 < ∫ ω, X j 0 ω ∂μ) :
    ∃ C : ι → ℝ, (∀ j, 0 < C j) ∧
      ∃ r : ι → ℝ, (∀ j, r j ∈ Ioo (0 : ℝ) 1) ∧
        ∀ (x : ι → ℝ) (cap n : ℕ), (∀ j, C j * max (x j) 0 ≤ n) →
          μ.real {ω | n < cleanupCycleExit X x cap ω} ≤ ∑ j, (r j)^n := by
  classical
  have hOne (j : ι) : ∃ C > (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (n : ℕ) (x : ℝ),
      C * max x 0 ≤ n → μ.real {ω | epochWalk (X j) n ω ≤ x} ≤ r^n := by
    obtain ⟨t,ht,q,hq,hTail⟩ := cleanup_walk_chernoff (X j) (hX j) (hInd j) (hIdent j) (hExp j) (hMean j)
    obtain ⟨C,hC,r,hr,hRate⟩ := cleanup_linear_chernoff t q ht hq
    exact ⟨C,hC,r,hr,fun n x hn => (by simpa using hTail 0 n x :
      μ.real {ω | epochWalk (X j) n ω ≤ x} ≤ Real.exp (-t*x)*q^n).trans (hRate n x hn)⟩
  choose C hC r hr hBound using hOne
  refine ⟨C,hC,r,hr,fun x cap n hn => ?_⟩
  calc
    _ ≤ μ.real (⋃ j : ι, {ω | epochWalk (X j) n ω ≤ x j}) :=
      measureReal_mono (cleanupCycleExit_survives X x cap n) (measure_ne_top _ _)
    _ ≤ _ := (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => hBound j n (x j) (hn j))

/-- A nonnegative finite-horizon survival sum converts the geometric
cycle tail to a bound linear in the entry magnitudes. -/
theorem cleanup_cycle_duration_bound [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    (X : ι → ℕ → Ω → ℝ) (C r : ι → ℝ)
    (hC : ∀ j, 0 < C j) (hr : ∀ j, r j ∈ Ioo (0 : ℝ) 1)
    (hTail : ∀ (x : ι → ℝ) (cap n : ℕ), (∀ j, C j*max (x j) 0 ≤ n) →
      μ.real {ω | n < cleanupCycleExit X x cap ω} ≤ ∑ j, (r j)^n)
    (x : ι → ℝ) (cap : ℕ) :
    ∑ n ∈ Finset.range cap, μ.real {ω | n < cleanupCycleExit X x cap ω} ≤
      (∑ j, C j*max (x j) 0)+1 + ∑ j, 1/(1-r j) := by
  let m := ∑ j, C j*max (x j) 0
  let N := ⌈m⌉₊
  have hm : 0 ≤ m := Finset.sum_nonneg fun j _ => mul_nonneg (hC j).le (le_max_right _ _)
  have hN : (N:ℝ) ≤ m+1 := (Nat.ceil_lt_add_one hm).le
  let f (n : ℕ) := μ.real {ω | n < cleanupCycleExit X x cap ω}
  have hOne (n : ℕ) : f n ≤ 1 := by
    have h := measureReal_mono (Set.subset_univ {ω | n < cleanupCycleExit X x cap ω})
      (measure_ne_top μ _)
    simpa [f,measureReal_def] using h
  have hFew (n : ℕ) : f n ≤ (if n < N then (1:ℝ) else 0) + ∑ j, (r j)^n := by
    by_cases hn : n < N
    · rw [if_pos hn]
      exact (hOne n).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => pow_nonneg (hr j).1.le _))
    · rw [if_neg hn,zero_add]
      apply hTail x cap n
      intro j
      refine (Finset.single_le_sum (fun i _ => mul_nonneg (hC i).le (le_max_right _ _))
        (Finset.mem_univ j)).trans ((Nat.le_ceil m).trans ?_)
      exact_mod_cast le_of_not_gt hn
  have hGeom (j : ι) : (∑ n ∈ Finset.range cap, (r j)^n) ≤ 1/(1-r j) := by
    rw [le_div_iff₀ (sub_pos.mpr (hr j).2), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (hr j).1.le _)
  have hEarly : ∑ n ∈ Finset.range cap, (if n < N then (1:ℝ) else 0) ≤ N := by
    calc
      _ = ∑ _n ∈ (Finset.range cap).filter (· < N), (1:ℝ) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ _n ∈ Finset.range N, (1:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) (fun _ _ _ => zero_le_one)
      _ = _ := by simp
  change ∑ n ∈ Finset.range cap, f n ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.range cap, ((if n < N then (1:ℝ) else 0) + ∑ j, (r j)^n) :=
      Finset.sum_le_sum fun n _ => hFew n
    _ ≤ (N:ℝ) + ∑ j, 1/(1-r j) := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.range cap)]
      exact add_le_add hEarly (Finset.sum_le_sum fun j _ => hGeom j)
    _ ≤ _ := add_le_add hN le_rfl

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
