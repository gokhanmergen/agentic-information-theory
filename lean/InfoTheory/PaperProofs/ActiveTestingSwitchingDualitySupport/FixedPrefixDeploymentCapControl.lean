module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentCapControlCounts
public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedPrefixDeploymentNoncoreCoverage

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

noncomputable section

universe u

variable {H A Y : Type u} [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
  [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Y]
  {M : MacroscopicExperiment H A Y} {i : H} (B : FixedChernoffBasis M i)

/-- The global cap has the required lower linear bound. This handles
the ceil and the positive sublinear allowance exactly. -/
theorem launchCap_lower (L : ℝ) (hL : 0 ≤ L) :
    2*L*(∑ a ∈ B.support, B.count a) ≤ (B.launchCap L:ℝ) := by
  have he : (∑ a : B.support, B.count a.val) = ∑ a ∈ B.support, B.count a :=
    Finset.sum_coe_sort B.support B.count
  have h : 2*L*(∑ a : B.support, B.count a.val)+L^(3/4:ℝ) ≤ (B.launchCap L:ℝ) := Nat.le_ceil _
  rw [he] at h
  exact (le_add_of_nonneg_right (Real.rpow_nonneg hL _)).trans h

section Launch

variable (start : B.support) (st : FixedPrefixDeploymentStages A) (q : ℝ≥0∞) (L : ℝ)

/-- The duration estimate through an actual capped history. Each
non-cleanup action uses its last positive-coordinate pull, and each
core action is pulled exactly once per complete cleanup sweep. -/
theorem launchDuration_le_of_good
    (hCore : ∀ a ∈ st.core, a ∈ B.support) (hNoncore : ∀ a ∈ st.noncore, a ∈ B.support)
    (hNodup : st.core.Nodup) {ε M₀ : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M₀) (hL : 0 ≤ L)
    {ω : LaunchOutcomes Y} (hGood : ω ∈ B.launchGoodEvent start st q L ε)
    (e f N : ℕ) (hef : e ≤ f) (hfN : f ≤ N) (hN : N ≤ B.launchCap L)
    (hEmpty : st.core = [] → f=e)
    (hProbe : ∀ a : B.support, ((B.launchProbeActions q L).length:ℝ) ≤
      B.count a.val * fixedPrefixThreshold H L+ε*L+1)
    (hOutside : ∀ k < N, (B.launchProbeActions q L).length ≤ k → k < e ∨ f ≤ k →
      ∀ a : B.support, B.launchAction start st q L k ω = a.val →
        0 < B.launchCoordinate start st q L a k ω)
    (hEntry : e < N → ∀ a : B.support, a.val ∈ st.core → B.launchCoordinate start st q L a e ω ≤ M₀)
    (hSchedule : ∀ k < f-e, B.launchAction start st q L (e+k) ω =
      listedSchedule start.val st.core (k%st.core.length))
    (hContinue : ∀ k : ℕ, 0 < k → st.core.length*k < f-e →
      ∃ a : B.support, a.val ∈ st.core ∧
        0 < B.launchCoordinate start st q L a (e+st.core.length*k) ω) :
    (N:ℝ) ≤ fixedPrefixThreshold H L * (∑ a ∈ B.support, B.count a) +
      (B.support.card:ℝ)*(ε*L+1)+(st.core.length:ℝ)*(M₀+2*(ε*L)+1) := by
  classical
  let act (n : ℕ) := B.launchAction start st q L n ω
  let select (n : ℕ) := decide (n < e ∨ f ≤ n)
  let probe (n : ℕ) := decide (n < (B.launchProbeActions q L).length)
  let U (a : B.support) (n : ℕ) := B.launchCenteredDeviation start st q L (Sum.inl a) n ω
  let θ (a : B.support) (n : ℕ) := B.launchCoordinate start st q L a n ω
  let C (a : B.support) (n : ℕ) := B.launchPullCount start st q L a.val n ω
  have hU (a : B.support) {n : ℕ} (hn : n ≤ N) : |U a n| ≤ ε*L := hGood _ n (hn.trans hN)
  have hIdent (a : B.support) (n : ℕ) :
      θ a n = B.count a.val*fixedPrefixThreshold H L-(C a n:ℝ)+U a n := by
    dsimp only [θ,C,U]
    rw [B.launchCenteredDeviation_inl start st q L hCore hNoncore]
    ring
  have hSelected (a : B.support) : (fixedPullCount act select a.val N:ℝ) ≤
      B.count a.val*fixedPrefixThreshold H L+ε*L+1 := by
    have hProbe' (n : ℕ) (_ : n < N) (hp : probe n = true) :
        (fixedPullCount act (fun _ => true) a.val (n+1):ℝ) ≤ ((B.launchProbeActions q L).length:ℝ) := by
      have hn : n < (B.launchProbeActions q L).length := of_decide_eq_true hp
      exact_mod_cast (B.launchPullCount_le start st q L a.val (n+1) ω).trans (Nat.succ_le_of_lt hn)
    have hPos (n : ℕ) (hn : n < N) (hp : probe n = false) (hs : select n = true) (ha : act n = a.val) :
        0 < θ a n :=
      hOutside n hn (Nat.le_of_not_gt (of_decide_eq_false hp)) (of_decide_eq_true hs) a ha
    have h := fixed_noncleanup_count_bound act select probe a.val N (B.count a.val)
      (fixedPrefixThreshold H L) (ε*L) ((B.launchProbeActions q L).length:ℝ) (θ a) (U a)
      (fun n _ => hIdent a n) (fun n hn => (abs_le.mp (hU a hn.le)).2) hProbe' hPos (by positivity)
    rwa [max_eq_right (hProbe a)] at h
  have hCleanup : ((f-e:ℕ):ℝ) ≤ (st.core.length:ℝ)*(M₀+2*(ε*L)+1) := by
    by_cases hCoreZero : st.core = []
    · simp [hEmpty hCoreZero,hCoreZero]
    · refine fixedCleanup_duration_le_of_cycle_bounds (List.length_pos_iff.mpr hCoreZero)
        (by positivity) ?_
      intro k hk hLen
      obtain ⟨a,haCore,hPos⟩ := hContinue k hk hLen
      have hCount : C a (e+st.core.length*k) = C a e+k :=
        fixedCleanup_completeCycle_pullCount act start.val a.val st.core hNodup haCore e k
          (fun j hj => hSchedule j (hj.trans hLen))
      have hReal : (C a (e+st.core.length*k):ℝ) = (C a e:ℝ)+(k:ℝ) := by
        exact_mod_cast hCount
      have h1 := hIdent a (e+st.core.length*k)
      have h0 := hIdent a e
      have hU0 := (abs_le.mp (hU a (hef.trans hfN))).1
      have hUk := (abs_le.mp (hU a (by omega : e+st.core.length*k ≤ N))).2
      have hM₀ : θ a e ≤ M₀ := hEntry (by omega) a haCore
      have hPos' : 0 < θ a (e+st.core.length*k) := hPos
      linarith only [hReal,h1,h0,hU0,hUk,hM₀,hPos']
  have hCount := fixedCleanup_partition_counts act B.support e f N hef hfN (fun k _ =>
    B.launchAction_mem_support start st q L hCore hNoncore k ω)
  have hCountReal : (∑ a ∈ B.support,(fixedPullCount act select a N:ℝ)) + ((f-e:ℕ):ℝ) = (N:ℝ) := by
    have h : ((∑ a ∈ B.support, fixedPullCount act select a N)+(f-e):ℕ) = N := hCount
    exact_mod_cast h
  have hSum : (∑ a ∈ B.support,(fixedPullCount act select a N:ℝ)) ≤
      (∑ a ∈ B.support, (B.count a*fixedPrefixThreshold H L+ε*L+1)) := by
    apply Finset.sum_le_sum
    intro a ha
    exact hSelected ⟨a,ha⟩
  have hSumForm : (∑ a ∈ B.support, (B.count a*fixedPrefixThreshold H L+ε*L+1)) =
      fixedPrefixThreshold H L * (∑ a ∈ B.support, B.count a)+(B.support.card:ℝ)*(ε*L+1) := by
    rw [show (∑ a ∈ B.support, (B.count a*fixedPrefixThreshold H L+ε*L+1)) =
      (∑ a ∈ B.support, ((B.count a*fixedPrefixThreshold H L)+(ε*L+1))) from
        Finset.sum_congr rfl fun _ _ => by ring,Finset.sum_add_distrib,← Finset.sum_mul]
    simp only [Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hSumForm] at hSum
  linarith only [hCountReal,hSum,hCleanup]

end Launch

/-- The paper's choice of tolerances makes the derived sample-count
bound eventually smaller than the actual global cap. -/
theorem eventually_launchDuration_lt_cap {ε d u : ℝ} (r : ℕ)
    (hSlack : (B.support.card:ℝ)*ε+(r:ℝ)*(d+4*ε) < ∑ a ∈ B.support, B.count a) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ,
      (n:ℝ) ≤ fixedPrefixThreshold H L*(∑ a ∈ B.support, B.count a) +
        (B.support.card:ℝ)*(ε*L+1)+(r:ℝ)*(d*L+4*(ε*L)+u+1) →
      n < B.launchCap L := by
  let s := ∑ a ∈ B.support, B.count a
  let c := Real.log (2*(Fintype.card H:ℝ))
  let b := (B.support.card:ℝ)*ε+(r:ℝ)*(d+4*ε)
  let C := c*s+(B.support.card:ℝ)+(r:ℝ)*(u+1)
  have hGap : 0 < s-b := sub_pos.mpr hSlack
  filter_upwards [eventually_gt_atTop (C/(s-b)),eventually_ge_atTop (0:ℝ)] with L hLarge hL
  intro n hn
  have hh : C < L*(s-b) := (div_lt_iff₀ hGap).mp hLarge
  have hN : (n:ℝ) < 2*L*s := by
    change C < L*(s-b) at hh
    dsimp only [C,b] at hh
    change (n:ℝ) ≤ (L+c)*s+(B.support.card:ℝ)*(ε*L+1)+(r:ℝ)*(d*L+4*(ε*L)+u+1) at hn
    nlinarith only [hh,hn]
  have h := hN.trans_le (B.launchCap_lower L hL)
  exact_mod_cast h

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis

run_cmd do
  let results := #[
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchCap_lower,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.launchDuration_le_of_good,
    ``InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.FixedChernoffBasis.eventually_launchDuration_lt_cap]
  for result in results do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
