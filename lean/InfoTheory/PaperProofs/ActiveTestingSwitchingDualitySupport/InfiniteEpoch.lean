module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.ConditionalEpoch
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

@[expose] public section

open MeasureTheory ProbabilityTheory Set Preorder MeasurableEquiv
open scoped ENNReal ProbabilityTheory Function

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

universe u

namespace CausalHistory

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]

def truncateTo {n m : ℕ} (h : n ≤ m) : CausalHistory R Y m → CausalHistory R Y n :=
  Nat.leRec (motive := fun j _ => CausalHistory R Y j → CausalHistory R Y n)
    id (fun {_} _ f => f ∘ Prod.fst) h

omit [MeasurableSpace R] [MeasurableSpace Y] in
theorem truncateTo_self (n : ℕ) :
    truncateTo (R := R) (Y := Y) (le_refl n) = id := by simp [truncateTo]

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem truncateTo_succ {n m : ℕ} (h : n ≤ m) :
    truncateTo (R := R) (Y := Y) (Nat.le_succ_of_le h) = truncateTo h ∘ Prod.fst := by
  unfold truncateTo
  rw [Nat.leRec_succ _ _ h]
  rfl

omit [MeasurableSpace R] [MeasurableSpace Y] in
/-- Dropping one more observation from a truncated history gives the
history at the preceding time. -/
theorem truncateTo_pred {n m : ℕ} (h : n + 1 ≤ m) (x : CausalHistory R Y m) :
    truncateTo (Nat.le_trans (Nat.le_succ n) h) x = (truncateTo h x).1 := by
  induction h using Nat.leRec with
  | refl =>
    rw [truncateTo_succ (le_refl n), truncateTo_self, truncateTo_self]
    rfl
  | le_succ_of_le h ih =>
    rw [truncateTo_succ (Nat.le_trans (Nat.le_succ n) h), truncateTo_succ h]
    exact ih x.1

private theorem measurable_truncateTo {n m : ℕ} (h : n ≤ m) :
    Measurable (truncateTo (R := R) (Y := Y) h) := by
  induction h using Nat.leRec with
  | refl => rw [truncateTo_self]; exact measurable_id
  | le_succ_of_le h ih => rw [truncateTo_succ h]; exact ih.comp measurable_fst

/-- View an observed history as the tuple of all its earlier histories.
The original history is its last coordinate. -/
def toTrajectoryPrefix (n : ℕ) (x : CausalHistory R Y n) :
    (i : Finset.Iic n) → CausalHistory R Y i :=
  fun i => truncateTo (Finset.mem_Iic.mp i.2) x

theorem measurable_toTrajectoryPrefix (n : ℕ) :
    Measurable (toTrajectoryPrefix (R := R) (Y := Y) n) :=
  Measurable.of_eval fun i => measurable_truncateTo (Finset.mem_Iic.mp i.2)

omit [MeasurableSpace R] [MeasurableSpace Y] in
@[simp] theorem toTrajectoryPrefix_last (n : ℕ) (x : CausalHistory R Y n) :
    toTrajectoryPrefix n x ⟨n, Finset.mem_Iic.mpr le_rfl⟩ = x := by
  simp [toTrajectoryPrefix, truncateTo_self]

private theorem toTrajectoryPrefix_succ (n : ℕ) (x : CausalHistory R Y (n+1)) :
    toTrajectoryPrefix (n+1) x =
      _root_.IicProdIoc n (n+1) (toTrajectoryPrefix n x.1, piSingleton n x) := by
  ext i
  by_cases hi : i.1 ≤ n
  · simp only [toTrajectoryPrefix, _root_.IicProdIoc, hi, dite_true]
    rw [truncateTo_succ hi]
    rfl
  · obtain ⟨i, hiUpper⟩ := i
    have hiEq : i = n+1 := by
      have hu : i ≤ n+1 := Finset.mem_Iic.mp hiUpper
      change ¬i ≤ n at hi
      omega
    subst i
    simp [_root_.IicProdIoc, piSingleton]

end CausalHistory

namespace CausalPolicy

noncomputable section

variable {R Y : Type u} {A : Type*} [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace A]

/-- Extend a prefix of the history trajectory by one causal observation. -/
def trajectoryStep (policy : CausalPolicy R Y A) (P : Kernel A Y) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → CausalHistory R Y i) (CausalHistory R Y (n+1)) :=
  let i : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  (policy.advanceKernel P n).comap (fun p => p i) (measurable_pi_apply i)

instance (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P] (n : ℕ) :
    IsMarkovKernel (policy.trajectoryStep P n) := by
  unfold trajectoryStep
  infer_instance

/-- The law of the whole trajectory restarted at a fixed observed history.
Ionescu--Tulcea extends the causal kernels on all finite histories. -/
def trajectoryRestart (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P] (n : ℕ) :
    Kernel (CausalHistory R Y n) ((i : ℕ) → CausalHistory R Y i) :=
  (Kernel.traj (policy.trajectoryStep P) n).comap (CausalHistory.toTrajectoryPrefix n)
    (CausalHistory.measurable_toTrajectoryPrefix n)

instance (policy : CausalPolicy R Y A) (P : Kernel A Y) [IsMarkovKernel P] (n : ℕ) :
    IsMarkovKernel (policy.trajectoryRestart P n) := by
  unfold trajectoryRestart
  infer_instance

private theorem partialTraj_advance (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n : ℕ) :
    (Kernel.partialTraj (policy.trajectoryStep P) n (n+1)).comap
        (CausalHistory.toTrajectoryPrefix n) (CausalHistory.measurable_toTrajectoryPrefix n) =
      (policy.advanceKernel P n).map (CausalHistory.toTrajectoryPrefix (n+1)) := by
  ext x S hS
  rw [Kernel.comap_apply, Kernel.partialTraj_succ_self,
    Kernel.map_apply' _ (by fun_prop) _ hS,
    Kernel.id_prod_apply' _ _ (hS.preimage (by fun_prop)),
    Kernel.map_apply' _ (by fun_prop) _ ((hS.preimage (by fun_prop)).preimage (by fun_prop)),
    trajectoryStep, Kernel.comap_apply, CausalHistory.toTrajectoryPrefix_last,
    Kernel.map_apply' _ (CausalHistory.measurable_toTrajectoryPrefix _) _ hS]
  let L (p : CausalHistory R Y n × Y) :=
    _root_.IicProdIoc n (n+1) (CausalHistory.toTrajectoryPrefix n x,
      piSingleton n (show CausalHistory R Y (n+1) from p))
  let G (p : CausalHistory R Y n × Y) :=
    CausalHistory.toTrajectoryPrefix (n+1) (show CausalHistory R Y (n+1) from p)
  have hL : Measurable L :=
    measurable_IicProdIoc.comp (measurable_const.prodMk (piSingleton n).measurable)
  have hG : Measurable G := CausalHistory.measurable_toTrajectoryPrefix _
  let K := Kernel.id ×ₖ P.comap (policy.next n) (policy.next_measurable n)
  change K x (L ⁻¹' S) = K x (G ⁻¹' S)
  unfold K
  rw [Kernel.id_prod_apply' _ _ (hS.preimage hL), Kernel.id_prod_apply' _ _ (hS.preimage hG)]
  congr 1
  ext y
  change L (x,y) ∈ S ↔ G (x,y) ∈ S
  have hEq : L (x,y) = G (x,y) :=
    (CausalHistory.toTrajectoryPrefix_succ n (show CausalHistory R Y (n+1) from (x,y))).symm
  rw [hEq]

private theorem partialTraj_restart (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n : ℕ) : ∀ k,
    (Kernel.partialTraj (policy.trajectoryStep P) n (n+k)).comap
        (CausalHistory.toTrajectoryPrefix n) (CausalHistory.measurable_toTrajectoryPrefix n) =
      (policy.restartKernel P n k).map (CausalHistory.toTrajectoryPrefix (n+k))
  | 0 => by
      change (Kernel.partialTraj (policy.trajectoryStep P) n n).comap _ _ =
        Kernel.id.map (CausalHistory.toTrajectoryPrefix (R := R) (Y := Y) n)
      rw [Kernel.partialTraj_self, Kernel.id_comap,
        Kernel.id_map (CausalHistory.measurable_toTrajectoryPrefix n)]
  | k+1 => by
      let hpre := CausalHistory.measurable_toTrajectoryPrefix (R := R) (Y := Y) n
      let π := CausalHistory.toTrajectoryPrefix (R := R) (Y := Y) n
      change (Kernel.partialTraj (policy.trajectoryStep P) n (n+k+1)).comap π hpre =
        (policy.advanceKernel P (n+k) ∘ₖ policy.restartKernel P n k).map
          (CausalHistory.toTrajectoryPrefix (n+k+1))
      rw [Kernel.partialTraj_succ_eq_comp (Nat.le_add_right n k),
        ← Kernel.comp_deterministic_eq_comap, Kernel.comp_assoc,
        Kernel.comp_deterministic_eq_comap, partialTraj_restart policy P n k,
        Kernel.comp_map _ _ (CausalHistory.measurable_toTrajectoryPrefix _),
        partialTraj_advance policy P (n+k), Kernel.map_comp]

/-- The finite prefix of a restarted trajectory is the tuple of
prefixes of the restarted finite history. -/
theorem trajectoryRestart_map_prefix (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n k : ℕ) :
    (policy.trajectoryRestart P n).map (frestrictLe (n+k)) =
      (policy.restartKernel P n k).map (CausalHistory.toTrajectoryPrefix (n+k)) := by
  unfold trajectoryRestart
  rw [← Kernel.comap_map_comm _ (CausalHistory.measurable_toTrajectoryPrefix n)
    (measurable_frestrictLe (n+k)), Kernel.traj_map_frestrictLe, partialTraj_restart]

/-- The complete continuation has the current history as its entry marginal. -/
theorem trajectoryRestart_map_entry (policy : CausalPolicy R Y A) (P : Kernel A Y)
    [IsMarkovKernel P] (n : ℕ) :
    (policy.trajectoryRestart P n).map (fun x => x n) = Kernel.id := by
  let last : ((i : Finset.Iic n) → CausalHistory R Y i) → CausalHistory R Y n :=
    fun x => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hm : Measurable last := measurable_pi_apply _
  change ((Kernel.traj (policy.trajectoryStep P) n).comap (CausalHistory.toTrajectoryPrefix n)
    (CausalHistory.measurable_toTrajectoryPrefix n)).map (last ∘ frestrictLe n) = Kernel.id
  rw [← Kernel.comap_map_comm _ (CausalHistory.measurable_toTrajectoryPrefix n)
      (hm.comp (measurable_frestrictLe n)),
    Kernel.map_comp_right _ (measurable_frestrictLe n) hm,
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.id_map hm,
    ← Kernel.comp_deterministic_eq_comap, Kernel.deterministic_comp_deterministic]
  ext x : 1
  rw [Kernel.deterministic_apply, Kernel.id_apply]
  exact congrArg Measure.dirac (CausalHistory.toTrajectoryPrefix_last n x)

end

end CausalPolicy

namespace CausalTrace

noncomputable section

variable {Ω A : Type*} {R Y : Type u} [mΩ : MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace Y] [MeasurableSpace A]

/-- The measurable trajectory of all observed histories. -/
def trajectory (trace : CausalTrace Ω R Y) (ω : Ω) (n : ℕ) : CausalHistory R Y n :=
  trace.atTime n ω

theorem measurable_trajectory (trace : CausalTrace Ω R Y) : Measurable trace.trajectory :=
  Measurable.of_eval trace.measurable_atTime

private theorem trajectoryPrefix_eq (trace : CausalTrace Ω R Y) (n : ℕ) :
    frestrictLe n ∘ trace.trajectory = CausalHistory.toTrajectoryPrefix n ∘ trace.atTime n := by
  funext ω i
  change trace.atTime i ω = CausalHistory.truncateTo (Finset.mem_Iic.mp i.2) (trace.atTime n ω)
  have heq {l m : ℕ} (h : l ≤ m) :
      CausalHistory.truncateTo h (trace.atTime m ω) = trace.atTime l ω := by
    induction h using Nat.leRec with
    | refl => rw [CausalHistory.truncateTo_self]; rfl
    | le_succ_of_le h ih =>
      rw [CausalHistory.truncateTo_succ h]
      change CausalHistory.truncateTo h (trace.atTime (_+1) ω).1 = _
      rw [trace.coherent]
      exact ih
  exact (heq (Finset.mem_Iic.mp i.2)).symm

/-- The full trajectory law is an explicit mixture of the continuation
kernels against the measured entry histories. No regular conditional
probability existence hypothesis on the observation space is needed. -/
theorem HasCausalLaw.map_trajectory_restart_on {trace : CausalTrace Ω R Y} {μ : Measure Ω}
    [IsFiniteMeasure μ] {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : trace.HasCausalLaw μ policy P) (n : ℕ) {E : Set Ω}
    (hE : MeasurableSet[trace.historySigma n] E) :
    (μ.restrict E).map trace.trajectory = policy.trajectoryRestart P n ∘ₘ
      (μ.restrict E).map (trace.atTime n) := by
  let F (m : ℕ) := ((μ.restrict E).map trace.trajectory).map (frestrictLe m)
  have hfun : ∀ m, F m = ((μ.restrict E).map (trace.atTime m)).map (CausalHistory.toTrajectoryPrefix m) := by
    intro m
    dsimp only [F]
    rw [Measure.map_map (measurable_frestrictLe m) trace.measurable_trajectory,
      trajectoryPrefix_eq trace, ← Measure.map_map (CausalHistory.measurable_toTrajectoryPrefix m)
        (trace.measurable_atTime m)]
  have hprojective : IsProjectiveMeasureFamily (inducedFamily F) := by
    apply isProjectiveMeasureFamily_inducedFamily
    intro i j hij
    dsimp only [F]
    rw [Measure.map_map (measurable_frestrictLe₂ hij) (measurable_frestrictLe j),
      frestrictLe₂_comp_frestrictLe hij]
  have : ∀ m, IsFiniteMeasure (F m) := by intro m; dsimp [F]; infer_instance
  have hOriginal : IsProjectiveLimit ((μ.restrict E).map trace.trajectory) (inducedFamily F) :=
    (isProjectiveLimit_nat_iff hprojective _).mpr fun m => (inducedFamily_Iic F m).symm
  apply hOriginal.unique
  apply (isProjectiveLimit_nat_iff' hprojective _ n).mpr
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [inducedFamily_Iic, hfun, h.map_atTime_restart_on n k hE, Measure.map_comp _ _
      (CausalHistory.measurable_toTrajectoryPrefix _), ← CausalPolicy.partialTraj_restart]
  have heq : (policy.trajectoryRestart P n).map (frestrictLe (n+k)) =
      (Kernel.partialTraj (policy.trajectoryStep P) n (n+k)).comap
        (CausalHistory.toTrajectoryPrefix n) (CausalHistory.measurable_toTrajectoryPrefix n) := by
    unfold CausalPolicy.trajectoryRestart
    rw [← Kernel.comap_map_comm _ (CausalHistory.measurable_toTrajectoryPrefix n)
        (measurable_frestrictLe (n+k)), Kernel.traj_map_frestrictLe]
  rw [Measure.map_comp _ _ (measurable_frestrictLe (n+k)), heq]


/-- Integrate a measurable test of the entire future on an entry-history
condition. The explicit restart law handles arbitrary measurable spaces. -/
theorem HasCausalLaw.setLIntegral_trajectory_restart {trace : CausalTrace Ω R Y} {μ : Measure Ω}
    [IsFiniteMeasure μ] {policy : CausalPolicy R Y A} {P : Kernel A Y} [IsMarkovKernel P]
    (h : trace.HasCausalLaw μ policy P) (n : ℕ) {E : Set Ω}
    (hE : MeasurableSet[trace.historySigma n] E)
    {f : ((i : ℕ) → CausalHistory R Y i) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in E, f (trace.trajectory ω) ∂μ =
      ∫⁻ ω in E, ∫⁻ y, f y ∂policy.trajectoryRestart P n (trace.atTime n ω) ∂μ := by
  rw [← lintegral_map hf trace.measurable_trajectory, h.map_trajectory_restart_on n hE]
  rw [Measure.lintegral_bind (policy.trajectoryRestart P n).aemeasurable hf.aemeasurable,
    lintegral_map hf.lintegral_kernel (trace.measurable_atTime n)]

/-- The full-trajectory conditional law at a random entry time, obtained
by gluing the identities on the stopping-time slices. -/
theorem HasCausalLaw.setLIntegral_stopped_trajectory_restart {trace : CausalTrace Ω R Y}
    {μ : Measure Ω} [IsFiniteMeasure μ] {policy : CausalPolicy R Y A} {P : Kernel A Y}
    [IsMarkovKernel P] (h : trace.HasCausalLaw μ policy P) (τ : Ω → ℕ) (E : Set Ω)
    (hE : ∀ n, MeasurableSet[trace.historySigma n] (E ∩ {ω | τ ω = n}))
    (f : ℕ → ((i : ℕ) → CausalHistory R Y i) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    ∫⁻ ω in E, f (τ ω) (trace.trajectory ω) ∂μ =
      ∫⁻ ω in E, ∫⁻ y, f (τ ω) y ∂policy.trajectoryRestart P (τ ω) (trace.atTime (τ ω) ω) ∂μ := by
  let S (n : ℕ) := E ∩ {ω | τ ω = n}
  have hS (n : ℕ) : MeasurableSet (S n) := trace.historySigma_le n _ (hE n)
  have hdis : Pairwise (Disjoint on S) := by
    intro n j hne
    exact Set.disjoint_left.mpr (fun _ hn hj => hne (hn.2.symm.trans hj.2))
  have hcover : (⋃ n, S n) = E := by
    ext ω
    simp [S]
  rw [← hcover, lintegral_iUnion hS hdis, lintegral_iUnion hS hdis]
  apply tsum_congr
  intro n
  calc
    _ = ∫⁻ ω in S n, f n (trace.trajectory ω) ∂μ :=
      setLIntegral_congr_fun (hS n) (fun ω hω => by rw [hω.2])
    _ = ∫⁻ ω in S n, ∫⁻ y, f n y ∂policy.trajectoryRestart P n (trace.atTime n ω) ∂μ :=
      h.setLIntegral_trajectory_restart n (hE n) (hf n)
    _ = _ := setLIntegral_congr_fun (hS n) (fun ω hω => by rw [hω.2])

end

end CausalTrace

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
