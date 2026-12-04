module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.TapeProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy

noncomputable section

universe u

variable {R Y : Type u} [MeasurableSpace R] [MeasurableSpace Y]

/-- Form the nested observation history from the seed and the first
finite segment of a chronological sample sequence. -/
def historyOfVector : (n : ℕ) → R × (Fin n → Y) → CausalHistory R Y n
  | 0 => Prod.fst
  | n+1 => fun z =>
    (historyOfVector n (z.1,fun j => z.2 j.castSucc),z.2 (Fin.last n))

theorem measurable_historyOfVector : ∀ n, Measurable (historyOfVector (R := R) (Y := Y) n)
  | 0 => measurable_fst
  | n+1 =>
    (((measurable_historyOfVector n).comp (measurable_fst.prodMk
      (Measurable.of_eval fun j => (measurable_pi_apply j.castSucc).comp measurable_snd))).prodMk
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd))

variable {A : Type*} [MeasurableSpace A] [DecidableEq A] [Countable A] [MeasurableSingletonClass A]
    (p : CausalPolicy R Y A)

theorem tapeHistory_schedulePolicy_eq_vector (act : ℕ → A) (z : R × (A × ℕ → Y)) :
    ∀ n, (p.schedulePolicy act).tapeHistory n z =
      historyOfVector n (z.1,fun j => z.2 (scheduledAddress act j.val))
  | 0 => rfl
  | n+1 => by
    let x := (p.schedulePolicy act).tapeHistory n z
    change (x,z.2 (act n,(p.schedulePolicy act).actionCount n x (act n))) =
      (historyOfVector n (z.1,fun j => z.2 (scheduledAddress act j.val)),
        z.2 (scheduledAddress act n))
    rw [p.actionCount_schedulePolicy_eq act (act n) n x]
    rw [show x = _ from tapeHistory_schedulePolicy_eq_vector act z n]
    rfl

private theorem infinitePi_prefix_indep_next (μ : ℕ → Measure Y)
    [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) :
    IndepFun (fun z : ℕ → Y => fun j : Fin n => z j.val) (fun z => z n)
      (Measure.infinitePi μ) := by
  let S := Set.Iio n
  let T : Set ℕ := {n}
  have hST : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    have hEq : u = n := hv
    subst u
    exact (Nat.lt_irrefl n) hu
  have hInd : iIndepFun (fun (j : ℕ) (z : ℕ → Y) => z j) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ y => y) (fun _ => measurable_id)
  have h := hInd.indepFun_set S T hST (fun j => measurable_pi_apply j)
  let f (z : S → Y) (j : Fin n) := z ⟨j.val,j.isLt⟩
  let g (z : T → Y) := z ⟨n,rfl⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hg : Measurable g := measurable_pi_apply _
  exact h.comp hf hg

private theorem independent_prefix_step (seed : Measure R) [IsProbabilityMeasure seed]
    (μ : ℕ → Measure Y) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) :
    (seed.prod (Measure.infinitePi μ)).map
      (fun z => (historyOfVector n (z.1,fun j => z.2 j.val),z.2 n)) =
      ((seed.prod (Measure.infinitePi μ)).map
        (fun z => historyOfVector n (z.1,fun j => z.2 j.val))).prod (μ n) := by
  let tape := Measure.infinitePi μ
  let f (z : ℕ → Y) (j : Fin n) := z j.val
  let g (z : ℕ → Y) := z n
  let F := Prod.map (id : R → R) (fun z => (f z,g z))
  let assoc := (MeasurableEquiv.prodAssoc : (R × (Fin n → Y)) × Y ≃ᵐ R × (Fin n → Y) × Y).symm
  have hf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply j.val
  have hg : Measurable g := measurable_pi_apply _
  have hF : Measurable F := measurable_id.prodMap (hf.prodMk hg)
  have hfg : tape.map (fun z => (f z,g z)) = (tape.map f).prod (μ n) := by
    rw [IndepFun.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable (infinitePi_prefix_indep_next μ n)]
    exact congrArg ((tape.map f).prod) (Measure.infinitePi_map_eval μ n)
  have hMap : (seed.prod tape).map F = seed.prod ((tape.map f).prod (μ n)) := by
    change (seed.prod tape).map (Prod.map id (fun z => (f z,g z))) = _
    rw [← Measure.map_prod_map seed tape measurable_id (hf.prodMk hg),Measure.map_id,hfg]
  have hAssoc : (seed.prod ((tape.map f).prod (μ n))).map assoc =
      (seed.prod (tape.map f)).prod (μ n) :=
    (measurePreserving_prodAssoc seed (tape.map f) (μ n)).symm.map_eq
  have hCombined : (seed.prod tape).map (assoc ∘ F) = (seed.prod (tape.map f)).prod (μ n) := by
    rw [← Measure.map_map assoc.measurable hF,hMap,hAssoc]
  have hPrefix : (seed.prod tape).map (fun z => historyOfVector n (z.1,f z.2)) =
      (seed.prod (tape.map f)).map (historyOfVector n) := by
    change (seed.prod tape).map (historyOfVector n ∘ Prod.map id f) = _
    rw [← Measure.map_map (measurable_historyOfVector n) (measurable_id.prodMap hf),
      ← Measure.map_prod_map seed tape measurable_id hf,Measure.map_id]
  let G := Prod.map (historyOfVector (R := R) (Y := Y) n) (id : Y → Y)
  change (seed.prod tape).map (G ∘ assoc ∘ F) = _
  rw [← Measure.map_map ((measurable_historyOfVector n).prodMap measurable_id)
      (assoc.measurable.comp hF),hCombined,
    ← Measure.map_prod_map (seed.prod (tape.map f)) (μ n) (measurable_historyOfVector n) measurable_id,
    Measure.map_id,← hPrefix]

/-- A deterministic schedule replayed on the action tapes has exactly
its actual finite causal history law. -/
theorem tapeHistory_schedulePolicy_map (P : Kernel A Y) [IsMarkovKernel P] (act : ℕ → A) :
    ∀ n, (p.tapeLaw P).map ((p.schedulePolicy act).tapeHistory n) =
      (p.schedulePolicy act).historyLaw P n := by
  let μ (n : ℕ) := P (act n)
  letI : ∀ n, IsProbabilityMeasure (μ n) := fun _ => inferInstance
  letI : IsProbabilityMeasure p.seed := p.seed_probability
  have h (n : ℕ) : (p.tapeLaw P).map ((p.schedulePolicy act).tapeHistory n) =
      (p.seed.prod (Measure.infinitePi μ)).map (fun z => historyOfVector n (z.1,fun j => z.2 j.val)) := by
    let f (z : R × (ℕ → Y)) := historyOfVector n (z.1,fun j => z.2 j.val)
    let g (z : R × (A × ℕ → Y)) := (z.1,fun n => z.2 (scheduledAddress act n))
    have hf : Measurable f := (measurable_historyOfVector n).comp
      (measurable_fst.prodMk (Measurable.of_eval fun j => (measurable_pi_apply j.val).comp measurable_snd))
    have hg : Measurable g := measurable_fst.prodMk
      (Measurable.of_eval fun j => (measurable_pi_apply (scheduledAddress act j)).comp measurable_snd)
    have he : (p.schedulePolicy act).tapeHistory n = f ∘ g :=
      funext fun z => p.tapeHistory_schedulePolicy_eq_vector act z n
    rw [he,← Measure.map_map hf hg,p.tapeLaw_map_scheduled_sequence P act]
  intro n
  induction n with
  | zero =>
    rw [h]
    change (p.seed.prod (Measure.infinitePi μ)).map Prod.fst = p.seed
    simp
  | succ n ih =>
    rw [h]
    change (p.seed.prod (Measure.infinitePi μ)).map
      (fun z => (historyOfVector n (z.1,fun j => z.2 j.val),z.2 n)) = _
    rw [independent_prefix_step p.seed μ,← h n,ih]
    change ((p.schedulePolicy act).historyLaw P n).prod (P (act n)) =
      ((p.schedulePolicy act).historyLaw P n) ⊗ₘ (P.comap ((p.schedulePolicy act).next n)
        ((p.schedulePolicy act).next_measurable n))
    rw [← Measure.compProd_const]
    congr 1

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality.CausalPolicy
