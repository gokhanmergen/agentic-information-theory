module

public import InfoTheory.PaperProofs.ActiveTestingSwitchingDualitySupport.FixedFallback

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.ActiveTestingSwitchingDuality

noncomputable section

universe u

namespace CausalHistory

variable {R R' Y : Type u} [MeasurableSpace R] [MeasurableSpace R'] [MeasurableSpace Y]

theorem measurable_mapRestartSeed {f : R → R'} (hf : Measurable f) :
    ∀ n, Measurable (mapRestartSeed (Y := Y) f n)
  | 0 => hf
  | n+1 => ((measurable_mapRestartSeed hf n).comp measurable_fst).prodMk measurable_snd

omit [MeasurableSpace R] [MeasurableSpace Y] in
theorem truncateTo_next {n m : ℕ} (h : n ≤ m) (x : CausalHistory R Y (m+1)) :
    truncateTo (Nat.le_succ_of_le h) x = truncateTo h x.1 := by
  unfold truncateTo
  rw [Nat.leRec_succ]
  rfl

end CausalHistory

namespace CausalTrace

variable {Ω : Type*} {R R' Y : Type u} [MeasurableSpace Ω] [MeasurableSpace R]
  [MeasurableSpace R'] [MeasurableSpace Y]

/-- Change the initial seed of an observation trace. Its observations at all
positive times are unchanged. -/
def mapRestartSeed (tr : CausalTrace Ω R Y) {f : R → R'} (hf : Measurable f) :
    CausalTrace Ω R' Y where
  atTime n ω := CausalHistory.mapRestartSeed f n (tr.atTime n ω)
  measurable_atTime n := (CausalHistory.measurable_mapRestartSeed hf n).comp (tr.measurable_atTime n)
  coherent n ω := by
    change CausalHistory.mapRestartSeed f n (tr.atTime (n+1) ω).1 = _
    rw [tr.coherent]

theorem truncateTo_atTime (tr : CausalTrace Ω R Y) {n m : ℕ} (h : n ≤ m) (ω : Ω) :
    CausalHistory.truncateTo h (tr.atTime m ω) = tr.atTime n ω := by
  induction h using Nat.leRec with
  | refl => simp [CausalHistory.truncateTo_self]
  | le_succ_of_le h ih =>
    rw [CausalHistory.truncateTo_next h, tr.coherent, ih]

end CausalTrace

namespace FiniteController

variable {R Y A S U : Type u} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace R] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace U]

variable (p : FiniteController R Y S A) (f : A → FiniteController PUnit.{u+1} Y U A)

/-- The actual predecessor of the next sample, with the external initial
action used if the prefix stopped before taking its first sample. -/
def splicePredecessor (a₀ : A) : (n : ℕ) → CausalHistory R Y n → A
  | 0 => fun _ => a₀
  | n+1 => fun x => p.action (p.replay n x.1)

theorem measurable_splicePredecessor (a₀ : A) :
    ∀ n, Measurable (p.splicePredecessor a₀ n)
  | 0 => measurable_const
  | n+1 => p.action_measurable.comp ((p.measurable_replay n).comp measurable_fst)

def spliceEnter (s : S) (a : A) : S ⊕ (A × U) :=
  if p.announcement s = 2 then .inr (a,(f a).initial PUnit.unit) else .inl s

theorem measurable_spliceEnter :
    Measurable (fun z : S × A => p.spliceEnter f z.1 z.2) := by
  refine Measurable.ite ((p.announcement_measurable.comp measurable_fst)
    (measurableSet_singleton 2)) ?_ (measurable_inl.comp measurable_fst)
  exact measurable_inr.comp ((measurable_of_countable
    (fun a : A => (a,(f a).initial PUnit.unit))).comp measurable_snd)

def spliceUpdate : (S ⊕ (A × U)) × Y → S ⊕ (A × U)
  | (.inl s,y) => p.spliceEnter f (p.update (s,y)) (p.action s)
  | (.inr (a,s),y) => .inr (a,(f a).update (s,y))

theorem measurable_spliceUpdate : Measurable (p.spliceUpdate f) := by
  let g₁ (z : S × Y) := p.spliceEnter f (p.update z) (p.action z.1)
  let g₂ (z : A × U × Y) : S ⊕ (A × U) := .inr (z.1,(f z.1).update z.2)
  have h₁ : Measurable g₁ :=
    (p.measurable_spliceEnter f).comp (p.update_measurable.prodMk (p.action_measurable.comp measurable_fst))
  have h₂ : Measurable g₂ := by
    apply measurable_from_prod_countable_right
    intro a
    exact measurable_inr.comp (measurable_const.prodMk (f a).update_measurable)
  let regroup : MeasurableEquiv ((A × U) × Y) (A × U × Y) := MeasurableEquiv.prodAssoc
  have hForm : p.spliceUpdate f =
      Sum.elim g₁ (g₂ ∘ regroup) ∘ MeasurableEquiv.sumProdDistrib S (A×U) Y := by
    funext z
    rcases z with ⟨s | ⟨a,s⟩, y⟩ <;> rfl
  rw [hForm]
  exact (h₁.sumElim (h₂.comp regroup.measurable)).comp
    (MeasurableEquiv.sumProdDistrib S (A×U) Y).measurable

def spliceAnnouncement (target : ℕ) : S ⊕ (A × U) → ℕ
  | .inl s => if p.announcement s = 0 then 0 else target+1
  | .inr (a,z) => (f a).announcement z

theorem measurable_spliceAnnouncement (target : ℕ) :
    Measurable (p.spliceAnnouncement f target) := by
  refine (Measurable.ite (p.announcement_measurable (measurableSet_singleton 0))
    measurable_const measurable_const).sumElim ?_
  exact measurable_from_prod_countable_right fun a => (f a).announcement_measurable

def spliceRank : S ⊕ (A × U) → ℕ
  | .inl s => p.rank s + (∑ a, (f a).rank ((f a).initial PUnit.unit)) + 1
  | .inr (a,s) => (f a).rank s

theorem spliceRank_lt (target : ℕ) (z : S ⊕ (A × U))
    (h : p.spliceAnnouncement f target z = 0) (y : Y) :
    p.spliceRank f (p.spliceUpdate f (z,y)) < p.spliceRank f z := by
  classical
  cases z with
  | inl s =>
    have h₀ : p.announcement s = 0 := by simpa [spliceAnnouncement] using h
    change p.spliceRank f (p.spliceEnter f (p.update (s,y)) (p.action s)) < _
    unfold spliceEnter
    split
    · change (f (p.action s)).rank ((f (p.action s)).initial PUnit.unit) <
        p.rank s + (∑ a, (f a).rank ((f a).initial PUnit.unit)) + 1
      have hn := Finset.single_le_sum
        (f := fun a => (f a).rank ((f a).initial PUnit.unit))
        (fun a _ => Nat.zero_le _) (Finset.mem_univ (p.action s))
      omega
    · change p.rank (p.update (s,y)) + _ + 1 < p.rank s + _ + 1
      have hn := p.progress s h₀ y
      omega
  | inr az =>
    obtain ⟨a,z⟩ := az
    exact (f a).progress z h y

/-- Compose a finite acceptance/restart prefix and a fresh deterministic
continuation for every possible preceding action. Raw prefix announcement two
enters the continuation. Any other nonzero announcement accepts the target. -/
def spliceFallback (a₀ : A) (target : ℕ) : FiniteController R Y (S ⊕ (A × U)) A where
  initial r := p.spliceEnter f (p.initial r) a₀
  action := Sum.elim p.action fun az => (f az.1).action az.2
  update := p.spliceUpdate f
  announcement := p.spliceAnnouncement f target
  rank := p.spliceRank f
  initial_measurable := (p.measurable_spliceEnter f).comp
    (p.initial_measurable.prodMk measurable_const)
  action_measurable := p.action_measurable.sumElim
    (measurable_from_prod_countable_right fun a => (f a).action_measurable)
  update_measurable := p.measurable_spliceUpdate f
  announcement_measurable := p.measurable_spliceAnnouncement f target
  progress := p.spliceRank_lt f target

variable (a₀ : A) (target : ℕ)

theorem splice_replay_prefix (n : ℕ) (x : CausalHistory R Y n)
    (h : ∀ k (hk : k < n), p.announcement (p.replay k
      (CausalHistory.truncateTo hk.le x)) = 0) :
    (p.spliceFallback f a₀ target).replay n x =
      p.spliceEnter f (p.replay n x) (p.splicePredecessor a₀ n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh (k : ℕ) (hk : k < n) :
        p.announcement (p.replay k (CausalHistory.truncateTo hk.le x.1)) = 0 := by
      rw [← CausalHistory.truncateTo_next hk.le]
      exact h k (by omega)
    have h₀ : p.announcement (p.replay n x.1) = 0 := by
      have he := h n (Nat.lt_succ_self n)
      rwa [CausalHistory.truncateTo_next (le_refl n), CausalHistory.truncateTo_self] at he
    change p.spliceUpdate f ((p.spliceFallback f a₀ target).replay n x.1,x.2) = _
    rw [ih _ hh]
    simp [spliceEnter,h₀,spliceUpdate,splicePredecessor,replay]
    rfl

/-- At every time before the prefix announces, the actions of the spliced
controller coincide with the prefix actions. -/
theorem splice_replay_wait (n : ℕ) (x : CausalHistory R Y n)
    (h : ∀ k (hk : k < n), p.announcement (p.replay k
      (CausalHistory.truncateTo hk.le x)) = 0)
    (h₀ : p.announcement (p.replay n x) = 0) :
    (p.spliceFallback f a₀ target).replay n x = .inl (p.replay n x) := by
  rw [p.splice_replay_prefix f a₀ target n x h]
  simp [spliceEnter,h₀]

/-- Every continuation uses its own fresh observations. The predecessor
selected at the first restart is held fixed in the composition. -/
theorem splice_replay_restart (n k : ℕ) (y : CausalHistory R Y (n+k))
    (h : ∀ m (hm : m < n), p.announcement (p.replay m
      (CausalHistory.truncateTo hm.le (CausalHistory.truncate n k y))) = 0)
    (h₂ : p.announcement (p.replay n (CausalHistory.truncate n k y)) = 2) :
    let a := p.splicePredecessor a₀ n (CausalHistory.truncate n k y)
    let tail := (CausalHistory.extendEquiv n k).symm y
    (p.spliceFallback f a₀ target).replay (n+k) y =
      .inr (a,(f a).replay k (CausalHistory.mapRestartSeed (fun _ => PUnit.unit) k tail)) := by
  induction k with
  | zero =>
    simp only [CausalHistory.truncate,id_eq,Nat.add_zero] at h h₂ ⊢
    rw [p.splice_replay_prefix f a₀ target n y h]
    simp [spliceEnter,h₂,replay,CausalHistory.mapRestartSeed]
  | succ k ih =>
    change p.spliceUpdate f ((p.spliceFallback f a₀ target).replay (n+k) y.1,y.2) = _
    rw [ih y.1 h h₂]
    rfl

end FiniteController

end

end InfoTheory.PaperProofs.ActiveTestingSwitchingDuality
