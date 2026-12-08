import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.OneBit
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.SharedExtension
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.AdjacentExtension

/-! Successive exact binary pair extensions from a realized initial code. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

structure PairLayer where
  first : ℕ
  last : ℕ
  firstCount : ℕ
  lastCount : ℕ

def PairLayer.profile (P : PairLayer) : List ℕ :=
  List.replicate P.firstCount P.first ++ List.replicate P.lastCount P.last

def PairLayer.weight (P : PairLayer) : ℚ :=
  (P.firstCount : ℚ) / 2 ^ P.first + (P.lastCount : ℚ) / 2 ^ P.last

def planWeight (ps : List PairLayer) : ℚ :=
  (ps.map PairLayer.weight).sum

theorem planWeight_nonneg (ps : List PairLayer) : 0 ≤ planWeight ps := by
  induction ps with
  | nil => exact le_rfl
  | cons P ps ih =>
    change 0 ≤ P.weight + planWeight ps
    have h : 0 ≤ P.weight := by unfold PairLayer.weight; positivity
    linarith


/-- The spacing conditions available for appending a binary pair. -/
inductive PairSpacing (m k L : ℕ) : Prop
  | shared (hLo : 3 * k ≤ 2 * L) (hHi : L + m ≤ 2 * k) : PairSpacing m k L
  | oneBit (hk : 2 * m ≤ k) (hl : L = 2 * k - 1) : PairSpacing m k L
  | adjacent (hk : 2 * m + 2 + adjacentWindow m ≤ k) (hl : L = k + 1) : PairSpacing m k L

private theorem PairSpacing.bounds {m k L : ℕ} (hm : 1 ≤ m) (h : PairSpacing m k L) :
    m ≤ L ∧ k ≤ L := by
  cases h <;> omega

private theorem PairSpacing.extension {C : List (List Bool)} {m k L r s : ℕ}
    (hS : PairSpacing m k L) (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m)
    (hm : 1 ≤ m) (hK : kraft C + (r : ℚ) / 2 ^ k + (s : ℚ) / 2 ^ L ≤ 3 / 4) :
    ExtendsBy C k L r s := by
  cases hS with
  | shared hLo hHi =>
    exact extendsBy_twoLayer (by decide) hC hCm hm hLo hHi (by simpa using hK)
  | oneBit hk hL =>
    subst L
    exact extendsBy_oneBit hC hCm hm hk hK
  | adjacent hk hL =>
    subst L
    exact extendsBy_adjacent hC hCm hm hk hK

/-- Each successive pair uses a permissible spacing from the previous maximum. -/
inductive PairPlan : ℕ → List PairLayer → Prop
  | nil (m : ℕ) : PairPlan m []
  | cons {m : ℕ} {P : PairLayer} {ps : List PairLayer} (hm : 1 ≤ m)
      (hSpacing : PairSpacing m P.first P.last)
      (hTail : PairPlan P.last ps) : PairPlan m (P :: ps)


theorem kraft_append {α : Type*} [Fintype α] (C D : List (List α)) :
    kraft (C ++ D) = kraft C + kraft D := by
  simp [kraft, List.sum_append]

theorem kraft_layer {C : List (List Bool)} {r k : ℕ}
    (hC : C.map List.length = List.replicate r k) : kraft C = (r : ℚ) / 2 ^ k := by
  change ((C.map ((fun l => ((Fintype.card Bool : ℚ) ^ l)⁻¹) ∘ List.length)).sum) = _
  rw [← List.map_map, hC]
  simp [List.sum_replicate, nsmul_eq_mul, div_eq_mul_inv]

/-- A sequence of permissible pairs can be appended without changing any of the
previous words whenever the final Kraft budget is at most 3/4. -/
theorem extendsBy_pairPlan {m : ℕ} {ps : List PairLayer} (hp : PairPlan m ps)
    {C : List (List Bool)} (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m)
    (hK : kraft C + planWeight ps ≤ 3 / 4) :
    ∃ E : List (List Bool), IsBifix (C ++ E) ∧ E.map List.length = ps.flatMap PairLayer.profile := by
  induction hp generalizing C with
  | nil =>
    exact ⟨[], by simpa using hC, rfl⟩
  | cons hm hSpacing hTail ih =>
    rename_i m P ps
    have ht : 0 ≤ planWeight ps := planWeight_nonneg ps
    change kraft C + (P.weight + planWeight ps) ≤ 3 / 4 at hK
    have hP : kraft C + (P.firstCount : ℚ) / 2 ^ P.first +
        (P.lastCount : ℚ) / 2 ^ P.last ≤ 3 / 4 := by
      unfold PairLayer.weight at hK
      linarith
    obtain ⟨D, E, hC', hD, hE'⟩ := hSpacing.extension hC hCm hm hP
    obtain ⟨hmL, hkL⟩ := hSpacing.bounds hm
    have hC'm : ∀ c ∈ C ++ D ++ E, c.length ≤ P.last := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · have h := hCm c hc
          omega
        · have h := (List.eq_replicate_iff.mp hD).2 _ (List.mem_map_of_mem hc)
          omega
      · have h := (List.eq_replicate_iff.mp hE').2 _ (List.mem_map_of_mem hc)
        omega
    have hK' : kraft (C ++ D ++ E) + planWeight ps ≤ 3 / 4 := by
      rw [kraft_append, kraft_append, kraft_layer hD, kraft_layer hE']
      unfold PairLayer.weight at hK
      linarith
    obtain ⟨T, hT, hmT⟩ := ih hC' hC'm hK'
    refine ⟨D ++ E ++ T, by simpa [List.append_assoc] using hT, ?_⟩
    simp [List.map_append, hD, hE', hmT, PairLayer.profile, List.append_assoc]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
