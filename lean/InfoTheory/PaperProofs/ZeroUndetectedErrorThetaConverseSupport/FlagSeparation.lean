import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Geometry

/-! The explicit four-row, five-column separation from the flag relaxation. -/

open scoped BigOperators InfoTheory.Known

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

/-- Compatibility graph of a Boolean input-output support. -/
def supportGraph {X Y : Type*} (S : X → Y → Bool) :
    SimpleGraph {p : X × Y // S p.1 p.2 = true} where
  Adj p q := p.val.1 ≠ q.val.1 ∧ S p.val.1 q.val.2 = true ∧ S q.val.1 p.val.2 = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every supported choice of one incidence per row must retain a theta witness. -/
def InFlagThetaBody {X Y : Type*} [DecidableEq Y] (S : X → Y → Bool)
    (u : {p : X × Y // S p.1 p.2 = true} → ℝ) : Prop :=
  (∀ p, 0 ≤ u p) ∧
    ∀ f : X → Y, (∀ x, S x (f x) = true) →
      InThetaBody (supportGraph S) (fun p => if p.val.2 = f p.val.1 then u p else 0)

/-- The four by five counterexample support. -/
def counterSupport (x : Fin 4) (y : Fin 5) : Bool :=
  if x = 0 then true else
  if x = 1 then decide (y < 3) else
  if x = 2 then decide (2 ≤ y) else decide (y = 0 ∨ 3 ≤ y)

abbrev CounterVertex := {p : Fin 4 × Fin 5 // counterSupport p.1 p.2 = true}

private instance : DecidableRel (supportGraph counterSupport).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def c₀ : CounterVertex := ⟨(0, 0), by decide⟩
private def c₁ : CounterVertex := ⟨(1, 1), by decide⟩
private def c₂ : CounterVertex := ⟨(0, 2), by decide⟩
private def c₃ : CounterVertex := ⟨(2, 3), by decide⟩
private def c₄ : CounterVertex := ⟨(3, 4), by decide⟩

private def counterCycle (i : ZMod 5) : CounterVertex :=
  if i = 0 then c₀ else if i = 1 then c₁ else if i = 2 then c₂ else if i = 3 then c₃ else c₄

private theorem cycle_preserves_adjacency :
    ∀ i j, (cycleGraph 5).Adj i j → (supportGraph counterSupport).Adj (counterCycle i) (counterCycle j) := by
  decide

private def onCycle (v : CounterVertex) : Prop := ∃ i, counterCycle i = v
private instance (v : CounterVertex) : Decidable (onCycle v) :=
  inferInstanceAs (Decidable (∃ i : ZMod 5, counterCycle i = v))

/-- The vector equal to one half on the induced pentagon and zero elsewhere. -/
noncomputable def counterWeight (v : CounterVertex) : ℝ :=
  if onCycle v then 1/2 else 0

private theorem counterWeight_not_theta : ¬ InThetaBody (supportGraph counterSupport) counterWeight := by
  intro h
  have hC : InThetaBody (cycleGraph 5) (fun _ => (1/2 : ℝ)) := by
    convert thetaBody_pullback counterCycle cycle_preserves_adjacency h using 1
    funext i
    simp [counterWeight, onCycle, Function.comp_def]
  obtain ⟨s, hs, hcomp, ht, _⟩ := lovaszTheta_constant (cycleGraph 5)
  rw [InfoTheory.Known.lovaszTheta_cycle5] at ht
  have h := thetaBody_dot_le_one hC hcomp
  have h₅ : (5 : ℝ) * ((1 / 2) * s) ≤ 1 := by
    simpa [nsmul_eq_mul] using h
  have he : Real.sqrt 5 * s = 1 := by rw [ht, inv_mul_cancel₀ hs.ne']
  have hlt : Real.sqrt 5 < (5 : ℝ) / 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    nlinarith [Real.sqrt_nonneg 5, sq_nonneg (Real.sqrt 5 - 5/2)]
  have hm := mul_lt_mul_of_pos_right hlt hs
  linarith

private def colorA (v : CounterVertex) : Prop := v = c₀ ∨ v = c₃
private def colorB (v : CounterVertex) : Prop := v = c₁ ∨ v = c₄
private def colorC (v : CounterVertex) : Prop := v = c₁ ∨ v = c₃
private def colorD (v : CounterVertex) : Prop := v = c₂ ∨ v = c₄

private theorem colorA_independent :
    ∀ p q : CounterVertex, (supportGraph counterSupport).Adj p q → colorA p → ¬ colorA q := by
  rintro p q hp (rfl | rfl) (rfl | rfl) <;> exact (by decide : ¬ (supportGraph counterSupport).Adj _ _) hp

private theorem colorB_independent :
    ∀ p q : CounterVertex, (supportGraph counterSupport).Adj p q → colorB p → ¬ colorB q := by
  rintro p q hp (rfl | rfl) (rfl | rfl) <;> exact (by decide : ¬ (supportGraph counterSupport).Adj _ _) hp

private theorem colorC_independent :
    ∀ p q : CounterVertex, (supportGraph counterSupport).Adj p q → colorC p → ¬ colorC q := by
  rintro p q hp (rfl | rfl) (rfl | rfl) <;> exact (by decide : ¬ (supportGraph counterSupport).Adj _ _) hp

private theorem colorD_independent :
    ∀ p q : CounterVertex, (supportGraph counterSupport).Adj p q → colorD p → ¬ colorD q := by
  rintro p q hp (rfl | rfl) (rfl | rfl) <;> exact (by decide : ¬ (supportGraph counterSupport).Adj _ _) hp

private theorem cycle_list (v : CounterVertex) :
    onCycle v ↔ v = c₀ ∨ v = c₁ ∨ v = c₂ ∨ v = c₃ ∨ v = c₄ := by
  constructor
  · rintro ⟨i, rfl⟩
    simp only [counterCycle]
    split_ifs <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩

private theorem counterWeight_flag : InFlagThetaBody counterSupport counterWeight := by
  classical
  refine ⟨fun p => by unfold counterWeight; split_ifs <;> positivity, fun f _ => ?_⟩
  have hrestrict (A B : CounterVertex → Prop)
      (hA : ∀ p q, (supportGraph counterSupport).Adj p q → A p → ¬ A q)
      (hB : ∀ p q, (supportGraph counterSupport).Adj p q → B p → ¬ B q)
      (hcover : ∀ p : CounterVertex, onCycle p → p.val.2 = f p.val.1 → A p ∨ B p) :
      InThetaBody (supportGraph counterSupport)
        (fun p => if p.val.2 = f p.val.1 then counterWeight p else 0) := by
    have h := (thetaBody_convex (supportGraph counterSupport))
      (thetaBody_indicator A hA) (thetaBody_indicator B hB)
      (show 0 ≤ (1/2 : ℝ) by norm_num) (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    apply thetaBody_downward h
    · intro p
      unfold counterWeight
      split_ifs <;> positivity
    · intro p
      by_cases hp : onCycle p
      · by_cases hsel : p.val.2 = f p.val.1
        · rcases hcover p hp hsel with ha | hb
          · change _ ≤ (1/2 : ℝ) * (if A p then 1 else 0) + (1/2 : ℝ) * ite (B p) 1 0
            by_cases hb : B p <;> norm_num [counterWeight, hp, hsel, ha, hb]
          · change _ ≤ (1/2 : ℝ) * (if A p then 1 else 0) + (1/2 : ℝ) * ite (B p) 1 0
            by_cases ha : A p <;> norm_num [counterWeight, hp, hsel, ha, hb]
        · simpa [hsel] using thetaBody_nonneg h p
      · simpa [counterWeight, hp] using thetaBody_nonneg h p
  by_cases hsel : f 0 = 0
  · apply hrestrict colorA colorB colorA_independent colorB_independent
    intro p hp h
    rcases (cycle_list p).mp hp with rfl | rfl | rfl | rfl | rfl
    · simp [colorA]
    · simp [colorB]
    · change (2 : Fin 5) = f 0 at h
      exact (by simpa [hsel] using h : False).elim
    · simp [colorA]
    · simp [colorB]
  · apply hrestrict colorC colorD colorC_independent colorD_independent
    intro p hp h
    rcases (cycle_list p).mp hp with rfl | rfl | rfl | rfl | rfl
    · exact (hsel h.symm).elim
    · simp [colorC]
    · simp [colorD]
    · simp [colorC]
    · simp [colorD]

/-- The flag-wise theta relaxation strictly contains the compatibility theta body. -/
theorem counterSupport_strict :
    {u | InThetaBody (supportGraph counterSupport) u} ⊂ {u | InFlagThetaBody counterSupport u} := by
  apply Set.ssubset_iff_exists.mpr
  constructor
  · intro u hu
    refine ⟨thetaBody_nonneg hu, fun f _ => thetaBody_downward hu ?_ ?_⟩
    · intro p; split_ifs <;> first | exact thetaBody_nonneg hu p | exact le_rfl
    · intro p; split_ifs <;> first | exact le_rfl | exact thetaBody_nonneg hu p
  · exact ⟨counterWeight, counterWeight_flag, counterWeight_not_theta⟩

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
