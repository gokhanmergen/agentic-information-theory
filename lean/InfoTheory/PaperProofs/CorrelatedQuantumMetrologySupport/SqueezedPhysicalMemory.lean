import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryEntangledSchedule
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedSpinMoments
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.BigOperators

/-! The protected memory in its logical bit-string basis. A layout
places one chosen bit in the physical tag and leaves all other bits
as spectators. -/

open InfoTheory
open scoped BigOperators Matrix InnerProductSpace

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {d m : ℕ} {K : Type} [Fintype K]

local notation "Probe" => EuclideanSpace ℂ (Fin d)

/-- One selected tag leaves exactly 2^(m−1) spectator labels. -/
def logicalMemorySpectatorCount (m : ℕ) : ℕ := 2^(m-1)

private def logicalBoolNeg : Bool ≃ Bool where
  toFun b := !b
  invFun b := !b
  left_inv b := by simp
  right_inv b := by simp

/-- The +Z logical tag is tag zero, so Boolean true carries that tag. -/
def logicalTagIndex : Bool ≃ Fin 2 := logicalBoolNeg.trans finTwoEquiv.symm

@[simp] theorem logicalTagIndex_apply (b : Bool) : logicalTagIndex b = if b then 0 else 1 := by
  cases b <;> rfl

/-- The coding-basis equivalence placing the chosen bit at the tag and
all other memory labels in the spectator register. -/
def logicalSelectedProduct (i : Fin m) : LogicalBits m ≃ Fin (logicalMemorySpectatorCount m) × Fin 2 := by
  classical
  let rest : ({j : Fin m // j ≠ i} → Bool) ≃ Fin (logicalMemorySpectatorCount m) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun,Fintype.card_subtype_compl (fun j : Fin m => j=i)]
      simp [logicalMemorySpectatorCount])
  exact ((Equiv.funSplitAt i Bool).trans (Equiv.prodComm _ _)).trans (Equiv.prodCongr rest logicalTagIndex)

@[simp] theorem logicalSelectedProduct_tag (i : Fin m) (s : LogicalBits m) :
    (logicalSelectedProduct i s).2 = logicalTagIndex (s i) := rfl

private def logicalSelectedIndex (i : Fin m) : LogicalBits m ≃ Fin (logicalMemorySpectatorCount m * 2) :=
  (logicalSelectedProduct i).trans finProdFinEquiv

/-- A fixed enumeration of the full memory, independent of the slot
that is currently active. -/
def logicalMemoryIndex (hm : 0 < m) : LogicalBits m ≃ Fin (logicalMemorySpectatorCount m*2) :=
  logicalSelectedIndex ⟨0,hm⟩

/-- The fixed basis permutation used before the selected slot is
encoded into the tag. -/
def logicalSlotLayout (hm : 0 < m) (i : Fin m) :
    Fin (logicalMemorySpectatorCount m*2) ≃ Fin (logicalMemorySpectatorCount m*2) :=
  (logicalMemoryIndex hm).symm.trans (logicalSelectedIndex i)

/-- In the original memory basis, a selected slot multiplies exactly
its own pair of bit labels, including on entangled matrices. -/
theorem runReflectionMemorySlot_apply_logical (hm : 0 < m)
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖=1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω τ : ℝ) (r : ℕ) (ρ : LogicalOperator m) (i : Fin m) (x y : LogicalBits m) :
    let q := logicalSlotLayout hm i
    let R := logicalMemoryIndex hm
    runReflectionMemorySlot e u hu h J ω τ r (Matrix.reindex R R ρ) q (R x) (R y) =
      ρ x y * recoveryTagMultiplier (recoveredCoherence (fun z => Complex.normSq (u z)) h J ω τ)
        (logicalTagIndex (x i)) (logicalTagIndex (y i)) ^ (r+1) := by
  dsimp only
  let q := logicalSlotLayout hm i
  let R := logicalMemoryIndex hm
  have he (s : LogicalBits m) : logicalSlotLayout hm i (logicalMemoryIndex hm s) =
      stinespringBlockIndex (logicalSelectedProduct i s).1 (logicalTagIndex (s i)) := by
    simp only [logicalSlotLayout,Equiv.trans_apply,Equiv.symm_apply_apply,logicalSelectedIndex,stinespringBlockIndex]
    apply congrArg finProdFinEquiv
    exact Prod.ext rfl (logicalSelectedProduct_tag i s)
  unfold runReflectionMemorySlot
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,he]
  rw [reflectionEntangledMemoryStep_iterate_apply e u hu h J hh hJ]
  rw [← he x,← he y]
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]

/-- The finite memory fold is multiplication by the product of the
selected slots' coherence multipliers. Slot enumeration is arbitrary. -/
theorem runReflectionMemorySlots_apply (hm : 0 < m)
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖=1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω τ : ℝ) (r : ℕ) (ρ : LogicalOperator m) (is : List (Fin m)) (x y : LogicalBits m) :
    let R := logicalMemoryIndex hm
    let z := recoveredCoherence (fun v => Complex.normSq (u v)) h J ω τ
    ((is.map (logicalSlotLayout hm)).foldl (runReflectionMemorySlot e u hu h J ω τ r)
      (Matrix.reindex R R ρ)) (R x) (R y) =
      ρ x y * (is.map (fun i => recoveryTagMultiplier z (logicalTagIndex (x i)) (logicalTagIndex (y i))^(r+1))).prod := by
  dsimp only
  induction is generalizing ρ with
  | nil => simp [Matrix.reindex_apply]
  | cons i is ih =>
    let R := logicalMemoryIndex hm
    let F := fun q => runReflectionMemorySlot e u hu h J ω τ r (Matrix.reindex R R ρ) q
    let σ := Matrix.reindex R.symm R.symm (F (logicalSlotLayout hm i))
    have hσ : Matrix.reindex R R σ = F (logicalSlotLayout hm i) := by
      ext j k; simp [σ,Matrix.reindex_apply]
    simp only [List.map_cons,List.foldl_cons,List.prod_cons]
    change ((is.map (logicalSlotLayout hm)).foldl (runReflectionMemorySlot e u hu h J ω τ r)
      (F (logicalSlotLayout hm i))) (R x) (R y) = _
    rw [← hσ,ih σ]
    have hentry : σ x y = F (logicalSlotLayout hm i) (R x) (R y) := rfl
    rw [hentry]
    dsimp only [F]
    rw [runReflectionMemorySlot_apply_logical hm e u hu h J hh hJ]
    ring

/-- The decoded output of the actual equal-time physical controls has
exactly the scalar attenuation for each selected memory slot. -/
theorem reflectionMemorySchedule_apply_logical (hm : 0 < m)
    (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖=1) (h : Fin d → ℝ) (J : K → Fin d → ℝ)
    (hh : ∀ s, h (e s) = -h s) (hJ : ∀ k s, J k (e s) = -J k s)
    (ω τ : ℝ) (r : ℕ) (ρ : LogicalOperator m) (i : Fin m) (is : List (Fin m)) (x y : LogicalBits m) :
    let R := logicalMemoryIndex hm
    let layouts := (i::is).map (logicalSlotLayout hm)
    let f := logicalSlotLayout hm i
    let last := layouts.getLast (by simp [layouts])
    let controls := reflectionMemorySchedule (logicalMemorySpectatorCount m) e u hu r layouts
    let initial := encodeReflectionMemorySlot e u hu f (Matrix.reindex R R ρ)
    let z := recoveredCoherence (fun v => Complex.normSq (u v)) h J ω τ
    decodeReflectionMemorySlot e u hu last
      (controlledMatrix h J ω τ controls initial (layouts.length*(r+1))) (R x) (R y) =
      ρ x y * ((i::is).map (fun j => recoveryTagMultiplier z (logicalTagIndex (x j))
        (logicalTagIndex (y j))^(r+1))).prod := by
  dsimp only
  simp only [List.map_cons] at ⊢
  rw [reflectionMemorySchedule_decoded]
  simpa only [List.map_cons] using runReflectionMemorySlots_apply hm e u hu h J hh hJ ω τ r ρ (i::is) x y

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
