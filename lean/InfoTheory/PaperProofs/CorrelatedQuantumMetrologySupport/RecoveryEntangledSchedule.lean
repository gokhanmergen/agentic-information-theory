import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryEntangledMemory
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoverySchedule

/-! The finite sequence of fixed controls that moves one physical probe
through the logical slots of an entangled memory. -/

open InfoTheory
open scoped Matrix InnerProductSpace

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {a d : ℕ} {K : Type} [Fintype K]

local notation "Probe" => EuclideanSpace ℂ (Fin d)
local notation "Logical(" a ")" => Matrix (Fin (a*2)) (Fin (a*2)) ℂ
local notation "Physical(" a "," d ")" => Matrix (Fin ((a*2)*d)) (Fin ((a*2)*d)) ℂ
local notation "Layout(" a ")" => Fin (a*2) ≃ Fin (a*2)

private theorem matrix_reindex_comp {ι κ ν : Type*} (p : ι ≃ κ) (q : κ ≃ ν) (R : Matrix ι ι ℂ) :
    Matrix.reindex q q (Matrix.reindex p p R) = Matrix.reindex (p.trans q) (p.trans q) R := rfl

/-- Prepare the tagged physical register in the basis with the selected
slot as the active logical qubit. -/
def encodeReflectionMemorySlot (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (q : Layout(a)) (ρ : Logical(a)) : Physical(a,d) :=
  (reflectionMemoryEncoder a e u hu).applyMat (Matrix.reindex q q ρ)

/-- Fixed readout of the physical tag register in the original logical
memory basis. -/
def decodeReflectionMemorySlot (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (q : Layout(a)) (ρ : Physical(a,d)) : Logical(a) :=
  Matrix.reindex q.symm q.symm ((reflectionMemoryDecoder a e u hu).applyMat ρ)

/-- The logical evolution while one slot is selected, expressed in the
original memory basis. -/
def runReflectionMemorySlot (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ) (r : ℕ) (ρ : Logical(a)) (q : Layout(a)) : Logical(a) :=
  Matrix.reindex q.symm q.symm ((reflectionEntangledMemoryStep e u hu h J ω τ)^[r+1] (Matrix.reindex q q ρ))

/-- Schedule r+1 equally long interrogation slices per memory slot.
Within a block the control recovers the selected slot. At a block
boundary a fixed CPTP map selects the next slot. -/
def reflectionMemorySchedule (a : ℕ) (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (r : ℕ) : List (Layout(a)) → ℕ → QuantumChannel ((a*2)*d) ((a*2)*d)
  | [], _ => Bridge.idQuantumChannel ((a*2)*d)
  | [q], j => if j < r then reflectionMemoryRecovery a e u hu else Bridge.idQuantumChannel ((a*2)*d)
  | q :: q' :: qs, j => if j < r then reflectionMemoryRecovery a e u hu
      else if j = r then changeReflectionMemorySlot a e u hu (q.symm.trans q')
      else reflectionMemorySchedule a e u hu r (q' :: qs) (j-(r+1))

private theorem controlledMatrix_constant (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (R : QuantumChannel ((a*2)*d) ((a*2)*d)) (ρ : Physical(a,d)) (m : ℕ) :
    controlledMatrix h J ω τ (fun _ => R) ρ m =
      ((R.applyMat ∘ diagonalDephasingWithAncilla h J ω τ)^[m]) ρ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [controlledMatrix,ih,Function.iterate_succ_apply']; rfl

private theorem prefixReflectionMemorySchedule (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (r : ℕ) (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (q : Layout(a)) (qs : List (Layout(a))) (ρ : Logical(a)) :
    controlledMatrix h J ω τ (reflectionMemorySchedule a e u hu r (q::qs))
      (encodeReflectionMemorySlot e u hu q ρ) r =
      (reflectionMemoryEncoder a e u hu).applyMat
        ((reflectionEntangledMemoryStep e u hu h J ω τ)^[r] (Matrix.reindex q q ρ)) := by
  rw [controlledMatrix_congr h J ω τ _ (fun _ => reflectionMemoryRecovery a e u hu) _ _ (by
    intro j hj
    cases qs <;> simp [reflectionMemorySchedule,hj]), controlledMatrix_constant]
  exact reflectionMemoryRecovery_iterate_encoded e u hu h J ω τ _ r

/-- The last physical interrogation is followed by identity. The
readout channel in the next theorem can be applied to the retained
physical output. -/
theorem reflectionMemorySchedule_final (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (r : ℕ) (q : Layout(a)) (qs : List (Layout(a))) :
    reflectionMemorySchedule a e u hu r (q::qs) ((q::qs).length*(r+1)-1) =
      Bridge.idQuantumChannel ((a*2)*d) := by
  induction qs generalizing q with
  | nil => simp [reflectionMemorySchedule]
  | cons q' qs ih =>
    have hp : 0 < (q'::qs).length*(r+1) := Nat.mul_pos (by simp) (by omega)
    have he : (q::q'::qs).length*(r+1) = (q'::qs).length*(r+1)+(r+1) := by
      change ((q'::qs).length+1)*(r+1) = _
      rw [Nat.add_mul,one_mul]
    rw [reflectionMemorySchedule,he,if_neg (by omega),if_neg (by omega)]
    rw [show (q'::qs).length*(r+1)+(r+1)-1-(r+1) = (q'::qs).length*(r+1)-1 by omega,ih]

/-- The decoded output of the physical equal-slice schedule is the
successive logical evolution on the selected slots. This holds for
all input memory matrices, including entangled states. -/
theorem reflectionMemorySchedule_decoded (e : Fin d ≃ Fin d) (u : Probe) (hu : ‖u‖ = 1)
    (r : ℕ) (h : Fin d → ℝ) (J : K → Fin d → ℝ) (ω τ : ℝ)
    (q : Layout(a)) (qs : List (Layout(a))) (ρ : Logical(a)) :
    decodeReflectionMemorySlot e u hu ((q::qs).getLast (by simp))
      (controlledMatrix h J ω τ (reflectionMemorySchedule a e u hu r (q::qs))
        (encodeReflectionMemorySlot e u hu q ρ) ((q::qs).length*(r+1))) =
      (q::qs).foldl (runReflectionMemorySlot e u hu h J ω τ r) ρ := by
  induction qs generalizing q ρ with
  | nil =>
    simp only [List.length_cons,List.length_nil,zero_add,one_mul,List.getLast_singleton,List.foldl_cons,
      List.foldl_nil]
    rw [controlledMatrix,prefixReflectionMemorySchedule]
    simp only [reflectionMemorySchedule,lt_irrefl,if_false,Bridge.idQuantumChannel_applyMat]
    rw [decodeReflectionMemorySlot,runReflectionMemorySlot,Function.iterate_succ_apply']
    rfl
  | cons q' qs ih =>
    let C := reflectionMemorySchedule a e u hu r (q::q'::qs)
    have hlen : (q::q'::qs).length*(r+1) = (r+1)+(q'::qs).length*(r+1) := by
      rw [List.length_cons,Nat.add_mul,one_mul,add_comm]
    rw [hlen,controlledMatrix_append]
    have htail : (fun j => C (r+1+j)) = reflectionMemorySchedule a e u hu r (q'::qs) := by
      funext j
      simp [C,reflectionMemorySchedule,show ¬r+1+j<r by omega,show r+1+j≠r by omega]
    have hstep : controlledMatrix h J ω τ C (encodeReflectionMemorySlot e u hu q ρ) (r+1) =
        encodeReflectionMemorySlot e u hu q' (runReflectionMemorySlot e u hu h J ω τ r ρ q) := by
      rw [controlledMatrix,prefixReflectionMemorySchedule]
      simp only [C,reflectionMemorySchedule,lt_irrefl,if_false,if_pos,changeReflectionMemorySlot_apply]
      rw [encodeReflectionMemorySlot,runReflectionMemorySlot,Function.iterate_succ_apply',matrix_reindex_comp]
      rfl
    rw [hstep]
    simp only [C] at htail
    rw [htail]
    simpa using ih q' (runReflectionMemorySlot e u hu h J ω τ r ρ q)

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
