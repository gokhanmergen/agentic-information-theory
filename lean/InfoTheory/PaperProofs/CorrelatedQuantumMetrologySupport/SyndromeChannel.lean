import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SyndromeKraus
import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.RecoveryMemory

/-! Arbitrary finite syndrome indices can be numbered without changing
the physical channel or its trace-preservation equality. -/

open InfoTheory
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

variable {S T I : Type*} [Fintype S] [Fintype T] [Fintype I] [DecidableEq S]

/-- The repository's finite channel induced by a normalized Kraus
family on any finite input and output bases. -/
def indexedKrausChannel {d e : ℕ} (s : S ≃ Fin d) (t : T ≃ Fin e)
    (K : I → Matrix T S ℂ) (hK : (∑ i, (K i)ᴴ*K i)=1) : QuantumChannel d e where
  numKraus := Fintype.card I
  kraus := fun i => Matrix.reindex t s (K ((Fintype.equivFin I).symm i))
  tracePreserving := by
    have hm (i : I) :
        (Matrix.reindex t s (K i))ᴴ * Matrix.reindex t s (K i) =
          Matrix.reindexLinearEquiv ℂ ℂ s s ((K i)ᴴ*K i) := by
      rw [Matrix.conjTranspose_reindex]
      exact Matrix.reindexLinearEquiv_mul ℂ ℂ s t s _ _
    simp_rw [hm]
    have hs := (Fintype.equivFin I).symm.sum_comp
      (fun i : I => Matrix.reindexLinearEquiv ℂ ℂ s s ((K i)ᴴ*K i))
    refine hs.trans ?_
    rw [← map_sum,hK,Matrix.reindexLinearEquiv_one]

/-- The physical numbered channel has exactly the original Kraus sum. -/
theorem indexedKrausChannel_apply {d e : ℕ} (s : S ≃ Fin d) (t : T ≃ Fin e)
    (K : I → Matrix T S ℂ) (hK : (∑ i, (K i)ᴴ*K i)=1) (ρ : Matrix S S ℂ) :
    (indexedKrausChannel s t K hK).applyMat (Matrix.reindex s s ρ) =
      Matrix.reindex t t (∑ i, K i*ρ*(K i)ᴴ) := by
  unfold QuantumChannel.applyMat
  simp only [indexedKrausChannel]
  have hm (i : I) : Matrix.reindex t s (K i) * Matrix.reindex s s ρ * (Matrix.reindex t s (K i))ᴴ =
      Matrix.reindexLinearEquiv ℂ ℂ t t (K i * ρ * (K i)ᴴ) := by
    rw [Matrix.conjTranspose_reindex]
    change Matrix.reindexLinearEquiv ℂ ℂ t s (K i) * Matrix.reindexLinearEquiv ℂ ℂ s s ρ *
      Matrix.reindexLinearEquiv ℂ ℂ s t (K i)ᴴ = _
    rw [Matrix.reindexLinearEquiv_mul,Matrix.reindexLinearEquiv_mul]
  simp_rw [hm]
  have hs := (Fintype.equivFin I).symm.sum_comp
    (fun i : I => Matrix.reindexLinearEquiv ℂ ℂ t t (K i*ρ*(K i)ᴴ))
  refine hs.trans ?_
  rw [← map_sum]
  rfl

variable [DecidableEq I]

/-- The completed syndrome decoder is a finite CPTP map. -/
def syndromeDecoderChannel {d : ℕ} (e : S ≃ Fin d) (V : I → Matrix S Bool ℂ)
    (hv : SyndromeIsometries V) : QuantumChannel d 2 :=
  indexedKrausChannel e finTwoEquiv.symm (syndromeDecoderKraus V) (syndromeDecoderKraus_complete V hv)

/-- Encoding a logical qubit by its isometry is a finite CPTP map. -/
def syndromeEncoderChannel {d : ℕ} (e : S ≃ Fin d) (U : Matrix S Bool ℂ) (hu : Uᴴ*U=1) :
    QuantumChannel 2 d :=
  indexedKrausChannel finTwoEquiv.symm e (fun _ : Unit => U) (by simp [hu])

/-- The intermediate physical recovery decodes the syndrome and then
re-encodes the qubit in the original code copy. -/
def syndromeRecoveryChannel {d : ℕ} (e : S ≃ Fin d) (V : I → Matrix S Bool ℂ)
    (hv : SyndromeIsometries V) (j : I) : QuantumChannel d d :=
  composeFixedChannel (syndromeEncoderChannel e (V j) (by simpa using hv j j))
    (syndromeDecoderChannel e V hv)

/-- The recovery channel acting on the actual numbered physical output. -/
theorem syndromeRecoveryChannel_apply {d : ℕ} (e : S ≃ Fin d) (V : I → Matrix S Bool ℂ)
    (hv : SyndromeIsometries V) (j : I) (ρ : Matrix S S ℂ) :
    (syndromeRecoveryChannel e V hv j).applyMat (Matrix.reindex e e ρ) =
      Matrix.reindex e e (V j * syndromeDecoder V ρ * (V j)ᴴ) := by
  rw [syndromeRecoveryChannel,composeFixedChannel_apply]
  unfold syndromeDecoderChannel
  rw [indexedKrausChannel_apply]
  change (syndromeEncoderChannel e (V j) _).applyMat
    (Matrix.reindex finTwoEquiv.symm finTwoEquiv.symm (syndromeDecoder V ρ)) = _
  unfold syndromeEncoderChannel
  rw [indexedKrausChannel_apply]
  simp

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
