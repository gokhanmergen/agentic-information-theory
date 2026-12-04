import InfoTheory.PaperProofs.CorrelatedQuantumMetrologySupport.SqueezedRaisedCosineState

/-! The exact collective X expectation of the prepared raised-cosine
memory state and its normalized Dicke form. -/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CorrelatedQuantumMetrology

noncomputable section

private def raisedCosineShellMap (J L : ℕ) : Matrix (LogicalBits (2*J)) (Fin (2*L+1)) ℂ :=
  Matrix.of (fun s j => logicalDickeVector (J-L+(j:ℕ)) s)

private def raisedCosineLadderEntry (J L j : ℕ) : ℝ :=
  Real.sqrt (((2*J:ℕ):ℝ)-((J-L+j:ℕ):ℝ))*Real.sqrt ((J-L+j:ℕ)+1) /2

private theorem logicalJx_mul_YAxisRotation {m : ℕ} :
    (logicalJx (m := m))*logicalYAxisRotation = logicalYAxisRotation*logicalJx := by
  simp only [logicalJx,Matrix.smul_mul,Matrix.sum_mul,logicalPauliX_mul_YAxisRotation,Matrix.mul_smul,
    Matrix.mul_sum]

private theorem physical_raisedCosine_X_pullback (J L : ℕ) :
    (raisedCosineMemoryIsometryMatrix J L)ᴴ*logicalJx*raisedCosineMemoryIsometryMatrix J L =
      (raisedCosineShellMap J L)ᴴ*logicalJx*raisedCosineShellMap J L := by
  let V := raisedCosineShellMap J L
  let U := logicalYAxisRotation (m := 2*J)
  change (U*V)ᴴ*logicalJx*(U*V) = Vᴴ*logicalJx*V
  calc
    _ = Vᴴ*(Uᴴ*(logicalJx*U))*V := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [show logicalJx*U = U*logicalJx from logicalJx_mul_YAxisRotation,← Matrix.mul_assoc Uᴴ,
        logicalYAxisRotation_conjTranspose_mul,Matrix.one_mul]

private theorem shellMap_X_entry (J L : ℕ) (hLJ : L ≤ J) (j k : Fin (2*L+1)) :
    ((raisedCosineShellMap J L)ᴴ*(logicalJx (m := 2*J))*raisedCosineShellMap J L) j k =
      (if (k:ℕ)+1=j then (raisedCosineLadderEntry J L k:ℂ) else 0) +
        (if (j:ℕ)+1=k then (raisedCosineLadderEntry J L j:ℂ) else 0) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [raisedCosineShellMap,Matrix.of_apply,Matrix.conjTranspose_apply]
  have hrow (x : LogicalBits (2*J)) :
      ((logicalJx (m := 2*J)) * Matrix.of (fun (s : LogicalBits (2*J)) (l : Fin (2*L+1)) =>
        logicalDickeVector (J-L+(l:ℕ)) s)) x k =
        logicalJx.mulVec (logicalDickeVector (J-L+(k:ℕ))) x := rfl
  simp only [hrow]
  have hj : J-L+(j:ℕ) ≤ 2*J := by omega
  have hk : J-L+(k:ℕ) ≤ 2*J := by omega
  by_cases h₁ : (k:ℕ)+1 = (j:ℕ)
  · have he : J-L+(j:ℕ) = (J-L+(k:ℕ))+1 := by omega
    have ht : J-L+(k:ℕ) < 2*J := by omega
    rw [if_pos h₁,if_neg (by omega),add_zero,he,logicalDicke_upward_X_ladder _ ht]
    unfold raisedCosineLadderEntry
    rw [Real.sqrt_mul (by push_cast; exact sub_nonneg.2 (by exact_mod_cast hk))]
  · by_cases h₂ : (j:ℕ)+1 = (k:ℕ)
    · have he : J-L+(k:ℕ) = (J-L+(j:ℕ))+1 := by omega
      have ht : J-L+(j:ℕ) < 2*J := by omega
      rw [if_neg h₁,if_pos h₂,zero_add,he,logicalDicke_downward_X_ladder _ ht]
      unfold raisedCosineLadderEntry
      rw [Real.sqrt_mul (by push_cast; exact sub_nonneg.2 (by exact_mod_cast hj))]
    · rw [if_neg h₁,if_neg h₂,add_zero]
      apply logicalDicke_X_overlap_zero <;> omega

private theorem adjacent_sum_range (n : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1), if k=j+1 then f j else 0) =
      ∑ j ∈ Finset.range n, f j := by
  rw [Finset.sum_range_succ]
  have hzero : (∑ k ∈ Finset.range (n+1), if k=n+1 then f n else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg (Nat.ne_of_lt (Finset.mem_range.1 hk))
  rw [hzero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single (j+1)]
  · simp
  · intro k _ hk; exact if_neg hk
  · have hj' : j+1 ∈ Finset.range (n+1) := Finset.mem_range.2 (by have hx := Finset.mem_range.1 hj; omega)
    simp [hj']

private def rawRaisedCosineAmplitude (L j : ℕ) : ℂ :=
  (raisedCosineCoefficient L j / Real.sqrt L : ℝ)

/-- The physical raised-cosine X mean is exactly the sum over adjacent
Dicke-shell edges, with both directions of each edge included. -/
theorem raisedCosineMemoryState_X_edges (J L : ℕ) (hLJ : L ≤ J) :
    (raisedCosineMemoryState J L * logicalJx).trace =
      2 * ∑ j ∈ Finset.range (2*L), rawRaisedCosineAmplitude L j *
        rawRaisedCosineAmplitude L (j+1) * (raisedCosineLadderEntry J L j:ℂ) := by
  rw [trace_raisedCosineMemoryState_pull,physical_raisedCosine_X_pullback]
  rw [dotProduct]
  simp only [Pi.star_apply,Matrix.mulVec,dotProduct,Finset.mul_sum,shellMap_X_entry J L hLJ]
  let A := rawRaisedCosineAmplitude L
  let f (j : ℕ) := A j * A (j+1) * (raisedCosineLadderEntry J L j : ℂ)
  have hc (j : Fin (2*L+1)) : star (raisedCosineMemoryAmplitude L j) = A j := by
    simp [raisedCosineMemoryAmplitude,A,rawRaisedCosineAmplitude]
  have hprod (j k : Fin (2*L+1)) : star (raisedCosineMemoryAmplitude L j) *
      (((if (k:ℕ)+1=j then (raisedCosineLadderEntry J L k:ℂ) else 0) +
        (if (j:ℕ)+1=k then (raisedCosineLadderEntry J L j:ℂ) else 0)) * raisedCosineMemoryAmplitude L k) =
        (if (k:ℕ)+1=j then f k else 0) + (if (j:ℕ)+1=k then f j else 0) := by
    rw [hc]
    change A j * (_*A k) = _
    by_cases h₁ : (k:ℕ)+1=j
    · have h₂ : ¬ (j:ℕ)+1=k := by omega
      simp only [if_pos h₁,if_neg h₂,add_zero,f]
      rw [← h₁]
      ring
    · by_cases h₂ : (j:ℕ)+1=k
      · simp only [if_neg h₁,if_pos h₂,zero_add,f]
        rw [← h₂]
        ring
      · simp only [if_neg h₁,if_neg h₂,add_zero,zero_mul,mul_zero]
  simp_rw [hprod]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k : Fin (2*L+1),
    ((if (k:ℕ)+1=j then f k else 0)+(if j+1=k then f j else 0)))]
  have hs (j : ℕ) : (∑ k : Fin (2*L+1),
      ((if (k:ℕ)+1=j then f k else 0)+(if j+1=k then f j else 0))) =
      ∑ k ∈ Finset.range (2*L+1), ((if k+1=j then f k else 0)+(if j+1=k then f j else 0)) :=
    Fin.sum_univ_eq_sum_range
      (fun k => (if k+1=j then f k else 0)+(if j+1=k then f j else 0)) (2*L+1)
  simp_rw [hs,Finset.sum_add_distrib]
  have hleft : (∑ j ∈ Finset.range (2*L+1), ∑ k ∈ Finset.range (2*L+1), if k+1=j then f k else 0) =
      ∑ j ∈ Finset.range (2*L), f j := by
    rw [Finset.sum_comm]
    simpa only [eq_comm] using adjacent_sum_range (2*L) f
  have hright : (∑ j ∈ Finset.range (2*L+1), ∑ k ∈ Finset.range (2*L+1), if j+1=k then f j else 0) =
      ∑ j ∈ Finset.range (2*L), f j := by
    simpa only [eq_comm] using adjacent_sum_range (2*L) f
  rw [hleft,hright,← Finset.mul_sum]
  exact (two_mul _).symm

/-- The exact physical X mean divided by half the memory size is the
scalar normalized Dicke expression. -/
theorem raisedCosineMemoryState_X_normalized (J L : ℕ) (hL : 0 < L) (hLJ : L ≤ J) :
    (raisedCosineMemoryState J L * logicalJx).trace.re / J = raisedCosineDickeMean (2*J) L := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hJ : 0 < J := hL.trans_le hLJ
  have hJ' : 0 < (J:ℝ) := by exact_mod_cast hJ
  rw [raisedCosineMemoryState_X_edges J L hLJ]
  let f (j : ℕ) := raisedCosineCoefficient L j * raisedCosineCoefficient L (j+1) *
    normalizedDickeTransition (2*J) ((j:ℝ)-(L:ℝ))
  have hterm (j : ℕ) (hj : j ∈ Finset.range (2*L)) :
      2*rawRaisedCosineAmplitude L j*rawRaisedCosineAmplitude L (j+1)*(raisedCosineLadderEntry J L j:ℂ) =
        ((J*f j/L:ℝ):ℂ) := by
    have hc : (J-L+j:ℕ) ≤ 2*J := by have h := Finset.mem_range.1 hj; omega
    have hd : (J:ℝ)*normalizedDickeTransition (2*J) ((j:ℝ)-(L:ℝ)) = 2*raisedCosineLadderEntry J L j := by
      have H := normalizedDickeTransition_eq (2*J) (by omega) ((j:ℝ)-(L:ℝ))
      push_cast at H
      have h₁ : (2:ℝ)*(J:ℝ)/2 = J := by ring
      rw [h₁] at H
      rw [H]
      unfold raisedCosineLadderEntry
      have hn : 0 ≤ ((2*J:ℕ):ℝ)-((J-L+j:ℕ):ℝ) := sub_nonneg.2 (by exact_mod_cast hc)
      rw [← Real.sqrt_mul hn]
      have he : ((J:ℝ)-((j:ℝ)-(L:ℝ)))*((J:ℝ)+((j:ℝ)-(L:ℝ))+1) =
          (((2*J:ℕ):ℝ)-((J-L+j:ℕ):ℝ))*((J-L+j:ℕ)+1) := by
        push_cast [Nat.cast_sub hLJ]
        ring
      rw [he]
      ring
    have hcoef : rawRaisedCosineAmplitude L j*rawRaisedCosineAmplitude L (j+1) =
        ((raisedCosineCoefficient L j*raisedCosineCoefficient L (j+1)/L:ℝ):ℂ) := by
      unfold rawRaisedCosineAmplitude
      rw [← Complex.ofReal_mul]
      congr 1
      rw [div_mul_div_comm,← pow_two,Real.sq_sqrt hL'.le]
    have hcast := congrArg Complex.ofReal hd
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] at hcast
    calc
      _ = (rawRaisedCosineAmplitude L j*rawRaisedCosineAmplitude L (j+1)) *
          (2*(raisedCosineLadderEntry J L j:ℂ)) := by ring
      _ = _ := by
        rw [hcoef,← hcast]
        simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,f]
        ring
  have he : 2 * (∑ j ∈ Finset.range (2*L), rawRaisedCosineAmplitude L j *
      rawRaisedCosineAmplitude L (j+1) * (raisedCosineLadderEntry J L j:ℂ)) =
      ∑ j ∈ Finset.range (2*L), ((J*f j/L:ℝ):ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [mul_assoc] using hterm j hj
  rw [he,← Complex.ofReal_sum,Complex.ofReal_re]
  have hsum : (∑ j ∈ Finset.range (2*L), (J:ℝ)*f j/L) =
      J*((∑ j ∈ Finset.range (2*L), f j)/L) := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
    ring
  rw [hsum,mul_div_cancel_left₀ _ hJ'.ne']
  rfl

end
end InfoTheory.PaperProofs.CorrelatedQuantumMetrology
