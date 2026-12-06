import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.BlockConcatenation
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.DeletionBlockReference
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.PrefixDeletionCover
import InfoTheory.Bridge.ChannelCoding

/-!
# Domination of deletion suffixes at the whole-code normalization

All full blocks share one reference row. Each remainder uses the uniform
trace distribution. Tagged boundaries can then be erased by pushforward.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

private noncomputable def pushSubrow {A B : Type*} [Fintype A] (f : A → B)
    (G : A → ℝ) (y : B) : ℝ := by
  classical
  exact ∑ z, if f z = y then G z else 0

private theorem sum_pushSubrow {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (G : A → ℝ) : (∑ y, pushSubrow f G y) = ∑ z, G z := by
  classical
  unfold pushSubrow
  rw [Finset.sum_comm]
  simp

private theorem push_product_rows {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (f : A → B) (W : I → A → ℝ) (y : I → B) :
    pushSubrow (fun (z : I → A) i => f (z i)) (fun z => ∏ i, W i (z i)) y =
      ∏ i, pushSubrow f (W i) (y i) := by
  classical
  unfold pushSubrow
  have hpoint (z : I → A) :
      (if (fun i => f (z i)) = y then ∏ i, W i (z i) else 0) =
        ∏ i, if f (z i) = y i then W i (z i) else 0 := by
    by_cases hz : (fun i => f (z i)) = y
    · rw [ite_eq_left hz]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [congrFun hz i]
    · obtain ⟨i, hi⟩ : ∃ i, f (z i) ≠ y i := by simpa [funext_iff] using hz
      rw [ite_eq_right hz, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  simp only [hpoint]
  exact (Fintype.prod_sum (fun i z => if f z = y i then W i z else 0)).symm

/-- For (M) suffixes of length (m), the uniform remainder penalty is
linear in (M). Slack at any normalization (N ge M m) controls the
discarded mass even for short suffixes. -/
theorem exists_suffixRows_restriction (d : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)
    {η ξ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ (b : ℕ) (c : ℝ), 0 < b ∧ 0 < c ∧ ∀ (M m : ℕ) (N : ℝ),
      ((M * m : ℕ) : ℝ) ≤ N → ∃ Q : ProbDist (Fin M → Trace m),
        ∀ x : Fin M → Fin m → Bool, ∃ G : (Fin M → Trace m) → ℝ,
          (∀ y, 0 ≤ G y ∧ G y ≤ ∏ i, (deletionDMC d hd₀.le hd₁.le m).trans (x i) (y i)) ∧
          (∀ y, G y ≤ Real.exp (((M * m : ℕ) : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 +
            ((M * b : ℕ) : ℝ) * Real.log 2 + ξ * N) * Q.pmf y) ∧
          (∑ y, ((∏ i, (deletionDMC d hd₀.le hd₁.le m).trans (x i) (y i)) - G y)) ≤
            Real.exp (-c * N) := by
  classical
  obtain ⟨b, Qb, c, hb, hc, hblocks⟩ := exists_taggedBlock_restriction_with_slack d hd₀ hd₁ hη hξ
  refine ⟨b, c, hb, hc, fun M m N hN => ?_⟩
  let t := m / b
  let r := m % b
  have hr : r < b := Nat.mod_lt m hb
  have hlen : blockLength b r t = m := by
    rw [blockLength_eq, Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div m b
  have ht : t * b ≤ m := by have := blockLength_eq b r t; omega
  let I := Fin M × Fin t
  let A := (I → Trace b) × (Fin M → Trace r)
  let C (z : A) (i : Fin M) : Trace m := blockTraceAtLength hlen (fun j => z.1 (i,j), z.2 i)
  let Qr : ProbDist (Trace r) := ProbDist.uniform
  let fullRef : ProbDist (I → Trace b) :=
    ⟨fun y => ∏ i, Qb.pmf (y i), fun y => Finset.prod_nonneg fun i _ => Qb.nonneg _,
      by rw [← Fintype.prod_sum (fun (_ : I) y => Qb.pmf y)]; simp [Qb.sum_one]⟩
  let remRef := Bridge.piProdDist (fun _ : Fin M => Qr)
  let ref := fullRef.prod remRef
  let Q := ref.map C
  refine ⟨Q, fun x => ?_⟩
  have hwords (i : Fin M) := exists_concatBlockInputs (b := b) (r := r) (t := t)
    (List.ofFn (x i)) (by simp [hlen])
  choose full u hu hx using hwords
  let W := deletionDMC d hd₀.le hd₁.le b
  let fullRow (y : I → Trace b) := ∏ i, W.trans (full i.1 i.2) (y i)
  let rem (i : Fin M) (z : Trace r) := deletionProb d (u i) (traceList z)
  have hrem (i : Fin M) : (∑ z, rem i z) = 1 := deletionProb_sum_one d _ r (hu i).le
  have hrem₀ (i : Fin M) (z : Trace r) : 0 ≤ rem i z := by
    let xr (j : Fin r) := (u i).get (Fin.cast (hu i).symm j)
    have he : List.ofFn xr = u i := by
      rw [← List.ofFn_get (u i)]
      exact (List.ofFn_congr (hu i) (u i).get).symm
    change 0 ≤ deletionProb d (u i) (traceList z)
    rw [← he]
    exact (deletionDMC d hd₀.le hd₁.le r).nonneg xr z
  have hremdom (i : Fin M) (z : Trace r) : rem i z ≤ ((2 : ℝ) ^ b) * Qr.pmf z := by
    have h1 : rem i z ≤ 1 :=
      (Finset.single_le_sum (f := rem i) (fun w _ => hrem₀ i w) (Finset.mem_univ z)).trans_eq (hrem i)
    have hcard : Fintype.card (Trace r) ≤ 2 ^ b := by
      have hcard := card_trace_add_one r
      exact (by omega : Fintype.card (Trace r) ≤ 2 ^ (r + 1)).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    apply h1.trans
    change 1 ≤ ((2 : ℝ) ^ b) * (1 / (Fintype.card (Trace r) : ℝ))
    rw [mul_one_div]
    apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Trace r)))).2
    simpa using (show (Fintype.card (Trace r) : ℝ) ≤ (2 : ℝ) ^ b by exact_mod_cast hcard)
  let R : ProbDist (Fin M → Trace r) := Bridge.piProdDist (fun i => ⟨rem i, hrem₀ i, hrem i⟩)
  let original (z : A) := fullRow z.1 * R.pmf z.2
  have ht' : t ≤ m := (Nat.le_mul_of_pos_right t hb).trans ht
  have hIt : (Fintype.card I : ℝ) ≤ N := by
    apply _root_.le_trans _ hN
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_left M ht'
  obtain ⟨H, hH, hHdom, hHmass⟩ := hblocks (I := I) N hIt (fun i => full i.1 i.2)
  let G (z : A) := H z.1 * R.pmf z.2
  have hG (z : A) : 0 ≤ G z ∧ G z ≤ original z :=
    ⟨mul_nonneg (hH _).1 (R.nonneg _), mul_le_mul_of_nonneg_right (hH _).2 (R.nonneg _)⟩
  let factor := Real.exp (((M * m : ℕ) : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 +
    ((M * b : ℕ) : ℝ) * Real.log 2 + ξ * N)
  have hdom (z : A) : G z ≤ factor * ref.pmf z := by
    have hR : R.pmf z.2 ≤ Real.exp (((M * b : ℕ) : ℝ) * Real.log 2) * remRef.pmf z.2 := by
      change (∏ i, rem i (z.2 i)) ≤ _ * ∏ i, Qr.pmf (z.2 i)
      calc
        _ ≤ ∏ i, ((2 : ℝ) ^ b) * Qr.pmf (z.2 i) :=
          Finset.prod_le_prod₀ (fun i _ => hrem₀ i _) (fun i _ => hremdom i _)
        _ = _ := by
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm b M]
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hfull :
        Real.exp ((Fintype.card I : ℝ) * b * (binaryDeletionCapacity d + η) * Real.log 2 + ξ * N) ≤
          Real.exp (((M * m : ℕ) : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 + ξ * N) := by
      apply Real.exp_le_exp.mpr
      have hh : (Fintype.card I : ℝ) * b ≤ ((M * m : ℕ) : ℝ) := by
        simp only [I, Fintype.card_prod, Fintype.card_fin, ← Nat.cast_mul, mul_assoc]
        exact_mod_cast Nat.mul_le_mul_left M ht
      have hrate : 0 ≤ (binaryDeletionCapacity d + η) * Real.log 2 :=
        mul_nonneg (by linarith [Known.binaryDeletionCapacity_nonneg d])
          (Real.log_pos (by norm_num)).le
      linarith [mul_le_mul_of_nonneg_right hh hrate]
    have hH' (w : I → Trace b) : H w ≤
        Real.exp (((M * m : ℕ) : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 + ξ * N) * fullRef.pmf w :=
      (hHdom w).trans (mul_le_mul_of_nonneg_right hfull (fullRef.nonneg _))
    calc
      _ ≤ (Real.exp (((M * m : ℕ) : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 + ξ * N) *
          fullRef.pmf z.1) *
          (Real.exp (((M * b : ℕ) : ℝ) * Real.log 2) * remRef.pmf z.2) :=
        mul_le_mul (hH' _) hR (R.nonneg _) (mul_nonneg (Real.exp_pos _).le (fullRef.nonneg _))
      _ = (Real.exp (((M * m : ℕ) : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2 + ξ * N) *
          Real.exp (((M * b : ℕ) : ℝ) * Real.log 2)) * (fullRef.pmf z.1 * remRef.pmf z.2) := by ring
      _ = _ := by
        change _ = factor * (fullRef.pmf z.1 * remRef.pmf z.2)
        unfold factor
        rw [← Real.exp_add]
        congr 2
        ring
  let e : (Fin M → (Fin t → Trace b) × Trace r) ≃ A :=
    ⟨fun z => (fun ij => (z ij.1).1 ij.2, fun i => (z i).2),
      fun z i => (fun j => z.1 (i,j), z.2 i), fun _ => rfl, fun _ => rfl⟩
  have hpush (y : Fin M → Trace m) : pushSubrow C original y =
      ∏ i, (deletionDMC d hd₀.le hd₁.le m).trans (x i) (y i) := by
    let f := blockTraceAtLength hlen
    let R' (i : Fin M) (z : (Fin t → Trace b) × Trace r) :=
      (∏ j, W.trans (full i j) (z.1 j)) * rem i z.2
    have horig (z : Fin M → (Fin t → Trace b) × Trace r) :
        original (e z) = ∏ i, R' i (z i) := by
      unfold original fullRow R'
      change ((∏ ij : I, W.trans (full ij.1 ij.2) ((z ij.1).1 ij.2)) * ∏ i, rem i (z i).2) = _
      rw [Fintype.prod_prod_type, Finset.prod_mul_distrib]
    have hcast : pushSubrow C original y =
        pushSubrow (fun (z : Fin M → (Fin t → Trace b) × Trace r) i => f (z i))
          (fun z => ∏ i, R' i (z i)) y := by
      unfold pushSubrow
      rw [← e.sum_comp]
      simp_rw [horig]
      rfl
    rw [hcast, push_product_rows]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold pushSubrow
    have h := deletionProb_blockTraceAtLength d hlen (full i) (u i) (hu i) (y i)
    rw [hx i] at h
    simpa only [R', f, W, rem, deletionDMC, traceList] using h
  refine ⟨pushSubrow C G, ?_, ?_, ?_⟩
  · intro y
    rw [← hpush]
    exact ⟨Finset.sum_nonneg fun z _ => by by_cases hz : C z = y <;> simp [hz, (hG z).1],
      Finset.sum_le_sum fun z _ => by by_cases hz : C z = y <;> simp [hz, (hG z).2]⟩
  · intro y
    unfold Q ProbDist.map pushSubrow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : C z = y
    · simpa only [hz, ite_true] using hdom z
    · simp [hz]
  · simp only [← hpush, Finset.sum_sub_distrib, sum_pushSubrow]
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    have hsum (w : I → Trace b) : (∑ z : Fin M → Trace r,
        (original (w,z) - G (w,z))) = fullRow w - H w := by
      simp only [G, original, ← sub_mul, ← Finset.mul_sum, R.sum_one, mul_one]
    simp only [hsum]
    exact hHmass

run_cmd do
  let decl := ``exists_suffixRows_restriction
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
