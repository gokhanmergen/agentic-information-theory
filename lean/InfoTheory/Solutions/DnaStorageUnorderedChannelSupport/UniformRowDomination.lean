import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.BlockConcatenation
import InfoTheory.Solutions.DnaStorageUnorderedChannelSupport.DeletionBlockReference
import InfoTheory.Bridge.ChannelCoding

/-!
# Uniform domination for full deletion rows

Take products of full blocks, retain the remainder for the comparison, and
erase all block boundaries by concatenation. The restriction and reference
law push forward along the same concatenation map.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DnaStorageUnorderedChannel

private noncomputable def pushMass {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if f x = y then p x else 0

private theorem sum_pushMass {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p : X → ℝ) : (∑ y, pushMass f p y) = ∑ x, p x := by
  unfold pushMass
  rw [Finset.sum_comm]
  simp

/-- An output law common to every input word of length (n) dominates the
restricted deletion row at every rate above (C_{mathrm{del}}). The
discarded mass is exponentially small uniformly in the word. -/
theorem exists_uniform_deletionRow_restriction (d : ℝ) (hd₀ : 0 < d) (hd₁ : d < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀, ∃ Q : ProbDist (Trace n),
      ∀ x : Fin n → Bool, ∃ G : Trace n → ℝ,
        (∀ y, 0 ≤ G y ∧ G y ≤ (deletionDMC d hd₀.le hd₁.le n).trans x y) ∧
        (∀ y, G y ≤ Real.exp ((n : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2) * Q.pmf y) ∧
        (∑ y, ((deletionDMC d hd₀.le hd₁.le n).trans x y - G y)) ≤ Real.exp (-c * n) := by
  classical
  obtain ⟨b, Qb, a, hb, ha, hblock⟩ := exists_taggedBlock_restriction d hd₀ hd₁
    (show 0 < η / 2 by linarith)
  let B : ℝ := 1 + ∑ j : Fin b, (Fintype.card (Trace j.val) : ℝ)
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := (η / 2) * Real.log 2
  have hδ : 0 < δ := mul_pos (by linarith) (Real.log_pos (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log B / δ)
  refine ⟨a / 2, max N (2 * b), by linarith, fun n hn => ?_⟩
  let t := n / b
  let r := n % b
  have hr : r < b := Nat.mod_lt n hb
  have hlen : blockLength b r t = n := by
    rw [blockLength_eq, Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div n b
  have hrlen : t * b + r = n := (blockLength_eq b r t).symm.trans hlen
  let Cat (w : (Fin t → Trace b) × Trace r) : Trace n :=
    packTrace (traceList (concatBlockTraces t w.1 w.2))
      ((traceList_length_le _).trans (Nat.le_of_eq hlen))
  let Qr : ProbDist (Trace r) := ProbDist.uniform
  let prodQ := (Bridge.piProdDist (fun _ : Fin t => Qb)).prod Qr
  let Q := prodQ.map Cat
  refine ⟨Q, fun x => ?_⟩
  obtain ⟨xs, u, hu, hxu⟩ := exists_concatBlockInputs (b := b) (r := r) (t := t)
    (List.ofFn x) (by simp [hlen])
  obtain ⟨G, hG, hGdom, hGmass⟩ := hblock t xs
  let row (z : Fin t → Trace b) := ∏ j, (deletionDMC d hd₀.le hd₁.le b).trans (xs j) (z j)
  let rem (z : Trace r) := deletionProb d u (traceList z)
  let original (z : (Fin t → Trace b) × Trace r) := row z.1 * rem z.2
  let restricted (z : (Fin t → Trace b) × Trace r) := G z.1 * rem z.2
  have hrem : (∑ z, rem z) = 1 := deletionProb_sum_one d u r hu.le
  let xr (i : Fin r) := u.get (Fin.cast hu.symm i)
  have hxr : List.ofFn xr = u := by
    rw [← List.ofFn_get u]
    exact (List.ofFn_congr hu u.get).symm
  have hrem0 (z : Trace r) : 0 ≤ rem z := by
    change 0 ≤ deletionProb d u (traceList z)
    rw [← hxr]
    exact (deletionDMC d hd₀.le hd₁.le r).nonneg xr z
  have hrem1 (z : Trace r) : rem z ≤ 1 := hrem ▸ Finset.single_le_sum
    (f := rem) (fun y _ => hrem0 y) (Finset.mem_univ z)
  have hCcard : (Fintype.card (Trace r) : ℝ) ≤ B := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin b)))
      (f := fun j => (Fintype.card (Trace j.val) : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ (⟨r, hr⟩ : Fin b))
    dsimp [B]
    linarith
  have hremdom (z : Trace r) : rem z ≤ B * Qr.pmf z := by
    have hcard : 0 < (Fintype.card (Trace r) : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (hrem1 z).trans
    change 1 ≤ B * (1 / (Fintype.card (Trace r) : ℝ))
    rw [mul_one_div]
    exact (le_div_iff₀ hcard).mpr (by simpa using hCcard)
  let U := Real.exp (((t * b : ℕ) : ℝ) * (binaryDeletionCapacity d + η / 2) * Real.log 2)
  have htag (z : (Fin t → Trace b) × Trace r) :
      0 ≤ restricted z ∧ restricted z ≤ original z ∧ restricted z ≤ U * B * prodQ.pmf z := by
    refine ⟨mul_nonneg (hG _).1 (hrem0 _),
      mul_le_mul_of_nonneg_right (hG _).2 (hrem0 _), ?_⟩
    have hq : 0 ≤ U * (∏ j, Qb.pmf (z.1 j)) :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => Qb.nonneg _)
    have h := mul_le_mul (hGdom z.1) (hremdom z.2) (hrem0 z.2) hq
    change _ ≤ (U * B) * ((∏ j, Qb.pmf (z.1 j)) * Qr.pmf z.2)
    convert h using 1
    ring
  have hpush (y : Trace n) : pushMass Cat original y = (deletionDMC d hd₀.le hd₁.le n).trans x y := by
    let y' : Trace (blockLength b r t) := packTrace (traceList y)
      ((traceList_length_le y).trans (Nat.le_of_eq hlen.symm))
    have hy : traceList y' = traceList y := traceList_packTrace _ _
    have heq (z) : Cat z = y ↔ concatBlockTraces t z.1 z.2 = y' := by
      rw [← traceList_injective.eq_iff, ← traceList_injective.eq_iff]
      rw [hy, show traceList (Cat z) = traceList (concatBlockTraces t z.1 z.2)
        from traceList_packTrace _ _]
    unfold pushMass
    simp_rw [heq]
    rw [show (∑ z : (Fin t → Trace b) × Trace r,
        if concatBlockTraces t z.1 z.2 = y' then original z else 0) =
        deletionProb d (concatBlockInputs t xs u) (traceList y') from
      deletionProb_concatBlockTraces d xs u hu y']
    rw [hxu, hy]
    rfl
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N (2 * b)).trans hn
  have hblog : Real.log B ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).mp (hN.trans hN')
  have htb : (t * b : ℕ) ≤ n := by omega
  have htb' : (t * b : ℕ) ≥ n - b := by omega
  have hnb : 2 * b ≤ n := (le_max_right N _).trans hn
  have hrate : 0 ≤ (binaryDeletionCapacity d + η / 2) * Real.log 2 :=
    mul_nonneg (by linarith [Known.binaryDeletionCapacity_nonneg d])
      (Real.log_pos (by norm_num)).le
  have hscale : U * B ≤ Real.exp ((n : ℝ) * (binaryDeletionCapacity d + η) * Real.log 2) := by
    rw [← Real.exp_log hB, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htbr : ((t * b : ℕ) : ℝ) ≤ n := by exact_mod_cast htb
    have hl := mul_le_mul_of_nonneg_right htbr hrate
    dsimp [U, δ] at *
    linarith
  let G' := pushMass Cat restricted
  refine ⟨G', fun y => ?_, fun y => ?_, ?_⟩
  · rw [← hpush y]
    exact ⟨Finset.sum_nonneg fun z _ => by
      by_cases h : Cat z = y <;> simp [h, (htag z).1],
      Finset.sum_le_sum fun z _ => by by_cases h : Cat z = y <;> simp [h, (htag z).2.1]⟩
  · calc
      G' y ≤ (U * B) * Q.pmf y := by
        unfold Q ProbDist.map
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases h : Cat z = y <;> simp [h, (htag z).2.2]
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (Q.nonneg y)
  · simp only [← hpush, G', Finset.sum_sub_distrib, sum_pushMass]
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    have hs (z : Fin t → Trace b) :
        ∑ w : Trace r, (original (z, w) - restricted (z, w)) = row z - G z := by
      simp only [original, restricted, ← sub_mul, ← Finset.mul_sum, hrem, mul_one]
    simp only [hs]
    apply hGmass.trans (Real.exp_le_exp.mpr ?_)
    have hn' : (n : ℝ) ≤ 2 * ((t * b : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (t * b) by omega)
    nlinarith [mul_le_mul_of_nonneg_left hn' ha.le]

run_cmd do
  let decl := ``exists_uniform_deletionRow_restriction
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DnaStorageUnorderedChannel
