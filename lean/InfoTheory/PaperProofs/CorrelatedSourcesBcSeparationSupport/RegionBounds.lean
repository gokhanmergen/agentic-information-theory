import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Regions

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

open InfoTheory.Bridge (map_comp_eq condMutualInfo_nonneg)
open InfoTheory.Known.Operational (map_snd_eq_snd shannonEntropy_map_of_injective)
open scoped BigOperators

variable {U V : Type*} [Fintype U] [Fintype V]

/-- The Gray–Wyner cut for the two receivers together. -/
theorem grayWyner_sum_ge (P : ProbDist (U × V)) {r : Rates} (hr : r ∈ grayWynerRegion P) :
    shannonEntropy P ≤ r 0 + r 1 + r 2 := by
  let S : Set Rates := {r | shannonEntropy P ≤ r 0 + r 1 + r 2}
  have hclosed : IsClosed S := isClosed_le continuous_const
    (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
  have hconvex : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change shannonEntropy P ≤ x 0 + x 1 + x 2 at hx
    change shannonEntropy P ≤ y 0 + y 1 + y 2 at hy
    change shannonEntropy P ≤ (a • x + b • y) 0 + (a • x + b • y) 1 + (a • x + b • y) 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun t => t * shannonEntropy P) hab]
  have hsub : grayWynerAuxiliaryRates P ⊆ S := by
    rintro s ⟨m, Q, hm, h₀, h₁, h₂⟩
    let e := Equiv.prodAssoc U V (Fin m)
    have hc := condMutualInfo_nonneg (Q.map e)
    unfold condMutualInfo at hc
    simp only [map_comp_eq, Function.comp_def, e, Equiv.prodAssoc_apply] at hc
    have hQ : shannonEntropy (Q.map e) = shannonEntropy Q :=
      shannonEntropy_map_of_injective _ e.injective _
    rw [hQ, map_snd_eq_snd] at hc
    unfold mutualInfo at h₀
    rw [hm] at h₀
    unfold condEntropy at h₁ h₂
    have h₁s : (Q.map (fun z => (z.1.1, z.2))).snd = Q.snd := by
      rw [← map_snd_eq_snd, map_comp_eq]
      exact map_snd_eq_snd Q
    have h₂s : (Q.map (fun z => (z.1.2, z.2))).snd = Q.snd := by
      rw [← map_snd_eq_snd, map_comp_eq]
      exact map_snd_eq_snd Q
    rw [h₁s] at h₁
    rw [h₂s] at h₂
    change shannonEntropy P ≤ s 0 + s 1 + s 2
    linarith
  exact closure_minimal (convexHull_min hsub hconvex) hclosed hr

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

private theorem count_le_twice_outputWords [Nonempty Y₁] [Nonempty Y₂]
    {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ m₂ : ℕ}
    (C : CommonPrivateCode W n m₀ m₁ m₂) (hM : 0 < (m₀ * m₁ * m₂ : ℕ))
    (hC : C.averageError ≤ 1 / 2) :
    (m₀ * m₁ * m₂ : ℕ) ≤ 2 * (Fintype.card (Y₁ × Y₂) : ℝ)^n := by
  classical
  let M := Fin m₀ × Fin m₁ × Fin m₂
  let D := (m₀ * m₁ * m₂ : ℕ)
  let ok (y : Fin n → Y₁ × Y₂) (m : M) :=
    C.decode₁ (fun i => (y i).1) = (m.1, m.2.1) ∧
    C.decode₂ (fun i => (y i).2) = (m.1, m.2.2)
  let A (m : M) (y : Fin n → Y₁ × Y₂) := (W.power n).trans (C.encode m) y
  have hA₀ m y : 0 ≤ A m y := (W.power n).nonneg _ _
  have hA₁ m y : A m y ≤ 1 := by
    rw [← (W.power n).sum_one (C.encode m)]
    exact Finset.single_le_sum (fun z _ => hA₀ m z) (Finset.mem_univ y)
  let B (m : M) (y : Fin n → Y₁ × Y₂) := if ok y m then A m y else 0
  have hrow (y : Fin n → Y₁ × Y₂) : ∑ m, B m y ≤ 1 := by
    let m : M := ((C.decode₁ (fun i => (y i).1)).1,
      (C.decode₁ (fun i => (y i).1)).2, (C.decode₂ (fun i => (y i).2)).2)
    rw [Finset.sum_eq_single m]
    · dsimp [B]
      split_ifs
      · exact hA₁ m y
      · norm_num
    · intro a _ ha
      have hn : ¬ ok y a := by
        intro h
        apply ha
        have h₀ := congrArg Prod.fst h.1
        have h₁ := congrArg Prod.snd h.1
        have h₂ := congrArg Prod.snd h.2
        exact Prod.ext h₀.symm (Prod.ext h₁.symm h₂.symm)
      simp [B, hn]
    · simp
  have hsum : (∑ m, ∑ y, B m y) ≤ (Fintype.card (Y₁ × Y₂) : ℝ)^n := by
    rw [Finset.sum_comm]
    calc
      (∑ y, ∑ m, B m y) ≤ ∑ _y : Fin n → Y₁ × Y₂, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ => hrow y
      _ = _ := by simp
  have herr (m : M) : C.errorAt m = 1 - ∑ y, B m y := by
    rw [← (W.power n).sum_one (C.encode m), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (if ok y m then 0 else A m y) = A m y - B m y
    dsimp [B]
    split_ifs <;> simp
  have hcard : (Fintype.card M : ℝ) = D := by simp [M, D, mul_assoc]
  have hD : 0 < (D : ℝ) := by exact_mod_cast hM
  have hb := (div_le_iff₀ hD).mp hC
  simp only [herr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, hcard] at hb
  change (D : ℝ) ≤ _
  linarith

private theorem messageCount_twice_ge (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (2 : ℝ) ^ ((n : ℝ) * r) ≤ 2 * messageCount n r := by
  have he : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * r) := Real.one_le_rpow (by norm_num) (by positivity)
  have hfloor := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * r))
  have h₁ : (1 : ℝ) ≤ messageCount n r := by
    exact_mod_cast (le_max_left 1 _)
  have h₂ : (⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊ : ℝ) ≤ messageCount n r := by
    exact_mod_cast (le_max_right 1 ⌊(2 : ℝ) ^ ((n : ℝ) * r)⌋₊)
  linarith

/-- A finite bound on every coordinate of the operational broadcast region. -/
theorem commonPrivateCapacity_le [Nonempty Y₁] [Nonempty Y₂]
    (W : BroadcastChannel X Y₁ Y₂) {r : Rates} (hr : r ∈ commonPrivateCapacity W) (j : Fin 3) :
    r j ≤ log2 (Fintype.card (Y₁ × Y₂) : ℝ) + 2 := by
  let B : ℝ := Fintype.card (Y₁ × Y₂)
  have hB : 1 ≤ B := by
    change (1 : ℝ) ≤ (Fintype.card (Y₁ × Y₂) : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Y₁ × Y₂))
  refine closure_minimal (t := {s : Rates | s j ≤ log2 B + 2}) ?_
    (isClosed_le (continuous_apply j) continuous_const) hr
  intro s hs
  obtain ⟨hs, hcode⟩ := hs
  obtain ⟨N, hN⟩ := hcode (1 / 2) (by norm_num)
  let n := max N 1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast le_max_right N 1
  obtain ⟨C, hC⟩ := hN n (le_max_left N 1)
  have hm : ∀ i, 0 < messageCount n (s i) := by
    intro i
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hcount := count_le_twice_outputWords C (by exact Nat.mul_pos (Nat.mul_pos (hm 0) (hm 1)) (hm 2)) hC
  have hsize : messageCount n (s j) ≤
      messageCount n (s 0) * messageCount n (s 1) * messageCount n (s 2) := by
    fin_cases j <;> simp only [Fin.reduceFinMk] <;> nlinarith
      [Nat.mul_pos (hm 0) (hm 1), Nat.mul_pos (hm 1) (hm 2), hm 0, hm 1, hm 2]
  have hsize' : (messageCount n (s j) : ℝ) ≤
      (messageCount n (s 0) * messageCount n (s 1) * messageCount n (s 2) : ℕ) := by
    exact_mod_cast hsize
  change _ ≤ 2 * B^n at hcount
  have hpower : (2 : ℝ) ^ ((n : ℝ) * s j) ≤ 4 * B^n := by
    calc
      _ ≤ (2 : ℝ) * messageCount n (s j) := messageCount_twice_ge n (hs j)
      _ ≤ (2 : ℝ) * (messageCount n (s 0) * messageCount n (s 1) * messageCount n (s 2) : ℕ) :=
        mul_le_mul_of_nonneg_left hsize' (by norm_num)
      _ ≤ _ := by linarith
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hpower
  have hBpos : 0 < B := by linarith
  rw [Real.log_rpow (by norm_num), Real.log_mul (by norm_num) (pow_ne_zero n hBpos.ne'),
    Real.log_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change s j ≤ log2 B + 2
  unfold log2
  apply (le_of_mul_le_mul_right ?_ htwo)
  have hnr : 0 < (n : ℝ) := by linarith
  have hmul : (n : ℝ) * (s j * Real.log 2) ≤ (n : ℝ) * (Real.log B + 2 * Real.log 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) htwo.le]
  have hh := le_of_mul_le_mul_left hmul hnr
  simpa [add_mul, div_mul_cancel₀ _ htwo.ne'] using hh

/-- Positive joint entropy makes the support of the separation supremum bounded. -/
theorem separationRatios_bddAbove [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hP : 0 < shannonEntropy P) :
    BddAbove (feasibleRatios (grayWynerRegion P) (commonPrivateCapacity W)) := by
  let B := log2 (Fintype.card (Y₁ × Y₂) : ℝ) + 2
  refine ⟨(3 * B) / shannonEntropy P, ?_⟩
  rintro ρ ⟨hρ, r, hr, hcap⟩
  apply (le_div_iff₀ hP).mpr
  have hcut := mul_le_mul_of_nonneg_left (grayWyner_sum_ge P hr) hρ
  have h₀ := commonPrivateCapacity_le W hcap 0
  have h₁ := commonPrivateCapacity_le W hcap 1
  have h₂ := commonPrivateCapacity_le W hcap 2
  change ρ * r 0 ≤ B at h₀
  change ρ * r 1 ≤ B at h₁
  change ρ * r 2 ≤ B at h₂
  linarith

theorem trivialSeparationRatio_le [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hP : 0 < shannonEntropy P) :
    trivialSeparationRatio P W ≤ separationRatio P W := by
  apply csSup_le_csSup (separationRatios_bddAbove P W hP)
  · refine ⟨0, le_rfl, trivialVertices P 0, trivialVertex_mem_trivialSplitRegion P 0, ?_⟩
    simpa using zero_mem_commonPrivateCapacity W
  · rintro ρ ⟨hρ, r, hr, hc⟩
    exact ⟨hρ, r, trivialSplitRegion_subset_grayWynerRegion P hr, hc⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
