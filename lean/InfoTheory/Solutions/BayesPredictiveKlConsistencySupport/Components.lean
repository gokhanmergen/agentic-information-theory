import InfoTheory.Known.Certificates.BayesPredictiveKlConsistency
import Mathlib.Data.Finset.Powerset

open scoped ENNReal
open Filter

namespace InfoTheory.Solutions.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency
open InfoTheory.Known.Certificates.BayesPredictiveKlConsistency

/-- The probability distribution that is uniform on a finite nonempty set. -/
noncomputable def finiteUniform (S : Finset ℕ) (hS : S.Nonempty) : PMF ℕ := by
  classical
  refine PMF.ofFinset (fun x => if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S ?_ ?_
  · have h0 : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.card_ne_zero
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)
  · intro x hx
    simp [hx]

theorem finiteUniform_apply (S : Finset ℕ) (hS : S.Nonempty) (x : ℕ) :
    finiteUniform S hS x = if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  simp only [finiteUniform, PMF.ofFinset_apply]

/-- Replace the law within a finite block with a uniform law on a nonempty subset. -/
noncomputable def replaceBlock (P : PMF ℕ) (B S : Finset ℕ) (hS : S.Nonempty) : PMF ℕ := by
  classical
  exact P.bind (fun x => if x ∈ B then finiteUniform S hS else PMF.pure x)

theorem replaceBlock_apply_of_mem (P : PMF ℕ) (B S : Finset ℕ) (hS : S.Nonempty)
    {x : ℕ} (hx : x ∈ B) :
    replaceBlock P B S hS x = (∑ y ∈ B, P y) * finiteUniform S hS x := by
  classical
  unfold replaceBlock
  rw [PMF.bind_apply]
  have heq (y : ℕ) :
      P y * (if y ∈ B then finiteUniform S hS else PMF.pure y) x =
        if y ∈ B then P y * finiteUniform S hS x else 0 := by
    by_cases hy : y ∈ B
    · simp [hy]
    · have hxy : x ≠ y := fun heq => hy (heq ▸ hx)
      simp [hy, PMF.pure_apply, hxy]
  simp_rw [heq]
  rw [tsum_eq_sum (s := B) (fun y hy => by simp [hy])]
  simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_mul]

theorem replaceBlock_apply_of_notMem (P : PMF ℕ) (B S : Finset ℕ) (hS : S.Nonempty)
    (hSB : S ⊆ B) {x : ℕ} (hx : x ∉ B) : replaceBlock P B S hS x = P x := by
  classical
  have hxS : x ∉ S := fun h => hx (hSB h)
  have hU : finiteUniform S hS x = 0 := by simp [finiteUniform_apply, hxS]
  unfold replaceBlock
  rw [PMF.bind_apply, tsum_eq_single x]
  · simp [hx]
  · intro y hy
    by_cases hyB : y ∈ B <;> simp [hyB, hU, PMF.pure_apply, Ne.symm hy]

/-- Keep the source with probability a, and otherwise emit z. -/
noncomputable def contaminated (P : PMF ℕ) (z : ℕ) (a : ℝ) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) : PMF ℕ := by
  let coin := PMF.ofFintype
    (fun b : Bool => if b then ENNReal.ofReal a else ENNReal.ofReal (1 - a)) (by
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add ha₀ (sub_nonneg.mpr ha₁)]
      ring_nf
      simp)
  exact coin.bind (fun b => if b then P else PMF.pure z)

theorem contaminated_apply (P : PMF ℕ) (z : ℕ) (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (x : ℕ) : contaminated P z a ha₀ ha₁ x =
      ENNReal.ofReal a * P x + ENNReal.ofReal (1 - a) * (PMF.pure z) x := by
  rw [contaminated, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.ofFintype_apply, add_comm]

theorem klNat_contaminated (P : PMF ℕ) {z : ℕ} (hz : P z = 0) {a : ℝ} (ha₀ : 0 < a)
    (ha₁ : a ≤ 1) :
    klNat P (contaminated P z a ha₀.le ha₁) = ENNReal.ofReal (-Real.log a) := by
  let Q := contaminated P z a ha₀.le ha₁
  have hscaled {x : ℕ} (hx : P x ≠ 0) : Q x = ENNReal.ofReal a * P x := by
    have hne : x ≠ z := fun heq => hx (heq ▸ hz)
    change contaminated P z a ha₀.le ha₁ x = _
    rw [contaminated_apply, PMF.pure_apply]
    simp [hne]
  have hac (x : ℕ) (hx : P x ≠ 0) : Q x ≠ 0 := by
    rw [hscaled hx]
    exact mul_ne_zero (by simp [ha₀]) hx
  have hterm (x : ℕ) :
      (P x).toReal * Real.log ((P x).toReal / (Q x).toReal) =
        (P x).toReal * (-Real.log a) := by
    by_cases hx : P x = 0
    · simp [hx]
    · have hp : 0 < (P x).toReal := ENNReal.toReal_pos hx (P.apply_ne_top x)
      rw [hscaled hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha₀.le]
      have heq : (P x).toReal / (a * (P x).toReal) = a⁻¹ := by field_simp
      rw [heq, Real.log_inv]
  have hpSum : Summable fun x => (P x).toReal :=
    ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)
  have hs : Summable fun x => (P x).toReal * Real.log ((P x).toReal / (Q x).toReal) := by
    simp_rw [hterm]
    exact hpSum.mul_right _
  change klNat P Q = _
  rw [klNat_eq_ofReal_tsum hac hs]
  simp_rw [hterm]
  rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun x => P.apply_ne_top x), P.tsum_coe,
    ENNReal.toReal_one, one_mul]

/-- Positive prior weights at contaminations whose retained mass tends to one give KL support. -/
theorem hasKLSupport_of_contaminated (P w : PMF ℕ) (Q : ℕ → PMF ℕ) {z : ℕ}
    (hz : P z = 0) (i : ℕ → ℕ) (a : ℕ → ℝ) (ha₀ : ∀ j, 0 < a j)
    (ha₁ : ∀ j, a j ≤ 1) (ha : Tendsto a atTop (nhds 1))
    (hw : ∀ j, w (i j) ≠ 0) (hQ : ∀ j, Q (i j) = contaminated P z (a j) (ha₀ j).le (ha₁ j)) :
    HasKLSupport P w Q := by
  intro ε hε
  have hlog : Tendsto (fun j => -Real.log (a j)) atTop (nhds 0) := by
    simpa using ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ha).neg
  have hof : Tendsto (fun j => ENNReal.ofReal (-Real.log (a j))) atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlog)
  obtain ⟨j, hj⟩ := Filter.Eventually.exists (hof.eventually (gt_mem_nhds hε))
  exact ⟨i j, hw j, by simpa only [hQ j, klNat_contaminated P hz (ha₀ j) (ha₁ j)] using hj⟩

/-- Average likelihood factor of a uniform sized-support family on distinct
observations with seen set T, conditional on their occurrence in the block B. -/
noncomputable def uniformSupportLikelihood (B T : Finset ℕ) (k : ℕ) : ℝ :=
  (∑ S ∈ B.powersetCard k, if T ⊆ S then ((B.card : ℝ) / (k : ℝ)) ^ T.card else 0) /
    (B.card.choose k : ℝ)

theorem uniformSupportLikelihood_eq {B T : Finset ℕ} {k : ℕ} (hTB : T ⊆ B)
    (hTk : T.card ≤ k) (hkB : k ≤ B.card) :
    uniformSupportLikelihood B T k =
      (k.choose T.card : ℝ) / (B.card.choose T.card : ℝ) *
        ((B.card : ℝ) / (k : ℝ)) ^ T.card := by
  classical
  unfold uniformSupportLikelihood
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_filter_powersetCard_subset T B k hTB hTk]
  have hchoose :
      (B.card.choose k : ℝ) * (k.choose T.card : ℝ) =
          (B.card.choose T.card : ℝ) * ((B.card - T.card).choose (k - T.card) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := B.card) hTk
  have hk : (B.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkB).ne'
  have hT : (B.card.choose T.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hTk.trans hkB)).ne'
  field_simp
  linear_combination -(((B.card : ℝ) / (k : ℝ)) ^ T.card) * hchoose

/-- One increment in fitted support size increases the evidence by at most
the new support size. This accounts for all surviving subsets jointly. -/
theorem uniformSupportLikelihood_succ_le {B T : Finset ℕ} {k : ℕ}
    (hTB : T ⊆ B) (hk : 0 < k) (hTk : T.card ≤ k) (hkB : k + 1 ≤ B.card) :
    uniformSupportLikelihood B T (k + 1) ≤
      (k + 1 : ℝ) * uniformSupportLikelihood B T k := by
  rw [uniformSupportLikelihood_eq hTB (hTk.trans (Nat.le_succ k)) hkB,
    uniformSupportLikelihood_eq hTB hTk ((Nat.le_succ k).trans hkB)]
  have hchooseNat : (k + 1).choose T.card ≤ (k + 1) * k.choose T.card := by
    have hd : 1 ≤ k + 1 - T.card := by omega
    calc
      _ ≤ (k + 1).choose T.card * (k + 1 - T.card) := by
        simpa using Nat.mul_le_mul_left ((k + 1).choose T.card) hd
      _ = k.choose T.card * (k + 1) := (Nat.choose_mul_succ_eq _ _).symm
      _ = _ := Nat.mul_comm _ _
  have hchoose : ((k + 1).choose T.card : ℝ) ≤
      (k + 1 : ℝ) * (k.choose T.card : ℝ) := by exact_mod_cast hchooseNat
  have hv : (B.card : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (B.card : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k)
  calc
    _ ≤ ((k + 1 : ℝ) * (k.choose T.card : ℝ) / (B.card.choose T.card : ℝ)) *
        ((B.card : ℝ) / (k : ℝ)) ^ T.card :=
      mul_le_mul (div_le_div_of_nonneg_right hchoose (by positivity))
        (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity)
    _ = _ := by ring

/-- The observed letters in the selected block, with repeats removed. -/
def observedInBlock {n : ℕ} (B : Finset ℕ) (xs : Fin n → ℕ) : Finset ℕ :=
  (Finset.univ.filter fun i => xs i ∈ B).image xs

/-- The likelihood of one replacement component on a history whose
in-block observations are distinct. -/
theorem replaceBlock_prod_of_distinct {n : ℕ} (P : PMF ℕ) (B S : Finset ℕ)
    (hS : S.Nonempty) (hSB : S ⊆ B) (xs : Fin n → ℕ)
    (hUniform : ∀ x ∈ B, P x = (∑ y ∈ B, P y) / (B.card : ℝ≥0∞))
    (hDistinct : Set.InjOn xs ↑(Finset.univ.filter fun i => xs i ∈ B)) :
    (∏ i, replaceBlock P B S hS (xs i)) =
      (∏ i, P (xs i)) *
        if observedInBlock B xs ⊆ S then
          ((B.card : ℝ≥0∞) / (S.card : ℝ≥0∞)) ^ (observedInBlock B xs).card else 0 := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i => xs i ∈ B
  have hI (i : Fin n) : i ∈ I ↔ xs i ∈ B := by simp [I]
  have hBT : observedInBlock B xs = I.image xs := rfl
  have hB : B.Nonempty := hS.mono hSB
  have hB0 : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  let r : ℝ≥0∞ := (B.card : ℝ≥0∞) / (S.card : ℝ≥0∞)
  by_cases hTS : observedInBlock B xs ⊆ S
  · simp only [hTS, ↓reduceIte]
    have hcard := Finset.card_image_of_injOn hDistinct
    change (I.image xs).card = I.card at hcard
    have hprod (i : Fin n) :
        replaceBlock P B S hS (xs i) = P (xs i) * (if i ∈ I then r else 1) := by
      by_cases hi : i ∈ I
      · have hiB := (hI i).mp hi
        have hiS := hTS (hBT.symm ▸ Finset.mem_image_of_mem xs hi)
        rw [replaceBlock_apply_of_mem P B S hS hiB, finiteUniform_apply]
        simp only [hi, hiS, ↓reduceIte]
        rw [hUniform _ hiB]
        unfold r
        simp only [div_eq_mul_inv, mul_assoc]
        rw [← mul_assoc (B.card : ℝ≥0∞)⁻¹,
          ENNReal.inv_mul_cancel hB0 (ENNReal.natCast_ne_top _), one_mul]
      · rw [replaceBlock_apply_of_notMem P B S hS hSB (fun hy => hi ((hI i).2 hy))]
        simp [hi]
    simp_rw [hprod]
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, hBT, hcard]
    simp [r]
  · simp only [hTS, ↓reduceIte, mul_zero]
    simp only [Finset.subset_iff, not_forall] at hTS
    obtain ⟨y, hyT, hyS⟩ := hTS
    rw [hBT] at hyT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyT
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [replaceBlock_apply_of_mem P B S hS ((hI i).mp hi)]
    simp [finiteUniform_apply, hyS]

end InfoTheory.Solutions.BayesPredictiveKlConsistency
