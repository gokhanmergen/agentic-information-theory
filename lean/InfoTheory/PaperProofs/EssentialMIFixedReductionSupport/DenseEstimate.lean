import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.CellContributions
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.DistinctBound

/-! # Dense observation bins -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EssentialMIFixedReduction

private theorem weightedColumnGap_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p x : β → ℝ) :
    weightedColumnGap (p ∘ e) (x ∘ e) = weightedColumnGap p x := by
  unfold weightedColumnGap entropyMergeGap
  simp only [Function.comp_apply]
  rw [show (∑ i, p (e i) * (x (e i) * Real.log (x (e i)))) =
      ∑ i, p i * (x i * Real.log (x i)) from
        e.sum_comp (fun i : β => p i * (x i * Real.log (x i))),
    show (∑ i, p (e i)) = ∑ i, p i from e.sum_comp p,
    show (∑ i, p (e i) * x (e i)) = ∑ i, p i * x i from
      e.sum_comp (fun i : β => p i * x i)]

theorem singleMergeLoss_image_eq_groupMergeLoss {N M k : ℕ}
    (P : ProbDist (Fin N × Fin M)) (s : Fin k → Fin N) (hs : Function.Injective s) :
    singleMergeLoss P (Finset.univ.image s) =
      groupMergeLoss P.fst.pmf (fun i c => P.pmf (i, c) / P.fst.pmf i) s := by
  let U := Finset.univ.image s
  let e : Fin k ≃ U := Equiv.ofBijective
    (fun j => ⟨s j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) ⟨
      fun _ _ h => hs (congrArg Subtype.val h),
      fun i => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
        exact ⟨j, Subtype.ext hj⟩⟩
  unfold singleMergeLoss groupMergeLoss
  exact Finset.sum_congr rfl fun c _ =>
    (weightedColumnGap_comp_equiv e (fun i : U => P.fst.pmf i.val)
      (fun i : U => P.pmf (i.val, c) / P.fst.pmf i.val)).symm

/-- The dense-bin bound for a group large enough for the uniform
distinct-sampling estimate. -/
theorem dense_bin_charge {N M r B : ℕ} (P : ProbDist (Fin N × Fin M))
    (hpos : ∀ i c, 0 < P.pmf (i, c)) (U : Finset (Fin N))
    (hBu : B ≤ U.card) (hk : r + 1 ≤ B) (hr : 1 ≤ r)
    {pmin pmax : ℝ} (hmin : 0 < pmin)
    (hp : ∀ i ∈ U, pmin ≤ P.fst.pmf i ∧ P.fst.pmf i ≤ pmax)
    (hΨ : 0 < 1 - ((r + 1 : ℕ) * (r : ℝ) / 2) / (B : ℝ))
    {L : ℝ} (hL : 0 ≤ L) (hminL : ∀ S : Finset (Fin N), S.card = r + 1 → L ≤ singleMergeLoss P S)
    [Nonempty (Fin M)] [Nonempty (Fin N)] :
    (U.card : ℝ) * L ≤
      cConst r * (pmax / pmin) / (1 - ((r + 1 : ℕ) * (r : ℝ) / 2) / (B : ℝ)) *
        ∑ i ∈ U, rowContribution P i := by
  classical
  let n := U.card
  let Ψ := 1 - ((r + 1 : ℕ) * (r : ℝ) / 2) / (B : ℝ)
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  haveI : Nonempty U := hU.to_subtype
  have hB : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hpn (i : Fin N) : 0 < P.fst.pmf i :=
    Finset.sum_pos (fun c _ => hpos i c) Finset.univ_nonempty
  have hqn (c : Fin M) : 0 < P.snd.pmf c :=
    Finset.sum_pos (fun i _ => hpos i c) Finset.univ_nonempty
  let q := fun (i : U) (c : Fin M) => P.pmf (i.val, c) / P.fst.pmf i.val
  have hq (i : U) (c : Fin M) : 0 < q i c := div_pos (hpos i.val c) (hpn i.val)
  let Pgood := iidInjectiveMass (r + 1) (fun _ : U => (n : ℝ)⁻¹)
  have hPn : Ψ ≤ Pgood := by
    have hh := iidInjectiveMass_uniform_ge (ι := U) (show r + 1 ≤ Fintype.card U by
      rw [Fintype.card_coe]; omega)
    rw [Fintype.card_coe] at hh
    change _ ≤ Pgood at hh
    have hnB : (B : ℝ) ≤ n := by exact_mod_cast hBu
    have hr' : ((r + 1 : ℕ) : ℝ) - 1 = r := by push_cast; ring
    rw [hr'] at hh
    exact (sub_le_sub_left
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ ((r + 1 : ℕ) : ℝ) * (r : ℝ) / 2) hB hnB)
      1).trans hh
  have hPgood : 0 < Pgood := (show 0 < Ψ from hΨ).trans_le hPn
  obtain ⟨s, hs, hl⟩ := comparable_mass_bound
    (fun i : U => P.fst.pmf i.val) q P.snd.pmf hmin (fun i => hp i.val i.property)
    (fun i c => (hq i c).le) hqn
    (fun c => Finset.sum_pos (fun i _ => hq i c) Finset.univ_nonempty)
    hr (by rw [Fintype.card_coe]; exact hPgood)
  let s' := fun j => (s j).val
  have hs' : Function.Injective s' := Subtype.val_injective.comp hs
  have hc : (Finset.univ.image s').card = r + 1 := by
    rw [Finset.card_image_of_injective _ hs']; simp
  rw [Fintype.card_coe] at hl
  change groupMergeLoss (fun i : U => P.fst.pmf i.val) q s ≤
    cConst r * pmax / (pmin * (n : ℝ) * Pgood) *
      ∑ i : U, P.fst.pmf i.val * ∑ c, klKernel (q i c) (P.snd.pmf c) at hl
  have hl' : L ≤ cConst r * pmax / (pmin * (n : ℝ) * Pgood) * ∑ i ∈ U, rowContribution P i := by
    have he : (∑ i : U, P.fst.pmf i.val * ∑ c, klKernel (q i c) (P.snd.pmf c)) =
        ∑ i ∈ U, rowContribution P i := by
      conv_rhs => rw [← Finset.sum_coe_sort (s := U)]
      exact Finset.sum_congr rfl fun i _ => (rowContribution_eq_posterior P i.val (hpn i.val)).symm
    rw [he] at hl
    exact ((hminL _ hc).trans_eq (singleMergeLoss_image_eq_groupMergeLoss P s' hs')).trans hl
  have hmul : L * (pmin * (n : ℝ) * Pgood) ≤ cConst r * pmax * ∑ i ∈ U, rowContribution P i := by
    rw [div_mul_eq_mul_div] at hl'
    exact (le_div_iff₀ (by positivity)).mp hl'
  have hsmall := mul_le_mul_of_nonneg_left hPn (show 0 ≤ L * (pmin * (n : ℝ)) by positivity)
  have hreal : (n : ℝ) * L * (pmin * Ψ) ≤ cConst r * pmax * ∑ i ∈ U, rowContribution P i :=
    by nlinarith only [hsmall, hmul]
  change (n : ℝ) * L ≤ cConst r * (pmax / pmin) / Ψ * _
  have hcoef : cConst r * (pmax / pmin) / Ψ = cConst r * pmax / (pmin * Ψ) := by
    field_simp [hmin.ne', (show 0 < Ψ from hΨ).ne']
  rw [hcoef, div_mul_eq_mul_div]
  exact (le_div_iff₀ (mul_pos hmin hΨ)).mpr hreal

end InfoTheory.PaperProofs.EssentialMIFixedReduction
