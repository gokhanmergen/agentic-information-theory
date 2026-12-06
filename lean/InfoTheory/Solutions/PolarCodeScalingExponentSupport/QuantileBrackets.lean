import InfoTheory.Bridge.MrsGerber
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.BracketCount
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FiniteCdf
import Mathlib.Data.Fin.Tuple.Sort

/-! Uniform quantile-cell brackets on an entropy mesh. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Bridge

private theorem mesh_mem {n : ℕ} (i : Fin (n + 1)) :
    (i.val : ℝ) / (n : ℝ) ∈ Set.Icc 0 1 := by
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg _)⟩

/-- One grid endpoint of the finite degradation family. Each label is
equally likely and its entropy is prescribed on the mesh. -/
noncomputable def meshChannel {n : ℕ} (hn : 0 < n) (f : Fin n → Fin (n + 1)) :
    ReliabilityLabels (Fin n) where
  law := (FiniteCdf.equalCells n hn).law
  crossover := fun i => invBinaryEntropy ((f i).val / (n : ℝ))
  crossover_nonneg := fun i => (invBinaryEntropy_mem_Icc (mesh_mem (f i)).1 (mesh_mem (f i)).2).1
  crossover_le_half := fun i => (invBinaryEntropy_mem_Icc (mesh_mem (f i)).1 (mesh_mem (f i)).2).2

theorem meshChannel_entropy {n : ℕ} (hn : 0 < n) (f : Fin n → Fin (n + 1)) :
    (meshChannel hn f).channel.entropy = (∑ i, ((f i).val : ℝ) / (n : ℝ)) / (n : ℝ) := by
  rw [ReliabilityLabels.entropy_channel]
  have h (i : Fin n) :
      (meshChannel hn f).law.pmf i * binaryEntropy ((meshChannel hn f).crossover i) =
        (1 / (n : ℝ)) * ((f i).val / (n : ℝ)) := by
    change (FiniteCdf.equalCells n hn).law.pmf i *
      binaryEntropy (invBinaryEntropy ((f i).val / (n : ℝ))) = _
    rw [FiniteCdf.equalCells_pmf, binaryEntropy_invBinaryEntropy (mesh_mem (f i)).1 (mesh_mem (f i)).2]
  simp_rw [h, ← Finset.mul_sum]
  ring

private noncomputable def meshFloor (n : ℕ) (x : ℝ) (hx : x ≤ 1) : Fin (n + 1) :=
  ⟨⌊(n : ℝ) * x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)))⟩

private noncomputable def meshCeil (n : ℕ) (x : ℝ) (hx : x ≤ 1) : Fin (n + 1) :=
  ⟨⌈(n : ℝ) * x⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n)))⟩

private theorem meshFloor_bounds {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    x - 1 / (n : ℝ) ≤ ((meshFloor n x hx.2).val : ℝ) / (n : ℝ) ∧
      ((meshFloor n x hx.2).val : ℝ) / (n : ℝ) ≤ x := by
  have h₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ h₀).mpr
    have h := (Nat.lt_floor_add_one ((n : ℝ) * x)).le
    change _ ≤ (⌊(n : ℝ) * x⌋₊ : ℝ)
    rw [sub_mul, div_mul_cancel₀ _ h₀.ne']
    linarith only [h]
  · apply (div_le_iff₀ h₀).mpr
    simpa only [meshFloor, mul_comm (n : ℝ)] using Nat.floor_le (mul_nonneg h₀.le hx.1)

private theorem meshCeil_bounds {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    x ≤ ((meshCeil n x hx.2).val : ℝ) / (n : ℝ) ∧
      ((meshCeil n x hx.2).val : ℝ) / (n : ℝ) ≤ x + 1 / (n : ℝ) := by
  have h₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ h₀).mpr
    simpa only [meshCeil, mul_comm (n : ℝ)] using Nat.le_ceil ((n : ℝ) * x)
  · apply (div_le_iff₀ h₀).mpr
    have h := (Nat.ceil_lt_add_one (mul_nonneg h₀.le hx.1)).le
    change (⌈(n : ℝ) * x⌉₊ : ℝ) ≤ _
    rw [add_mul, div_mul_cancel₀ _ h₀.ne']
    linarith only [h]

/-- Every ordered reliability law admits upgraded and degraded mesh
channels whose entropy gap is at most three mesh steps. -/
theorem ordered_quantile_brackets {m n : ℕ} (hn : 0 < n) (R : ReliabilityLabels (Fin m))
    (hR : Monotone R.crossover) :
    ∃ lo hi : Fin n → Fin (n + 1), Monotone lo ∧ Monotone hi ∧
      (meshChannel hn lo).channel.DegradesTo R.channel ∧
      R.channel.DegradesTo (meshChannel hn hi).channel ∧
      (meshChannel hn hi).channel.entropy - (meshChannel hn lo).channel.entropy ≤ 3 / (n : ℝ) := by
  classical
  let F := FiniteCdf.ofLaw R.law
  let U := FiniteCdf.equalCells n hn
  let S (j : Fin n) := Finset.univ.filter (fun i : Fin m => 0 < F.overlap U i j)
  have hS (j : Fin n) : (S j).Nonempty := by
    by_contra h
    have hzero (i : Fin m) : U.overlap F j i = 0 := by
      rw [FiniteCdf.overlap_comm]
      exact le_antisymm (le_of_not_gt fun hpos => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)
        (FiniteCdf.overlap_nonneg F U i j)
    have hmass := U.overlap_sum F j
    simp only [hzero, Finset.sum_const_zero, U, FiniteCdf.equalCells_pmf] at hmass
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (one_div_pos.mpr hn').ne' hmass.symm
  let H (i : Fin m) := binaryEntropy (R.crossover i)
  have hpr (i : Fin m) : R.crossover i ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨R.crossover_nonneg i, R.crossover_le_half i⟩
  have hH (i : Fin m) : H i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Known.binaryEntropy_nonneg (hpr i).1 (by linarith [(hpr i).2]),
      Known.binaryEntropy_le_one (hpr i).1 (by linarith [(hpr i).2])⟩
  have hmono : Monotone H := fun i j hij =>
    binaryEntropy_strictMonoOn.monotoneOn (hpr i) (hpr j) (hR hij)
  let a (j : Fin n) : ℝ := (S j).inf' (hS j) H
  let b (j : Fin n) : ℝ := (S j).sup' (hS j) H
  have hmin (j : Fin n) : ∃ i ∈ S j, a j = H i :=
    Finset.exists_mem_eq_sup' (α := ℝᵒᵈ) (hS j) H
  have hmax (j : Fin n) : ∃ i ∈ S j, b j = H i := Finset.exists_mem_eq_sup' (hS j) H
  have ha (j : Fin n) : a j ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨i, _, h⟩ := hmin j
    exact h ▸ hH i
  have hb (j : Fin n) : b j ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨i, _, h⟩ := hmax j
    exact h ▸ hH i
  have hsep (j j' : Fin n) (h : j < j') : b j ≤ a j' := by
    obtain ⟨i, hi, h₁⟩ := hmax j
    obtain ⟨i', hi', h₂⟩ := hmin j'
    rw [h₁, h₂]
    exact hmono (FiniteCdf.overlap_support_mono F U h
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2)
  have hab (j : Fin n) : a j ≤ b j := by
    obtain ⟨i, hi, h⟩ := hmin j
    rw [h]
    exact Finset.le_sup' H hi
  let lo (j : Fin n) := meshFloor n (a j) (ha j).2
  let hi (j : Fin n) := meshCeil n (b j) (hb j).2
  have hLo (j : Fin n) := meshFloor_bounds hn (ha j)
  have hHi (j : Fin n) := meshCeil_bounds hn (hb j)
  refine ⟨lo, hi, ?_, ?_, ?_, ?_, ?_⟩
  · intro j j' hj
    rcases lt_or_eq_of_le hj with h | rfl
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_left ((hab j).trans (hsep j j' h)) (Nat.cast_nonneg n))
    · exact le_rfl
  · intro j j' hj
    rcases lt_or_eq_of_le hj with h | rfl
    · exact Nat.ceil_mono (mul_le_mul_of_nonneg_left ((hsep j j' h).trans (hab j')) (Nat.cast_nonneg n))
    · exact le_rfl
  · obtain ⟨K, hmarg, hmass⟩ := U.exists_overlap_kernel F
    refine ReliabilityLabels.degradesTo_of_label_kernel _ _ K ?_ ?_
    · intro i
      change (∑ j, U.law.pmf j * K.trans j i) = R.law.pmf i
      rw [hmarg]
      exact FiniteCdf.ofLaw_pmf R.law i
    · intro j i hp
      change 0 < U.law.pmf j * K.trans j i at hp
      rw [hmass, FiniteCdf.overlap_comm] at hp
      have hiS : i ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      change invBinaryEntropy ((lo j).val / (n : ℝ)) ≤ R.crossover i
      rw [← invBinaryEntropy_binaryEntropy (hpr i).1 (hpr i).2]
      exact invBinaryEntropy_mono (mesh_mem (lo j)) (hH i) ((hLo j).2.trans (Finset.inf'_le H hiS))
  · obtain ⟨K, hmarg, hmass⟩ := F.exists_overlap_kernel U
    refine ReliabilityLabels.degradesTo_of_label_kernel _ _ K ?_ ?_
    · intro j
      change (∑ i, R.law.pmf i * K.trans i j) = U.law.pmf j
      simpa only [F, FiniteCdf.ofLaw_law] using hmarg j
    · intro i j hp
      change 0 < R.law.pmf i * K.trans i j at hp
      have hm : R.law.pmf i * K.trans i j = F.overlap U i j := by
        simpa only [F, FiniteCdf.ofLaw_law] using hmass i j
      rw [hm] at hp
      have hiS : i ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      change R.crossover i ≤ invBinaryEntropy ((hi j).val / (n : ℝ))
      rw [← invBinaryEntropy_binaryEntropy (hpr i).1 (hpr i).2]
      exact invBinaryEntropy_mono (hH i) (mesh_mem (hi j)) ((Finset.le_sup' H hiS).trans (hHi j).1)
  · rw [meshChannel_entropy, meshChannel_entropy, ← sub_div, ← Finset.sum_sub_distrib]
    exact rounded_bracket_mean_width_le hn a b _ _ (fun j => (ha j).1) (fun j => (hb j).2)
      hab hsep (fun j => (hLo j).1) (fun j => (hHi j).2)

/-- Finite quantile brackets apply to every finite BMS, including the
noncanonical alphabets of synthesized channels. -/
theorem bms_quantile_brackets {n : ℕ} (hn : 0 < n) (W : FiniteBMS) :
    ∃ lo hi : Fin n → Fin (n + 1), Monotone lo ∧ Monotone hi ∧
      (meshChannel hn lo).channel.DegradesTo W ∧
      W.DegradesTo (meshChannel hn hi).channel ∧
      (meshChannel hn hi).channel.entropy - (meshChannel hn lo).channel.entropy ≤ 3 / (n : ℝ) := by
  classical
  let R := W.reliability
  let m := Fintype.card W.Output
  let f : Fin m ≃ W.Output := (Fintype.equivFin W.Output).symm
  let σ := Tuple.sort (R.crossover ∘ f)
  let e := σ.trans f
  let S : ReliabilityLabels (Fin m) :=
    { law :=
        { pmf := fun i => R.law.pmf (e i)
          nonneg := fun i => R.law.nonneg _
          sum_one := (e.sum_comp R.law.pmf).trans R.law.sum_one }
      crossover := fun i => R.crossover (e i)
      crossover_nonneg := fun i => R.crossover_nonneg _
      crossover_le_half := fun i => R.crossover_le_half _ }
  have hmono : Monotone S.crossover := Tuple.monotone_sort (R.crossover ∘ f)
  let E : S.channel.Output ≃ R.channel.Output := (Equiv.refl (ZMod 2)).prodCongr e
  have he (b : ZMod 2) (y : S.channel.Output) :
      R.channel.channel.trans b (E y) = S.channel.channel.trans b y := rfl
  have h₁ := FiniteBMS.degradesTo_of_output_equiv E he
  have h₂ := FiniteBMS.degradesTo_of_output_equiv E.symm fun b y => by
    rw [← he, E.apply_symm_apply]
  obtain ⟨lo, hi, hlo, hhi, left, right, width⟩ := ordered_quantile_brackets hn S hmono
  obtain ⟨hWR, hRW⟩ := W.reliability_degradation_equivalence
  exact ⟨lo, hi, hlo, hhi, left.trans (h₁.trans hRW), (hWR.trans h₂).trans right, width⟩

run_cmd do
  for decl in [``ordered_quantile_brackets, ``bms_quantile_brackets] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
