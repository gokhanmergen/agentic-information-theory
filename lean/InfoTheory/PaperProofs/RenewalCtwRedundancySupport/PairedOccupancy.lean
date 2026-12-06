import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.PairedEvent
import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.GapConcentration

/-! A positive-probability occupancy estimate for the paired gap family. -/

namespace InfoTheory.PaperProofs.RenewalCtwRedundancy

open MeasureTheory
open scoped ENNReal BigOperators

/-- Paired atoms seen among the first `k` independent future gaps. -/
def sampledPairs {L n k : ℕ} (θ : Word L) (hk : k ≤ n) (z : Fin n → ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i => ∃ j : Fin k, z (Fin.castLE hk j) = pairedGapIndex i (θ i)

private theorem iid_atom_absence {n k : ℕ} (gap : PMF ℕ) (hk : k ≤ n) (a : ℕ) :
    (iidGaps gap n).toMeasure {z | ∀ j : Fin k, z (Fin.castLE hk j) ≠ a} =
      (1 - gap a) ^ k := by
  classical
  let S (i : Fin n) : Set ℕ := if i.val < k then {a}ᶜ else Set.univ
  have he : {z : Fin n → ℕ | ∀ j : Fin k, z (Fin.castLE hk j) ≠ a} = Set.univ.pi S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : i.val < k
      · have hi' : Fin.castLE hk ⟨i.val, hi⟩ = i := Fin.ext rfl
        simpa [S, hi, hi'] using (h ⟨i.val, hi⟩)
      · simp [S, hi]
    · intro h j
      have hh := h (Fin.castLE hk j)
      simpa [S, show (Fin.castLE hk j).val = j.val from rfl, j.isLt] using hh
  rw [he, iidGaps_toMeasure, Measure.pi_pi]
  have hf (i : Fin n) : gap.toMeasure (S i) = if i.val < k then 1 - gap a else 1 := by
    dsimp [S]
    split
    · rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    · exact measure_univ
  simp_rw [hf, ← Finset.prod_filter, Finset.prod_const]
  congr 1
  have hmap : Finset.univ.filter (fun i : Fin n => i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, h⟩ => h ▸ j.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem atom_seen_probability {n k : ℕ} (gap : PMF ℕ) (hk : k ≤ n) (a : ℕ)
    (hn : 4 ≤ n) (hk' : n ≤ 3 * k) (ha : gap a = (n : ℝ≥0∞)⁻¹) :
    ENNReal.ofReal (1 / 4) ≤ (iidGaps gap n).toMeasure {z | ∃ j : Fin k, z (Fin.castLE hk j) = a} := by
  classical
  let A : Set (Fin n → ℕ) := {z | ∀ j : Fin k, z (Fin.castLE hk j) ≠ a}
  have he : {z : Fin n → ℕ | ∃ j : Fin k, z (Fin.castLE hk j) = a} = Aᶜ := by
    ext z
    simp [A]
  rw [he, measure_compl (Set.to_countable A).measurableSet (measure_ne_top _ _), measure_univ]
  have hA : (iidGaps gap n).toMeasure A ≤ ENNReal.ofReal (3 / 4) := by
    change (iidGaps gap n).toMeasure {z | ∀ j : Fin k, z (Fin.castLE hk j) ≠ a} ≤ _
    rw [iid_atom_absence gap hk a, ha, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_inv_of_pos (show 0 < (n : ℝ) by positivity),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
        ← ENNReal.ofReal_pow (by
          have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hn'))]
    apply ENNReal.ofReal_le_ofReal
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hpos : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn')
    have hk'' : (n : ℝ) ≤ 3 * k := by exact_mod_cast hk'
    calc
      _ ≤ (Real.exp (-(n : ℝ)⁻¹)) ^ k := pow_le_pow_left₀ hpos (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-((k : ℝ) / n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(1 / 3)) := by
        apply Real.exp_le_exp.mpr
        have h : 1 / 3 ≤ (k : ℝ) / n := by
          apply (le_div_iff₀ (by positivity)).2
          linarith
        linarith
      _ ≤ 3 / 4 := by
        rw [Real.exp_neg]
        have h := Real.add_one_le_exp (1 / 3 : ℝ)
        apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2
        nlinarith
  have hf : ENNReal.ofReal (1 / 4) = 1 - ENNReal.ofReal (3 / 4) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  rw [hf]
  exact tsub_le_tsub_left hA 1

/-- With probability at least one eighth, at least `floor (L/8)` pairs have
appeared among the first half-block of gap draws. -/
theorem sampledPairs_many {L n k : ℕ} (θ : Word L) (hL : 0 < L) (hn : 4 ≤ n)
    (hk : k ≤ n) (hk' : n ≤ 3 * k) (hp : (L : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ ≤ 1) :
    ENNReal.ofReal (1 / 8) ≤
      (iidGaps (pairedGap θ (n : ℝ≥0∞)⁻¹ hp) n).toMeasure
        {z | L / 8 ≤ (sampledPairs θ hk z).card} := by
  classical
  let gap := pairedGap θ (n : ℝ≥0∞)⁻¹ hp
  let μ := (iidGaps gap n).toMeasure
  let B : Set (Fin n → ℕ) := {z | L / 8 ≤ (sampledPairs θ hk z).card}
  let f (z : Fin n → ℕ) : ℝ≥0∞ := (sampledPairs θ hk z).card
  have hE : (L : ℝ≥0∞) * ENNReal.ofReal (1 / 4) ≤ ∫⁻ z, f z ∂μ := by
    let A (i : Fin L) : Set (Fin n → ℕ) :=
      {z | ∃ j : Fin k, z (Fin.castLE hk j) = pairedGapIndex i (θ i)}
    have he (z : Fin n → ℕ) : f z = ∑ i : Fin L, (A i).indicator (fun _ => (1 : ℝ≥0∞)) z := by
      simp [f, sampledPairs, A, Set.indicator]
    simp_rw [he]
    rw [lintegral_finsetSum _ (fun _ _ => measurable_of_countable _)]
    have h i : (∫⁻ z, (A i).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ) = μ (A i) := by
      rw [lintegral_indicator (Set.to_countable _).measurableSet, lintegral_const, one_mul,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    simp_rw [h]
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (f := fun _ => ENNReal.ofReal (1 / 4))
        (g := fun i => μ (A i)) (fun i _ => atom_seen_probability gap hk _ hn hk' (pairedGap_atom θ _ hp i)))
  have hE' : (∫⁻ z, f z ∂μ) ≤ (L : ℝ≥0∞) * ENNReal.ofReal (1 / 8) + (L : ℝ≥0∞) * μ B := by
    calc
      _ ≤ ∫⁻ z, ((L : ℝ≥0∞) * ENNReal.ofReal (1 / 8)) +
          B.indicator (fun _ => (L : ℝ≥0∞)) z ∂μ := by
        apply lintegral_mono
        intro z
        change f z ≤ (L : ℝ≥0∞) * ENNReal.ofReal (1 / 8) + B.indicator (fun _ => (L : ℝ≥0∞)) z
        by_cases hz : z ∈ B
        · rw [Set.indicator_of_mem hz]
          have hle : (sampledPairs θ hk z).card ≤ L := by
            unfold sampledPairs
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L)) _
          have hle' : f z ≤ (L : ℝ≥0∞) := by dsimp [f]; exact_mod_cast hle
          exact hle'.trans le_add_self
        · rw [Set.indicator_of_notMem hz, add_zero]
          have hz' : (sampledPairs θ hk z).card ≤ L / 8 := Nat.le_of_lt (not_le.mp hz)
          change (((sampledPairs θ hk z).card : ℕ) : ℝ≥0∞) ≤ _
          rw [← ENNReal.ofReal_natCast (sampledPairs θ hk z).card, ← ENNReal.ofReal_natCast L,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg L)]
          apply ENNReal.ofReal_le_ofReal
          have h := Nat.mul_div_le L 8
          have hh : ((L / 8 : ℕ) : ℝ) ≤ (L : ℝ) / 8 := by
            apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
            rw [mul_comm]
            exact_mod_cast h
          rw [one_div, ← div_eq_mul_inv]

          apply (le_trans _ hh)
          exact_mod_cast hz'
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator (Set.to_countable B).measurableSet, lintegral_const,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have h := ENNReal.toReal_mono (by finiteness : (L : ℝ≥0∞) * ENNReal.ofReal (1 / 8) +
      (L : ℝ≥0∞) * μ B ≠ ⊤) (hE.trans hE')
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hh : (1 / 8 : ℝ) ≤ (μ B).toReal := by
    apply (le_of_mul_le_mul_left · hL')
    linarith
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mp
    (by simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8)] using hh)

end InfoTheory.PaperProofs.RenewalCtwRedundancy
