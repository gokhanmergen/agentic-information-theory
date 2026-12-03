import InfoTheory.PaperProofs.CantorMmseMidpointSupport.ResidualMoment
import InfoTheory.PaperProofs.CantorMmseMidpointSupport.ClusterRisk

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.CantorMmseMidpoint

noncomputable section

private theorem cantorCoarseBlock_nonneg {M : ℕ} (hM : 2 ≤ M) {m : ℕ} (b : Fin m → Bool) :
    0 ≤ cantorCoarseBlock M m b := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hM') (by split_ifs <;> norm_num)) (by positivity)

private theorem cantorCoarseBlock_le {M : ℕ} (hM : 2 ≤ M) {m : ℕ} (b : Fin m → Bool) :
    cantorCoarseBlock M m b ≤ (M : ℝ)^m - 1 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  calc
    _ ≤ ∑ i : Fin m, ((M : ℝ)-1)*(M : ℝ)^i.val := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> simp [mul_nonneg (sub_nonneg.mpr hM') (pow_nonneg (by positivity) _)]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((M : ℝ)-1)*(M : ℝ)^i), ← Finset.mul_sum, mul_comm]
      exact geom_sum_mul _ _

theorem cantorClusterLaw_ae_mem_Icc {M : ℕ} (hM : 2 ≤ M) (m : ℕ) :
    ∀ᵐ x ∂cantorClusterLaw M m, x ∈ Icc (0 : ℝ) ((M : ℝ)^m) := by
  unfold cantorClusterLaw
  have hm : Measurable (cantorCoarseBlock M m) := Measurable.of_discrete
  have hmap : Measurable (fun p : (Fin m → Bool) × ℝ => cantorCoarseBlock M m p.1 + p.2) :=
    (hm.comp measurable_fst).add measurable_snd
  apply (ae_map_iff hmap.aemeasurable
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) ((M : ℝ)^m)))).mpr
  have hν : IsProbabilityMeasure (cantorLaw M) := by unfold cantorLaw; infer_instance
  have h : ∀ᵐ w ∂((Measure.pi (fun _ : Fin m => coin)).prod (cantorLaw M)),
      w.2 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (cantorLaw_ae_mem_Icc hM)
  filter_upwards [h] with w hw
  exact ⟨add_nonneg (cantorCoarseBlock_nonneg hM _) hw.1, by linarith [cantorCoarseBlock_le hM w.1, hw.2]⟩

private def coarseNatural (M m : ℕ) (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, (if b i then 1 else 0) * M^i.val

private theorem coarseNatural_succ (M m : ℕ) (b : Fin (m+1) → Bool) :
    coarseNatural M (m+1) b = (if b 0 then 1 else 0) + M*coarseNatural M m (b ∘ Fin.succ) := by
  unfold coarseNatural
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ, pow_succ, Function.comp_apply]
  ring

private theorem coarseNatural_injective {M : ℕ} (hM : 2 ≤ M) (m : ℕ) :
    Function.Injective (coarseNatural M m) := by
  induction m with
  | zero => intro _ _ _; subsingleton
  | succ m ih =>
    intro b c he
    rw [coarseNatural_succ, coarseNatural_succ] at he
    have hm (d : Bool) : (if d then 1 else 0 : ℕ) % M = if d then 1 else 0 := by
      apply Nat.mod_eq_of_lt
      split_ifs <;> omega
    have hhead := congrArg (fun x : ℕ => x % M) he
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, hm] at hhead
    have hbc : b 0 = c 0 := by
      cases hb : b 0 <;> cases hc : c 0 <;> simp_all
    rw [hbc] at he
    have ht : b ∘ Fin.succ = c ∘ Fin.succ := ih
      (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he))
    funext i
    refine Fin.cases hbc (fun j => congrFun ht j) i

private theorem cantorCoarseBlock_eq_natural {M : ℕ} {m : ℕ} (b : Fin m → Bool) :
    cantorCoarseBlock M m b = ((M : ℝ)-1) * (coarseNatural M m b : ℝ) := by
  unfold cantorCoarseBlock coarseNatural
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem cantorCoarseBlock_separated {M : ℕ} (hM : 2 ≤ M) {m : ℕ}
    {b c : Fin m → Bool} (hbc : b ≠ c) :
    (M : ℝ)-1 ≤ |cantorCoarseBlock M m b-cantorCoarseBlock M m c| := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hne : coarseNatural M m b ≠ coarseNatural M m c :=
    fun h => hbc (coarseNatural_injective hM m h)
  have hdiff : (1 : ℝ) ≤ |(coarseNatural M m b : ℝ) - coarseNatural M m c| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hb : (coarseNatural M m b : ℝ) + 1 ≤ coarseNatural M m c := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hc : (coarseNatural M m c : ℝ) + 1 ≤ coarseNatural M m b := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [cantorCoarseBlock_eq_natural, cantorCoarseBlock_eq_natural, ← mul_sub, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hM')]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hM')

theorem cantorClusterLaw_eq_scale_map {M : ℕ} (hM : 2 ≤ M) (m : ℕ) :
    cantorClusterLaw M m = (cantorLaw M).map (fun x => (M : ℝ)^m*x) := by
  let μ := Measure.infinitePi (fun _ : ℕ => coin)
  let P := Measure.pi (fun _ : Fin m => coin)
  let rev : (Fin m → Bool) → (Fin m → Bool) := fun b => b ∘ Fin.rev
  let split (b : ℕ → Bool) : (Fin m → Bool) × (ℕ → Bool) :=
    (fun i => b i, fun j => b (m+j))
  let F (x : (Fin m → Bool) × ℝ) := cantorCoarseBlock M m x.1+x.2
  let X := cantorMap M
  let scale : ℝ → ℝ := fun x => (M : ℝ)^m*x
  have hν : IsProbabilityMeasure (cantorLaw M) := by unfold cantorLaw; infer_instance
  have hrev : Measurable rev := Measurable.of_discrete
  have hP : P.map rev = P := by
    have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m => Bool) (Fin.revPerm (n := m))) = rev := by
      funext v i
      calc
        _ = (MeasurableEquiv.piCongrLeft (fun _ : Fin m => Bool) Fin.revPerm) v (Fin.revPerm i.rev) := by
          simp only [Fin.revPerm_apply, Fin.rev_rev]
        _ = _ := MeasurableEquiv.piCongrLeft_apply_apply _ _ _
    simpa only [heq] using
      (measurePreserving_piCongrLeft (fun _ : Fin m => coin) (Fin.revPerm (n := m))).map_eq
  have hsplit : Measurable split := by dsimp [split]; fun_prop
  have hX : Measurable X := measurable_cantorMap hM
  have hF : Measurable F :=
    ((Measurable.of_discrete : Measurable (cantorCoarseBlock M m)).comp measurable_fst).add measurable_snd
  have hscale : Measurable scale := by dsimp [scale]; fun_prop
  change (P.prod (μ.map X)).map F = (μ.map X).map scale
  rw [← hP, Measure.map_prod_map P μ hrev hX, Measure.map_map hF (by fun_prop),
    ← cantor_digit_prefix_suffix_law m, Measure.map_map (hF.comp (by fun_prop)) hsplit,
    Measure.map_map hscale hX]
  congr 1
  funext b
  change cantorCoarseBlock M m (fun i => b i.rev) + cantorMap M (fun j => b (m+j)) =
    (M : ℝ)^m*cantorMap M b
  rw [scaled_cantorMap_split hM]
  congr 1
  · unfold cantorCoarseBlock
    rw [← Fin.sum_univ_eq_sum_range
      (fun j : ℕ => ((M : ℝ)-1)*(if b j then 1 else 0)*(M : ℝ)^(m-j-1))]
    refine Fintype.sum_equiv (Fin.revPerm (n := m)) _ _ fun i => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hi : i.val < m := i.isLt
    congr 2
    omega
  · congr 1
    funext j
    rw [Nat.add_comm]

private noncomputable def cantorHighBlockLaw (M m n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => coin)).map (fun b => (M : ℝ)^m * cantorCoarseBlock M n b)

private theorem cantorClusterLaw_eq_independent_clusters {M : ℕ} (hM : 2 ≤ M) (m n : ℕ) :
    cantorClusterLaw M (m+n) =
      independentSum (cantorHighBlockLaw M m n) (cantorClusterLaw M m) := by
  let ν := cantorLaw M
  let P := Measure.pi (fun _ : Fin n => coin)
  let a := cantorCoarseBlock M n
  let scale : ℝ → ℝ := fun x => (M : ℝ)^m*x
  let s : ℝ × ℝ → ℝ := fun p => p.1+p.2
  have hν : IsProbabilityMeasure ν := by dsimp only [ν,cantorLaw]; infer_instance
  have ha : Measurable a := Measurable.of_discrete
  have hscale : Measurable scale := by dsimp [scale]; fun_prop
  have hs : Measurable s := by dsimp [s]; fun_prop
  have h₁ : cantorClusterLaw M (m+n) = (cantorClusterLaw M n).map scale := by
    rw [cantorClusterLaw_eq_scale_map hM (m+n), cantorClusterLaw_eq_scale_map hM n,
      Measure.map_map hscale (by fun_prop)]
    congr 1
    funext x
    simp [scale, pow_add, mul_assoc]
  rw [h₁]
  unfold independentSum cantorHighBlockLaw
  rw [cantorClusterLaw_eq_scale_map hM m]
  change ((P.prod ν).map (fun p : (Fin n → Bool) × ℝ => a p.1+p.2)).map scale =
    ((P.map (scale ∘ a)).prod (ν.map scale)).map s
  have hg : Measurable (fun p : (Fin n → Bool) × ℝ => a p.1+p.2) :=
    (ha.comp measurable_fst).add measurable_snd
  rw [Measure.map_prod_map P ν (hscale.comp ha) hscale,
    Measure.map_map hscale hg,
    Measure.map_map hs (by fun_prop)]
  congr 1
  funext x
  simp [scale, s, mul_add, Function.comp_apply]

/-- Revealing extra coarse digits is the lower bound in the cluster
comparison. Consequently, the fixed-SNR cluster risk increases with m. -/
theorem cantorClusterLaw_mmse_monotone {M : ℕ} (hM : 2 ≤ M) (γ : ℝ) :
    Monotone (fun m : ℕ => mmse (cantorClusterLaw M m) γ) := by
  intro m k hmk
  change mmse (cantorClusterLaw M m) γ ≤ mmse (cantorClusterLaw M k) γ
  have he : m+(k-m) = k := by omega
  have hμ : IsProbabilityMeasure (cantorClusterLaw M m) := by
    unfold cantorClusterLaw cantorLaw
    infer_instance
  have hν : IsProbabilityMeasure (cantorHighBlockLaw M m (k-m)) := by
    unfold cantorHighBlockLaw
    infer_instance
  rw [show cantorClusterLaw M k = cantorClusterLaw M (m+(k-m)) by rw [he],
    cantorClusterLaw_eq_independent_clusters hM]
  exact mmse_le_independentSum _ _ _

/-- Scaling the observation according to the prefix length converts the
original high-SNR risk to the fixed-SNR cluster risk. -/
theorem cantorClusterLaw_scaled_mmse_eq {M : ℕ} (hM : 2 ≤ M) (k : ℕ)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    ENNReal.ofReal γ * mmse (cantorClusterLaw M k) γ =
      ENNReal.ofReal (γ*((M : ℝ)^k)^2) * mmse (cantorLaw M) (γ*((M : ℝ)^k)^2) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h := mmse_map_affine (cantorLaw M) hγ (pow_pos hm k) 0
  simp only [add_zero] at h
  rw [cantorClusterLaw_eq_scale_map hM k, h, ENNReal.ofReal_mul hγ, mul_assoc]

/-- Both cluster risk inequalities before passage to the limit. In the
original law the SNR is multiplied by M^(2(m+n)). -/
theorem cantor_scaled_mmse_cluster_bounds {M : ℕ} (hM : 3 ≤ M) (m n : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    let A := (M : ℝ)^m
    let scale := (M : ℝ)^(m+n)
    let low := ENNReal.ofReal γ * mmse (cantorClusterLaw M m) γ
    let high := ENNReal.ofReal (γ*scale^2) * mmse (cantorLaw M) (γ*scale^2)
    low ≤ high ∧ high ≤ low +
      ENNReal.ofReal γ * clusterRiskTail A (((M : ℝ)-2)*A) (√γ) := by
  dsimp only
  have hM₂ : 2 ≤ M := by omega
  let μ := cantorClusterLaw M m
  let ν := cantorHighBlockLaw M m n
  let A := (M : ℝ)^m
  let B := (M : ℝ)^(m+n)
  let a := fun b : Fin n → Bool => A*cantorCoarseBlock M n b
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hμ : IsProbabilityMeasure μ := by dsimp [μ,cantorClusterLaw,cantorLaw]; infer_instance
  have hν : IsProbabilityMeasure ν := by dsimp [ν,cantorHighBlockLaw]; infer_instance
  have ha : Measurable a := Measurable.of_discrete
  have hsupport : ∀ᵐ x ∂ν, x ∈ Set.range a := by
    change ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => coin)).map a, x ∈ Set.range a
    apply (ae_map_iff ha.aemeasurable (Set.finite_range a).measurableSet).mpr
    exact Filter.Eventually.of_forall fun b => ⟨b,rfl⟩
  have hsep (b c : Fin n → Bool) (hbc : b ≠ c) : A+((M : ℝ)-2)*A ≤ |a b-a c| := by
    change A+((M : ℝ)-2)*A ≤ |A*cantorCoarseBlock M n b-A*cantorCoarseBlock M n c|
    rw [← mul_sub, abs_mul, abs_of_pos hA, show A+((M : ℝ)-2)*A = A*((M : ℝ)-1) by ring]
    exact mul_le_mul_of_nonneg_left (cantorCoarseBlock_separated hM₂ hbc) hA.le
  have hlo := mmse_le_independentSum ν μ γ
  have hhi := mmse_independentSum_le_cluster_tail a μ ν A (((M : ℝ)-2)*A) γ hA.le hγ
    (cantorClusterLaw_ae_mem_Icc hM₂ m) hsupport hsep
  have heq : ENNReal.ofReal γ * mmse (independentSum ν μ) γ =
      ENNReal.ofReal (γ*B^2) * mmse (cantorLaw M) (γ*B^2) := by
    rw [← cantorClusterLaw_eq_independent_clusters hM₂ m n]
    exact cantorClusterLaw_scaled_mmse_eq hM₂ _ γ hγ.le
  refine ⟨?_,?_⟩
  · rw [← heq]
    exact mul_le_mul' le_rfl hlo
  · rw [← heq, ← mul_add]
    exact mul_le_mul' le_rfl hhi

end

end InfoTheory.PaperProofs.CantorMmseMidpoint
