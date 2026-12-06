import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Transport

/-! A finite Hellinger certificate for strict lower bounds on mixture cost. -/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.ShearerGibbsStability

abbrev BinaryCube (n : ℕ) := Fin n → Bool

/-- The square-root density of a product law relative to the fair cube. -/
noncomputable def productAtom {n : ℕ} (q : Fin n → ProbDist Bool) (x : BinaryCube n) : ℝ :=
  ∏ i, Real.sqrt (2 * (q i).pmf (x i))

private theorem productAtom_nonneg {n : ℕ} (q : Fin n → ProbDist Bool) (x : BinaryCube n) :
    0 ≤ productAtom q x :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

private theorem mean_log_sqrt (P : ProbDist Bool) :
    mean P (fun b => log2 (Real.sqrt (2 * P.pmf b))) = (1 - shannonEntropy P) / 2 := by
  have h (b : Bool) : P.pmf b * log2 (Real.sqrt (2 * P.pmf b)) =
      (P.pmf b + P.pmf b * log2 (P.pmf b)) / 2 := by
    rcases (P.nonneg b).eq_or_lt with hp | hp
    · simp [← hp]
    · have hlog := Real.log_sqrt (show 0 ≤ 2 * P.pmf b by positivity)
      unfold log2
      rw [hlog, Real.log_mul (by norm_num) hp.ne']
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  unfold mean
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib, P.sum_one, mass_log_eq_neg_entropy]
  ring

private theorem mean_log_atom {n : ℕ} (P : ProbDist (BinaryCube n)) :
    mean P (fun x => log2 (productAtom (fun i => P.map (fun y => y i)) x)) =
      ((n : ℝ) - ∑ i, shannonEntropy (P.map (fun x => x i))) / 2 := by
  have ht (x : BinaryCube n) : P.pmf x * log2 (productAtom (fun i => P.map (fun y => y i)) x) =
      ∑ i, P.pmf x * log2 (Real.sqrt (2 * (P.map (fun y => y i)).pmf (x i))) := by
    rcases (P.nonneg x).eq_or_lt with hp | hp
    · simp [← hp]
    · unfold productAtom
      rw [log2, Real.log_prod (fun i _ => (Real.sqrt_pos.2
        (mul_pos (by norm_num) (map_mass_positive P (fun y => y i) x hp))).ne'),
        Finset.sum_div, Finset.mul_sum]
      rfl
  unfold mean
  simp_rw [ht]
  rw [Finset.sum_comm]
  have hsite (i : Fin n) :
      (∑ x, P.pmf x * log2 (Real.sqrt (2 * (P.map (fun y => y i)).pmf (x i)))) =
      (1 - shannonEntropy (P.map (fun x => x i))) / 2 := by
    let f : BinaryCube n → Bool := fun x => x i
    let Q := P.map f
    change (∑ x, P.pmf x * log2 (Real.sqrt (2 * Q.pmf (f x)))) = _
    rw [sum_pmf_mul_comp P f (fun b => log2 (Real.sqrt (2 * Q.pmf b)))]
    exact mean_log_sqrt Q
  simp_rw [hsite]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp

/-- The atom certificate bounds the sum of one-site entropy deficits for
every law by twice its KL divergence to the witness. -/
theorem productAtom_entropy_certificate {n : ℕ} (ν P : ProbDist (BinaryCube n))
    (hν : ∀ x, 0 < ν.pmf x) (hc : ∀ q, mean ν (productAtom q) ≤ 1) :
    (n : ℝ) - (∑ i, shannonEntropy (P.map fun x => x i)) ≤ 2 * klDivergence P ν := by
  let g := productAtom (fun i => P.map fun x => x i)
  let Z := mean ν g
  have hZ_le : Z ≤ 1 := hc _
  have hg (x : BinaryCube n) (hx : 0 < P.pmf x) : 0 < g x := by
    apply Finset.prod_pos
    intro i _
    apply Real.sqrt_pos.2
    exact mul_pos (by norm_num) (map_mass_positive P (fun y => y i) x hx)
  have hZ : 0 < Z := by
    have h : ∃ x, 0 < P.pmf x := by
      by_contra! h
      have hzero (x) : P.pmf x = 0 := le_antisymm (h x) (P.nonneg x)
      simpa [hzero] using P.sum_one
    obtain ⟨x, hx⟩ := h
    exact (mul_pos (hν x) (hg x hx)).trans_le
      (Finset.single_le_sum (fun y _ => mul_nonneg (ν.nonneg y) (productAtom_nonneg _ y))
        (Finset.mem_univ x))
  let Q : ProbDist (BinaryCube n) :=
    { pmf := fun x => ν.pmf x * g x / Z
      nonneg := fun x => div_nonneg (mul_nonneg (ν.nonneg x) (productAtom_nonneg _ x)) hZ.le
      sum_one := by rw [← Finset.sum_div]; exact div_self hZ.ne' }
  have ha : AbsCont P Q := by
    intro x hx
    by_contra hp
    exact (div_pos (mul_pos (hν x) (hg x (lt_of_le_of_ne (P.nonneg x) (Ne.symm hp)))) hZ).ne' hx
  have ht (x : BinaryCube n) :
      P.pmf x * log2 (Q.pmf x) =
        P.pmf x * log2 (ν.pmf x) + P.pmf x * log2 (g x) - P.pmf x * log2 Z := by
    rcases (P.nonneg x).eq_or_lt with hp | hp
    · simp [← hp]
    · unfold Q log2
      dsimp only
      rw [Real.log_div (mul_pos (hν x) (hg x hp)).ne' hZ.ne',
        Real.log_mul (hν x).ne' (hg x hp).ne', sub_div, add_div]
      ring
  have hK := klDivergence_nonneg P Q ha
  rw [kl_eq_log_sub P Q ha] at hK
  simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hK
  rw [← Finset.sum_mul, P.sum_one, one_mul] at hK
  have hlog : log2 Z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hZ.le hZ_le) (Real.log_pos (by norm_num)).le
  have hmean := mean_log_atom P
  change (∑ x, P.pmf x * log2 (g x)) = _ at hmean
  rw [kl_eq_log_sub P ν (absCont_of_pos P ν hν)]
  linarith only [hK, hlog, hmean]

end InfoTheory.PaperProofs.ShearerGibbsStability
