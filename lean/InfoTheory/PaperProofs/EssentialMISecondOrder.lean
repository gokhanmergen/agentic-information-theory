import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.CellContributions
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.Perturbation
import InfoTheory.PaperProofs.EssentialMIFixedReductionSupport.LowerConsequences

/-!
# Essential average mutual information: singleton floor and second-order deficit

For the frozen retention constant `essentialAvgMI N M` (Abu-Mostafa's `a(N, M)`):

* `essentialAvgMI_ge_singleton`: `(M - 1)/N ≤ a(N, M)` for `2 ≤ M ≤ N`
  (the singleton-retention bound of Bhatt, Nazer, Ordentlich and Polyanskiy,
  IEEE T-IT 67(4), 2021, Prop. 1), proved here against the frozen definitions with
  one nonsingleton cell chosen by a cyclic-window averaging argument.
* `cConst_sub_ge`: `r + 1/2 - 1/(2r) ≤ c_r = r (r+1) log(1 + 1/r)`.
* `scaled_deficit_ge`: for `r ≥ 1` and `N > r + r(2r+1)`, the second-order deficit
  `N (1 - a(N, N - r)) - r` is at least `1/2 - 1/(2r) - 2 r² (r+1)(2r+1)/N`,
  uniformly in `r`.  Hence the deficit tends to `1/2` along any sequence with
  `r → ∞` and `r⁴/N → 0`, whereas the linear benchmark `(M-1)/(N-1)` has deficit
  `r/(N-1) → 0` there.
* `scaled_deficit_le_one`: the deficit is at most `1` (singleton floor).
-/

open scoped BigOperators
open Filter

namespace InfoTheory.PaperProofs.EssentialMISecondOrder

open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.EssentialAverageMutualInformation
open InfoTheory.Known.Certificates.EssentialAverageMutualInformation
open InfoTheory.PaperProofs.EssentialMIFixedReduction

/-- Among the `N` cyclic windows of length `k ≤ N` in `Fin N`, one has at most the
average share `k/N` of any real weights. -/
theorem exists_window_sum_le {N k : ℕ} [NeZero N] (hk : k ≤ N) (J : Fin N → ℝ) :
    ∃ U : Finset (Fin N), U.card = k ∧ (N : ℝ) * ∑ i ∈ U, J i ≤ (k : ℝ) * ∑ i, J i := by
  classical
  let win (j : Fin N) : Fin k → Fin N := fun t => j + Fin.castLE hk t
  have hinj (j : Fin N) : Function.Injective (win j) := by
    intro a b h
    exact Fin.castLE_injective hk (add_left_cancel h)
  let U (j : Fin N) : Finset (Fin N) := Finset.univ.image (win j)
  have hcard (j : Fin N) : (U j).card = k := by
    simp [U, Finset.card_image_of_injective _ (hinj j)]
  have hsumU (j : Fin N) : ∑ i ∈ U j, J i = ∑ t : Fin k, J (win j t) := by
    rw [Finset.sum_image (fun a _ b _ h => hinj j h)]
  have htot : ∑ j : Fin N, ∑ i ∈ U j, J i = (k : ℝ) * ∑ i, J i := by
    simp_rw [hsumU]
    rw [Finset.sum_comm]
    have h (t : Fin k) : ∑ j : Fin N, J (win j t) = ∑ i, J i :=
      Fintype.sum_equiv (Equiv.addRight (Fin.castLE hk t)) _ _ (fun j => rfl)
    simp_rw [h]
    simp
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin N)),
      (N : ℝ) * ∑ i ∈ U j, J i ≤ (k : ℝ) * ∑ i, J i := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [← Finset.mul_sum, htot]
    simp
  obtain ⟨j, -, hj⟩ := hex
  exact ⟨U j, hcard j, hj⟩

/-- Singleton retention for a strictly positive law: merging the `r + 1` rows of a
cheapest cyclic window loses at most the fraction `(r + 1)/N`. -/
theorem positive_singleton_loss {N M r : ℕ} (hM : M = N - r) (hrN : r + 1 ≤ N)
    (Q : ProbDist (Fin N × Fin M)) (hQ : ∀ xy, 0 < Q.pmf xy) :
    ∃ f : Fin N → Fin M, mutualInfo Q - mutualInfo (Q.map (fun xy => (f xy.1, xy.2))) ≤
      (((r : ℝ) + 1) / N) * mutualInfo Q := by
  subst hM
  have : NeZero N := ⟨by omega⟩
  have : NeZero (N - r) := ⟨by omega⟩
  have hqrow (i : Fin N) : 0 < Q.fst.pmf i :=
    Finset.sum_pos (fun j _ => hQ (i, j)) Finset.univ_nonempty
  have hqcol (j : Fin (N - r)) : 0 < Q.snd.pmf j :=
    Finset.sum_pos (fun i _ => hQ (i, j)) Finset.univ_nonempty
  obtain ⟨U, hUc, hUsum⟩ := exists_window_sum_le (show r + 1 ≤ N from hrN)
    (rowContribution Q)
  have hUne : U.Nonempty := Finset.card_pos.mp (by rw [hUc]; omega)
  obtain ⟨f, -, hf⟩ := exists_single_merge_quantizer Q U hUc
  refine ⟨f, ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpool : 0 ≤ pooledContribution Q U := by
    unfold pooledContribution
    exact Finset.sum_nonneg fun c _ => klKernel_nonnegative
      (Finset.sum_nonneg fun i _ => Q.nonneg _)
      (mul_pos (Finset.sum_pos (fun i _ => hqrow i) hUne) (hqcol c))
  rw [singleMergeLoss_eq_contributions Q hqrow hqcol U hUne] at hf
  have htot := mutualInfo_eq_sum_rowContribution Q
  have hkey : Real.log 2 * (mutualInfo Q - mutualInfo (Q.map (fun xy => (f xy.1, xy.2)))) ≤
      Real.log 2 * ((((r : ℝ) + 1) / N) * mutualInfo Q) := by
    rw [hf]
    have h1 : (∑ i ∈ U, rowContribution Q i) ≤ (((r : ℝ) + 1) / N) * (Real.log 2 * mutualInfo Q) := by
      rw [htot, div_mul_eq_mul_div, le_div_iff₀ hN]
      have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [this] at hUsum
      linarith
    nlinarith
  exact le_of_mul_le_mul_left hkey hlog

/-- Singleton retention for every law with positive information. -/
theorem bestQuantizerRatio_ge_singleton {N M r : ℕ} (hM : M = N - r) (hrN : r + 1 ≤ N)
    (P : ProbDist (Fin N × Fin M)) (hI : 0 < mutualInfo P) :
    1 - ((r : ℝ) + 1) / N ≤ bestQuantizerRatio P := by
  have : Nonempty (Fin N × Fin M) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨f, -, hf⟩ := exists_quantizer_bound_of_positive_pmf
    (Finset.univ : Finset (Fin N → Fin M)) (((r : ℝ) + 1) / N) P hI
    (fun Q hQ _ => by
      obtain ⟨f, hf⟩ := positive_singleton_loss hM hrN Q hQ
      exact ⟨f, Finset.mem_univ _, hf⟩)
  have hopt : quantizedInfo P f / mutualInfo P ≤ bestQuantizerRatio P := by
    unfold bestQuantizerRatio
    exact div_le_div_of_nonneg_right (le_ciSup (bddAbove_range_quantizedInfo P) f) hI.le
  refine le_trans ?_ hopt
  change mutualInfo P - quantizedInfo P f ≤ _ at hf
  rw [le_div_iff₀ hI]
  nlinarith

/-- **Singleton floor** for the frozen constant: `(M - 1)/N ≤ a(N, M)` for `2 ≤ M ≤ N`. -/
theorem essentialAvgMI_ge_singleton {N M : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    ((M : ℝ) - 1) / N ≤ essentialAvgMI N M := by
  have hN : 2 ≤ N := le_trans hM hMN
  apply le_csInf (ratioSet_nonempty hN hM)
  rintro _ ⟨P, hI, rfl⟩
  have h := bestQuantizerRatio_ge_singleton (r := N - M) (by omega) (by omega) P hI
  have hNr : ((N - M : ℕ) : ℝ) = (N : ℝ) - M := by
    rw [Nat.cast_sub hMN]
  rw [hNr] at h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have : 1 - ((N : ℝ) - M + 1) / N = ((M : ℝ) - 1) / N := by
    field_simp
    ring
  linarith

/-- `x - x²/2 ≤ log (1 + x)` for `x ≥ 0`. -/
theorem sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun y => Real.log (1 + y) - y + y ^ 2 / 2
  have hpos : ∀ y ∈ Set.Ici (0 : ℝ), 0 < 1 + y := fun y hy => by
    simp only [Set.mem_Ici] at hy; linarith
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt g (1 / (1 + y) - 1 + y) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := by
      simpa using (hasDerivAt_id y).const_add 1
    have h2 := (h1.log (hpos y hy).ne')
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
      have := (hasDerivAt_pow 2 y).div_const 2
      simpa using this
    exact (h2.sub (hasDerivAt_id' y)).add h3
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hderiv y (Set.mem_Ici.mpr (le_of_lt hy))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 0 ≤ y := le_of_lt hy
      rw [(hderiv y hy').deriv]
      have h1y : 0 < 1 + y := by linarith
      have : 1 / (1 + y) - 1 + y = y ^ 2 / (1 + y) := by
        field_simp
        ring
      rw [this]
      positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [g, add_zero, Real.log_one, sub_zero] at h
  norm_num at h
  linarith

/-- The fixed-reduction constant exceeds `r + 1/2 - 1/(2r)`. -/
theorem cConst_sub_ge {r : ℕ} (hr : 1 ≤ r) :
    (1 : ℝ) / 2 - 1 / (2 * r) ≤ cConst r - r := by
  have h : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hl := sub_sq_div_two_le_log_one_add (le_of_lt (one_div_pos.mpr h))
  have hm := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1))
  have hc : cConst r = (r : ℝ) * ((r : ℝ) + 1) * Real.log (1 + 1 / (r : ℝ)) := by
    simp [cConst, Nat.cast_add]
  rw [hc]
  have : (r : ℝ) * ((r : ℝ) + 1) * (1 / r - (1 / r) ^ 2 / 2) =
      (r : ℝ) + 1 / 2 - 1 / (2 * r) := by
    field_simp
    ring
  linarith

/-- **Second-order deficit, uniform in `r`.**  For `r ≥ 1` and `N > r + r(2r+1)`,
`N (1 - a(N, N - r)) - r ≥ 1/2 - 1/(2r) - 2 r² (r+1)(2r+1)/N`. -/
theorem scaled_deficit_ge {N r : ℕ} (hr : 1 ≤ r) (hN : r + r * (2 * r + 1) < N) :
    (1 : ℝ) / 2 - 1 / (2 * r) - 2 * (r : ℝ) ^ 2 * (r + 1) * (2 * r + 1) / N ≤
      (N : ℝ) * (1 - essentialAvgMI N (N - r)) - r := by
  obtain ⟨P, hI, -, hL⟩ := exists_uniform_witness_finite_loss hr hN
  have hMpos : 0 < N - r := by omega
  have ha := essentialAvgMI_le_bestQuantizerRatio hMpos P hI
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  set L := lowerCorrection r with hLdef
  have hL0 : 0 ≤ L := lowerCorrection_nonneg r
  have hLval : L = 4 * (r : ℝ) ^ 2 * (r + 1) := by
    rw [hLdef, lowerCorrection]; ring
  set c := cConst r
  have hc := cConst_sub_ge hr
  have hcr : (r : ℝ) < c := lt_cConst hr
  -- N (1 - a) ≥ N c / (N + L)
  have h1 : (N : ℝ) * (c / (N + L)) ≤ (N : ℝ) * (1 - essentialAvgMI N (N - r)) :=
    mul_le_mul_of_nonneg_left (by linarith) hN0.le
  -- N c/(N+L) - r ≥ δ - (δ + r) L / N where δ = 1/2 - 1/(2r) ≤ c - r
  set δ : ℝ := 1 / 2 - 1 / (2 * r)
  have hδ : δ ≤ 1 / 2 := by
    have : 0 ≤ 1 / (2 * (r : ℝ)) := by positivity
    simp only [δ]; linarith
  have hNL : 0 < (N : ℝ) + L := by linarith
  have h2 : δ - (δ + r) * L / N ≤ (N : ℝ) * (c / (N + L)) - r := by
    have e : (N : ℝ) * (c / (N + L)) - r = (N * (c - r) - r * L) / (N + L) := by
      field_simp
      ring
    rw [e, le_div_iff₀ hNL]
    have hδc : δ ≤ c - r := hc
    -- (δ - (δ+r)L/N)(N+L) = Nδ - rL - (δ+r)L²/N ≤ N(c-r) - rL
    have hexp : (δ - (δ + r) * L / N) * (N + L) =
        N * δ - r * L - (δ + r) * L ^ 2 / N := by
      field_simp
      ring
    rw [hexp]
    have hδr : 0 ≤ δ + r := by
      have : 0 ≤ 1 / (2 * (r : ℝ)) := by positivity
      have : 1 / (2 * (r : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      simp only [δ]; linarith
    have : 0 ≤ (δ + r) * L ^ 2 / N := by positivity
    nlinarith
  have h3 : (1 : ℝ) / 2 - 1 / (2 * r) - 2 * (r : ℝ) ^ 2 * (r + 1) * (2 * r + 1) / N ≤
      δ - (δ + r) * L / N := by
    have hcoef : (δ + r) * L ≤ 2 * (r : ℝ) ^ 2 * (r + 1) * (2 * r + 1) := by
      rw [hLval]
      have : 0 ≤ 4 * (r : ℝ) ^ 2 * (r + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (show δ + r ≤ 1 / 2 + r by linarith) this
      nlinarith
    have : (δ + r) * L / N ≤ 2 * (r : ℝ) ^ 2 * (r + 1) * (2 * r + 1) / N :=
      div_le_div_of_nonneg_right hcoef hN0.le
    simp only [δ] at this ⊢
    linarith
  have hδdef : δ = 1 / 2 - 1 / (2 * r) := rfl
  linarith

/-- The singleton floor caps the second-order deficit at `1`. -/
theorem scaled_deficit_le_one {N r : ℕ} (hr : 1 ≤ r) (hN : r + 2 ≤ N) :
    (N : ℝ) * (1 - essentialAvgMI N (N - r)) - r ≤ 1 := by
  have h := essentialAvgMI_ge_singleton (N := N) (M := N - r) (by omega) (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : ((N - r : ℕ) : ℝ) = (N : ℝ) - r := Nat.cast_sub (by omega)
  rw [hc] at h
  rw [div_le_iff₀ hN0] at h
  nlinarith

/-- **Intermediate regime.**  Along any sequence with `r_n → ∞` and `r_n⁴/N_n → 0`,
the second-order deficit `N(1 - a(N, N-r)) - r` has `liminf ≥ 1/2`; precisely, for
every `ε > 0` it eventually exceeds `1/2 - ε`. -/
theorem deficit_eventually_ge {N r : ℕ → ℕ} (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hratio : Tendsto (fun n => (r n : ℝ) ^ 4 / N n) atTop (nhds 0))
    (hNpos : ∀ n, 0 < N n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (1 : ℝ) / 2 - ε ≤
      (N n : ℝ) * (1 - essentialAvgMI (N n) (N n - r n)) - r n := by
  set ε' : ℝ := min ε 1 with hε'def
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hr1 : ∀ᶠ n in atTop, (max 2 (2 / ε) : ℝ) ≤ r n := hr.eventually_ge_atTop _
  have hsmall : ∀ᶠ n in atTop, (r n : ℝ) ^ 4 / N n < ε' / 24 :=
    hratio.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hr1, hsmall] with n hn1 hn2
  have hr2 : (2 : ℝ) ≤ r n := le_trans (le_max_left _ _) hn1
  have hrε : 2 / ε ≤ r n := le_trans (le_max_right _ _) hn1
  have hrpos : (0 : ℝ) < r n := by linarith
  have hr1' : 1 ≤ r n := by exact_mod_cast (show (1 : ℝ) ≤ r n by linarith)
  have hNpos : (0 : ℝ) < N n := by exact_mod_cast hNpos n
  have hbig : 24 * (r n : ℝ) ^ 4 < ε' * N n := by
    rw [div_lt_iff₀ hNpos] at hn2
    linarith
  have hbig' : 24 * (r n : ℝ) ^ 4 < N n := by
    nlinarith
  have hεr : 2 ≤ ε * r n := by
    rw [div_le_iff₀ hε] at hrε
    linarith
  have hNlarge : (r n : ℝ) + r n * (2 * r n + 1) < N n := by
    nlinarith [pow_pos hrpos 2, pow_pos hrpos 3]
  have hNnat : r n + r n * (2 * r n + 1) < N n := by exact_mod_cast hNlarge
  have h := scaled_deficit_ge hr1' hNnat
  push_cast at h
  have ha : 1 / (2 * (r n : ℝ)) ≤ ε / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb : 2 * (r n : ℝ) ^ 2 * (r n + 1) * (2 * r n + 1) / N n ≤ ε / 2 := by
    rw [div_le_iff₀ hNpos]
    have : 2 * (r n : ℝ) ^ 2 * (r n + 1) * (2 * r n + 1) ≤ 12 * (r n : ℝ) ^ 4 := by
      nlinarith [pow_pos hrpos 2, pow_pos hrpos 3]
    nlinarith
  linarith

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``exists_window_sum_le, ``positive_singleton_loss,
      ``bestQuantizerRatio_ge_singleton, ``essentialAvgMI_ge_singleton,
      ``sub_sq_div_two_le_log_one_add, ``cConst_sub_ge, ``scaled_deficit_ge,
      ``scaled_deficit_le_one, ``deficit_eventually_ge] do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end InfoTheory.PaperProofs.EssentialMISecondOrder
