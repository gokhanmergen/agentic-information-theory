import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.AntiflagSpectrum
import InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.ThetaCertificate

/-! The exact Lovász theta of the projective antiflag graph. -/

namespace InfoTheory.PaperProofs.ShannonUnionProductAntiflag

open InfoTheory.Known Matrix
open scoped Matrix Classical

noncomputable section

variable {F : Type*} [Field F] [Finite F] {n : ℕ}

local notation "P" => ProjectivePoint F (n + 2)
local notation "A" => Antiflag F (n + 2)
local notation "q" => (Nat.card F : ℝ)
local notation "k" => (projectiveCount F (n + 1) : ℝ)
local notation "s" => (q ^ n)
local notation "l" => (projectiveCount F n : ℝ)
local notation "K" => (incidenceMatrix (F := F) (n := n))
local notation "D" => (crossMatrix (F := F) (n := n))
local notation "N" => (Fintype.card P : ℝ)
local notation "δ" => (Real.sqrt s)
local notation "ρ" => (1 + k / δ)

private theorem antiflag_nonempty : Nonempty A := by
  have hi := (antiflag_exact_parameters (F := F) (r := n + 2)).1
  have hc := indepNumber_le_card (antiflagGraph F (n + 2))
  exact Fintype.card_pos_iff.mp (by omega)

private theorem sum_K_col (h : P) : ∑ p, K p h = k := by
  calc
    _ = ∑ p, K h p := Finset.sum_congr rfl fun p _ =>
      congrFun (congrFun (incidenceMatrix_transpose (F := F) (n := n)) h) p
    _ = _ := incidenceMatrix_rows h

private theorem K_cols_dot (h₁ h₂ : P) :
    (K).col h₁ ⬝ᵥ (K).col h₂ = s * (if h₁ = h₂ then 1 else 0) + l := by
  change (Kᵀ * K) h₁ h₂ = _
  rw [incidenceMatrix_transpose, incidenceMatrix_sq]
  simp [Matrix.one_apply, allOnes]

private theorem parameter_square (p : P) : k ^ 2 = s + l * N := by
  have h := congrFun (congrArg (fun M : Matrix P P ℝ => M *ᵥ (fun _ => 1))
    (incidenceMatrix_sq (F := F) (n := n))) p
  have hK : K *ᵥ (fun _ => 1) = fun _ => k := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using incidenceMatrix_rows i
  rw [← mulVec_mulVec, hK, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at h
  simpa [Matrix.mulVec, dotProduct, allOnes, ← Finset.sum_mul, incidenceMatrix_rows,
    nsmul_eq_mul, mul_comm, pow_two] using h

private def centered (v : P → ℝ) : P → ℝ := v - ((∑ i, v i) / N) • fun _ => 1

private theorem centered_dot (v w : P → ℝ) (hN : N ≠ 0) :
    centered v ⬝ᵥ centered w = v ⬝ᵥ w - (∑ i, v i) * (∑ i, w i) / N := by
  let e : P → ℝ := fun _ => 1
  have hev : e ⬝ᵥ w = ∑ i, w i := by simp [dotProduct, e]
  have hve : v ⬝ᵥ e = ∑ i, v i := by simp [dotProduct, e]
  have hee : e ⬝ᵥ e = N := by simp [dotProduct, e]
  change (v - ((∑ i, v i) / N) • e) ⬝ᵥ (w - ((∑ i, w i) / N) • e) = _
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    hev, hve, hee, smul_eq_mul]
  field_simp
  ring

private def rawVector (x : A) : P → ℝ :=
  Pi.single x.val.1 1 - δ⁻¹ • (K).col x.val.2

private theorem raw_sum (x : A) : (∑ p, rawVector x p) = 1 - k / δ := by
  simp only [rawVector, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    Matrix.col, ← Finset.mul_sum]
  change (∑ p : P, Pi.single x.val.1 (1 : ℝ) p) - δ⁻¹ * (∑ p, K p x.val.2) = _
  rw [sum_K_col (F := F) (n := n) x.val.2]
  simp [div_eq_mul_inv, mul_comm]

private theorem centered_antiflag_dot (x y : A) (hN : N ≠ 0) (hd : δ ≠ 0) :
    centered (rawVector x) ⬝ᵥ centered (rawVector y) =
        (if x.val.1 = y.val.1 then 1 else 0) + (if x.val.2 = y.val.2 then 1 else 0) -
          (K x.val.1 y.val.2 + K y.val.1 x.val.2) / δ + 2 * (k / δ - 1) / N := by
  have hsq : δ ^ 2 = s := Real.sq_sqrt (zero_le_one.trans
    (projective_parameters (F := F) (n := n)).2.1)
  rw [centered_dot _ _ hN, raw_sum, raw_sum]
  simp only [rawVector, sub_dotProduct, dotProduct_sub]
  simp only [dotProduct_smul, smul_dotProduct, single_dotProduct, dotProduct_single,
    mul_one, one_mul, K_cols_dot, smul_eq_mul]
  simp only [Matrix.col, Pi.single_apply]
  have hss : s ≠ 0 := hsq ▸ pow_ne_zero 2 hd
  have hconst : l / s - (1 - k / δ) * (1 - k / δ) / N = 2 * (k / δ - 1) / N := by
    have hcalc : (1 - k / δ) * (1 - k / δ) = 1 - 2 * k / δ + k ^ 2 / s := by
      rw [show k ^ 2 / s = k ^ 2 / δ ^ 2 from congrArg (fun y : ℝ => k ^ 2 / y) hsq.symm]
      field_simp
      ring
    rw [hcalc, parameter_square x.val.1]
    field_simp
    ring
  have hraw :
      δ⁻¹ * (δ⁻¹ * (s * (if x.val.2 = y.val.2 then 1 else 0) + l)) =
        (if x.val.2 = y.val.2 then 1 else 0) + l / s := by
    calc
      _ = (s * (if x.val.2 = y.val.2 then 1 else 0) + l) / δ ^ 2 := by field_simp
      _ = _ := by rw [hsq, add_div, mul_div_cancel_left₀ _ hss]
  have hp : (if y.val.1 = x.val.1 then (1 : ℝ) else 0) =
      (if x.val.1 = y.val.1 then 1 else 0) :=
    ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
  rw [hraw, hp]
  simp only [Pi.smul_apply, smul_eq_mul, transpose_apply]
  linarith only [hconst, show (K x.val.1 y.val.2 + K y.val.1 x.val.2) / δ =
    δ⁻¹ * K x.val.1 y.val.2 + δ⁻¹ * K y.val.1 x.val.2 by ring]

/-- An explicit centered incidence representation and constant handle for the antiflag graph. -/
theorem antiflag_theta_upper : lovaszTheta (antiflagGraph F (n + 2)) ≤ ρ := by
  classical
  let : Nonempty A := antiflag_nonempty
  let : Nonempty P := ⟨(Classical.choice ‹Nonempty A›).val.1⟩
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hks, hs, hk⟩ := projective_parameters (F := F) (n := n)
  have hd : 0 < δ := Real.sqrt_pos.2 (zero_lt_one.trans_le hs)
  have hr : 0 < ρ := by positivity
  have hsq : δ ^ 2 = s := Real.sq_sqrt (zero_le_one.trans hs)
  let d : ℝ := 2 + 2 / δ
  let γ : ℝ := d / ρ
  have hd₀ : 0 < d := by dsimp [d]; positivity
  have hg : 0 < γ := div_pos hd₀ hr
  have hγ : γ + 2 * (k / δ - 1) / N = 2 / δ := by
    let p : P := Classical.choice ‹Nonempty P›
    have hrel : N * (k - s) = k ^ 2 - s := by
      rw [hks]
      nlinarith only [parameter_square (F := F) (n := n) p, hks]
    have hγ' : γ = 2 * (δ + 1) / (δ + k) := by
      dsimp [γ, d]
      field_simp
    rw [hγ']
    field_simp
    nlinarith only [hrel, congrArg (fun a : ℝ => N * a) hsq, hsq]
  let z (x : A) := centered (rawVector x)
  let u (x : A) (i : Option P) : ℝ :=
    (i.elim (Real.sqrt γ) (z x)) / Real.sqrt d
  let c (i : Option P) : ℝ := i.elim 1 (fun _ => 0)
  have hu (x y : A) : (∑ i, u x i * u y i) = (γ + z x ⬝ᵥ z y) / d := by
    have hsqd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd₀.le
    have hsqg : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hg.le
    have he (i : P) : u x (some i) * u y (some i) = z x i * z y i / d := by
      change z x i / Real.sqrt d * (z y i / Real.sqrt d) = _
      rw [div_mul_div_comm, ← pow_two, hsqd]
    rw [Fintype.sum_option]
    simp_rw [he]
    change Real.sqrt γ / Real.sqrt d * (Real.sqrt γ / Real.sqrt d) +
      (∑ i, z x i * z y i / d) = _
    rw [div_mul_div_comm, ← pow_two, hsqg, ← pow_two, hsqd, ← Finset.sum_div, ← add_div]
    rfl
  have hcn : (∑ i, (c i) ^ 2) = 1 := by simp [c, Fintype.sum_option]
  have hhandle (x : A) : (∑ i, c i * u x i) = Real.sqrt γ / Real.sqrt d := by
    simp [c, u, Fintype.sum_option]
  let e := (Fintype.equivFin (Option P)).symm
  refine csInf_le (lovaszTheta_set_bddBelow _) ⟨_, fun x i => u x (e i), fun i => c (e i),
    ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    rw [show (∑ i, u x (e i) ^ 2) = ∑ i, u x i ^ 2 from e.sum_comp (fun i => u x i ^ 2)]
    simp only [pow_two, hu]
    change (γ + centered (rawVector x) ⬝ᵥ centered (rawVector x)) / d = 1
    rw [centered_antiflag_dot x x hN.ne' hd.ne']
    simp only [ite_true, incidenceMatrix, x.property, ite_false, add_zero, zero_div, sub_zero]
    apply (div_eq_iff hd₀.ne').2
    dsimp [d]
    linarith only [hγ]
  · intro x y hne hn
    rw [show (∑ i, u x (e i) * u y (e i)) = ∑ i, u x i * u y i from e.sum_comp (fun i => u x i * u y i), hu]
    have hxy : incident x.val.1 y.val.2 ∧ incident y.val.1 x.val.2 :=
      not_not.mp fun hh => hn ⟨hne, hh⟩
    have hp : x.val.1 ≠ y.val.1 := fun hh => y.property (by simpa only [hh] using hxy.1)
    have hh : x.val.2 ≠ y.val.2 := fun he => x.property (by simpa only [← he] using hxy.1)
    change (γ + centered (rawVector x) ⬝ᵥ centered (rawVector y)) / d = 0
    rw [centered_antiflag_dot x y hN.ne' hd.ne']
    simp only [hp, hh, ite_false, incidenceMatrix, hxy.1, hxy.2, ite_true, zero_add]
    apply (div_eq_iff hd₀.ne').2
    linarith only [hγ]
  · exact (e.sum_comp (fun i => c i ^ 2)).trans hcn
  · intro x
    rw [show (∑ i, c (e i) * u x (e i)) = ∑ i, c i * u x i from
      e.sum_comp (fun i => c i * u x i), hhandle]
    refine ⟨by positivity, le_of_eq ?_⟩
    rw [div_pow, Real.sq_sqrt hg.le, Real.sq_sqrt hd₀.le]
    dsimp [γ]
    field_simp

/-- Exact theta in geometric-sum form. -/
theorem antiflag_theta_geometric :
    lovaszTheta (antiflagGraph F (n + 2)) = ρ := by
  classical
  let : Nonempty A := antiflag_nonempty
  have hd : 0 < δ := Real.sqrt_pos.2 (zero_lt_one.trans_le
    (projective_parameters (F := F) (n := n)).2.1)
  have hk := (projective_parameters (F := F) (n := n)).2.2
  refine le_antisymm antiflag_theta_upper
    (theta_ge_of_regular_psd _ crossGram crossGram_posSemidef ?_ ?_ ρ (by positivity) ?_)
  · intro x
    simp [crossGram, crossMatrix_diag]
  · intro x y hxy
    have he : ¬ (antiflagGraph F (n + 2))ᶜ.Adj x y := fun h => h.2 hxy
    simp [crossGram, crossMatrix_eq_edge, he, Matrix.one_apply_ne hxy.ne]
  · intro x
    have hs : 0 < s := zero_lt_one.trans_le (projective_parameters (F := F) (n := n)).2.1
    simp only [crossGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, crossMatrix_rows, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    field_simp

/-- For a finite field of size `q` and rank `r ≥ 2`, the projective antiflag graph has
Lovász theta `1 + (q^(r-1) - 1) / ((q-1) * sqrt (q^(r-2)))`. -/
theorem antiflag_theta_exact {r : ℕ} (hr : 2 ≤ r) :
    lovaszTheta (antiflagGraph F r) =
      1 + (q ^ (r - 1) - 1) / ((q - 1) * Real.sqrt (q ^ (r - 2))) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, (Nat.sub_add_cancel hr).symm⟩
  have hq : 1 < q := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hd : 0 < Real.sqrt (q ^ n) := by positivity
  have hgeom : (projectiveCount F (n + 1) : ℝ) * (q - 1) = q ^ (n + 1) - 1 := by
    simpa [projectiveCount] using geom_sum_mul q (n + 1)
  rw [antiflag_theta_geometric, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel,
    ← hgeom]
  field_simp

/-- Every nonempty finite graph of `F`-minrank at most `r ≥ 2` has Lovász theta at most
that of the projective antiflag graph `antiflagGraph F r`. -/
theorem theta_le_antiflag_of_minrank_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    (h : WitsenhausenForestSubadditivity.haemersMinrank F G ≤ r) :
    lovaszTheta G ≤ lovaszTheta (antiflagGraph F r) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, (Nat.sub_add_cancel hr).symm⟩
  let : Nonempty (Antiflag F (n + 2)) := antiflag_nonempty
  obtain ⟨f, hf⟩ := antiflag_universal (F := F) (r := n + 2) G h
  exact theta_mono_nonadj f hf

/-- Closed-form extremal bound: every nonempty finite graph with `F`-minrank at most `r ≥ 2`
satisfies `lovaszTheta G ≤ 1 + (q^(r-1) - 1) / ((q-1) * sqrt (q^(r-2)))`. -/
theorem theta_le_of_minrank_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 2 ≤ r)
    (h : WitsenhausenForestSubadditivity.haemersMinrank F G ≤ r) :
    lovaszTheta G ≤
      1 + (q ^ (r - 1) - 1) / ((q - 1) * Real.sqrt (q ^ (r - 2))) :=
  (theta_le_antiflag_of_minrank_le G hr h).trans (le_of_eq (antiflag_theta_exact hr))

end

end InfoTheory.PaperProofs.ShannonUnionProductAntiflag
