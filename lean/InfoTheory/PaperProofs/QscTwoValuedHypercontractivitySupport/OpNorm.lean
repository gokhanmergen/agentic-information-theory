import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.TwoValued

/-!
# Theorem 2 of the paper: two-valued operator-norm extremality, full form

`‖T_λ‖_{p → q}` equals the supremum of `Φ` over nonzero nonnegative two-valued vectors, and
(for `α ∉ {0, (m-1)/m}`, `p < q`) every global maximizer of `Φ` is strictly positive and
two-valued. The formal solution proves the threshold form (`opnorm_le_one_*`); here the
maximizer statements are extracted, and Case (iii) is proved by Hölder duality for
maximizers.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

/-! ### Hölder identities and duality with a constant -/

lemma holder_identity {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) {q : ℝ} (hq : 1 < q)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (normR q (Tlam lam f)) ^ q = avg (fun x => f x * Tlam lam (fun y => (Tlam lam f y) ^ (q - 1)) x) ∧
      normR (conjExp q) (fun y => (Tlam lam f y) ^ (q - 1)) = (normR q (Tlam lam f)) ^ (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hTf_nn : ∀ y, 0 ≤ Tlam lam f y := Tlam_nonneg hm hlo hhi hf
  let g : Fin m → ℝ := fun y => (Tlam lam f y) ^ (q - 1)
  constructor
  · rw [← Tlam_self_adjoint lam f g, normR_rpow hq0 hTf_nn]
    unfold avg meanPow
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [g]
    rcases (hTf_nn y).eq_or_lt with h0y | hposy
    · rw [← h0y, zero_mul, Real.zero_rpow (ne_of_gt hq0)]
    · rw [← Real.rpow_one_add' (le_of_lt hposy) (by linarith : 1 + (q - 1) ≠ 0)]
      ring_nf
  · have hmp : meanPow (conjExp q) g = meanPow q (Tlam lam f) := by
      unfold meanPow
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [g]
      rw [← Real.rpow_mul (hTf_nn y), conjExp_sub_one_mul hq]
    unfold normR
    rw [hmp, ← Real.rpow_mul (meanPow_nonneg hTf_nn)]
    congr 1
    unfold conjExp
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]

/-- Pointwise Hölder duality with a constant `M`: a dual bound at `g = (T f)^{q-1}` gives the
primal bound at `f`. -/
lemma bound_of_dual_at {m : ℕ} (hm : 2 ≤ m) {lam : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1)
    {p q M : ℝ} (hp : 1 < p) (hq : 1 < q) (hM : 0 ≤ M) {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hd : normR (conjExp p) (Tlam lam (fun y => (Tlam lam f y) ^ (q - 1))) ≤
      M * normR (conjExp q) (fun y => (Tlam lam f y) ^ (q - 1))) :
    normR q (Tlam lam f) ≤ M * normR p f := by
  have hm0 : 0 < m := by omega
  have hTf_nn : ∀ y, 0 ≤ Tlam lam f y := Tlam_nonneg hm hlo hhi hf
  let g : Fin m → ℝ := fun y => (Tlam lam f y) ^ (q - 1)
  have hg_nn : ∀ y, 0 ≤ g y := fun y => Real.rpow_nonneg (hTf_nn y) _
  obtain ⟨h1, hgnorm⟩ := holder_identity hm hlo hhi hq hf
  have h2 : avg (fun x => f x * Tlam lam g x) ≤ normR p f * normR (conjExp p) (Tlam lam g) :=
    holder_avg hm0 hp hf (Tlam_nonneg hm hlo hhi hg_nn)
  have hcomb : (normR q (Tlam lam f)) ^ q ≤ M * normR p f * (normR q (Tlam lam f)) ^ (q - 1) := by
    calc (normR q (Tlam lam f)) ^ q
        = avg (fun x => f x * Tlam lam g x) := h1
      _ ≤ normR p f * normR (conjExp p) (Tlam lam g) := h2
      _ ≤ normR p f * (M * normR (conjExp q) g) := mul_le_mul_of_nonneg_left hd (normR_nonneg hf)
      _ = M * normR p f * (normR q (Tlam lam f)) ^ (q - 1) := by
          change normR p f * (M * normR (conjExp q) g) = _
          rw [show normR (conjExp q) g = (normR q (Tlam lam f)) ^ (q - 1) from hgnorm]; ring
  rcases (normR_nonneg hTf_nn (r := q)).eq_or_lt with h0n | hposn
  · rw [← h0n]; exact mul_nonneg hM (normR_nonneg hf)
  · have hpow_split : (normR q (Tlam lam f)) ^ q =
        normR q (Tlam lam f) * (normR q (Tlam lam f)) ^ (q - 1) := by
      rw [← Real.rpow_one_add' (le_of_lt hposn) (by linarith : 1 + (q - 1) ≠ 0)]
      ring_nf
    rw [hpow_split] at hcomb
    exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hposn _)

/-! ### Every maximizer on `S` is two-valued -/

lemma avg_smul {m : ℕ} (c : ℝ) (f : Fin m → ℝ) : avg (fun i => c * f i) = c * avg f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

lemma simplex_ne_zero {m : ℕ} {f : Fin m → ℝ} (hf : f ∈ simplex m) : f ≠ 0 := by
  intro h
  have := hf.2
  rw [h] at this
  simp [avg] at this

lemma normR_pos_of_simplex {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 ≤ r) {f : Fin m → ℝ}
    (hf : f ∈ simplex m) : 0 < normR r f :=
  lt_of_lt_of_le zero_lt_one (by rw [← hf.2]; exact avg_le_normR hm hr hf.1)

/-- Case (i): `λ ∈ (0, 1)`, `1 < p < q`. -/
theorem maximizer_twoValued_pos {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 1 < p) (hpq : p < q)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    IsTwoValued f := by
  have hlo : -(1 / ((m : ℝ) - 1)) ≤ lam := by
    have : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
    have : 0 < 1 / ((m : ℝ) - 1) := by positivity
    linarith
  obtain ⟨hA_pos, hB_ge1, hC_ge1, hf_pos, _, hEL⟩ :=
    euler_lagrange_of_maximizer hm hlo hlam1 (ne_of_gt hlam0) hp hpq hf hmax
  set A := meanPow (q - 1) (Tlam lam f)
  set B := meanPow q (Tlam lam f)
  set C := meanPow p f
  have hc1 : 0 < B / C := div_pos (by linarith) (by linarith)
  have hc2 : 0 < (1 - lam) * A := mul_pos (by linarith) hA_pos
  refine isTwoValued_of_at_most_two_roots
    (P := fun x => 0 < x ∧ elH lam p q (B / C) x = (1 - lam) * A) ?_ f
    (fun i => ⟨hf_pos i, hEL i⟩)
  intro x₁ x₂ x₃ h1 h2 h3 h12 h23
  rcases le_or_gt p 2 with hp2 | hp2
  · exact at_most_two_roots_pos_le_two hlam0 hlam1 hp hp2 hpq hc1 h1.1 h12 h23 h1.2 h2.2 h3.2
  · exact at_most_two_roots_pos_gt_two hlam0 hlam1 hp2 hpq hc1 hc2 h1.1 h12 h23 h1.2 h2.2 h3.2

/-- Case (ii): `λ ∈ [-1/(m-1), 0)`, `2 ≤ p < q`. -/
theorem maximizer_twoValued_neg_ge_two {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hlam_neg : lam < 0) (hp2 : 2 ≤ p) (hpq : p < q)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    IsTwoValued f := by
  have hp : 1 < p := by linarith
  obtain ⟨_, hB_ge1, hC_ge1, hf_pos, hTf_pos, hEL⟩ :=
    euler_lagrange_of_maximizer hm hlo (by linarith) (ne_of_lt hlam_neg) hp hpq hf hmax
  set A := meanPow (q - 1) (Tlam lam f)
  set B := meanPow q (Tlam lam f)
  set C := meanPow p f
  have hc1 : 0 < B / C := div_pos (by linarith) (by linarith)
  refine isTwoValued_of_at_most_two_roots
    (P := fun x => 0 < x ∧ 0 < lam * x + (1 - lam) ∧ elH lam p q (B / C) x = (1 - lam) * A)
    ?_ f (fun i => ⟨hf_pos i, by
      have := hTf_pos i; unfold Tlam at this; rwa [hf.2, mul_one] at this, hEL i⟩)
  intro x₁ x₂ x₃ h1 h2 h3 h12 h23
  exact at_most_two_roots_neg_ge_two hlam_neg hp2 hpq hc1 h1.1 h12 h23 h3.2.1 h1.2.2 h2.2.2 h3.2.2

/-- Case (iii): `λ ∈ [-1/(m-1), 0)`, `1 < p < q ≤ 2`, by Hölder duality for maximizers. -/
theorem maximizer_twoValued_neg_le_two {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hlam_neg : lam < 0) (hp : 1 < p) (hpq : p < q)
    (hq2 : q ≤ 2)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    IsTwoValued f := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hq : 1 < q := lt_trans hp hpq
  have hhi : lam ≤ 1 := by linarith
  have hq' : 1 < conjExp q := conjExp_gt_one hq
  have hp' : 1 < conjExp p := conjExp_gt_one hp
  have hq'2 : 2 ≤ conjExp q := by
    unfold conjExp
    rw [le_div_iff₀ (by linarith : 0 < q - 1)]
    linarith
  have hq'p' : conjExp q < conjExp p := conjExp_lt_conjExp hp hpq
  obtain ⟨hf_pos, hTf_pos⟩ :=
    positivity_of_maximizer hm hlo (by linarith) (ne_of_lt hlam_neg) hp hpq hf hmax
  set M := Phi lam p q f with hM_def
  have hfp : 0 < normR p f := normR_pos_of_simplex hm0 hp.le hf
  have hM0 : 0 ≤ M := div_nonneg (normR_nonneg (Tlam_nonneg hm2 hlo hhi hf.1)) hfp.le
  -- Step A: `‖T u‖_q ≤ M ‖u‖_p`
  have hA : ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) → normR q (Tlam lam u) ≤ M * normR p u := by
    intro u hu
    rcases (avg_nonneg hu).eq_or_lt with h0 | hpos
    · have hsum0 : ∑ i : Fin m, u i = 0 := by
        unfold avg at h0
        rcases mul_eq_zero.mp h0.symm with h1 | h2
        · exfalso; exact ne_of_gt (by positivity : (0 : ℝ) < 1 / (m : ℝ)) h1
        · exact h2
      have hu0 : ∀ i, u i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).mp hsum0 i (Finset.mem_univ i)
      have hTz : ∀ y, Tlam lam u y = 0 := fun y => by simp [Tlam, avg, hu0]
      rw [(normR_eq_zero_iff hm0 (by linarith) (Tlam_nonneg hm2 hlo hhi hu)).mpr hTz]
      exact mul_nonneg hM0 (normR_nonneg hu)
    · have hPhi : Phi lam p q u ≤ M := Phi_le_of_max_on_simplex hm2 hlo hhi hp hq hmax hu hpos
      have hden : 0 < normR p u := lt_of_lt_of_le hpos (avg_le_normR hm0 hp.le hu)
      unfold Phi at hPhi
      exact (div_le_iff₀ hden).mp hPhi
  -- Step B: `‖T h‖_{p'} ≤ M ‖h‖_{q'}`
  have hB : ∀ h : Fin m → ℝ, (∀ i, 0 ≤ h i) →
      normR (conjExp p) (Tlam lam h) ≤ M * normR (conjExp q) h := by
    intro h hh
    apply bound_of_dual_at hm2 hlo hhi hq' hp' hM0 hh
    rw [conjExp_conjExp hq, conjExp_conjExp hp]
    exact hA _ (fun y => Real.rpow_nonneg (Tlam_nonneg hm2 hlo hhi hh y) _)
  -- Step C: `g = (T f)^{q-1}` attains `M` in the dual problem
  let g : Fin m → ℝ := fun y => (Tlam lam f y) ^ (q - 1)
  have hg_pos : ∀ y, 0 < g y := fun y => Real.rpow_pos_of_pos (hTf_pos y) _
  have hg_nn : ∀ y, 0 ≤ g y := fun y => (hg_pos y).le
  obtain ⟨h1, hgnorm⟩ := holder_identity hm2 hlo hhi hq hf.1
  have hC : M * normR (conjExp q) g ≤ normR (conjExp p) (Tlam lam g) := by
    have h2 : avg (fun x => f x * Tlam lam g x) ≤ normR p f * normR (conjExp p) (Tlam lam g) :=
      holder_avg hm0 hp hf.1 (Tlam_nonneg hm2 hlo hhi hg_nn)
    have hTq_pos : 0 < normR q (Tlam lam f) := by
      have hge : avg (Tlam lam f) ≤ normR q (Tlam lam f) :=
        avg_le_normR hm0 hq.le (Tlam_nonneg hm2 hlo hhi hf.1)
      rw [Tlam_avg hm0, hf.2] at hge
      linarith
    have hkey : M * normR (conjExp q) g * normR p f = (normR q (Tlam lam f)) ^ q := by
      change M * normR (conjExp q) g * normR p f = _
      rw [show normR (conjExp q) g = (normR q (Tlam lam f)) ^ (q - 1) from hgnorm, hM_def]
      unfold Phi
      field_simp
      rw [← Real.rpow_one_add' hTq_pos.le (by linarith : 1 + (q - 1) ≠ 0)]
      ring_nf
    have := h1.le.trans h2
    rw [← hkey] at this
    rw [mul_comm (normR p f)] at this
    exact le_of_mul_le_mul_right this hfp
  -- Step D: the normalized `g` maximizes the dual objective on `S`
  have hgavg : 0 < avg g := avg_pos_of_ne_zero hg_nn (fun h => by
    have := hg_pos ⟨0, hm0⟩; rw [h] at this; exact lt_irrefl _ this)
  let g' : Fin m → ℝ := fun y => (avg g)⁻¹ * g y
  have hg'_mem : g' ∈ simplex m := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hgavg.le) (hg_nn i), ?_⟩
    change avg (fun y => (avg g)⁻¹ * g y) = 1
    rw [avg_smul, inv_mul_cancel₀ (ne_of_gt hgavg)]
  have hPhi_g' : Phi lam (conjExp q) (conjExp p) g' = Phi lam (conjExp q) (conjExp p) g :=
    Phi_smul hm2 hlo hhi (by linarith) (by linarith) (inv_pos.mpr hgavg) hg_nn
  have hgq'_pos : 0 < normR (conjExp q) g := lt_of_lt_of_le hgavg (avg_le_normR hm0 hq'.le hg_nn)
  have hmax' : IsMaxOn (Phi lam (conjExp q) (conjExp p)) (simplex m) g' := by
    intro h hh
    change Phi lam (conjExp q) (conjExp p) h ≤ Phi lam (conjExp q) (conjExp p) g'
    rw [hPhi_g']
    have hh_pos : 0 < normR (conjExp q) h := normR_pos_of_simplex hm0 hq'.le hh
    have hle1 : Phi lam (conjExp q) (conjExp p) h ≤ M := by
      unfold Phi; rw [div_le_iff₀ hh_pos]; exact hB h hh.1
    have hle2 : M ≤ Phi lam (conjExp q) (conjExp p) g := by
      unfold Phi; rw [le_div_iff₀ hgq'_pos]; exact hC
    linarith
  -- Step E: Case (ii) at the dual exponents
  have hg'2 : IsTwoValued g' :=
    maximizer_twoValued_neg_ge_two hm hlo hlam_neg hq'2 hq'p' hg'_mem hmax'
  have hg2 : IsTwoValued g := by
    obtain ⟨a, b, hab⟩ := hg'2
    refine ⟨avg g * a, avg g * b, fun y => ?_⟩
    have hy : g y = avg g * g' y := by
      change g y = avg g * ((avg g)⁻¹ * g y)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hgavg), one_mul]
    rcases hab y with h | h
    · left; rw [hy, h]
    · right; rw [hy, h]
  -- Step F: back to `T f` and `f`
  have hTf2 : IsTwoValued (Tlam lam f) := by
    have heq : Tlam lam f = fun y => (g y) ^ (q - 1)⁻¹ := by
      funext y
      exact (Real.rpow_rpow_inv (hTf_pos y).le (by linarith)).symm
    rw [heq]
    exact rpow_twoValued _ hg2
  obtain ⟨a, b, hab⟩ := hTf2
  refine ⟨(a - (1 - lam) * avg f) / lam, (b - (1 - lam) * avg f) / lam, fun y => ?_⟩
  have hy : f y = (Tlam lam f y - (1 - lam) * avg f) / lam := by
    unfold Tlam; field_simp [ne_of_lt hlam_neg]; ring
  rcases hab y with h | h
  · left; rw [hy, h]
  · right; rw [hy, h]

/-- Every maximizer of `Φ` on `S` is two-valued and strictly positive, in the three cases of
Theorem 2 with `λ ∉ {0, 1}` and `p < q`. -/
theorem maximizer_twoValued {m : ℕ} (hm : 3 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam < 1) (hne : lam ≠ 0) (hp : 1 < p) (hpq : p < q)
    (hcase : 0 < lam ∨ 2 ≤ p ∨ q ≤ 2)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    IsTwoValued f ∧ ∀ i, 0 < f i := by
  refine ⟨?_, (positivity_of_maximizer hm hlo hhi hne hp hpq hf hmax).1⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rcases hcase with h | h | h
    · exact absurd h (not_lt.mpr hneg.le)
    · exact maximizer_twoValued_neg_ge_two hm hlo hneg h hpq hf hmax
    · exact maximizer_twoValued_neg_le_two hm hlo hneg hp hpq h hf hmax
  · exact maximizer_twoValued_pos hm hpos hhi hp hpq hf hmax

/-! ### The identity channel `λ = 1` -/

lemma sum_rpow_le_rpow_sum {m : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : Fin m → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin m, (f i) ^ q ≤ (∑ i : Fin m, (f i) ^ p) ^ (q / p) := by
  set S := ∑ i : Fin m, (f i) ^ p
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) p
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  rcases hS.eq_or_lt with h0 | hSpos
  · have hz : ∀ i, f i = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.rpow_nonneg (hf j) p)).mp
        h0.symm i (Finset.mem_univ i)
      rcases (hf i).eq_or_lt with h | h
      · exact h.symm
      · exact absurd hi (ne_of_gt (Real.rpow_pos_of_pos h p))
    simp [hz, Real.zero_rpow (ne_of_gt hq)]
    exact Real.rpow_nonneg hS _
  · have hterm : ∀ i, (f i) ^ q ≤ S ^ (q / p) * ((f i) ^ p / S) := by
      intro i
      have hx0 : 0 ≤ (f i) ^ p / S := div_nonneg (Real.rpow_nonneg (hf i) p) hSpos.le
      have hx1 : (f i) ^ p / S ≤ 1 := (div_le_one hSpos).mpr
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hf j) p) (Finset.mem_univ i))
      have hle := Real.rpow_le_self_of_le_one hx0 hx1 hqp
      rw [Real.div_rpow (Real.rpow_nonneg (hf i) p) hSpos.le, ← Real.rpow_mul (hf i),
        mul_div_cancel₀ _ (ne_of_gt hp)] at hle
      have hSq : 0 < S ^ (q / p) := Real.rpow_pos_of_pos hSpos _
      rw [div_le_iff₀ hSq] at hle
      linarith
    calc ∑ i : Fin m, (f i) ^ q ≤ ∑ i : Fin m, S ^ (q / p) * ((f i) ^ p / S) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = S ^ (q / p) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, div_self (ne_of_gt hSpos), mul_one]

/-- For `λ = 1` the vector `m e_i ∈ S` maximizes `Φ` on `S`. -/
theorem lam_one_max {m : ℕ} (hm : 2 ≤ m) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (i : Fin m) :
    single i (m : ℝ) 0 ∈ simplex m ∧ IsMaxOn (Phi 1 p q) (simplex m) (single i (m : ℝ) 0) := by
  have hm0 : 0 < m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hT1 : ∀ f : Fin m → ℝ, Tlam 1 f = f := fun f => by funext y; simp [Tlam]
  have hmem : single i (m : ℝ) 0 ∈ simplex m := by
    refine ⟨single_nonneg hmpos.le le_rfl, ?_⟩
    rw [avg_single (by omega)]
    field_simp; ring
  refine ⟨hmem, fun f hf => ?_⟩
  change Phi 1 p q f ≤ Phi 1 p q (single i (m : ℝ) 0)
  -- `Φ(f) ≤ (1/m)^{1/q} / (1/m)^{1/p} = Φ(m e_i)`
  have hsplit : ∀ (r : ℝ) (g : Fin m → ℝ), (∀ j, 0 ≤ g j) → 0 < r →
      normR r g = (1 / (m : ℝ)) ^ (1 / r) * (∑ j : Fin m, (g j) ^ r) ^ (1 / r) := by
    intro r g hg hr
    unfold normR meanPow
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hg j) r)]
  have hSp : 0 < ∑ j : Fin m, (f j) ^ p := by
    have hav := hf.2
    obtain ⟨j, hj⟩ : ∃ j, 0 < f j := by
      by_contra h
      push Not at h
      have : ∀ j, f j = 0 := fun j => le_antisymm (h j) (hf.1 j)
      simp [avg, this] at hav
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hj p)
      (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hf.1 k) p) (Finset.mem_univ j))
  have hfq : (∑ j : Fin m, (f j) ^ q) ^ (1 / q) ≤ (∑ j : Fin m, (f j) ^ p) ^ (1 / p) := by
    have h := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hf.1 j) q)
      (sum_rpow_le_rpow_sum hp0 hpq hf.1) (le_of_lt (one_div_pos.mpr hq0))
    rwa [← Real.rpow_mul hSp.le, show q / p * (1 / q) = 1 / p by field_simp] at h
  have he_sum : ∀ r : ℝ, 0 < r → ∑ j : Fin m, (single i (m : ℝ) 0 j) ^ r = (m : ℝ) ^ r := by
    intro r hr
    have h := sum_single (by omega) i (fun x : ℝ => x ^ r) (m : ℝ) 0
    rw [h, Real.zero_rpow (ne_of_gt hr)]; ring
  unfold Phi
  rw [hT1, hT1, hsplit q f hf.1 hq0, hsplit p f hf.1 hp0,
    hsplit q _ (single_nonneg hmpos.le le_rfl) hq0, hsplit p _ (single_nonneg hmpos.le le_rfl) hp0,
    he_sum q hq0, he_sum p hp0, ← Real.rpow_mul hmpos.le, ← Real.rpow_mul hmpos.le,
    mul_one_div_cancel (ne_of_gt hq0), mul_one_div_cancel (ne_of_gt hp0), Real.rpow_one]
  have hmq : 0 < (1 / (m : ℝ)) ^ (1 / q) := Real.rpow_pos_of_pos (by positivity) _
  have hmp : 0 < (1 / (m : ℝ)) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  have hSp' : 0 < (∑ j : Fin m, (f j) ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hSp _
  rw [mul_div_mul_right _ _ (ne_of_gt hmpos), div_le_div_iff₀ (mul_pos hmp hSp') hmp]
  have := mul_le_mul_of_nonneg_left hfq hmq.le
  nlinarith

/-! ### Theorem 2 -/

/-- `‖T_λ‖_{p → q}` as the supremum of `Φ` over nonzero nonnegative vectors. -/
def opNorm (m : ℕ) (lam p q : ℝ) : ℝ :=
  sSup (Phi lam p q '' {f : Fin m → ℝ | (∀ i, 0 ≤ f i) ∧ f ≠ 0})

/-- The supremum of `Φ` over nonzero nonnegative two-valued vectors. -/
def twoValuedSup (m : ℕ) (lam p q : ℝ) : ℝ :=
  sSup (Phi lam p q '' {f : Fin m → ℝ | (∀ i, 0 ≤ f i) ∧ f ≠ 0 ∧ IsTwoValued f})

/-- A global maximizer of `Φ` over nonzero nonnegative vectors. -/
def IsGlobalMax (m : ℕ) (lam p q : ℝ) (f : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ f i) ∧ f ≠ 0 ∧
    ∀ g : Fin m → ℝ, (∀ i, 0 ≤ g i) → g ≠ 0 → Phi lam p q g ≤ Phi lam p q f

lemma qscLam_nonneg_iff {m : ℕ} (hm : 2 ≤ m) {α : ℝ} :
    0 ≤ qscLam m α ↔ α ≤ ((m : ℝ) - 1) / (m : ℝ) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  unfold qscLam
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hm1, le_div_iff₀ hmpos]
  constructor <;> intro h <;> linarith

lemma qscLam_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) {α : ℝ} :
    qscLam m α = 0 ↔ α = ((m : ℝ) - 1) / (m : ℝ) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  unfold qscLam
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

lemma qscLam_eq_one_iff {m : ℕ} (hm : 2 ≤ m) {α : ℝ} : qscLam m α = 1 ↔ α = 0 := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm; linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  unfold qscLam
  constructor
  · intro h
    have : (m : ℝ) / ((m : ℝ) - 1) * α = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (ne_of_gt (div_pos hmpos hm1))
    · exact h'
  · intro h; rw [h]; ring

/-- A maximizer on `S` dominates every nonzero nonnegative vector. -/
lemma globalMax_of_simplexMax {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 1 < p) (hq : 1 < q)
    {f : Fin m → ℝ} (hf : f ∈ simplex m) (hmax : IsMaxOn (Phi lam p q) (simplex m) f) :
    IsGlobalMax m lam p q f :=
  ⟨hf.1, simplex_ne_zero hf, fun g hg hne =>
    Phi_le_of_max_on_simplex hm hlo hhi hp hq hmax hg (avg_pos_of_ne_zero hg hne)⟩

/-- A global maximizer, normalized to mean one, maximizes `Φ` on `S`. -/
lemma simplexMax_of_globalMax {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 0 < p) (hq : 0 < q)
    {f : Fin m → ℝ} (hf : IsGlobalMax m lam p q f) :
    (fun i => (avg f)⁻¹ * f i) ∈ simplex m ∧
      IsMaxOn (Phi lam p q) (simplex m) (fun i => (avg f)⁻¹ * f i) := by
  obtain ⟨hfnn, hne, hmax⟩ := hf
  have hav := avg_pos_of_ne_zero hfnn hne
  have hmem : (fun i => (avg f)⁻¹ * f i) ∈ simplex m := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hav.le) (hfnn i), ?_⟩
    rw [avg_smul, inv_mul_cancel₀ (ne_of_gt hav)]
  refine ⟨hmem, fun g hg => ?_⟩
  change Phi lam p q g ≤ Phi lam p q (fun i => (avg f)⁻¹ * f i)
  rw [Phi_smul hm hlo hhi hp hq (inv_pos.mpr hav) hfnn]
  exact hmax g hg.1 (simplex_ne_zero hg)

/-- **Theorem 2 (two-valued operator-norm extremality).** Let `m ≥ 3`, `α ∈ [0, 1]`,
`1 < p ≤ q`, and assume (i) `α ≤ (m-1)/m`, or (ii) `α > (m-1)/m` and `p ≥ 2`, or
(iii) `α > (m-1)/m` and `q ≤ 2`. Then `‖T_λ‖_{p → q}` equals the two-valued supremum and is
attained at a two-valued vector; moreover, if `α ∉ {0, (m-1)/m}` and `p < q`, every global
maximizer is strictly positive and two-valued. -/
theorem thm2_opNorm_twoValued {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hcase : α ≤ ((m : ℝ) - 1) / (m : ℝ) ∨ (((m : ℝ) - 1) / (m : ℝ) < α ∧ 2 ≤ p) ∨
      (((m : ℝ) - 1) / (m : ℝ) < α ∧ q ≤ 2)) :
    opNorm m (qscLam m α) p q = twoValuedSup m (qscLam m α) p q ∧
      (∃ f, IsGlobalMax m (qscLam m α) p q f ∧ IsTwoValued f) ∧
      (α ≠ 0 → α ≠ ((m : ℝ) - 1) / (m : ℝ) → p < q →
        ∀ f, IsGlobalMax m (qscLam m α) p q f → (∀ i, 0 < f i) ∧ IsTwoValued f) := by
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  set lam := qscLam m α with hlam
  obtain ⟨hlo, hhi⟩ := qscLam_bounds hm2 h0 h1
  -- The "moreover" part
  have hmore : α ≠ 0 → α ≠ ((m : ℝ) - 1) / (m : ℝ) → p < q →
      ∀ f, IsGlobalMax m lam p q f → (∀ i, 0 < f i) ∧ IsTwoValued f := by
    intro hα0 hαm hpq' f hf
    have hne : lam ≠ 0 := fun h => hαm ((qscLam_eq_zero_iff hm2).mp h)
    have hlt1 : lam < 1 := lt_of_le_of_ne hhi (fun h => hα0 ((qscLam_eq_one_iff hm2).mp h))
    have hcase' : 0 < lam ∨ 2 ≤ p ∨ q ≤ 2 := by
      rcases hcase with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl (lt_of_le_of_ne ((qscLam_nonneg_iff hm2).mpr h) (Ne.symm hne))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    obtain ⟨hmem, hmax⟩ := simplexMax_of_globalMax hm2 hlo hhi (by linarith) (by linarith) hf
    obtain ⟨h2, hpos⟩ := maximizer_twoValued hm hlo hlt1 hne hp hpq' hcase' hmem hmax
    have hav := avg_pos_of_ne_zero hf.1 hf.2.1
    have hfeq : ∀ i, f i = avg f * ((avg f)⁻¹ * f i) := fun i => by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hav), one_mul]
    refine ⟨fun i => ?_, ?_⟩
    · rw [hfeq i]; exact mul_pos hav (hpos i)
    · obtain ⟨a, b, hab⟩ := h2
      refine ⟨avg f * a, avg f * b, fun i => ?_⟩
      rw [hfeq i]
      rcases hab i with h | h
      · left; rw [show (avg f)⁻¹ * f i = a from h]
      · right; rw [show (avg f)⁻¹ * f i = b from h]
  -- Existence of a two-valued maximizer on `S`
  have hexists : ∃ f, f ∈ simplex m ∧ IsMaxOn (Phi lam p q) (simplex m) f ∧ IsTwoValued f := by
    have hone : (fun _ : Fin m => (1 : ℝ)) ∈ simplex m := one_mem_simplex hm0
    have hone2 : IsTwoValued (fun _ : Fin m => (1 : ℝ)) := ⟨1, 1, fun _ => Or.inl rfl⟩
    have hPhi1 : Phi lam p q (fun _ : Fin m => (1 : ℝ)) = 1 :=
      Phi_const hm0 lam (by linarith) (by linarith) zero_lt_one
    have hconst_max : (∀ g : Fin m → ℝ, (∀ i, 0 ≤ g i) → normR q (Tlam lam g) ≤ normR p g) →
        ∃ f, f ∈ simplex m ∧ IsMaxOn (Phi lam p q) (simplex m) f ∧ IsTwoValued f := by
      intro hb
      refine ⟨_, hone, fun g hg => ?_, hone2⟩
      change Phi lam p q g ≤ Phi lam p q (fun _ : Fin m => (1 : ℝ))
      rw [hPhi1]
      unfold Phi
      rw [div_le_one (normR_pos_of_simplex hm0 hp.le hg)]
      exact hb g hg.1
    rcases eq_or_lt_of_le hpq with hpq_eq | hpq_lt
    · subst hpq_eq
      exact hconst_max (fun g hg => opnorm_p_eq_q hm2 α h0 h1 hp g hg)
    by_cases hα0 : α = 0
    · have hl1 : lam = 1 := (qscLam_eq_one_iff hm2).mpr hα0
      obtain ⟨hmem, hmax⟩ := lam_one_max hm2 hp hpq (⟨0, hm0⟩ : Fin m)
      rw [hl1]
      exact ⟨_, hmem, hmax, single_twoValued _ _ _⟩
    by_cases hαm : α = ((m : ℝ) - 1) / (m : ℝ)
    · have hl0 : lam = 0 := (qscLam_eq_zero_iff hm2).mpr hαm
      rw [hl0] at hconst_max ⊢
      exact hconst_max (fun g hg => opnorm_lam_zero hm0 hp hpq g hg)
    obtain ⟨f, hfmem, hfmax⟩ := exists_max_Phi hm0 lam hp hq
    have hne : lam ≠ 0 := fun h => hαm ((qscLam_eq_zero_iff hm2).mp h)
    have hlt1 : lam < 1 := lt_of_le_of_ne hhi (fun h => hα0 ((qscLam_eq_one_iff hm2).mp h))
    have hcase' : 0 < lam ∨ 2 ≤ p ∨ q ≤ 2 := by
      rcases hcase with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl (lt_of_le_of_ne ((qscLam_nonneg_iff hm2).mpr h) (Ne.symm hne))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    exact ⟨f, hfmem, hfmax,
      (maximizer_twoValued hm hlo hlt1 hne hp hpq_lt hcase' hfmem hfmax).1⟩
  obtain ⟨f, hfmem, hfmax, hf2⟩ := hexists
  have hglob := globalMax_of_simplexMax hm2 hlo hhi hp hq hfmem hfmax
  refine ⟨?_, ⟨f, hglob, hf2⟩, hmore⟩
  have hG1 : IsGreatest (Phi lam p q '' {f : Fin m → ℝ | (∀ i, 0 ≤ f i) ∧ f ≠ 0})
      (Phi lam p q f) := by
    refine ⟨⟨f, ⟨hglob.1, hglob.2.1⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, ⟨hg, hgne⟩, rfl⟩
    exact hglob.2.2 g hg hgne
  have hG2 : IsGreatest (Phi lam p q '' {f : Fin m → ℝ | (∀ i, 0 ≤ f i) ∧ f ≠ 0 ∧ IsTwoValued f})
      (Phi lam p q f) := by
    refine ⟨⟨f, ⟨hglob.1, hglob.2.1, hf2⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, ⟨hg, hgne, _⟩, rfl⟩
    exact hglob.2.2 g hg hgne
  unfold opNorm twoValuedSup
  rw [hG1.csSup_eq, hG2.csSup_eq]

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
