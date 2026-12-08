import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ActiveRows

/-! Tensorization of the compatibility-graph witnesses and objectives. -/

open scoped BigOperators Matrix Kronecker

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X₁ Y₁ X₂ Y₂ : Type*} [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]

/-- The independent product of two channels. -/
def channelProduct (W₁ : DMC X₁ Y₁) (W₂ : DMC X₂ Y₂) : DMC (X₁ × X₂) (Y₁ × Y₂) where
  trans x y := W₁.trans x.1 y.1 * W₂.trans x.2 y.2
  nonneg _ _ := mul_nonneg (W₁.nonneg _ _) (W₂.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W₂.sum_one, mul_one, W₁.sum_one]

private theorem product_pos_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    rcases mul_pos_iff.mp h with h | h
    · exact h
    · exact (ha.not_gt h.1).elim
  · rintro ⟨ha', hb'⟩
    exact mul_pos ha' hb'

private def suppFst {W₁ : DMC X₁ Y₁} {W₂ : DMC X₂ Y₂} (p : Supp (channelProduct W₁ W₂)) : Supp W₁ :=
  ⟨(p.val.1.1, p.val.2.1), ((product_pos_iff (W₁.nonneg _ _) (W₂.nonneg _ _)).mp p.property).1⟩

private def suppSnd {W₁ : DMC X₁ Y₁} {W₂ : DMC X₂ Y₂} (p : Supp (channelProduct W₁ W₂)) : Supp W₂ :=
  ⟨(p.val.1.2, p.val.2.2), ((product_pos_iff (W₁.nonneg _ _) (W₂.nonneg _ _)).mp p.property).2⟩

private theorem adj_product_elim {W₁ : DMC X₁ Y₁} {W₂ : DMC X₂ Y₂}
    {p q : Supp (channelProduct W₁ W₂)} (h : (compatGraph (channelProduct W₁ W₂)).Adj p q) :
    (compatGraph W₁).Adj (suppFst p) (suppFst q) ∨ (compatGraph W₂).Adj (suppSnd p) (suppSnd q) := by
  classical
  have h₁ := (product_pos_iff (W₁.nonneg p.val.1.1 q.val.2.1)
    (W₂.nonneg p.val.1.2 q.val.2.2)).mp h.2.1
  have h₂ := (product_pos_iff (W₁.nonneg q.val.1.1 p.val.2.1)
    (W₂.nonneg q.val.1.2 p.val.2.2)).mp h.2.2
  by_cases h' : p.val.1.1 = q.val.1.1
  · exact Or.inr ⟨fun h'' => h.1 (Prod.ext h' h''), h₁.2, h₂.2⟩
  · exact Or.inl ⟨h', h₁.1, h₂.1⟩

private theorem eq_or_adj_of_not_compl {U : Type*} (G : SimpleGraph U) (a b : U) (h : ¬ Gᶜ.Adj a b) : a = b ∨ G.Adj a b  := by
  classical
  by_cases he : a = b
  · exact Or.inl he
  · exact Or.inr (by by_contra ha; exact h ⟨he, ha⟩)
private theorem cross_pos_of_eq_or_adj {X Y : Type*} [Fintype X] [Fintype Y] {W : DMC X Y} {p q : Supp W}
    (h : p = q ∨ (compatGraph W).Adj p q) :
    0 < W.trans p.val.1 q.val.2 ∧ 0 < W.trans q.val.1 p.val.2 := by
  rcases h with rfl | h
  · exact ⟨p.property, p.property⟩
  · exact h.2

private theorem compl_adj_product_elim {W₁ : DMC X₁ Y₁} {W₂ : DMC X₂ Y₂}
    {p q : Supp (channelProduct W₁ W₂)} (h : (compatGraph (channelProduct W₁ W₂))ᶜ.Adj p q) :
    (compatGraph W₁)ᶜ.Adj (suppFst p) (suppFst q) ∨
      (compatGraph W₂)ᶜ.Adj (suppSnd p) (suppSnd q) := by
  classical
  by_contra! hn
  have h₁ := eq_or_adj_of_not_compl (compatGraph W₁) _ _ hn.1
  have h₂ := eq_or_adj_of_not_compl (compatGraph W₂) _ _ hn.2
  have ha := cross_pos_of_eq_or_adj h₁
  have hb := cross_pos_of_eq_or_adj h₂
  have hr : p.val.1 ≠ q.val.1 := by
    intro he
    rcases h₁ with ha' | ha'
    · rcases h₂ with hb' | hb'
      · have hy₁ : p.val.2.1 = q.val.2.1 := congrArg (fun z : Supp W₁ => z.val.2) ha'
        have hy₂ : p.val.2.2 = q.val.2.2 := congrArg (fun z : Supp W₂ => z.val.2) hb'
        exact h.1 (Subtype.ext (Prod.ext he (Prod.ext hy₁ hy₂)))
      · exact hb'.1 (congrArg (fun z : X₁ × X₂ => z.2) he)
    · exact ha'.1 (congrArg (fun z : X₁ × X₂ => z.1) he)
  exact h.2 ⟨hr, mul_pos ha.1 hb.1, mul_pos ha.2 hb.2⟩

private theorem thetaBody_tensor {U V Z : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} {J : SimpleGraph Z}
    (f : Z → U) (g : Z → V)
    (h : ∀ p q, J.Adj p q → G.Adj (f p) (f q) ∨ H.Adj (g p) (g q))
    {u : U → ℝ} {v : V → ℝ} (hu : InThetaBody G u) (hv : InThetaBody H v) :
    InThetaBody J (fun p => u (f p) * v (g p)) := by
  rcases hu with ⟨A, ⟨hA, hA00, hA0, hAe⟩, hAd⟩
  rcases hv with ⟨B, ⟨hB, hB00, hB0, hBe⟩, hBd⟩
  let k (p : Option Z) := (p.map f, p.map g)
  let C := (A ⊗ₖ B).submatrix k k
  refine ⟨C, ⟨(hA.kronecker hB).submatrix k, ?_, ?_, ?_⟩, ?_⟩
  · simp [C, k, hA00, hB00]
  · intro p
    simp [C, k, hA0, hB0]
  · intro p q hpq
    rcases h p q hpq with he | he
    · simp [C, k, hAe _ _ he]
    · simp [C, k, hBe _ _ he]
  · intro p
    simp [C, k, hAd, hBd]

private theorem rowCost_tensor (W₁ : DMC X₁ Y₁) (W₂ : DMC X₂ Y₂)
    {u : Supp W₁ → ℝ} {v : Supp W₂ → ℝ} (hu : ∀ p, 0 < u p) (hv : ∀ p, 0 < v p)
    (x : X₁ × X₂) :
    rowCost (channelProduct W₁ W₂) (fun p => u (suppFst p) * v (suppSnd p)) x =
      rowCost W₁ u x.1 + rowCost W₂ v x.2 := by
  classical
  have hh (y : Y₁ × Y₂) :
      (channelProduct W₁ W₂).trans x y *
        logLikelihood (channelProduct W₁ W₂) (fun p => u (suppFst p) * v (suppSnd p)) x y =
      W₁.trans x.1 y.1 * W₂.trans x.2 y.2 * (logLikelihood W₁ u x.1 y.1 + logLikelihood W₂ v x.2 y.2) := by
    by_cases h₁ : 0 < W₁.trans x.1 y.1
    · by_cases h₂ : 0 < W₂.trans x.2 y.2
      · have h : 0 < (channelProduct W₁ W₂).trans x y := mul_pos h₁ h₂
        unfold logLikelihood log2
        rw [supportWeight_of_pos _ h, supportWeight_of_pos _ h₁, supportWeight_of_pos _ h₂]
        change _ * (Real.log ((W₁.trans x.1 y.1 * W₂.trans x.2 y.2) /
          (u ⟨(x.1, y.1), h₁⟩ * v ⟨(x.2, y.2), h₂⟩)) / Real.log 2) = _
        rw [← div_mul_div_comm, Real.log_mul (div_pos h₁ (hu _)).ne' (div_pos h₂ (hv _)).ne']
        simp only [channelProduct]
        ring
      · have hz := le_antisymm (le_of_not_gt h₂) (W₂.nonneg x.2 y.2)
        simp [channelProduct, hz]
    · have hz := le_antisymm (le_of_not_gt h₁) (W₁.nonneg x.1 y.1)
      simp [channelProduct, hz]
  unfold rowCost
  simp_rw [hh, mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [mul_right_comm (W₁.trans x.1 y), ← Finset.mul_sum, W₂.sum_one, mul_one]
  · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, W₁.sum_one, one_mul]

/-- Tensoring primal witnesses gives subadditivity, for the exact primal functional. -/
theorem thetaCirc_product_le (W₁ : DMC X₁ Y₁) (W₂ : DMC X₂ Y₂)
    [Nonempty X₁] [Nonempty X₂] :
    thetaCirc (channelProduct W₁ W₂) ≤ thetaCirc W₁ + thetaCirc W₂ := by
  obtain ⟨u, hu, hup, hue⟩ := thetaCirc_attained W₁
  obtain ⟨v, hv, hvp, hve⟩ := thetaCirc_attained W₂
  let w (p : Supp (channelProduct W₁ W₂)) := u (suppFst p) * v (suppSnd p)
  have hw : InThetaBody (compatGraph (channelProduct W₁ W₂))ᶜ w :=
    thetaBody_tensor suppFst suppSnd (fun _ _ h => compl_adj_product_elim h) hu hv
  apply (thetaCirc_le_witnessCost (channelProduct W₁ W₂) hw (fun _ => mul_pos (hup _) (hvp _))).trans
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  rw [rowCost_tensor W₁ W₂ hup hvp, ← hue, ← hve]
  exact add_le_add (rowCost_le_witnessCost _ _ _) (rowCost_le_witnessCost _ _ _)


private theorem rowGeom_tensor (W₁ : DMC X₁ Y₁) (W₂ : DMC X₂ Y₂)
    {u : Supp W₁ → ℝ} {v : Supp W₂ → ℝ} (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p)
    (x : X₁ × X₂) :
    rowGeom (channelProduct W₁ W₂) (fun p => u (suppFst p) * v (suppSnd p)) x =
      rowGeom W₁ u x.1 * rowGeom W₂ v x.2 := by
  classical
  let p := W₁.trans x.1
  let q := W₂.trans x.2
  let a := supportWeight W₁ u x.1
  let b := supportWeight W₂ v x.2
  have hna (y : Y₁) : 0 ≤ a y := by
    unfold a supportWeight
    split
    · exact hu _
    · exact zero_le_one
  have hnb (y : Y₂) : 0 ≤ b y := by
    unfold b supportWeight
    split
    · exact hv _
    · exact zero_le_one
  have he (y : Y₁ × Y₂) :
      (supportWeight (channelProduct W₁ W₂) (fun z => u (suppFst z) * v (suppSnd z)) x y)
        ^ ((channelProduct W₁ W₂).trans x y) =
        (a y.1)^(p y.1 * q y.2) * (b y.2)^(p y.1 * q y.2) := by
    by_cases h : 0 < (channelProduct W₁ W₂).trans x y
    · have h' := (product_pos_iff (W₁.nonneg x.1 y.1) (W₂.nonneg x.2 y.2)).mp h
      rw [supportWeight_of_pos _ h]
      simp only [channelProduct]
      simp only [a, b, supportWeight_of_pos _ h'.1, supportWeight_of_pos _ h'.2]
      exact Real.mul_rpow (hu _) (hv _)
    · have hz := le_antisymm (le_of_not_gt h) ((channelProduct W₁ W₂).nonneg x y)
      change p y.1 * q y.2 = 0 at hz
      change _ ^ (p y.1 * q y.2) = _
      simp [hz]
  unfold rowGeom
  simp_rw [he, Finset.prod_mul_distrib, Fintype.prod_prod_type]
  congr 1
  · change (∏ y₁, ∏ y₂, a y₁ ^ (p y₁ * q y₂)) = ∏ y₁, a y₁ ^ p y₁
    refine Finset.prod_congr rfl fun y₁ _ => ?_
    simp_rw [Real.rpow_mul (hna y₁)]
    rw [← Real.rpow_sum_of_nonneg (Real.rpow_nonneg (hna y₁) (p y₁))
      (fun y₂ _ => W₂.nonneg x.2 y₂), show ∑ y₂, q y₂ = 1 from W₂.sum_one x.2, Real.rpow_one]
  · change (∏ y₁, ∏ y₂, b y₂ ^ (p y₁ * q y₂)) = ∏ y₂, b y₂ ^ q y₂
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun y₂ _ => ?_
    simp_rw [mul_comm _ (q y₂), Real.rpow_mul (hnb y₂)]
    rw [← Real.rpow_sum_of_nonneg (Real.rpow_nonneg (hnb y₂) (q y₂))
      (fun y₁ _ => W₁.nonneg x.1 y₁), show ∑ y₁, p y₁ = 1 from W₁.sum_one x.1, Real.rpow_one]

private theorem maximizing_sum_pos {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] (W : DMC X Y)
    (t : Supp W → ℝ) (ht : InThetaBody (compatGraph W) t)
    (hm : ∀ v, InThetaBody (compatGraph W) v → ∑ x, rowGeom W v x ≤ ∑ x, rowGeom W t x) :
    0 < ∑ x, rowGeom W t x := by
  have hs : sSup {r | ∃ v : Supp W → ℝ, InThetaBody (compatGraph W) v ∧
      ∑ x, rowGeom W v x = r} = ∑ x, rowGeom W t x :=
    IsGreatest.csSup_eq ⟨⟨t, ht, rfl⟩, fun _ ⟨v, hv, he⟩ => he ▸ hm v hv⟩
  exact zero_lt_one.trans_le (hs ▸ one_le_dual_sup W)

/-- Exact tensorization of the channel theta bound. -/
theorem thetaCirc_product (W₁ : DMC X₁ Y₁) (W₂ : DMC X₂ Y₂)
    [Nonempty X₁] [Nonempty X₂] :
    thetaCirc (channelProduct W₁ W₂) = thetaCirc W₁ + thetaCirc W₂ := by
  refine le_antisymm (thetaCirc_product_le W₁ W₂) ?_
  obtain ⟨u, hu, hmu, hue⟩ := thetaCircDual_attained W₁
  obtain ⟨v, hv, hmv, hve⟩ := thetaCircDual_attained W₂
  obtain ⟨z, hz, hmz, hze⟩ := thetaCircDual_attained (channelProduct W₁ W₂)
  let w (p : Supp (channelProduct W₁ W₂)) := u (suppFst p) * v (suppSnd p)
  have hw : InThetaBody (compatGraph (channelProduct W₁ W₂)) w :=
    thetaBody_tensor suppFst suppSnd (fun _ _ h => adj_product_elim h) hu hv
  have h := hmz w hw
  have he :
      (∑ x, rowGeom (channelProduct W₁ W₂) w x) =
        (∑ x, rowGeom W₁ u x) * (∑ x, rowGeom W₂ v x) := by
    simp_rw [w, rowGeom_tensor W₁ W₂ (thetaBody_nonneg hu) (thetaBody_nonneg hv), Fintype.sum_prod_type,
      ← Finset.mul_sum, ← Finset.sum_mul]
  rw [he] at h
  have hp₁ := maximizing_sum_pos W₁ u hu hmu
  have hp₂ := maximizing_sum_pos W₂ v hv hmv
  rw [thetaCirc_eq_thetaCircDual W₁, thetaCirc_eq_thetaCircDual W₂,
    thetaCirc_eq_thetaCircDual (channelProduct W₁ W₂), hue, hve, hze]
  unfold log2
  rw [← add_div, ← Real.log_mul hp₁.ne' hp₂.ne']
  exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hp₁ hp₂) h)
    (Real.log_nonneg (by norm_num))


private theorem thetaCirc_le_relabel (W₁ : DMC X₁ Y₁) (W₂ : DMC X₂ Y₂)
    [Nonempty X₁] [Nonempty X₂] (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (he : ∀ x y, W₂.trans (eX x) (eY y) = W₁.trans x y) : thetaCirc W₁ ≤ thetaCirc W₂ := by
  obtain ⟨w, hw, hp, hcost⟩ := thetaCirc_attained W₂
  let e (p : Supp W₁) : Supp W₂ := ⟨(eX p.val.1, eY p.val.2), by rw [he]; exact p.property⟩
  have hinj : Function.Injective e := by
    intro p q h
    have hx : eX p.val.1 = eX q.val.1 := congrArg (fun z : Supp W₂ => z.val.1) h
    have hy : eY p.val.2 = eY q.val.2 := congrArg (fun z : Supp W₂ => z.val.2) h
    exact Subtype.ext (Prod.ext (eX.injective hx) (eY.injective hy))
  have hW : InThetaBody (compatGraph W₁)ᶜ (w ∘ e) :=
    thetaBody_pullback (G := (compatGraph W₂)ᶜ) (H := (compatGraph W₁)ᶜ) e (fun p q h => ⟨hinj.ne h.1, fun h' => h.2
      ⟨fun heq => h'.1 (congrArg eX heq), by simpa only [e, he] using h'.2.1,
        by simpa only [e, he] using h'.2.2⟩⟩) hw
  refine (thetaCirc_le_witnessCost W₁ hW (fun _ => hp _)).trans ?_
  rw [← hcost]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  refine le_trans ?_ (rowCost_le_witnessCost W₂ w (eX x))
  apply le_of_eq
  unfold rowCost
  rw [← eY.sum_comp (fun y => W₂.trans (eX x) y * logLikelihood W₂ w (eX x) y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [he]
  by_cases h : 0 < W₁.trans x y
  · have h' : 0 < W₂.trans (eX x) (eY y) := he x y ▸ h
    simp [logLikelihood, he, supportWeight_of_pos _ h, supportWeight_of_pos _ h', e]
  · have hz := le_antisymm (le_of_not_gt h) (W₁.nonneg x y)
    simp [hz]

/-- Theta is invariant under bijective relabeling of both alphabets. -/
theorem thetaCirc_relabel (W₁ : DMC X₁ Y₁) (W₂ : DMC X₂ Y₂)
    [Nonempty X₁] [Nonempty X₂] (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (he : ∀ x y, W₂.trans (eX x) (eY y) = W₁.trans x y) :
    thetaCirc W₁ = thetaCirc W₂ := by
  refine le_antisymm (thetaCirc_le_relabel W₁ W₂ eX eY he)
    (thetaCirc_le_relabel W₂ W₁ eX.symm eY.symm fun x y => ?_)
  simpa using (he (eX.symm x) (eY.symm y)).symm

/-- The product theorem applies to the frozen memoryless powers, including zero uses. -/
theorem thetaCirc_power (W : DMC X₁ Y₁) [Nonempty X₁] (n : ℕ) :
    thetaCirc (W.power n) = (n : ℝ) * thetaCirc W := by
  induction n with
  | zero =>
    let w : Supp (W.power 0) → ℝ := fun _ => 1
    have hW : InThetaBody (compatGraph (W.power 0))ᶜ w := by
      classical
      convert thetaBody_indicator (G := (compatGraph (W.power 0))ᶜ) (fun _ => True) ?_ using 1
      · funext; simp [w]
      · intro p q hp
        have eq : p = q := Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        exact (hp.1 eq).elim
    have hcost : witnessCost (W.power 0) w = 0 := by
      apply IsGreatest.csSup_eq
      have he (x : Fin 0 → X₁) : rowCost (W.power 0) w x = 0 := by
        unfold rowCost logLikelihood log2
        have hy (y : Fin 0 → Y₁) : (W.power 0).trans x y = 1 := by simp [DMC.power]
        simp [hy, supportWeight, w]
      exact ⟨⟨fun i => i.elim0, he _⟩, fun _ ⟨x, hx⟩ => hx ▸ (he x).le⟩
    have hu := thetaCirc_le_witnessCost (W.power 0) hW (fun _ => zero_lt_one)
    rw [hcost] at hu
    have hl : 0 ≤ thetaCirc (W.power 0) := by
      obtain ⟨u, hu, hp, he⟩ := thetaCirc_attained (W.power 0)
      exact he ▸ witnessCost_nonneg _ hu hp
    simpa using le_antisymm hu hl
  | succ n ih =>
    have he := thetaCirc_relabel (channelProduct W (W.power n)) (W.power (n+1))
      (Fin.consEquiv (fun _ => X₁)) (Fin.consEquiv (fun _ => Y₁))
      (by intro x y; simp [DMC.power, Fin.prod_univ_succ, Fin.consEquiv_apply, channelProduct])
    rw [← he, thetaCirc_product, ih, Nat.cast_succ]
    ring

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
