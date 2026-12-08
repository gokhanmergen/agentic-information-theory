import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ActiveRows

/-! Monotonicity under row-wise couplings that enlarge the support of an output. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- A row coupling from `V` to `W` that can only enlarge an output's input support. -/
structure SupportCoupling (V : DMC X Z) (W : DMC X Y) where
  mass : X → Z → Y → ℝ
  nonneg : ∀ x z y, 0 ≤ mass x z y
  left : ∀ x z, ∑ y, mass x z y = V.trans x z
  right : ∀ x y, ∑ z, mass x z y = W.trans x y
  includes : ∀ x z y, 0 < mass x z y → ∀ a, 0 < V.trans a z → 0 < W.trans a y

private theorem mass_left_le {V : DMC X Z} {W : DMC X Y}
    (K : SupportCoupling V W) (x : X) (z : Z) (y : Y) :
    K.mass x z y ≤ V.trans x z := by
  rw [← K.left]
  exact Finset.single_le_sum (fun i _ => K.nonneg x z i) (Finset.mem_univ y)

private theorem mass_right_le {V : DMC X Z} {W : DMC X Y}
    (K : SupportCoupling V W) (x : X) (z : Z) (y : Y) :
    K.mass x z y ≤ W.trans x y := by
  rw [← K.right]
  exact Finset.single_le_sum (fun i _ => K.nonneg x i y) (Finset.mem_univ z)

private theorem exists_max_coupled {V : DMC X Z} {W : DMC X Y}
    (K : SupportCoupling V W) (u : Supp W → ℝ) (p : Supp V) :
    ∃ y, 0 < K.mass p.val.1 p.val.2 y ∧
      ∀ y', 0 < K.mass p.val.1 p.val.2 y' →
        supportWeight W u p.val.1 y' ≤ supportWeight W u p.val.1 y := by
  classical
  let s := Finset.univ.filter (fun y => 0 < K.mass p.val.1 p.val.2 y)
  have hn : s.Nonempty := by
    by_contra he
    have hz (y : Y) : K.mass p.val.1 p.val.2 y = 0 := by
      apply le_antisymm _ (K.nonneg _ _ _)
      by_contra! h
      exact he ⟨y, by simp [s, h]⟩
    have h := K.left p.val.1 p.val.2
    simp only [hz, Finset.sum_const_zero] at h
    exact p.property.ne' h.symm
  obtain ⟨y, hy, hm⟩ := s.exists_mem_eq_sup' hn (supportWeight W u p.val.1)
  refine ⟨y, (Finset.mem_filter.mp hy).2, fun y' h' => ?_⟩
  exact hm ▸ Finset.le_sup' _ (show y' ∈ s by simp [s, h'])

private theorem dual_transfer {V : DMC X Z} {W : DMC X Y}
    (K : SupportCoupling V W) {u : Supp W → ℝ} (hu : InThetaBody (compatGraph W) u) :
    ∃ v : Supp V → ℝ, InThetaBody (compatGraph V) v ∧ ∀ x, rowGeom W u x ≤ rowGeom V v x := by
  classical
  choose y hy hm using exists_max_coupled K u
  let f (p : Supp V) : Supp W :=
    ⟨(p.val.1, y p), (hy p).trans_le (mass_right_le K p.val.1 p.val.2 (y p))⟩
  let v := u ∘ f
  have hv : InThetaBody (compatGraph V) v := thetaBody_pullback (G := compatGraph W) (H := compatGraph V) f (fun p q h =>
    ⟨h.1, K.includes q.val.1 q.val.2 (y q) (hy q) p.val.1 h.2.1,
      K.includes p.val.1 p.val.2 (y p) (hy p) q.val.1 h.2.2⟩) hu
  refine ⟨v, hv, fun x => ?_⟩
  have hwn (a : Y) : 0 ≤ supportWeight W u x a := by
    unfold supportWeight
    split
    · exact thetaBody_nonneg hu _
    · exact zero_le_one
  have hvn (z : Z) : 0 ≤ supportWeight V v x z := by
    unfold supportWeight
    split
    · exact thetaBody_nonneg hv _
    · exact zero_le_one
  unfold rowGeom
  simp_rw [← K.right x, ← K.left x, Real.rpow_sum_of_nonneg (hwn _) (fun z _ => K.nonneg x z _),
    Real.rpow_sum_of_nonneg (hvn _) (fun y _ => K.nonneg x _ y)]
  rw [Finset.prod_comm]
  apply Finset.prod_le_prod₀
  · exact fun z _ => Finset.prod_nonneg fun a _ => Real.rpow_nonneg (hwn a) _
  · intro z _
    apply Finset.prod_le_prod₀
    · exact fun a _ => Real.rpow_nonneg (hwn a) _
    · intro a _
      by_cases h : 0 < K.mass x z a
      · let p : Supp V := ⟨(x, z), h.trans_le (mass_left_le K x z a)⟩
        have hmax := hm p a h
        have he : supportWeight V v x z = supportWeight W u x (y p) := by
          rw [supportWeight_of_pos _ p.property, supportWeight_of_pos _ (f p).property]
          rfl
        exact Real.rpow_le_rpow (hwn a) (he ▸ hmax) h.le
      · have hz := le_antisymm (le_of_not_gt h) (K.nonneg x z a)
        simp [hz]

/-- Theta is monotone when the receiving channel has the smaller compatibility supports. -/
theorem thetaCirc_mono_coupling {V : DMC X Z} {W : DMC X Y} [Nonempty X]
    (K : SupportCoupling V W) : thetaCirc W ≤ thetaCirc V := by
  obtain ⟨u, hu, hm, he⟩ := thetaCircDual_attained W
  obtain ⟨v, hv, ht⟩ := dual_transfer K hu
  obtain ⟨z, _, hz, hze⟩ := thetaCircDual_attained V
  have hle := (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => ht x).trans (hz v hv)
  have hsup : (sSup {t | ∃ v, InThetaBody (compatGraph W) v ∧ ∑ x, rowGeom W v x = t}) =
      ∑ x, rowGeom W u x := IsGreatest.csSup_eq
        ⟨⟨u, hu, rfl⟩, fun _ ⟨v, hv, h⟩ => h ▸ hm v hv⟩
  have hpos : 0 < ∑ x, rowGeom W u x := zero_lt_one.trans_le (hsup ▸ one_le_dual_sup W)
  rw [thetaCirc_eq_thetaCircDual W, thetaCirc_eq_thetaCircDual V, he, hze]
  exact div_le_div_of_nonneg_right (Real.log_le_log hpos hle) (Real.log_nonneg (by norm_num))

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
