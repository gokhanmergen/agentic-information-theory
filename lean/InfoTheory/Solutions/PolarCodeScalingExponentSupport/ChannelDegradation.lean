import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ChannelChild

/-! Physical degradation and its preservation by the kernel transform. -/

open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent

/-- Either entry can be used as the Bernoulli parameter after normalizing the cell. -/
theorem posteriorCellEntropy_as_first {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    posteriorCellEntropy a b = (a + b) * binaryEntropy (a / (a + b)) := by
  unfold posteriorCellEntropy
  by_cases h : a ≤ b
  · rw [min_eq_left h]
  · have hs : a + b ≠ 0 := (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hb (lt_of_not_ge h)) hb).ne'
    rw [min_eq_right (le_of_not_ge h), Known.binaryEntropy_symm (b / (a + b))]
    congr 2
    field_simp
    ring

theorem posteriorCellEntropy_nonneg_le_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ posteriorCellEntropy a b ∧ posteriorCellEntropy a b ≤ a + b := by
  rw [posteriorCellEntropy_as_first ha hb]
  have hx : 0 ≤ a / (a + b) := div_nonneg ha (by positivity)
  have hx' : a / (a + b) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right hb) (by positivity)
  exact ⟨mul_nonneg (by positivity) (Known.binaryEntropy_nonneg hx hx'),
    by simpa using mul_le_mul_of_nonneg_left (Known.binaryEntropy_le_one hx hx') (by positivity : 0 ≤ a + b)⟩

private theorem posteriorCellEntropy_add_le {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    posteriorCellEntropy a b + posteriorCellEntropy c d ≤ posteriorCellEntropy (a + c) (b + d) := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    simp [h₁, h₂, posteriorCellEntropy]
  rcases (add_nonneg hc hd).eq_or_lt with ht | ht
  · have h₁ : c = 0 := by linarith
    have h₂ : d = 0 := by linarith
    simp [h₁, h₂, posteriorCellEntropy]
  let s := a + b
  let t := c + d
  have hst : 0 < s + t := add_pos hs ht
  have hq : a / s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha hs.le, (div_le_one hs).mpr (le_add_of_nonneg_right hb)⟩
  have hr : c / t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hc ht.le, (div_le_one ht).mpr (le_add_of_nonneg_right hd)⟩
  have hw : s / (s + t) + t / (s + t) = 1 := by rw [← add_div, div_self hst.ne']
  have hmix : (s / (s + t)) * (a / s) + (t / (s + t)) * (c / t) =
      (a + c) / (s + t) := by
    field_simp [show s ≠ 0 from hs.ne', show t ≠ 0 from ht.ne']
  have hpr : (a + c) / (s + t) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (add_nonneg ha hc) hst.le, (div_le_one hst).mpr (by dsimp [s, t]; linarith)⟩
  have hj := Real.strictConcave_binEntropy.concaveOn.2 hq hr
    (div_nonneg hs.le hst.le) (div_nonneg ht.le hst.le) hw
  simp only [smul_eq_mul] at hj
  change s / (s + t) * Real.binEntropy (a / s) + t / (s + t) * Real.binEntropy (c / t) ≤
    Real.binEntropy (s / (s + t) * (a / s) + t / (s + t) * (c / t)) at hj
  rw [hmix] at hj
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnorm := mul_le_mul_of_nonneg_left hj (div_nonneg hst.le hlog.le)
  rw [posteriorCellEntropy_as_first ha hb, posteriorCellEntropy_as_first hc hd,
    posteriorCellEntropy_as_first (add_nonneg ha hc) (add_nonneg hb hd),
    Known.binaryEntropy_eq_binEntropy hq.1 hq.2,
    Known.binaryEntropy_eq_binEntropy hr.1 hr.2,
    show a + c + (b + d) = s + t by dsimp [s, t]; ring,
    Known.binaryEntropy_eq_binEntropy hpr.1 hpr.2]
  change s * (Real.binEntropy (a / s) / Real.log 2) +
      t * (Real.binEntropy (c / t) / Real.log 2) ≤
      (s + t) * (Real.binEntropy ((a + c) / (s + t)) / Real.log 2)
  convert hnorm using 1 <;> field_simp <;> ring

theorem sum_posteriorCellEntropy_le {A : Type*} (s : Finset A) (f g : A → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hg : ∀ a ∈ s, 0 ≤ g a) :
    (∑ a ∈ s, posteriorCellEntropy (f a) (g a)) ≤
      posteriorCellEntropy (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [posteriorCellEntropy]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs := Finset.subset_insert a s
    have hf' : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (hs hx)
    have hg' : ∀ x ∈ s, 0 ≤ g x := fun x hx => hg x (hs hx)
    exact (add_le_add le_rfl (ih hf' hg')).trans (posteriorCellEntropy_add_le
      (hf a (Finset.mem_insert_self _ _)) (hg a (Finset.mem_insert_self _ _))
      (Finset.sum_nonneg hf') (Finset.sum_nonneg hg'))

namespace FiniteBMS

theorem entropy_mem_Icc (W : FiniteBMS) : W.entropy ∈ Set.Icc (0 : ℝ) 1 := by
  have hy (y : W.Output) := posteriorCellEntropy_nonneg_le_mass
    (W.channel.nonneg 0 y) (W.channel.nonneg 1 y)
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => (hy y).1), ?_⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => (hy y).2)
    (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans_eq ?_
  rw [Finset.sum_add_distrib, W.channel.sum_one, W.channel.sum_one]
  norm_num

/-- A physical garbling kernel independent of the transmitted bit. -/
def DegradesTo (W V : FiniteBMS) : Prop :=
  ∃ D : DMC W.Output V.Output, ∀ b z,
    V.channel.trans b z = ∑ y, W.channel.trans b y * D.trans y z

theorem DegradesTo.trans {U W V : FiniteBMS} (h₁ : U.DegradesTo W) (h₂ : W.DegradesTo V) :
    U.DegradesTo V := by
  obtain ⟨D, hD⟩ := h₁
  obtain ⟨E, hE⟩ := h₂
  let K : DMC U.Output V.Output :=
    { trans := fun y z => ∑ w, D.trans y w * E.trans w z
      nonneg := fun y z => Finset.sum_nonneg fun w _ => mul_nonneg (D.nonneg _ _) (E.nonneg _ _)
      sum_one := fun y => by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, E.sum_one, mul_one, D.sum_one] }
  refine ⟨K, fun b z => ?_⟩
  change V.channel.trans b z = ∑ y, U.channel.trans b y * ∑ w, D.trans y w * E.trans w z
  rw [hE]
  simp_rw [hD, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Relabeling outputs by an equivalence preserves the physical experiment. -/
theorem degradesTo_of_output_equiv {W V : FiniteBMS} (e : W.Output ≃ V.Output)
    (he : ∀ b y, V.channel.trans b (e y) = W.channel.trans b y) :
    W.DegradesTo V := by
  classical
  let D : DMC W.Output V.Output :=
    { trans := fun y z => if e y = z then 1 else 0
      nonneg := fun y z => by split_ifs <;> norm_num
      sum_one := fun y => by simp }
  refine ⟨D, fun b z => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective z
  rw [he, Finset.sum_eq_single y]
  · simp [D]
  · intro y' _ hne
    simp [D, hne]
  · simp

theorem entropy_le_of_degradesTo {W V : FiniteBMS} (h : W.DegradesTo V) :
    W.entropy ≤ V.entropy := by
  obtain ⟨D, hD⟩ := h
  unfold entropy
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hcell (z : V.Output) :
      (∑ y, D.trans y z * posteriorCellEntropy (W.channel.trans 0 y) (W.channel.trans 1 y)) ≤
        posteriorCellEntropy (V.channel.trans 0 z) (V.channel.trans 1 z) := by
    rw [hD, hD]
    simp_rw [← posteriorCellEntropy_mul (D.nonneg _ _), mul_comm (D.trans _ _)]
    exact sum_posteriorCellEntropy_le Finset.univ _ _
      (fun y _ => mul_nonneg (W.channel.nonneg _ _) (D.nonneg _ _))
      (fun y _ => mul_nonneg (W.channel.nonneg _ _) (D.nonneg _ _))
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset V.Output)) fun z _ => hcell z
  rw [Finset.sum_comm] at hh
  simp_rw [← Finset.sum_mul, D.sum_one, one_mul] at hh
  exact hh

/-- Applying the garbling independently to the physical observations leaves
the known raw prefix untouched. -/
theorem child_degradesTo {W V : FiniteBMS} (h : W.DegradesTo V) {ℓ : ℕ}
    (G : Fin ℓ → Fin ℓ → ZMod 2) (a : Fin ℓ) :
    (W.child G a).DegradesTo (V.child G a) := by
  classical
  obtain ⟨D, hD⟩ := h
  let d (y : Fin ℓ → W.Output) (z : Fin ℓ → V.Output) := ∏ j, D.trans (y j) (z j)
  let pass : DMC ((Fin ℓ → W.Output) × (Fin a.val → ZMod 2))
      ((Fin ℓ → V.Output) × (Fin a.val → ZMod 2)) :=
    { trans := fun y z => if y.2 = z.2 then d y.1 z.1 else 0
      nonneg := fun y z => by split_ifs; exact Finset.prod_nonneg fun j _ => D.nonneg _ _; rfl
      sum_one := fun y => by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        unfold d
        rw [← Fintype.prod_sum (fun j z => D.trans (y.1 j) z)]
        simp only [D.sum_one, Finset.prod_const_one] }
  refine ⟨pass, fun b z => ?_⟩
  rcases z with ⟨z, pre⟩
  change bitNormalizer ℓ * childLikelihood G V a z pre b =
    ∑ y : (Fin ℓ → W.Output) × (Fin a.val → ZMod 2),
      (W.child G a).channel.trans b y * pass.trans y (z, pre)
  rw [Fintype.sum_prod_type]
  have hp (y : Fin ℓ → W.Output) :
      (∑ r : Fin a.val → ZMod 2, (W.child G a).channel.trans b (y, r) * pass.trans (y, r) (z, pre)) =
        bitNormalizer ℓ * (childLikelihood G W a y pre b * d y z) := by
    rw [Finset.sum_eq_single pre]
    · simp [pass, mul_assoc]
    · intro r _ hr
      simp [pass, hr]
    · simp
  simp_rw [hp, ← Finset.mul_sum]
  congr 1
  unfold childLikelihood
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : (∀ i, u (beforeIndex a i) = pre i) ∧ u a = b
  · simp only [ite_eq_left hu, hD]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib
  · simp [hu]

end FiniteBMS

run_cmd do
  for decl in [``sum_posteriorCellEntropy_le, ``FiniteBMS.entropy_le_of_degradesTo,
      ``FiniteBMS.child_degradesTo, ``FiniteBMS.DegradesTo.trans,
      ``FiniteBMS.degradesTo_of_output_equiv] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
