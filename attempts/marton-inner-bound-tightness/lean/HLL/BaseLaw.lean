import HLL.LiftTools
import HLL.Channel
import HLL.BaseTable
import HLL.LogBounds

/-!
# HLL's Appendix-A law `P*` on `T^{⊗2}`, and the entropy-certificate machinery

* `hllPstar` — HLL's two-letter law (Appendix A) with `W = (Q, W_c)` as one variable, built from the
  generated tables `hllTabQ`, `hllFXQ` (`HLL/BaseTable.lean`); `X = (x₁, x₂)` is a function of
  `(W, U, V)`.
* `hllJ` — its Marton joint law on the base two-letter channel `bcPow hllBase 2`.
* `pmf_vLaw`, `pmf_vY`, `pmf_vZ` — every marginal of `hllPstar` / `hllJ` that occurs below has an
  explicit rational mass function (`vLaw`, `vY`, `vZ`), computable in the kernel.
* `iW₁_eq`, `iU₁W_eq`, `iUVW_eq`, … — the Marton quantities as signed sums of entropies of these
  marginals (generic in the channel and the law).
* `ent_lo_of_cert`, `ent_hi_of_cert` — rational enclosures of `ln 2 · H(D)` from a certificate
  `q = 2ᵃ 3ᵇ 5ᶜ 7ᵈ` per atom, via `ln(p/q) ≤ p/q - 1` and `ln(q/p) ≤ q/p - 1`.
-/

open scoped BigOperators

namespace InfoTheory.HLL

open InfoTheory InfoTheory.Bridge

/-! ### Rational versions of the base channel -/

/-- HLL (14) as exact rationals. -/
def hllTYQ : Fin 3 → Fin 3 → ℚ :=
  ![![385361043864 / 10 ^ 12, 358548005177 / 10 ^ 12, 256090950959 / 10 ^ 12],
    ![790302113033 / 10 ^ 12, 91025394735 / 10 ^ 12, 118672492232 / 10 ^ 12],
    ![113168779849 / 10 ^ 12, 520687239901 / 10 ^ 12, 366143980250 / 10 ^ 12]]

/-- HLL (15) as exact rationals. -/
def hllTZQ : Fin 3 → Fin 3 → ℚ :=
  ![![390396602690 / 10 ^ 12, 207292393713 / 10 ^ 12, 402311003597 / 10 ^ 12],
    ![293627666338 / 10 ^ 12, 40944965497 / 10 ^ 12, 665427368165 / 10 ^ 12],
    ![396880111705 / 10 ^ 12, 507497881167 / 10 ^ 12, 95622007128 / 10 ^ 12]]

theorem hllTY_eq (x y : Fin 3) : hllTY x y = (hllTYQ x y : ℝ) := by
  fin_cases x <;> fin_cases y <;> norm_num [hllTY, hllTYQ]

theorem hllTZ_eq (x z : Fin 3) : hllTZ x z = (hllTZQ x z : ℝ) := by
  fin_cases x <;> fin_cases z <;> norm_num [hllTZ, hllTZQ]

/-! ### The law `P*` -/

/-- The input word of an input pair. -/
def vecOf (p : Fin 3 × Fin 3) : Fin 2 → Fin 3 := ![p.1, p.2]

theorem hllTabQ_nonneg : ∀ w u v, 0 ≤ hllTabQ w u v := by decide +kernel

theorem hllTabQ_sum : ∑ w, ∑ u, ∑ v, hllTabQ w u v = 1 := by decide +kernel

/-- **HLL's Appendix-A law** `P*` for `T^{⊗2}`, with `W = (Q, W_c) ∈ Fin 4`, `U, V ∈ Fin 4`. -/
noncomputable def hllPstar : ProbDist (Fin 4 × Fin 4 × Fin 4 × (Fin 2 → Fin 3)) where
  pmf t := if t.2.2.2 = vecOf (hllFXQ t.1 t.2.1 t.2.2.1) then (hllTabQ t.1 t.2.1 t.2.2.1 : ℝ) else 0
  nonneg t := by
    split_ifs
    · exact_mod_cast hllTabQ_nonneg _ _ _
    · exact le_refl 0
  sum_one := by
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact_mod_cast hllTabQ_sum

/-- The Marton joint law of `P*` on the base two-letter channel. -/
noncomputable abbrev hllJ := martonJoint (bcPow hllBase 2) hllPstar

theorem hllPstar_sum (g : Fin 4 × Fin 4 × Fin 4 × (Fin 2 → Fin 3) → ℝ) :
    ∑ a, hllPstar.pmf a * g a =
      ∑ w, ∑ u, ∑ v, (hllTabQ w u v : ℝ) * g (w, u, v, vecOf (hllFXQ w u v)) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  show ∑ x, (if x = vecOf (hllFXQ w u v) then (hllTabQ w u v : ℝ) else 0) * g (w, u, v, x) = _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Explicit mass functions of the marginals -/

section Marginals

variable {β : Type} [Fintype β] [DecidableEq β]

/-- Mass function of `P*.map φ`. -/
def vLaw (φ : Fin 4 × Fin 4 × Fin 4 × (Fin 2 → Fin 3) → β) (b : β) : ℚ :=
  ∑ w : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
    if φ (w, u, v, vecOf (hllFXQ w u v)) = b then hllTabQ w u v else 0

/-- Mass function of `hllJ.map (fun z => (φ z.1, z.2.1))`. -/
def vY (φ : Fin 4 × Fin 4 × Fin 4 × (Fin 2 → Fin 3) → β) (b : β) (y : Fin 2 → Fin 3) : ℚ :=
  ∑ w : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
    if φ (w, u, v, vecOf (hllFXQ w u v)) = b then
      hllTabQ w u v * (hllTYQ (hllFXQ w u v).1 (y 0) * hllTYQ (hllFXQ w u v).2 (y 1)) else 0

/-- Mass function of `hllJ.map (fun z => (φ z.1, z.2.2))`. -/
def vZ (φ : Fin 4 × Fin 4 × Fin 4 × (Fin 2 → Fin 3) → β) (b : β) (z : Fin 2 → Fin 3) : ℚ :=
  ∑ w : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
    if φ (w, u, v, vecOf (hllFXQ w u v)) = b then
      hllTabQ w u v * (hllTZQ (hllFXQ w u v).1 (z 0) * hllTZQ (hllFXQ w u v).2 (z 1)) else 0

theorem pmf_vLaw (φ : Fin 4 × Fin 4 × Fin 4 × (Fin 2 → Fin 3) → β) (b : β) :
    (hllPstar.map φ).pmf b = (vLaw φ b : ℝ) := by
  rw [lf_map_pmf]
  have h : ∀ a, (if φ a = b then hllPstar.pmf a else 0) =
      hllPstar.pmf a * (if φ a = b then 1 else 0) := by
    intro a; split_ifs <;> simp
  simp_rw [h, hllPstar_sum]
  simp only [vLaw]
  push_cast
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- Summing the base two-letter channel over the second output. -/
theorem bcPow_hllBase_sum_snd (x y : Fin 2 → Fin 3) :
    ∑ z, (bcPow hllBase 2).trans x (y, z) = ∏ ℓ, hllTY (x ℓ) (y ℓ) := by
  show ∑ z : Fin 2 → Fin 3, ∏ ℓ, (hllTY (x ℓ) (y ℓ) * hllTZ (x ℓ) (z ℓ)) = _
  simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun ℓ c => hllTZ (x ℓ) c)]
  simp [hllTZ_sum]

/-- Summing the base two-letter channel over the first output. -/
theorem bcPow_hllBase_sum_fst (x z : Fin 2 → Fin 3) :
    ∑ y, (bcPow hllBase 2).trans x (y, z) = ∏ ℓ, hllTZ (x ℓ) (z ℓ) := by
  show ∑ y : Fin 2 → Fin 3, ∏ ℓ, (hllTY (x ℓ) (y ℓ) * hllTZ (x ℓ) (z ℓ)) = _
  simp_rw [Finset.prod_mul_distrib, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun ℓ c => hllTY (x ℓ) c)]
  simp [hllTY_sum]

theorem pmf_vY (φ : Fin 4 × Fin 4 × Fin 4 × (Fin 2 → Fin 3) → β) (b : β) (y : Fin 2 → Fin 3) :
    (hllJ.map (fun z => (φ z.1, z.2.1))).pmf (b, y) = (vY φ b y : ℝ) := by
  rw [lf_map_pmf, Fintype.sum_prod_type]
  have hinner : ∀ a, ∑ o : (Fin 2 → Fin 3) × (Fin 2 → Fin 3),
      (if (φ (a, o).1, (a, o).2.1) = (b, y) then hllJ.pmf (a, o) else 0) =
      hllPstar.pmf a * (if φ a = b then ∏ ℓ, hllTY (a.2.2.2 ℓ) (y ℓ) else 0) := by
    intro a
    by_cases hb : φ a = b
    · rw [ite_eq_left hb, ← bcPow_hllBase_sum_snd, Finset.mul_sum, Fintype.sum_prod_type,
        Finset.sum_eq_single y]
      · refine Finset.sum_congr rfl fun z _ => ?_
        simp [hb]
        rfl
      · intro y' _ hy
        refine Finset.sum_eq_zero fun z _ => ?_
        simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hb, mul_zero]
      refine Finset.sum_eq_zero fun o _ => ?_
      simp [hb]
  rw [Finset.sum_congr rfl fun a _ => hinner a, hllPstar_sum]
  simp only [vY]
  push_cast
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · simp [Fin.prod_univ_two, vecOf, hllTY_eq]
  · simp

theorem pmf_vZ (φ : Fin 4 × Fin 4 × Fin 4 × (Fin 2 → Fin 3) → β) (b : β) (z : Fin 2 → Fin 3) :
    (hllJ.map (fun z => (φ z.1, z.2.2))).pmf (b, z) = (vZ φ b z : ℝ) := by
  rw [lf_map_pmf, Fintype.sum_prod_type]
  have hinner : ∀ a, ∑ o : (Fin 2 → Fin 3) × (Fin 2 → Fin 3),
      (if (φ (a, o).1, (a, o).2.2) = (b, z) then hllJ.pmf (a, o) else 0) =
      hllPstar.pmf a * (if φ a = b then ∏ ℓ, hllTZ (a.2.2.2 ℓ) (z ℓ) else 0) := by
    intro a
    by_cases hb : φ a = b
    · rw [ite_eq_left hb, ← bcPow_hllBase_sum_fst, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single z]
      · simp [hb]
        rfl
      · intro z' _ hz
        simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hb, mul_zero]
      refine Finset.sum_eq_zero fun o _ => ?_
      simp [hb]
  rw [Finset.sum_congr rfl fun a _ => hinner a, hllPstar_sum]
  simp only [vZ]
  push_cast
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · simp [Fin.prod_univ_two, vecOf, hllTZ_eq]
  · simp

end Marginals

/-! ### Marton quantities as entropies (generic) -/

section Decomp

variable {A B C X Y₁ Y₂ : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y₁]
  [Fintype Y₂]

theorem lf_martonJoint_map_fst (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X))
    {β : Type*} [Fintype β] (φ : A × B × C × X → β) :
    (martonJoint W P).map (fun z => φ z.1) = P.map φ := by
  classical
  refine pd_ext fun b => ?_
  rw [lf_map_pmf, lf_map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : φ a = b
  · simp_rw [ite_eq_left h]
    show ∑ o, P.pmf a * W.trans a.2.2.2 o = _
    rw [← Finset.mul_sum, W.sum_one, mul_one]
  · simp_rw [ite_eq_right h]
    exact Finset.sum_const_zero

/-- `((u, w), y) ↦ (u, y, w)`. -/
def lfE3 (α β γ : Type*) : ((α × γ) × β) ≃ (α × β × γ) where
  toFun t := (t.1.1, t.2, t.1.2)
  invFun t := ((t.1, t.2.2), t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (A × B × C × X))

theorem iW₁_eq : iW₁ W P = shannonEntropy (P.map (fun a => a.1)) +
    shannonEntropy ((martonJoint W P).map (fun z => z.2.1)) -
    shannonEntropy ((martonJoint W P).map (fun z => (z.1.1, z.2.1))) := by
  unfold iW₁
  rw [lf_mi_eq (martonJoint W P) (fun z => z.1.1) (fun z => z.2.1),
    lf_martonJoint_map_fst W P (fun a => a.1)]

theorem iW₂_eq : iW₂ W P = shannonEntropy (P.map (fun a => a.1)) +
    shannonEntropy ((martonJoint W P).map (fun z => z.2.2)) -
    shannonEntropy ((martonJoint W P).map (fun z => (z.1.1, z.2.2))) := by
  unfold iW₂
  rw [lf_mi_eq (martonJoint W P) (fun z => z.1.1) (fun z => z.2.2),
    lf_martonJoint_map_fst W P (fun a => a.1)]

theorem iU₁W_eq : iU₁W W P = shannonEntropy (P.map (fun a => (a.2.1, a.1))) +
    shannonEntropy ((martonJoint W P).map (fun z => (z.1.1, z.2.1))) -
    shannonEntropy ((martonJoint W P).map (fun z => ((z.1.2.1, z.1.1), z.2.1))) -
    shannonEntropy (P.map (fun a => a.1)) := by
  unfold iU₁W
  rw [lf_cmi_eq (martonJoint W P) (fun z => z.1.2.1) (fun z => z.2.1) (fun z => z.1.1),
    lf_martonJoint_map_fst W P (fun a => (a.2.1, a.1)), lf_martonJoint_map_fst W P (fun a => a.1)]
  have e1 : shannonEntropy ((martonJoint W P).map (fun z => (z.2.1, z.1.1))) =
      shannonEntropy ((martonJoint W P).map (fun z => (z.1.1, z.2.1))) :=
    lf_entropy_map_equiv (martonJoint W P) (fun z => (z.1.1, z.2.1)) (Equiv.prodComm _ _)
  have e2 : shannonEntropy ((martonJoint W P).map (fun z => (z.1.2.1, z.2.1, z.1.1))) =
      shannonEntropy ((martonJoint W P).map (fun z => ((z.1.2.1, z.1.1), z.2.1))) :=
    lf_entropy_map_equiv (martonJoint W P) (fun z => ((z.1.2.1, z.1.1), z.2.1)) (lfE3 _ _ _)
  rw [e1, e2]

theorem iV₂W_eq : iV₂W W P = shannonEntropy (P.map (fun a => (a.2.2.1, a.1))) +
    shannonEntropy ((martonJoint W P).map (fun z => (z.1.1, z.2.2))) -
    shannonEntropy ((martonJoint W P).map (fun z => ((z.1.2.2.1, z.1.1), z.2.2))) -
    shannonEntropy (P.map (fun a => a.1)) := by
  unfold iV₂W
  rw [lf_cmi_eq (martonJoint W P) (fun z => z.1.2.2.1) (fun z => z.2.2) (fun z => z.1.1),
    lf_martonJoint_map_fst W P (fun a => (a.2.2.1, a.1)),
    lf_martonJoint_map_fst W P (fun a => a.1)]
  have e1 : shannonEntropy ((martonJoint W P).map (fun z => (z.2.2, z.1.1))) =
      shannonEntropy ((martonJoint W P).map (fun z => (z.1.1, z.2.2))) :=
    lf_entropy_map_equiv (martonJoint W P) (fun z => (z.1.1, z.2.2)) (Equiv.prodComm _ _)
  have e2 : shannonEntropy ((martonJoint W P).map (fun z => (z.1.2.2.1, z.2.2, z.1.1))) =
      shannonEntropy ((martonJoint W P).map (fun z => ((z.1.2.2.1, z.1.1), z.2.2))) :=
    lf_entropy_map_equiv (martonJoint W P) (fun z => ((z.1.2.2.1, z.1.1), z.2.2)) (lfE3 _ _ _)
  rw [e1, e2]

theorem iUVW_eq : iUVW P = shannonEntropy (P.map (fun a => (a.2.1, a.1))) +
    shannonEntropy (P.map (fun a => (a.2.2.1, a.1))) -
    shannonEntropy (P.map (fun a => (a.2.1, a.2.2.1, a.1))) -
    shannonEntropy (P.map (fun a => a.1)) := by
  unfold iUVW
  exact lf_cmi_eq P (fun a => a.2.1) (fun a => a.2.2.1) (fun a => a.1)

theorem entropy_unit_fst {Y : Type*} [Fintype Y] (f : _ → Y) :
    shannonEntropy ((martonJoint W P).map f) =
      shannonEntropy ((martonJoint W P).map (fun z => ((), f z))) := by
  have h : (martonJoint W P).map (fun z => ((), f z)) =
      ((martonJoint W P).map f).map (fun y => ((), y)) := by
    rw [map_comp_eq]; rfl
  rw [h, entropy_map_inj _ (fun y y' hyy => congrArg Prod.snd hyy)]

end Decomp

/-! ### Entropy certificates -/

/-- `2ᵃ 3ᵇ 5ᶜ 7ᵈ`. -/
def qOf (e : ℤ × ℤ × ℤ × ℤ) : ℚ := 2 ^ e.1 * 3 ^ e.2.1 * 5 ^ e.2.2.1 * 7 ^ e.2.2.2

theorem qOf_pos (e : ℤ × ℤ × ℤ × ℤ) : 0 < qOf e := by unfold qOf; positivity

theorem log_qOf (e : ℤ × ℤ × ℤ × ℤ) : Real.log (qOf e : ℝ) =
    e.1 * Real.log 2 + e.2.1 * Real.log 3 + e.2.2.1 * Real.log 5 + e.2.2.2 * Real.log 7 := by
  simp only [qOf]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_zpow,
    Real.log_zpow]

section Cert

variable {β : Type*} [Fintype β]

/-- Rational part of the lower certificate: `Σ (p - p²/q)`. -/
def certRlo (v : β → ℚ) (ex : β → ℤ × ℤ × ℤ × ℤ) : ℚ := ∑ t, (v t - v t ^ 2 / qOf (ex t))

/-- Rational part of the upper certificate: `Σ_{p ≠ 0} (q - p)`. -/
def certRhi (v : β → ℚ) (ex : β → ℤ × ℤ × ℤ × ℤ) : ℚ :=
  ∑ t, (if v t = 0 then 0 else qOf (ex t) - v t)

/-- Coefficients of `ln 2, ln 3, ln 5, ln 7`: `Σ p · e`. -/
def certC (v : β → ℚ) (ex : β → ℤ × ℤ × ℤ × ℤ) : ℚ × ℚ × ℚ × ℚ :=
  (∑ t, v t * (ex t).1, ∑ t, v t * (ex t).2.1, ∑ t, v t * (ex t).2.2.1, ∑ t, v t * (ex t).2.2.2)

/-- Upper end of `c₂ ln 2 + c₃ ln 3 + c₅ ln 5 + c₇ ln 7` over the boxes of `lb_prime_logs`. -/
def boxMax (c : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  c.1 * (if 0 ≤ c.1 then 0.693147180559945310 else 0.693147180559945309) +
  c.2.1 * (if 0 ≤ c.2.1 then 1.098612288668109692 else 1.098612288668109691) +
  c.2.2.1 * (if 0 ≤ c.2.2.1 then 1.609437912434100375 else 1.609437912434100374) +
  c.2.2.2 * (if 0 ≤ c.2.2.2 then 1.945910149055313306 else 1.945910149055313305)

/-- Lower end of `c₂ ln 2 + c₃ ln 3 + c₅ ln 5 + c₇ ln 7` over the boxes of `lb_prime_logs`. -/
def boxMin (c : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  c.1 * (if 0 ≤ c.1 then 0.693147180559945309 else 0.693147180559945310) +
  c.2.1 * (if 0 ≤ c.2.1 then 1.098612288668109691 else 1.098612288668109692) +
  c.2.2.1 * (if 0 ≤ c.2.2.1 then 1.609437912434100374 else 1.609437912434100375) +
  c.2.2.2 * (if 0 ≤ c.2.2.2 then 1.945910149055313305 else 1.945910149055313306)

theorem lf_cast_mul_box (c lo hi : ℚ) {L : ℝ} (hl : (lo : ℝ) ≤ L) (hh : L ≤ (hi : ℝ)) :
    (c : ℝ) * L ≤ ((c * (if 0 ≤ c then hi else lo) : ℚ) : ℝ) := by
  split_ifs with h
  · push_cast
    exact mul_le_mul_of_nonneg_left hh (by exact_mod_cast h)
  · push_cast
    have hc : (c : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
    nlinarith

theorem lf_cast_box_le (c lo hi : ℚ) {L : ℝ} (hl : (lo : ℝ) ≤ L) (hh : L ≤ (hi : ℝ)) :
    ((c * (if 0 ≤ c then lo else hi) : ℚ) : ℝ) ≤ (c : ℝ) * L := by
  split_ifs with h
  · push_cast
    exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast h)
  · push_cast
    have hc : (c : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
    nlinarith

theorem lb_prime_logs_rat :
    (((0.693147180559945309 : ℚ) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ((0.693147180559945310 : ℚ) : ℝ)) ∧
    (((1.098612288668109691 : ℚ) : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ ((1.098612288668109692 : ℚ) : ℝ)) ∧
    (((1.609437912434100374 : ℚ) : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ ((1.609437912434100375 : ℚ) : ℝ)) ∧
    (((1.945910149055313305 : ℚ) : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ ((1.945910149055313306 : ℚ) : ℝ)) := by
  have h := lb_prime_logs
  norm_num at h ⊢
  exact h

theorem logSum_le_boxMax (c : ℚ × ℚ × ℚ × ℚ) :
    (c.1 : ℝ) * Real.log 2 + c.2.1 * Real.log 3 + c.2.2.1 * Real.log 5 + c.2.2.2 * Real.log 7 ≤
      (boxMax c : ℝ) := by
  obtain ⟨⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l5, u5⟩, ⟨l7, u7⟩⟩ := lb_prime_logs_rat
  have h2 := lf_cast_mul_box c.1 _ _ l2 u2
  have h3 := lf_cast_mul_box c.2.1 _ _ l3 u3
  have h5 := lf_cast_mul_box c.2.2.1 _ _ l5 u5
  have h7 := lf_cast_mul_box c.2.2.2 _ _ l7 u7
  simp only [boxMax, Rat.cast_add]
  linarith

theorem boxMin_le_logSum (c : ℚ × ℚ × ℚ × ℚ) :
    (boxMin c : ℝ) ≤
      (c.1 : ℝ) * Real.log 2 + c.2.1 * Real.log 3 + c.2.2.1 * Real.log 5 + c.2.2.2 * Real.log 7 := by
  obtain ⟨⟨l2, u2⟩, ⟨l3, u3⟩, ⟨l5, u5⟩, ⟨l7, u7⟩⟩ := lb_prime_logs_rat
  have h2 := lf_cast_box_le c.1 _ _ l2 u2
  have h3 := lf_cast_box_le c.2.1 _ _ l3 u3
  have h5 := lf_cast_box_le c.2.2.1 _ _ l5 u5
  have h7 := lf_cast_box_le c.2.2.2 _ _ l7 u7
  simp only [boxMin, Rat.cast_add]
  linarith

theorem log_two_mul_negPLogP {p : ℝ} (hp : 0 < p) : Real.log 2 * negPLogP p = -p * Real.log p := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [negPLogP, not_le.mpr hp, ite_false, log2]
  field_simp

/-- `ln 2 · H(D) ≥ Σ (p - p²/q) - Σ p ln q`. -/
theorem ent_lower_cert (D : ProbDist β) (v : β → ℚ) (hv : ∀ t, D.pmf t = v t)
    (ex : β → ℤ × ℤ × ℤ × ℤ) :
    (certRlo v ex : ℝ) - ((certC v ex).1 * Real.log 2 + (certC v ex).2.1 * Real.log 3 +
      (certC v ex).2.2.1 * Real.log 5 + (certC v ex).2.2.2 * Real.log 7) ≤
      Real.log 2 * shannonEntropy D := by
  have hterm : ∀ t, ((v t : ℝ) - (v t : ℝ) ^ 2 / (qOf (ex t) : ℝ)) -
      (v t : ℝ) * Real.log (qOf (ex t) : ℝ) ≤ Real.log 2 * negPLogP (D.pmf t) := by
    intro t
    have hq : (0 : ℝ) < qOf (ex t) := by exact_mod_cast qOf_pos _
    rw [hv]
    rcases (show (0 : ℝ) ≤ v t from hv t ▸ D.nonneg t).eq_or_lt with h0 | hp
    · rw [← h0]; simp [negPLogP]
    · rw [log_two_mul_negPLogP hp]
      have hpq : 0 < (v t : ℝ) / qOf (ex t) := div_pos hp hq
      have h1 := Real.log_le_sub_one_of_pos hpq
      rw [Real.log_div hp.ne' hq.ne'] at h1
      have h2 : (v t : ℝ) * (Real.log (v t) - Real.log (qOf (ex t))) ≤
          (v t : ℝ) * ((v t : ℝ) / qOf (ex t) - 1) := mul_le_mul_of_nonneg_left h1 hp.le
      have h3 : (v t : ℝ) * ((v t : ℝ) / qOf (ex t) - 1) = (v t : ℝ) ^ 2 / qOf (ex t) - v t := by
        field_simp
      nlinarith
  have hR : ∀ t, ((v t : ℝ) - (v t : ℝ) ^ 2 / (qOf (ex t) : ℝ)) -
      (v t : ℝ) * Real.log (qOf (ex t) : ℝ) = ((v t : ℝ) - (v t : ℝ) ^ 2 / (qOf (ex t) : ℝ)) -
      (Real.log 2 * ((v t : ℝ) * ((ex t).1 : ℝ)) + Real.log 3 * ((v t : ℝ) * ((ex t).2.1 : ℝ)) +
        Real.log 5 * ((v t : ℝ) * ((ex t).2.2.1 : ℝ)) +
        Real.log 7 * ((v t : ℝ) * ((ex t).2.2.2 : ℝ))) := by
    intro t; rw [log_qOf]; ring
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
  rw [← Finset.mul_sum] at hsum
  simp_rw [hR] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  refine le_trans (le_of_eq ?_) hsum
  simp only [certRlo, certC]
  push_cast
  ring

/-- `ln 2 · H(D) ≤ Σ_{p ≠ 0} (q - p) - Σ p ln q`. -/
theorem ent_upper_cert (D : ProbDist β) (v : β → ℚ) (hv : ∀ t, D.pmf t = v t)
    (ex : β → ℤ × ℤ × ℤ × ℤ) :
    Real.log 2 * shannonEntropy D ≤
      (certRhi v ex : ℝ) - ((certC v ex).1 * Real.log 2 + (certC v ex).2.1 * Real.log 3 +
        (certC v ex).2.2.1 * Real.log 5 + (certC v ex).2.2.2 * Real.log 7) := by
  have hterm : ∀ t, Real.log 2 * negPLogP (D.pmf t) ≤
      ((if v t = 0 then 0 else qOf (ex t) - v t : ℚ) : ℝ) -
        (v t : ℝ) * Real.log (qOf (ex t) : ℝ) := by
    intro t
    have hq : (0 : ℝ) < qOf (ex t) := by exact_mod_cast qOf_pos _
    rw [hv]
    rcases (show (0 : ℝ) ≤ v t from hv t ▸ D.nonneg t).eq_or_lt with h0 | hp
    · have hv0 : v t = 0 := by exact_mod_cast h0.symm
      rw [← h0]; simp [negPLogP, hv0]
    · have hv0 : v t ≠ 0 := by
        intro h; rw [h] at hp; simp at hp
      rw [log_two_mul_negPLogP hp, ite_eq_right hv0]
      have hqp : 0 < (qOf (ex t) : ℝ) / v t := div_pos hq hp
      have h1 := Real.log_le_sub_one_of_pos hqp
      rw [Real.log_div hq.ne' hp.ne'] at h1
      have h2 : (v t : ℝ) * (Real.log (qOf (ex t)) - Real.log (v t)) ≤
          (v t : ℝ) * ((qOf (ex t) : ℝ) / v t - 1) := mul_le_mul_of_nonneg_left h1 hp.le
      have h3 : (v t : ℝ) * ((qOf (ex t) : ℝ) / v t - 1) = qOf (ex t) - v t := by
        field_simp
      push_cast
      nlinarith
  have hR : ∀ t, ((if v t = 0 then 0 else qOf (ex t) - v t : ℚ) : ℝ) -
      (v t : ℝ) * Real.log (qOf (ex t) : ℝ) = ((if v t = 0 then 0 else qOf (ex t) - v t : ℚ) : ℝ) -
      (Real.log 2 * ((v t : ℝ) * ((ex t).1 : ℝ)) + Real.log 3 * ((v t : ℝ) * ((ex t).2.1 : ℝ)) +
        Real.log 5 * ((v t : ℝ) * ((ex t).2.2.1 : ℝ)) +
        Real.log 7 * ((v t : ℝ) * ((ex t).2.2.2 : ℝ))) := by
    intro t; rw [log_qOf]; ring
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
  rw [← Finset.mul_sum] at hsum
  simp_rw [hR] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  refine le_trans hsum (le_of_eq ?_)
  simp only [certRhi, certC]
  rw [Rat.cast_sum]
  push_cast
  ring

theorem ent_lo_of_cert (D : ProbDist β) (v : β → ℚ) (hv : ∀ t, D.pmf t = v t)
    (ex : β → ℤ × ℤ × ℤ × ℤ) (R c₂ c₃ c₅ c₇ lo : ℚ) (hR : certRlo v ex = R)
    (hC : certC v ex = (c₂, c₃, c₅, c₇)) (hlo : lo ≤ R - boxMax (c₂, c₃, c₅, c₇)) :
    (lo : ℝ) ≤ Real.log 2 * shannonEntropy D := by
  have h1 := ent_lower_cert D v hv ex
  have h2 := logSum_le_boxMax (certC v ex)
  rw [hR] at h1
  rw [hC] at h1 h2
  have h3 : (lo : ℝ) ≤ (R : ℝ) - (boxMax (c₂, c₃, c₅, c₇) : ℝ) := by exact_mod_cast hlo
  simp only at h1 h2
  linarith

theorem ent_hi_of_cert (D : ProbDist β) (v : β → ℚ) (hv : ∀ t, D.pmf t = v t)
    (ex : β → ℤ × ℤ × ℤ × ℤ) (R c₂ c₃ c₅ c₇ hi : ℚ) (hR : certRhi v ex = R)
    (hC : certC v ex = (c₂, c₃, c₅, c₇)) (hhi : R - boxMin (c₂, c₃, c₅, c₇) ≤ hi) :
    Real.log 2 * shannonEntropy D ≤ (hi : ℝ) := by
  have h1 := ent_upper_cert D v hv ex
  have h2 := boxMin_le_logSum (certC v ex)
  rw [hR] at h1
  rw [hC] at h1 h2
  have h3 : (R : ℝ) - (boxMin (c₂, c₃, c₅, c₇) : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  simp only at h1 h2
  linarith

end Cert

end InfoTheory.HLL
