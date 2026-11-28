import CESC.JointConvexity
import CESC.Main

/-!
# CESC.Twirl: data processing under `Tr_A` from joint convexity

Standard twirling argument (e.g. Lindblad 1975; Wilde, *Quantum Information Theory*,
Thm 11.9.2 / Lemma 11.9.x). For `A = ℂ^d`, the `d·2^d` unitaries
`G_{m,s} = g_{m,s} ⊗ 1_B`, `g_{m,s}|c⟩ = sgn(s c)|c + m⟩` (`m ∈ ℤ/d`, `s ∈ {±1}^d`) satisfy

  `∑_{m,s} G (X) G* = 2^d · (1_A ⊗ Tr_A X)`.

With unitary invariance and joint convexity of `D`,
`D(ρ_B‖τ_B) = D(1/d ⊗ ρ_B ‖ 1/d ⊗ τ_B) ≤ avg D(GρG*‖GτG*) = D(ρ‖τ)`.

Main result: `dpi_fin : DPIPartialTrace (Fin d) β` for every `d` and `β`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CESC

open Matrix

/-! ### Unitary invariance of the relative entropy -/

section UnitaryInv

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma mlog_conj (u : unitary (Matrix n n ℂ)) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    mlog ((u : Matrix n n ℂ) * X * star (u : Matrix n n ℂ)) =
      (u : Matrix n n ℂ) * mlog X * star (u : Matrix n n ℂ) := by
  have hfun : ⇑(Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) =
      fun Z => (u : Matrix n n ℂ) * Z * star (u : Matrix n n ℂ) := by
    funext Z; exact Unitary.conjStarAlgAut_apply _ _
  have hcont : Continuous (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) := by
    rw [hfun]; exact (continuous_const.mul continuous_id).mul continuous_const
  have hsa : IsSelfAdjoint ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) X) := by
    rw [hfun]; exact hX.isSelfAdjoint.conjugate _
  have h := StarAlgHomClass.map_cfc (S := ℂ) (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u)
    Real.log X (contOn _ X) hcont hX.isSelfAdjoint hsa
  rw [hfun] at h
  exact h.symm

lemma relEnt_conj (u : unitary (Matrix n n ℂ)) {X Y : Matrix n n ℂ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    relEnt ((u : Matrix n n ℂ) * X * star (u : Matrix n n ℂ))
      ((u : Matrix n n ℂ) * Y * star (u : Matrix n n ℂ)) = relEnt X Y := by
  rw [relEnt, relEnt, mlog_conj u hX, mlog_conj u hY]
  have hu : star (u : Matrix n n ℂ) * (u : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self u
  have hc : ∀ Z : Matrix n n ℂ, star (u : Matrix n n ℂ) * ((u : Matrix n n ℂ) * Z) = Z :=
    fun Z => by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  have e : (u : Matrix n n ℂ) * X * star (u : Matrix n n ℂ) *
      ((u : Matrix n n ℂ) * mlog X * star (u : Matrix n n ℂ) -
        (u : Matrix n n ℂ) * mlog Y * star (u : Matrix n n ℂ)) =
      (u : Matrix n n ℂ) * (X * (mlog X - mlog Y)) * star (u : Matrix n n ℂ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hc]
  rw [e, trace_conj_unitary hu]

end UnitaryInv

/-! ### Relative entropy of `c · (1 ⊗ X)` -/

section LiftEnt

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma lift_mul (X Y : Matrix β β ℂ) : lift α X * lift α Y = lift α (X * Y) :=
  ((liftHom (α := α) (β := β)).map_mul X Y).symm

lemma trace_lift (Z : Matrix β β ℂ) : (lift α Z).trace = (Fintype.card α : ℂ) * Z.trace := by
  rw [lift, trace_kronecker, trace_one]

lemma relEnt_smul_lift {c : ℝ} (hc : 0 < c) {X Y : Matrix β β ℂ} (hX : X.PosDef)
    (hY : Y.PosDef) :
    relEnt (c • lift α X) (c • lift α Y) = c * Fintype.card α * relEnt X Y := by
  rw [relEnt, mlog_smul (lift_posDef hX) hc, mlog_smul (lift_posDef hY) hc,
    mlog_lift hX.isHermitian, mlog_lift hY.isHermitian, add_sub_add_left_eq_sub, ← lift_sub,
    Matrix.smul_mul, lift_mul, trace_smul, trace_lift, Complex.smul_re, relEnt]
  simp only [smul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero]
  ring

end LiftEnt

/-! ### The twirling family -/

section Twirl

variable {d : ℕ} [NeZero d] {β : Type*} [Fintype β] [DecidableEq β]

/-- `±1` from a Boolean. -/
def sgn (b : Bool) : ℂ := if b then 1 else -1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma star_sgn (b : Bool) : star (sgn b) = sgn b := by cases b <;> simp [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- `g_{m,s}|c⟩ = sgn(s c)|c + m⟩`, i.e. `g a c = sgn(s c)` iff `c = a - m`. -/
def gmat (m : Fin d) (s : Fin d → Bool) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a c => if c = a - m then sgn (s c) else 0

lemma gmat_star_mul (m : Fin d) (s : Fin d → Bool) : star (gmat m s) * gmat m s = 1 := by
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_eq_single (c + m)]
  · simp only [gmat, Matrix.of_apply, Matrix.star_apply, add_sub_cancel_right, if_true,
      star_sgn, Matrix.one_apply]
    by_cases h : c = c'
    · subst h; simp [sgn_mul_self]
    · simp [h, Ne.symm h]
  · intro a ha
    have : c ≠ a - m := fun h => ha (by rw [h, sub_add_cancel])
    simp [gmat, Matrix.star_apply, this]

lemma gmat_mul_star (m : Fin d) (s : Fin d → Bool) : gmat m s * star (gmat m s) = 1 := by
  ext a a'
  rw [Matrix.mul_apply, Fintype.sum_eq_single (a - m)]
  · simp only [gmat, Matrix.of_apply, Matrix.star_apply, if_true, Matrix.one_apply, sub_left_inj]
    by_cases h : a = a'
    · subst h; simp [star_sgn, sgn_mul_self]
    · simp [h, Ne.symm h]
  · intro c hc
    simp [gmat, hc]

/-- `G_{m,s} = g_{m,s} ⊗ 1_B`. -/
def Gmat (k : Fin d × (Fin d → Bool)) : Matrix (Fin d × β) (Fin d × β) ℂ :=
  gmat k.1 k.2 ⊗ₖ (1 : Matrix β β ℂ)

lemma Gmat_star_mul (k : Fin d × (Fin d → Bool)) :
    star (Gmat (β := β) k) * Gmat k = 1 := by
  rw [Gmat, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← star_eq_conjTranspose, gmat_star_mul, Matrix.one_mul,
    one_kronecker_one]

lemma Gmat_mul_star (k : Fin d × (Fin d → Bool)) :
    Gmat (β := β) k * star (Gmat k) = 1 := by
  rw [Gmat, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← star_eq_conjTranspose, gmat_mul_star, Matrix.one_mul,
    one_kronecker_one]

/-- `G` as an element of the unitary group. -/
def Gunit (k : Fin d × (Fin d → Bool)) : unitary (Matrix (Fin d × β) (Fin d × β) ℂ) :=
  ⟨Gmat k, Unitary.mem_iff.mpr ⟨Gmat_star_mul k, Gmat_mul_star k⟩⟩

lemma Gmat_mul_apply (k : Fin d × (Fin d → Bool)) (X : Matrix (Fin d × β) (Fin d × β) ℂ)
    (p q : Fin d × β) :
    (Gmat k * X : Matrix (Fin d × β) (Fin d × β) ℂ) p q =
      sgn (k.2 (p.1 - k.1)) * X (p.1 - k.1, p.2) q := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (p.1 - k.1, p.2)]
  · simp [Gmat, gmat, Matrix.kroneckerMap_apply]
  · intro t ht
    by_cases h1 : t.1 = p.1 - k.1
    · have h2 : t.2 ≠ p.2 := fun h2 => ht (Prod.ext h1 h2)
      simp [Gmat, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm h2)]
    · simp [Gmat, gmat, Matrix.kroneckerMap_apply, h1]

lemma mul_star_Gmat_apply (k : Fin d × (Fin d → Bool)) (X : Matrix (Fin d × β) (Fin d × β) ℂ)
    (p q : Fin d × β) :
    (X * star (Gmat k) : Matrix (Fin d × β) (Fin d × β) ℂ) p q =
      X p (q.1 - k.1, q.2) * sgn (k.2 (q.1 - k.1)) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (q.1 - k.1, q.2)]
  · simp [Gmat, gmat, Matrix.kroneckerMap_apply, Matrix.star_apply, star_sgn]
  · intro t ht
    by_cases h1 : t.1 = q.1 - k.1
    · have h2 : t.2 ≠ q.2 := fun h2 => ht (Prod.ext h1 h2)
      simp [Gmat, Matrix.kroneckerMap_apply, Matrix.star_apply, Matrix.one_apply_ne (Ne.symm h2)]
    · simp [Gmat, gmat, Matrix.kroneckerMap_apply, Matrix.star_apply, h1]

lemma twirl_apply (k : Fin d × (Fin d → Bool)) (M : Matrix (Fin d × β) (Fin d × β) ℂ)
    (p q : Fin d × β) :
    (Gmat k * M * star (Gmat k) : Matrix (Fin d × β) (Fin d × β) ℂ) p q =
      sgn (k.2 (p.1 - k.1)) * sgn (k.2 (q.1 - k.1)) * M (p.1 - k.1, p.2) (q.1 - k.1, q.2) := by
  rw [Matrix.mul_assoc, Gmat_mul_apply, mul_star_Gmat_apply]
  ring

omit [NeZero d] in
lemma sign_sum (x y : Fin d) :
    ∑ s : Fin d → Bool, sgn (s x) * sgn (s y) = if x = y then (2 : ℂ) ^ d else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sgn_mul_self, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · rw [if_neg hxy]
    set F : (Fin d → Bool) → ℂ := fun s => sgn (s x) * sgn (s y) with hF
    have hinv : Function.Involutive (fun s : Fin d → Bool => Function.update s x (!s x)) := by
      intro s; funext z
      by_cases hz : z = x
      · subst hz; simp
      · simp [Function.update_of_ne hz]
    have hneg : ∀ s, F (Function.update s x (!s x)) = -F s := by
      intro s
      simp only [hF, Function.update_self, Function.update_of_ne (Ne.symm hxy), sgn_not]
      ring
    have hsum : ∑ s, F s = ∑ s, F (Function.update s x (!s x)) :=
      (Fintype.sum_equiv hinv.toPerm _ _ (fun s => rfl)).symm
    simp only [hneg, Finset.sum_neg_distrib] at hsum
    have : (2 : ℂ) * ∑ s, F s = 0 := by rw [two_mul]; nth_rewrite 2 [hsum]; ring
    simpa using this

lemma twirl_sum (M : Matrix (Fin d × β) (Fin d × β) ℂ) :
    ∑ k : Fin d × (Fin d → Bool), Gmat k * M * star (Gmat k) =
      ((2 : ℝ) ^ d) • lift (Fin d) (ptA M) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, twirl_apply, Fintype.sum_prod_type]
  have hinner : ∀ m : Fin d, ∑ s : Fin d → Bool,
      sgn (s (a - m)) * sgn (s (a' - m)) * M (a - m, b) (a' - m, b') =
      (if a = a' then (2 : ℂ) ^ d else 0) * M (a - m, b) (a' - m, b') := by
    intro m
    rw [← Finset.sum_mul, sign_sum]
    simp only [sub_left_inj]
  simp only [hinner]
  rw [Matrix.smul_apply, lift_apply, ptA_apply]
  by_cases h : a = a'
  · subst h
    simp only [if_true, Matrix.one_apply_eq, one_mul, ← Finset.mul_sum]
    rw [show (∑ m : Fin d, M (a - m, b) (a - m, b')) = ∑ c : Fin d, M (c, b) (c, b') from
      Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun m => rfl)]
    simp [Complex.real_smul]
  · simp [h, Matrix.one_apply_ne h]

end Twirl

/-! ### Data processing under `Tr_A` -/

theorem dpi_fin (d : ℕ) (β : Type*) [Fintype β] [DecidableEq β] :
    DPIPartialTrace (Fin d) β := by
  intro ρ τ hρ hτ hρ1 _hτ1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exfalso
    have : ρ.trace = 0 := by simp [Matrix.trace]
    rw [this] at hρ1
    exact zero_ne_one hρ1
  have : NeZero d := ⟨hd.ne'⟩
  set K := Fin d × (Fin d → Bool)
  have hKcard : (Fintype.card K : ℝ) = d * 2 ^ d := by
    simp [K, Fintype.card_prod, Fintype.card_fun]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hKpos : (0 : ℝ) < Fintype.card K := by rw [hKcard]; positivity
  set p : K → ℝ := fun _ => 1 / (Fintype.card K : ℝ) with hp
  set X : K → Matrix (Fin d × β) (Fin d × β) ℂ := fun k => Gmat k * ρ * star (Gmat k)
  set Y : K → Matrix (Fin d × β) (Fin d × β) ℂ := fun k => Gmat k * τ * star (Gmat k)
  have hinj : ∀ k : K, Function.Injective (Gmat (β := β) k).vecMul := by
    intro k v w h
    have := congrArg (fun z => z ᵥ* star (Gmat (β := β) k)) h
    simpa [Matrix.vecMul_vecMul, Gmat_mul_star] using this
  have hXpd : ∀ k, (X k).PosDef := fun k => by
    have := hρ.mul_mul_conjTranspose_same (hinj k)
    rwa [← star_eq_conjTranspose] at this
  have hYpd : ∀ k, (Y k).PosDef := fun k => by
    have := hτ.mul_mul_conjTranspose_same (hinj k)
    rwa [← star_eq_conjTranspose] at this
  have hmix : ∀ Z : Matrix (Fin d × β) (Fin d × β) ℂ,
      ∑ k, p k • (Gmat k * Z * star (Gmat k)) = (1 / (d : ℝ)) • lift (Fin d) (ptA Z) := by
    intro Z
    rw [← Finset.smul_sum, twirl_sum, smul_smul, hKcard]
    congr 1
    field_simp
  have hXm : (∑ k, p k • X k).PosDef := by
    rw [hmix]; exact (lift_posDef (ptA_posDef hρ)).smul (by positivity)
  have hYm : (∑ k, p k • Y k).PosDef := by
    rw [hmix]; exact (lift_posDef (ptA_posDef hτ)).smul (by positivity)
  have hjc := relEnt_jointly_convex p (fun _ => by positivity) X Y hXpd hYpd hXm hYm
  have hconj : ∀ k, relEnt (X k) (Y k) = relEnt ρ τ := fun k =>
    relEnt_conj (Gunit k) hρ.isHermitian hτ.isHermitian
  simp only [hconj] at hjc
  rw [hmix, hmix, relEnt_smul_lift (by positivity) (ptA_posDef hρ) (ptA_posDef hτ),
    Fintype.card_fin, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hjc
  have h1 : (1 / (d : ℝ)) * d = 1 := by field_simp
  have h2 : (Fintype.card K : ℝ) * (1 / (Fintype.card K : ℝ)) = 1 := by field_simp
  rw [h1, one_mul, h2, one_mul] at hjc
  exact hjc

end CESC
