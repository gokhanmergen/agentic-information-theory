import InfoTheory.PaperProofs.GraphEntropySubadditivityDisproofSupport.Rates
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.Powers
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! # Exact Fourier rank of the circulant fitting matrix -/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
open InfoTheory.Solutions.GraphEntropySubadditivitySupport
open scoped BigOperators

namespace InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof

variable {L : Type*} [Field L]

/-- A matrix indexed by the difference of two vertices. -/
def circulant (f : Alphabet → L) : Matrix Alphabet Alphabet L :=
  Matrix.of fun x y => f (x - y)

private def χ (ζ : L) (u x : Alphabet) : L := ζ ^ (phase u x).val

private theorem pow_val_add {ζ : L} (hζ : IsPrimitiveRoot ζ 5) (a b : Pentagon) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  simpa only [← hζ.eq_orderOf] using pow_mod_orderOf ζ (a.val + b.val)

private theorem chi_add {ζ : L} (hζ : IsPrimitiveRoot ζ 5) (u x y : Alphabet) :
    χ ζ u (x + y) = χ ζ u x * χ ζ u y := by
  have h : phase u (x + y) = phase u x + phase u y := by
    simp [phase, mul_add]
    ring
  exact (congrArg (fun v : Pentagon => ζ ^ v.val) h).trans
    (pow_val_add hζ _ _)

private theorem chi_sub_frequency {ζ : L} (hζ : IsPrimitiveRoot ζ 5) (u v x : Alphabet) :
    χ ζ (u - v) x = χ ζ u x * χ ζ v (-x) := by
  have h : phase (u - v) x = phase u x + phase v (-x) := by
    simp [phase, sub_mul]
    ring
  exact (congrArg (fun w : Pentagon => ζ ^ w.val) h).trans
    (pow_val_add hζ _ _)

private theorem phase_zero_iff (u : Alphabet) : (∀ x, phase u x = 0) ↔ u = 0 := by
  constructor
  · intro h
    have h₁ := h (1, 0, 0)
    have h₂ := h (0, 1, 0)
    have h₃ := h (0, 0, 1)
    simp [phase] at h₁ h₂ h₃
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  · rintro rfl x
    simp [phase]

private theorem chi_sum {ζ : L} (hζ : IsPrimitiveRoot ζ 5) (u : Alphabet) :
    ∑ x, χ ζ u x = if u = 0 then 125 else 0 := by
  classical
  let ψ : AddChar Alphabet L :=
    ⟨χ ζ u, by simp [χ, phase], chi_add hζ u⟩
  have hψ : ψ = 0 ↔ u = 0 := by
    rw [← phase_zero_iff]
    constructor
    · intro h x
      have hval : ζ ^ (phase u x).val = ζ ^ 0 := by
        change ψ x = _
        simp [h]
      exact ZMod.val_injective 5 (hζ.pow_inj (ZMod.val_lt _) (by decide) hval)
    · intro h
      ext x
      change ζ ^ (phase u x).val = 1
      simp [h]
  change ∑ x, ψ x = _
  rw [AddChar.sum_eq_ite, card_alphabet]
  simp only [hψ, Nat.cast_ofNat]

private noncomputable def eigenvalue (ζ : L) (f : Alphabet → L) (u : Alphabet) : L :=
  ∑ x, f x * χ ζ u (-x)

private theorem circulant_rank {ζ : L} (hζ : IsPrimitiveRoot ζ 5) [NeZero (5 : L)]
    (f : Alphabet → L) :
    (circulant f).rank = Nat.card {u // eigenvalue ζ f u ≠ 0} := by
  classical
  let C : Matrix Alphabet Alphabet L := Matrix.of fun x u => χ ζ u x
  let D : Matrix Alphabet Alphabet L := Matrix.of fun u x => χ ζ u (-x)
  have hDC : D * C = Matrix.diagonal (fun _ => (125 : L)) := by
    ext u v
    change (∑ x, χ ζ u (-x) * χ ζ v x) = _
    simp_rw [mul_comm (χ ζ u _), ← chi_sub_frequency hζ]
    rw [chi_sum hζ]
    by_cases h : u = v
    · subst v
      simp
    · simp [h, Ne.symm h, sub_eq_zero]
  have h125 : (125 : L) ≠ 0 := by
    rw [show (125 : L) = 5 ^ 3 by norm_num]
    exact pow_ne_zero _ (NeZero.ne _)
  have hC : C.det ≠ 0 := by
    have hd := congrArg Matrix.det hDC
    rw [Matrix.det_mul, Matrix.det_diagonal] at hd
    exact (mul_ne_zero_iff.mp (hd.symm ▸ Finset.prod_ne_zero_iff.mpr (fun _ _ => h125))).2
  have hdiag : circulant f * C = C * Matrix.diagonal (eigenvalue ζ f) := by
    ext x u
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    change (∑ y, f (x - y) * χ ζ u y) = χ ζ u x * eigenvalue ζ f u
    unfold eigenvalue
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
    change f (x - y) * χ ζ u y = χ ζ u x * (f (x - y) * χ ζ u (-(x - y)))
    rw [mul_left_comm, ← chi_add hζ, show x + -(x - y) = y by abel]
  calc
    (circulant f).rank = (circulant f * C).rank :=
      (Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hC).symm
    _ = (C * Matrix.diagonal (eigenvalue ζ f)).rank := congrArg Matrix.rank hdiag
    _ = (Matrix.diagonal (eigenvalue ζ f)).rank :=
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hC
    _ = _ := by rw [Matrix.rank_diagonal, Nat.card_eq_fintype_card]

private theorem kernel_eigenvalue {ζ : L} (hζ : IsPrimitiveRoot ζ 5) (u : Alphabet) :
    eigenvalue ζ (kernel ζ) u = ∑ k, if freq k = u then 125 * coefficient ζ k else 0 := by
  classical
  unfold eigenvalue kernel character
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_assoc]
  change (∑ x, coefficient ζ k * (χ ζ (freq k) x * χ ζ u (-x))) = _
  simp_rw [← chi_sub_frequency hζ]
  rw [← Finset.mul_sum, chi_sum hζ]
  by_cases h : freq k = u <;> simp [h, sub_eq_zero, mul_comm]

private theorem coefficient_ne_zero [CharP L 2] {ζ : L} (hζ : IsPrimitiveRoot ζ 5)
    (k : Fin 11) : coefficient ζ k ≠ 0 := by
  unfold coefficient
  split_ifs
  · exact one_ne_zero
  · intro h
    have htwo : (2 : L) = 0 := CharP.cast_eq_zero L 2
    have hp : ζ ^ 2 = ζ ^ 3 := by linear_combination htwo * ζ ^ 2 - h
    exact (by decide : (2 : ℕ) ≠ 3) (hζ.pow_inj (by decide) (by decide) hp)

theorem kernel_circulant_fits [CharP L 2] {ζ : L} (hζ : IsPrimitiveRoot ζ 5) :
    MatrixFits cube (circulant (kernel ζ)) := by
  constructor
  · intro x
    change kernel ζ (x - x) ≠ 0
    rw [sub_self, kernel_fits hζ _ (cube.irrefl (v := 0)), ite_eq_left rfl]
    exact one_ne_zero
  · intro x y hne hna
    exact (kernel_fits hζ _ (hna ∘ (cube_sub_iff x y).mp)).trans
      (ite_eq_right (sub_ne_zero.mpr hne))

/-- The specific fitting matrix has rank exactly eleven over any
characteristic-two field containing a primitive fifth root. -/
theorem kernel_circulant_rank [CharP L 2] {ζ : L} (hζ : IsPrimitiveRoot ζ 5) :
    (circulant (kernel ζ)).rank = 11 := by
  classical
  have h125 : (125 : L) ≠ 0 := by
    rw [← Nat.cast_ofNat]
    exact fun h => (by decide : ¬ 2 ∣ 125) ((CharP.cast_eq_zero_iff L 2 125).1 h)
  let : NeZero (5 : L) := ⟨fun h => h125 (by rw [show (125 : L) = 5 ^ 3 by norm_num, h]; simp)⟩
  have hf : Function.Injective freq := by decide
  have hk (u : Alphabet) : eigenvalue ζ (kernel ζ) u ≠ 0 ↔ u ∈ Set.range freq := by
    rw [kernel_eigenvalue hζ]
    by_cases hu : u ∈ Set.range freq
    · obtain ⟨k, rfl⟩ := hu
      simp only [hf.eq_iff]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      simp [h125, coefficient_ne_zero hζ]
    · have hn (k : Fin 11) : freq k ≠ u := fun he => hu ⟨k, he⟩
      simp [hn, hu]
  rw [circulant_rank hζ]
  simpa using Nat.card_congr ((Equiv.subtypeEquivRight hk).trans
    (Equiv.ofInjective freq hf).symm)

private theorem exists_primitive_fifth_F16 : ∃ ζ : GaloisField 2 4, IsPrimitiveRoot ζ 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : 5 ∣ Nat.card (GaloisField 2 4)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 4 (by decide : (4 : ℕ) ≠ 0)]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 5 hc
  refine ⟨(u : GaloisField 2 4), ?_⟩
  rw [← orderOf_units] at hu
  exact hu ▸ IsPrimitiveRoot.orderOf (u : GaloisField 2 4)

/-- A circulant fitting matrix over the field of sixteen elements has rank eleven. -/
theorem F16_fitting_rank_eleven :
    ∃ f : Alphabet → GaloisField 2 4,
      MatrixFits cube (circulant f) ∧ (circulant f).rank = 11 := by
  obtain ⟨ζ, hζ⟩ := exists_primitive_fifth_F16
  exact ⟨kernel ζ, kernel_circulant_fits hζ, kernel_circulant_rank hζ⟩


private def scale (a : Pentagon) (u : Alphabet) : Alphabet :=
  (a * u.1, a * u.2.1, a * u.2.2)

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def pivot (u : Alphabet) : Pentagon :=
  if u.1 ≠ 0 then u.1 else if u.2.1 ≠ 0 then u.2.1 else u.2.2

private def direction (u : Alphabet) : Alphabet := scale (pivot u)⁻¹ u

private theorem pivot_ne_zero {u : Alphabet} (hu : u ≠ 0) : pivot u ≠ 0 := by
  unfold pivot
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂
  · exact fun h₃ => hu (Prod.ext (not_not.mp h₁) (Prod.ext (not_not.mp h₂) h₃))

private theorem scale_scale (a b : Pentagon) (u : Alphabet) :
    scale a (scale b u) = scale (a * b) u := by simp [scale, mul_assoc]

private theorem scale_injective (u : Alphabet) (hu : u ≠ 0) :
    Function.Injective (fun a : Pentagon => scale a u) := by
  intro a b h
  by_cases h₁ : u.1 = 0
  · by_cases h₂ : u.2.1 = 0
    · have h₃ : u.2.2 ≠ 0 := fun h₃ => hu (Prod.ext h₁ (Prod.ext h₂ h₃))
      exact mul_right_cancel₀ h₃ (congrArg (fun v : Alphabet => v.2.2) h)
    · exact mul_right_cancel₀ h₂ (congrArg (fun v : Alphabet => v.2.1) h)
  · exact mul_right_cancel₀ h₁ (congrArg Prod.fst h)

private theorem scale_ne_zero (a : Pentagon) (u : Alphabet) (ha : a ≠ 0) (hu : u ≠ 0) :
    scale a u ≠ 0 := by
  intro h
  apply ha (scale_injective u hu _)
  simpa [scale] using h

private theorem direction_scale (a : Pentagon) (u : Alphabet) (ha : a ≠ 0) :
    direction (scale a u) = direction u := by
  have hp : pivot (scale a u) = a * pivot u := by
    by_cases h₁ : u.1 = 0 <;> by_cases h₂ : u.2.1 = 0 <;>
      simp [pivot, scale, mul_eq_zero, ha, h₁, h₂]
  unfold direction
  rw [hp, scale_scale, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha, mul_one]

private theorem direction_normal_form (u : Alphabet) (hu : u ≠ 0) :
    direction u ≠ 0 ∧ ∃ a : Pentagon, a ≠ 0 ∧ scale a (direction u) = u := by
  have hp := pivot_ne_zero hu
  refine ⟨scale_ne_zero _ _ (inv_ne_zero hp) hu, pivot u, hp, ?_⟩
  rw [direction, scale_scale, mul_inv_cancel₀ hp]
  simp [scale]

private theorem phase_scale (a : Pentagon) (u x : Alphabet) :
    phase (scale a u) x = a * phase u x := by
  simp only [phase, scale]
  ring

private theorem chi_scale {ζ : L} (hζ : IsPrimitiveRoot ζ 5) (a : Pentagon) (u x : Alphabet) :
    χ ζ (scale a u) x = (ζ ^ a.val) ^ (phase u x).val := by
  rw [χ, phase_scale, ZMod.val_mul, ← pow_mul]
  simpa only [← hζ.eq_orderOf] using
    pow_mod_orderOf ζ (a.val * (phase u x).val)

private theorem count_nonzero_orbits (s : Finset Alphabet) (hzero : 0 ∉ s)
    (hs : ∀ a u, a ≠ 0 → (scale a u ∈ s ↔ u ∈ s)) :
    ∃ n : ℕ, s.card = 4 * n := by
  classical
  let D := s.image direction
  let scalars := (Finset.univ : Finset Pentagon).erase 0
  have hcard : scalars.card = 4 := by decide
  refine ⟨D.card, ?_⟩
  have hf (v : Alphabet) (hv : v ∈ D) :
      s.filter (fun u => direction u = v) = scalars.image (fun a => scale a v) := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hw0 : w ≠ 0 := fun h => hzero (h ▸ hw)
    obtain ⟨hd, a, ha, haw⟩ := direction_normal_form w hw0
    have hds : direction w ∈ s := (hs a _ ha).1 (by rwa [haw])
    have hdd : direction (direction w) = direction w :=
      (direction_scale a (direction w) ha).symm.trans (congrArg direction haw)
    ext u
    constructor
    · intro hu
      obtain ⟨hus, hud⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, b, hb, hbu⟩ := direction_normal_form u (fun h => hzero (h ▸ hus))
      exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩,
        by rw [← hud, hbu]⟩
    · intro hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      have hb0 := (Finset.mem_erase.mp hb).1
      exact Finset.mem_filter.mpr ⟨(hs b _ hb0).2 hds,
        (direction_scale b _ hb0).trans hdd⟩
  calc
    s.card = ∑ v ∈ D, (s.filter (fun u => direction u = v)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hw => Finset.mem_image_of_mem _ hw)
    _ = ∑ _v ∈ D, 4 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [hf v hv]
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.card_image_of_injective _ (scale_injective _
        (direction_normal_form w (fun h => hzero (h ▸ hw))).1)).trans hcard
    _ = 4 * D.card := by simp [mul_comm]

private theorem rank_map {K L I : Type*} [Field K] [Field L] [Fintype I]
    [DecidableEq I] (f : K →+* L) (M : Matrix I I K) : (M.map f).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := M.exists_rank_normal_form
  let d : Fin M.rank ⊕ Fin (Fintype.card I - M.rank) → L := Sum.elim (fun _ => 1) (fun _ => 0)
  have hd : (Matrix.diagonal d).rank = M.rank := by
    rw [Matrix.rank_diagonal]
    let E : {i // d i ≠ 0} ≃ Fin M.rank :=
      ⟨fun i => match i with
        | ⟨.inl j, _⟩ => j
        | ⟨.inr j, hj⟩ => (hj rfl).elim,
        fun j => ⟨.inl j, one_ne_zero⟩,
        by rintro ⟨j | j, hj⟩; exacts [rfl, (hj rfl).elim], fun _ => rfl⟩
    simpa using Fintype.card_congr E
  have he : V.map f * M.map f * U.map f = (Matrix.diagonal d).submatrix e e := by
    have hm := congrArg f.mapMatrix h
    rw [map_mul, map_mul] at hm
    simp only [RingHom.mapMatrix_apply] at hm
    rw [hm]
    ext i j
    rcases ei : e i with a | a <;> rcases ej : e j with b | b <;>
      simp [d, ei, ej, Matrix.diagonal_apply, Matrix.one_apply]
  have hV' := (Matrix.isUnit_iff_isUnit_det _).mp (hV.map f.mapMatrix)
  have hU' := (Matrix.isUnit_iff_isUnit_det _).mp (hU.map f.mapMatrix)
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det (V.map f) _ hV',
    ← Matrix.rank_mul_eq_left_of_isUnit_det (U.map f) _ hU',
    he, Matrix.rank_submatrix _ e e, hd]

open Polynomial in
private theorem fifth_ne_zero_of_irreducible (K : Type*) [Field K]
    (hirr : Irreducible (cyclotomic 5 K)) : (5 : K) ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine fun h => hirr.not_isRoot_of_natDegree_ne_one ?_ (x := 1) ?_
  · simp [natDegree_cyclotomic]; decide
  · change (cyclotomic 5 K).eval 1 = 0
    simpa only [eval_one_cyclotomic_prime, Nat.cast_ofNat] using h

private theorem eigenvalue_scale_ne_zero {K : Type*} [Field K]
    [NeZero (5 : K)] [NeZero (5 : AlgebraicClosure K)] {ζ : AlgebraicClosure K}
    (hζ : IsPrimitiveRoot ζ 5) (hirr : Irreducible (Polynomial.cyclotomic 5 K))
    (f : Alphabet → K) (a : Pentagon) (ha : a ≠ 0) (u : Alphabet) :
    eigenvalue ζ (algebraMap K (AlgebraicClosure K) ∘ f) (scale a u) ≠ 0 ↔
    eigenvalue ζ (algebraMap K (AlgebraicClosure K) ∘ f) u ≠ 0 := by
  have hcop : a.val.Coprime 5 := by
    have h : ∀ b : Pentagon, b ≠ 0 → b.val.Coprime 5 := by decide
    exact h a ha
  have hmin := hζ.minpoly_eq_cyclotomic_of_irreducible (K := K) hirr
  have hmin' := (hζ.pow_of_coprime _ hcop).minpoly_eq_cyclotomic_of_irreducible (K := K) hirr
  have hconj : IsConjRoot K (ζ ^ a.val) ζ := hmin'.symm.trans hmin
  obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
  have hmap :
      σ (eigenvalue ζ (algebraMap K (AlgebraicClosure K) ∘ f) u) =
        eigenvalue ζ (algebraMap K (AlgebraicClosure K) ∘ f) (scale a u) := by
    unfold eigenvalue
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul, chi_scale hζ]
    simp [χ, hσ]
  rw [← hmap]
  exact not_congr ⟨fun h => σ.injective (h.trans (map_zero σ).symm),
    fun h => by rw [h, map_zero]⟩

/-- If the fifth cyclotomic polynomial is irreducible, the Fourier support of
a circulant decomposes into punctured lines of size four and possibly zero. -/
theorem circulant_rank_mod_four {K : Type*} [Field K]
    (hirr : Irreducible (Polynomial.cyclotomic 5 K)) (f : Alphabet → K) :
    (circulant f).rank % 4 = 0 ∨ (circulant f).rank % 4 = 1 := by
  classical
  let : NeZero (5 : K) := ⟨fifth_ne_zero_of_irreducible K hirr⟩
  let : NeZero (5 : AlgebraicClosure K) :=
    ⟨fun h => (NeZero.ne (5 : K)) ((algebraMap K (AlgebraicClosure K)).injective
      (by rwa [map_ofNat, map_zero]))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) 5
  let τ := eigenvalue ζ (algebraMap K (AlgebraicClosure K) ∘ f)
  let S : Finset Alphabet := Finset.univ.filter fun u => τ u ≠ 0
  have hS (u : Alphabet) : u ∈ S ↔ τ u ≠ 0 := by simp [S]
  have hr : (circulant f).rank = S.card := by
    rw [← rank_map (algebraMap K (AlgebraicClosure K)) (circulant f)]
    change (circulant (algebraMap K (AlgebraicClosure K) ∘ f)).rank = _
    rw [circulant_rank hζ]
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun u => (hS u).symm)
  have hinv (a u) (ha : a ≠ 0) : scale a u ∈ S ↔ u ∈ S :=
    (hS _).trans ((eigenvalue_scale_ne_zero hζ hirr f a ha u).trans (hS _).symm)
  obtain ⟨n, hn⟩ := count_nonzero_orbits (S.erase 0) (Finset.notMem_erase _ _) (by
    intro a u ha
    by_cases hu : u = 0
    · subst u
      simp [scale]
    · simp [Finset.mem_erase, hu, scale_ne_zero a u ha hu, hinv a u ha])
  by_cases h0 : 0 ∈ S
  · right
    have hn' := Finset.card_erase_add_one h0
    omega
  · left
    rw [Finset.erase_eq_of_notMem h0] at hn
    omega

private theorem indepNumber_le_minrank {V K : Type*} [Fintype V] [Field K]
    (J : SimpleGraph V) : indepNumber J ≤ haemersMinrank K J := by
  classical
  obtain ⟨M, hm, hr⟩ := HaemersQuantumFunctionalBarrier.matrixFits_minrank (F := K) J
  rw [← hr]
  obtain ⟨S, hS, hcard⟩ := exists_indepSet_card_eq_indepNumber J
  let d : S → K := fun u => M u u
  have hd : M.submatrix (fun u : S => (u : V)) (fun u : S => (u : V)) =
      Matrix.diagonal d := by
    ext u v
    by_cases h : u = v
    · subst v
      simp [d]
    · simp [h, hm.2 _ _ (Subtype.val_injective.ne h)
        (hS _ u.2 _ v.2)]
  have hD : (Matrix.diagonal d).rank = S.card := by
    rw [Matrix.rank_diagonal, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun u => hm.1 u))
  rw [← hcard, ← hD, ← hd]
  exact M.rank_submatrix_le _ _

private theorem haemers_capacity_le {V K : Type*} [Fintype V] [Field K]
    (J : SimpleGraph V) :
    shannonCapacity J ≤ haemersMinrank K J := by
  apply (capacity_le_iff_power_bound J (Nat.cast_nonneg _)).2
  intro t ht
  have h₁ : haemersMinrank K (strongPower J 1) = haemersMinrank K J :=
    HaemersQuantumFunctionalBarrier.minrank_reindex_eq (F := K)
      (G := strongPower J 1) (H := J) (Equiv.funUnique (Fin 1) V) (by
        intro x y
        change J.Adj (x 0) (y 0) ↔ _
        constructor
        · exact fun h => ⟨fun he => h.ne (congrFun he 0),
            fun i => by simpa only [Fin.fin_one_eq_zero i] using Or.inr h⟩
        · intro h
          exact (h.2 0).resolve_left (fun he => h.1 (funext fun i => by
            simpa only [Fin.fin_one_eq_zero i] using he)))
  have hpow (n : ℕ) (hn : 0 < n) :
      haemersMinrank K (strongPower J n) ≤ haemersMinrank K J ^ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · subst n
        change haemersMinrank K (strongPower J 1) ≤ haemersMinrank K J ^ 1
        rw [pow_one, h₁]
      · rw [pow_succ]
        exact (HaemersQuantumFunctionalBarrier.minrank_strongPower_add_le (F := K) J n 1).trans
          (Nat.mul_le_mul (ih (Nat.pos_of_ne_zero h)) h₁.le)
  exact_mod_cast (indepNumber_le_minrank (K := K) (strongPower J t)).trans (hpow t ht)

/-- A circulant fitting matrix over a field with irreducible fifth cyclotomic
polynomial has rank at least twelve. -/
theorem circulant_fitting_rank_ge_twelve {K : Type*} [Field K]
    (hirr : Irreducible (Polynomial.cyclotomic 5 K)) (f : Alphabet → K)
    (hfit : MatrixFits cube (circulant f)) : 12 ≤ (circulant f).rank := by
  have h10 : (10 : ℝ) ≤ ((circulant f).rank : ℝ) :=
    cube_capacity_ge.trans ((haemers_capacity_le (K := K) cube).trans
      (Nat.cast_le.mpr (HaemersQuantumFunctionalBarrier.minrank_le_matrixRank hfit)))
  have h10' : 10 ≤ (circulant f).rank := by exact_mod_cast h10
  rcases circulant_rank_mod_four hirr f with h | h <;> omega

end InfoTheory.PaperProofs.GraphEntropySubadditivityDisproof
