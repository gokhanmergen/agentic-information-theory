import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EntropyInterior

/-! Pulling a slice point toward the entropy barycenter gives rational lattice approximants
that still belong to the slice. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Finset

def gridDenominator (n k : ℕ) : ℕ := (k + 1) * entropySliceDimension n ^ 2

theorem slice_inward_grid {n : ℕ} (hn : 0 < n) (k : ℕ) (h : Vector n) (hh : h ∈ slice n) :
    ∃ g : Finset (Fin n) → ℕ, (∀ S, g S ≤ gridDenominator n k) ∧
      g ∅ = 0 ∧ g univ = gridDenominator n k ∧
      (fun S => (g S : ℝ) / gridDenominator n k) ∈ slice n ∧
      ‖(fun S => (g S : ℝ) / gridDenominator n k) - h‖ ≤ 2 / (k + 1 : ℕ) := by
  let d := entropySliceDimension n
  let D := gridDenominator n k
  let a : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  let b := entropyBarycenter n
  have hd : 0 < d := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne')
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hnk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hD : (0 : ℝ) < D := by
    simp only [D, gridDenominator, Nat.cast_mul, Nat.cast_pow, ← show d = entropySliceDimension n from rfl]
    positivity
  have ha : 0 < a := inv_pos.mpr hnk
  have hal : a ≤ 1 := by
    simp only [a, inv_le_one₀ hnk, Nat.one_le_cast]
    omega
  have hb : b ∈ slice n := entropyBarycenter_mem_slice hn
  let y : Vector n := (1 - a) • h + a • b
  have hy : y ∈ slice n :=
    convex_slice n hh hb (sub_nonneg.mpr hal) ha.le (sub_add_cancel _ _)
  let g : Finset (Fin n) → ℕ := fun S => ⌊(D : ℝ) * y S⌋.toNat
  have hgZ (S) : (g S : ℤ) = ⌊(D : ℝ) * y S⌋ := Int.toNat_of_nonneg
    (Int.floor_nonneg.mpr (mul_nonneg hD.le (slice_coord_bounds hy S).1))
  let x : Vector n := fun S => (g S : ℝ) / D
  have hxErr (S) : 0 ≤ y S - x S ∧ y S - x S ≤ (D : ℝ)⁻¹ := by
    have hg := hgZ S
    have hgR : (g S : ℝ) = (⌊(D : ℝ) * y S⌋ : ℤ) := by exact_mod_cast hg
    have hle := Int.floor_le ((D : ℝ) * y S)
    have hlt := Int.lt_floor_add_one ((D : ℝ) * y S)
    have hxs : x S * D = g S := div_mul_cancel₀ _ hD.ne'
    constructor
    · apply nonneg_of_mul_nonneg_left _ hD
      nlinarith only [hle, hgR, hxs]
    · rw [inv_eq_one_div, le_div_iff₀ hD]
      nlinarith only [hlt, hgR, hxs]
  have hgB (S) : g S ≤ D := by
    have hle : (g S : ℝ) ≤ D := by
      calc
        (g S : ℝ) = x S * D := (div_mul_cancel₀ _ hD.ne').symm
        _ ≤ 1 * D := mul_le_mul_of_nonneg_right
          ((sub_nonneg.mp (hxErr S).1).trans (slice_coord_bounds hy S).2) hD.le
        _ = D := one_mul _
    exact_mod_cast hle
  have hy₀ : y ∅ = 0 := (InfoTheory.Known.almostEntropic_isPolymatroid hy.1).1
  have hx₀ : x ∅ = 0 := by simp [x, g, hy₀]
  have hx₁ : x univ = 1 := by simp [x, g, hy.2, hD.ne']
  have hg₀ : g ∅ = 0 := by simp [g, hy₀]
  have hg₁ : g univ = D := by simp [g, hy.2]
  have hxy : ‖x - y‖ ≤ (D : ℝ)⁻¹ := by
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hD.le)).2
    intro S
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp (hxErr S).1))]
    linarith [(hxErr S).2]
  have hid : a⁻¹ * (D : ℝ)⁻¹ = (d : ℝ)⁻¹ ^ 2 := by
    have e : (D : ℝ) = (k + 1 : ℕ) * (d : ℝ) ^ 2 := by
      simp [D, gridDenominator, d]
    rw [e]
    dsimp [a]
    field_simp [hnk.ne', hd'.ne']
  let z : Vector n := b + a⁻¹ • (x - y)
  have hz₀ : z ∅ = 0 := by
    simp [z, hx₀, hy₀, (InfoTheory.Known.almostEntropic_isPolymatroid hb.1).1]
  have hz₁ : z univ = 1 := by simp [z, hx₁, hy.2, hb.2]
  have hz : z ∈ slice n := by
    apply entropyBarycenter_closedBall hn z hz₀ hz₁
    have he : z - b = a⁻¹ • (x - y) := add_sub_cancel_left _ _
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ← hid]
    exact mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr ha.le)
  have hx : x ∈ slice n := by
    have he : (1 - a) • h + a • z = x := by
      rw [show z = b + a⁻¹ • (x - y) from rfl, smul_add, ← smul_assoc, smul_eq_mul,
        mul_inv_cancel₀ ha.ne', one_smul, ← add_assoc]
      change y + (x - y) = x
      abel
    rw [← he]
    exact convex_slice n hh hz (sub_nonneg.mpr hal) ha.le (sub_add_cancel _ _)
  refine ⟨g, hgB, hg₀, hg₁, hx, ?_⟩
  have hbh : ‖b - h‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro S
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    obtain ⟨hb₀, hb₁⟩ := slice_coord_bounds hb S
    obtain ⟨hh₀, hh₁⟩ := slice_coord_bounds hh S
    constructor <;> linarith
  have hyh : ‖y - h‖ ≤ a := by
    have he : y - h = a • (b - h) := by
      ext S
      simp [y, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le hbh
  have had : (D : ℝ)⁻¹ ≤ a := by
    apply inv_anti₀ hnk
    have he : (D : ℝ) = ((k + 1 : ℕ) : ℝ) * (d : ℝ) ^ 2 := by simp [D, gridDenominator, d]
    rw [he]
    have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    exact le_mul_of_one_le_right hnk.le (by nlinarith)
  change ‖x - h‖ ≤ _
  have htri := dist_triangle x y h
  simp only [dist_eq_norm] at htri
  refine htri.trans ?_
  calc
    ‖x - y‖ + ‖y - h‖ ≤ a + a := add_le_add (hxy.trans had) hyh
    _ = 2 / (k + 1 : ℕ) := by ring

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for axiomName in ← Lean.collectAxioms
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.slice_inward_grid do
    unless allowed.contains axiomName do
      throwError "Non-standard axiom {axiomName} in slice_inward_grid"
