import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.FavorableEnds
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.TransitionDeficit
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.WindowSelection
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Uniform extensions at any fixed gap under the favorable-end condition. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

private theorem cube_le_twoPow {t : ℕ} (ht : 10 ≤ t) : t ^ 3 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have hnR : (10 : ℚ) ≤ n := by exact_mod_cast hn
    have hstep : ((n : ℚ) + 1) ^ 3 ≤ (5 / 4 * (n : ℚ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at hstep
    have ht : ((n : ℚ) + 1) ^ 3 ≤ 2 * (n : ℚ) ^ 3 := hstep.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have ht' : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by exact_mod_cast ht
    calc
      _ ≤ 2 * n ^ 3 := ht'
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = _ := Nat.mul_comm _ _

private theorem exists_small_window_loss (q d : ℕ) (hq : 2 ≤ q) {γ : ℚ} (hγ : 0 < γ) :
    ∃ h l : ℕ, 1 ≤ l ∧ d + l ≤ h ∧
      (h : ℚ) / (q : ℚ) ^ l + ((d + l - 1 : ℕ) : ℚ) / h ≤ γ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((3 : ℚ) / γ)
  let t := n + d + 10
  let h := q ^ t
  let l := 2 * t
  have ht : 10 ≤ t := by dsimp [t]; omega
  have hdt : d ≤ t := by dsimp [t]; omega
  have hCube : t ^ 3 ≤ h := (cube_le_twoPow ht).trans (Nat.pow_le_pow_left hq _)
  have hLen : d + l ≤ h := by
    have hSq : 3 ≤ t ^ 2 := (show 3 ≤ (10 : ℕ) ^ 2 by decide).trans (Nat.pow_le_pow_left ht _)
    calc
      d + l ≤ t * 3 := by dsimp [l]; omega
      _ ≤ t * t ^ 2 := Nat.mul_le_mul_left _ hSq
      _ = t ^ 3 := (pow_succ' t 2).symm
      _ ≤ h := hCube
  refine ⟨h, l, by dsimp [l]; omega, hLen, ?_⟩
  have hq' : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hh : (0 : ℚ) < h := by
    dsimp [h]
    push_cast
    positivity
  have hloss : (h : ℚ) / (q : ℚ) ^ l = 1 / (h : ℚ) := by
    have hc : (h : ℚ) = (q : ℚ) ^ t := by dsimp only [h]; push_cast; rfl
    rw [hc, show l = t + t by dsimp [l]; omega, pow_add (q : ℚ) t t,
      div_mul_eq_div_div, div_self (pow_ne_zero _ hq'.ne')]
  rw [hloss, ← add_div, div_le_iff₀ hh]
  have hnt : (n : ℚ) ≤ t := by exact_mod_cast (show n ≤ t by dsimp [t]; omega)
  have hγt := (div_le_iff₀ hγ).mp (hn.le.trans hnt)
  have htc : (10 : ℚ) ≤ t := by exact_mod_cast ht
  have hSq : (t : ℚ) ≤ (t : ℚ) ^ 2 := by nlinarith
  have hγt' : 3 ≤ (t : ℚ) ^ 2 * γ := hγt.trans (mul_le_mul_of_nonneg_right hSq hγ.le)
  have hγt'' : 3 * (t : ℚ) ≤ (t : ℚ) ^ 3 * γ := by
    have hc := mul_le_mul_of_nonneg_left hγt' (show 0 ≤ (t : ℚ) by positivity)
    nlinarith only [hc]
  have hCq : (t : ℚ) ^ 3 ≤ h := by exact_mod_cast hCube
  have hnum : 1 + ((d + l - 1 : ℕ) : ℚ) ≤ 3 * (t : ℚ) := by
    exact_mod_cast (show 1 + (d + l - 1) ≤ 3 * t by dsimp [l]; omega)
  have hγH : (t : ℚ) ^ 3 * γ ≤ γ * h := by
    rw [mul_comm γ (h : ℚ)]
    exact mul_le_mul_of_nonneg_right hCq hγ.le
  exact hnum.trans (hγt''.trans hγH)

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- At a fixed alphabet size, old maximum length and gap, the half-Kraft favorable-end
construction has a uniform lower threshold on the first new length. -/
theorem extendsBy_fixedGap_of_windowTests {m d : ℕ} (hq : 2 ≤ Fintype.card α)
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hTests : ∀ h l : ℕ, 1 ≤ l → d + l ≤ h → ∀ t : ℚ, 0 < t → t ≤ 1 →
      ∃ T : Finset (Word α h), t ≤ density T ∧
        density T ≤ t + (h : ℚ) / (Fintype.card α : ℚ) ^ l ∧
        density T - density (jointWindowTests d T) ≤ ((d + l - 1 : ℕ) : ℚ) / h) :
    ∃ k₀ : ℕ, ∀ C : List (List α), IsBifix C → (∀ w ∈ C, w.length ≤ m) →
      kraft C = 1 / 2 →
      (∃ x ∈ allowedLeft C m, ∃ y ∈ allowedRight C m,
        (allowedPrepends d (allowedLeft C m) x).card +
          (allowedAppends d (allowedRight C m) y).card ≤ Fintype.card α ^ d) →
      ∀ k ≥ k₀, ∀ r s : ℕ, kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
        (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4 →
        ExtendsBy C k (k + d) r s := by
  classical
  let q : ℚ := Fintype.card α
  let j := m ⌈/⌉ d
  let g : ℚ := (q ^ m)⁻¹ * (q ^ m)⁻¹
  have hj : 0 < j := by
    have hh : m ≤ d * j := by simpa only [j, smul_eq_mul] using le_smul_ceilDiv (b := m) (show 0 < d by omega)
    by_contra! h
    have h' : j = 0 := by omega
    simp [h'] at hh
    omega
  have hq' : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hg : 0 < g := by dsimp [g]; positivity
  obtain ⟨h, l, hl, hdl, hsmall⟩ :=
    exists_small_window_loss (Fintype.card α) d hq
      (show 0 < g / (j : ℚ) ^ 2 by positivity)
  refine ⟨2 * m + 2 * d + h, ?_⟩
  intro C hC hCm hHalf hEnds k hk r s hK
  let A := allowedLeft C m
  let B := allowedRight C m
  let a : ℚ := r / q ^ k
  let Δ := (1 / 2 - density (transitionPair d A)) * (1 / 2 - density (transitionPair d B))
  let ε₀ : ℚ := h / q ^ l
  let ε₁ : ℚ := (d + l - 1 : ℕ) / (h : ℚ)
  have hA : density A = 1 / 2 := by rw [density_allowedLeft hC hCm, hHalf]; norm_num
  have hB : density B = 1 / 2 := by rw [density_allowedRight hC hCm, hHalf]; norm_num
  obtain ⟨x, hx, y, hy, hfav⟩ := hEnds
  by_cases haSmall : a ≤ g
  · have hdens : density (endBlocks (by omega : m ≤ k) (by omega : m ≤ k) {x} {y}) = g := by
      rw [density_endBlocks (by omega)]
      simp [density, g, q, one_div]
    have hr := card_le_of_le_density (show a ≤ density
      (endBlocks (by omega : m ≤ k) (by omega : m ≤ k) {x} {y}) from by rw [hdens]; exact haSmall)
    exact extendsBy_of_favorableEnds hC hCm (by omega) (by omega) (by omega) {x} {y}
      (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
      (fun _ hx' _ hy' => by rw [mem_singleton.mp hx', mem_singleton.mp hy']; exact hfav) hr hK
  have haBig : g < a := lt_of_not_ge haSmall
  have hpos : 0 < a := hg.trans haBig
  have haFit : a / (1 / 2 : ℚ) ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num), one_mul]
    have hs : 0 ≤ (s : ℚ) / q ^ (k + d) := by positivity
    change kraft C + a + (s : ℚ) / q ^ (k + d) ≤ _ at hK
    rw [hHalf] at hK
    linarith only [hK, hs]
  obtain ⟨T, hLower, hUpper, hMismatch⟩ := hTests h l hl hdl (a / (1 / 2 : ℚ) ^ 2)
    (div_pos hpos (by norm_num)) haFit
  have hΔ : 1 / (16 * (j : ℚ) ^ 2) ≤ Δ := by
    have hT := transition_deficit_product hm hd A B (hA.trans hB.symm)
    rw [hA, hB] at hT
    change ((1 / 2 : ℚ) * (1 - 1 / 2) / j) ^ 2 ≤ Δ at hT
    refine le_trans ?_ hT
    apply le_of_eq
    have hj' : (j : ℚ) ≠ 0 := by positivity
    field_simp <;> ring
  have hEps : ε₀ + ε₁ ≤ g / (j : ℚ) ^ 2 := hsmall
  have hBud : (1 / 2 : ℚ) ^ 2 * (ε₀ + ε₁) ≤ Δ * a / (1 / 2 : ℚ) ^ 2 := by
    calc
      _ ≤ (1 / 2 : ℚ) ^ 2 * (g / (j : ℚ) ^ 2) := mul_le_mul_of_nonneg_left hEps (by norm_num)
      _ = (1 / (16 * (j : ℚ) ^ 2)) * g / (1 / 2 : ℚ) ^ 2 := by
        have hj' : (j : ℚ) ≠ 0 := by positivity
        field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul hΔ haBig.le hg.le ((by positivity : 0 ≤ 1 / (16 * (j : ℚ) ^ 2)).trans hΔ)) (by norm_num)
  apply extendsBy_of_windowTrial hC hCm hd hk T ε₀ ε₁ (by positivity) (by positivity) hK
  · dsimp only
    rw [hHalf, show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num]
    exact ⟨hLower, hUpper⟩
  · exact hMismatch
  · dsimp only
    rw [hHalf, sub_self, zero_pow (by decide), zero_add,
      show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num]
    exact hBud

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.FixFreeKraftExtensions
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
