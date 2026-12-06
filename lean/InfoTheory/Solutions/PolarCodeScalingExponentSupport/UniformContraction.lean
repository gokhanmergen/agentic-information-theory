import InfoTheory.Solutions.PolarCodeScalingExponentSupport.CenterBudget
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.FiniteContraction
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.JointSelection
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.PotentialBudget
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.SamplingBudget

/-! One binary kernel contracts the entropy potential for every finite BMS. -/

open Filter
open scoped BigOperators

namespace InfoTheory.Solutions.PolarCodeScalingExponent
open Problems.PolarCodeScalingExponent

/-- For every target exponent above two, one invertible binary kernel
works uniformly over finite-output BMS channels. -/
theorem exists_uniform_bms_contraction (ε : ℝ) (hε : 0 < ε) :
    ∃ (ℓ : ℕ) (_ : 2 ≤ ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) (α : ℝ),
      IsInvertibleKernel ℓ G ∧ 0 ≤ α ∧
        ∀ W : FiniteBMS, (∑ a, entropyPotential α (W.child G a).entropy) ≤
          (ℓ : ℝ) ^ (1 - (α + 1 / (2 + ε))) * entropyPotential α W.entropy := by
  classical
  let θ := 1 / (2 + ε)
  let β := (θ + 1 / 2) / 2
  let α := (β - θ) / 10
  have hθ₀ : 0 < θ := by dsimp only [θ]; positivity
  have hθ₁ : θ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith only [hε])
  have hβ₀ : 0 < β := by dsimp only [β]; linarith only [hθ₀]
  have hβ₁ : β < 1 / 2 := by dsimp only [β]; linarith only [hθ₁]
  have hα : 0 < α := by dsimp only [α, β]; linarith only [hθ₁]
  have hgap : θ + 5 * α < β := by dsimp only [α, β]; linarith only [hθ₁]
  obtain ⟨D, hDb⟩ := exists_nat_gt (4 + (θ + α) / α)
  have hrate : θ + α < α * ((D : ℝ) - 4) := by
    rw [mul_comm α]
    apply (div_lt_iff₀ hα).mp
    linarith only [hDb]
  have hD : 4 ≤ D := by
    have h := div_pos (add_pos hθ₀ hα) hα
    exact_mod_cast (show (4 : ℝ) ≤ D by linarith only [h, hDb])
  have hSample := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_sampling_budget hβ₀ hβ₁ D)
  have hCenter := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_center_budget hβ₁ D)
  have hPotential := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_potential_budget hα hgap hD hrate)
  obtain ⟨ℓ, hℓ, hsamp, hcent, hpot⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and (hSample.and (hCenter.and hPotential))).exists
  let x : ℝ := ℓ
  let w := x ^ (1 - β)
  let n := ⌈x ^ β⌉₊
  let b := ⌈w⌉₊
  let s := 2 * w / Real.log 2
  let e := x ^ (-(D : ℝ))
  let C := (4 / Real.log 2 + 8) * w
  let T := x ^ (1 - (α + θ))
  have hℓ₀ : 0 < ℓ := by omega
  have hx : 1 ≤ x := by change (1 : ℝ) ≤ (ℓ : ℝ); exact_mod_cast (show 1 ≤ ℓ by omega)
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hw : 0 ≤ w := Real.rpow_nonneg hx₀.le _
  have hw₁ : 1 ≤ w := Real.one_le_rpow hx (by linarith only [hβ₁])
  have hb : b ≤ ℓ := by
    apply Nat.ceil_le.mpr
    change w ≤ x
    rw [← Real.rpow_one x] at ⊢
    change x ^ (1 - β) ≤ x ^ (1 : ℝ)
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hβ₀])
  have hb' : (b : ℝ) ≤ 2 * w := by
    have h := (Nat.ceil_lt_add_one hw).le
    change (⌈w⌉₊ : ℝ) ≤ 2 * w
    linarith only [h, hw₁]
  have hn : 0 < n := by
    have h := (Real.rpow_pos_of_pos hx₀ β).trans_le (Nat.le_ceil (x ^ β))
    exact_mod_cast h
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn' : x / (n : ℝ) ≤ w := by
    apply (div_le_iff₀ hn₀).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil (x ^ β)) hw)
    change x ≤ x ^ (1 - β) * x ^ β
    rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 2 * s + 6 * x / (n : ℝ) + 2 ≤ C := by
    dsimp only [s, C]
    rw [show (4 / Real.log 2 + 8) * w = 2 * (2 * w / Real.log 2) + 8 * w by ring,
      show 6 * x / (n : ℝ) = 6 * (x / (n : ℝ)) by ring]
    linarith only [hw₁, hn']
  have hw' : w ≤ x * surprisalConstant := by
    have h : w ≤ x := by
      calc
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hβ₀])
        _ = _ := Real.rpow_one x
    have hc : 1 ≤ surprisalConstant := by
      have he : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
      change 1 ≤ 68 * Real.exp (1 / 2)
      linarith only [he]
    exact h.trans (le_mul_of_one_le_right hx₀.le hc)
  let F := GaloisField 2 ℓ
  let : Fintype F := Fintype.ofFinite F
  let E : (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] F := binaryFieldCoordinates ℓ hℓ₀
  obtain ⟨a, hdist, hleft, hright⟩ := exists_field_passing_center_and_distances hℓ₀ hn hb E hw hsamp
  let G (i j : Fin ℓ) := multiplicationKernel E a.val i j
  let K (i j : Fin ℓ) := multiplicationKernel E (scalarInverse a).val i j
  have hK : Function.LeftInverse (kernelWord K) (kernelWord G) := by
    have h := fieldPrefixHash_encode_inverse E (scalarInverse a)
    change Function.LeftInverse (kernelWord K) (kernelWord (fun i j => multiplicationKernel E (a.val⁻¹)⁻¹ i j)) at h
    rwa [inv_inv] at h
  have hwindow (W : FiniteBMS) : ∃ B : Finset (Fin ℓ), (B.card : ℝ) ≤ C ∧
      ∀ i ∉ B, min (W.child G i).entropy (1 - (W.child G i).entropy) ≤ e := by
    have hL (f : Fin n → Fin (n + 1)) (hf : Monotone f) {k : ℕ} (hk : k ≤ ℓ)
        (hcut : (k : ℝ) ≤ x * (meshChannel hn f).channel.entropy - s) :
        (k : ℝ) - (meshChannel hn f).labelPrefixEntropy K hk ≤ e := by
      have h := hleft ⟨f, hf⟩ hk (by
        have hh := mul_le_mul_of_nonneg_right hcut hl.le
        dsimp only [s, ReliabilityLabels.surprisalMean]
        rw [sub_mul, div_mul_cancel₀ _ hl.ne'] at hh
        convert hh using 1 <;> ring)
      have hh := (meshChannel hn f).field_leftHash_deficit hℓ₀ E (scalarInverse a) hk hw hw' h
      have hk' : (k : ℝ) ≤ x := by
        change (k : ℝ) ≤ (ℓ : ℝ)
        exact_mod_cast hk
      have hcoef : (1 + (k : ℝ) * Real.log 2) / Real.log 2 ≤
          (1 + x * Real.log 2) / Real.log 2 :=
        div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right hk' hl.le) 1) hl.le
      exact hh.trans ((mul_le_mul_of_nonneg_right hcoef (by positivity)).trans hcent.2.1)
    have hR (f : Fin n → Fin (n + 1)) (hf : Monotone f) {k : ℕ} (hk : k ≤ ℓ)
        (hcut : x * (meshChannel hn f).channel.entropy + s ≤ (k : ℝ)) :
        x * (meshChannel hn f).channel.entropy - (meshChannel hn f).labelPrefixEntropy K hk ≤ e := by
      have h := hright ⟨f, hf⟩ hk (by
        have hh := mul_le_mul_of_nonneg_right hcut hl.le
        dsimp only [s, ReliabilityLabels.surprisalMean]
        rw [add_mul, div_mul_cancel₀ _ hl.ne'] at hh
        convert hh using 1 <;> ring)
      have hh := (meshChannel hn f).field_rightHash_residual hℓ₀ E (scalarInverse a) hk hw hw' h hcent.1
      exact hh.trans hcent.2.2
    obtain ⟨B, hB, hi⟩ := transfer_center_window hn G K hK (by positivity : 0 ≤ s) hL hR W
    exact ⟨B, hB.trans hC, hi⟩
  refine ⟨ℓ, hℓ, G, α, multiplicationKernel_invertible E a.property, hα.le, ?_⟩
  intro W
  have hbad : (b : ℝ) * (2 * x) ^ α ≤ (2 * w) * (2 * x) ^ α :=
    mul_le_mul_of_nonneg_right hb' (by positivity)
  have hlo : (b : ℝ) * (2 * x) ^ α +
      x * (2 * (8 * x ^ 2 * x⁻¹ ^ (D - 2))) ^ α ≤ T :=
    (add_le_add hbad le_rfl).trans hpot.1
  have hhi : (b : ℝ) * (2 * x) ^ α +
      x * (2 * ((4 * x / Real.log 2) * x⁻¹ ^ (D - 1))) ^ α ≤ T :=
    (add_le_add hbad le_rfl).trans hpot.2.1
  exact field_uniform_potential_bound (show 1 ≤ ℓ by omega) hb (show 2 ≤ D by omega) E a hdist hα.le
    (Real.rpow_nonneg hx₀.le _) hlo hhi hpot.2.2 hwindow W

run_cmd do
  let decl := ``exists_uniform_bms_contraction
  let extra := (← Lean.collectAxioms decl).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PolarCodeScalingExponent
