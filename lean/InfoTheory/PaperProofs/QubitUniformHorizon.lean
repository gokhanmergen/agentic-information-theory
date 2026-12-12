import InfoTheory.Problems.QuantumCapacitySingleLetter

/-!
# Conditional horizon bounds for qubit channels

The assumed estimates are a capacity lower bound and a short-block converse
for a parameterized family. The choice `4kδ² = exp(-128)` gives both a
strict separation at every finite length and a quantitative obstruction to
uniform additive approximation.
-/

namespace InfoTheory.PaperProofs.QubitUniformHorizon

/-- The upper bound on total optimized coherent information, in nats. -/
noncomputable def converseBound (z : ℝ) : ℝ :=
  10^6 * z^2 + z / 2 * (3 + Real.exp 48) * (z / 80) *
    (1 + Real.log (1 + 80 / z))

/-- The two estimates needed for the horizon argument. The block quantity
`coherentInfoRegN` is in bits per use, so the factor `(log 2) * k` converts
it to total coherent information in nats. -/
def FamilyBounds : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∃ N : QuantumChannel 2 2, δ^2 / 9 ≤ quantumCapacity N ∧
      ∀ k : ℕ, 0 < k → 4 * (k : ℝ) * δ^2 ≤ 1 / 2 →
        Real.log 2 * (k : ℝ) * coherentInfoRegN N k ≤ converseBound (4 * (k : ℝ) * δ^2)

private theorem exp_neg_le_inv_pow {x : ℝ} (hx : x ≤ -32) :
    Real.exp x ≤ (2^32 : ℝ)⁻¹ := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow : (2^32 : ℝ) ≤ Real.exp 32 := by
    calc
      (2^32 : ℝ) ≤ Real.exp 1 ^ 32 :=
        pow_le_pow_left₀ (by norm_num) htwo _
      _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
  calc
    Real.exp x ≤ Real.exp (-32) := Real.exp_monotone hx
    _ = (Real.exp 32)⁻¹ := Real.exp_neg _
    _ ≤ (2^32 : ℝ)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 hpow

private theorem converseBound_at_exp_neg :
    converseBound (Real.exp (-128)) ≤ Real.log 2 * (Real.exp (-128) / 72) := by
  let z := Real.exp (-128)
  let c : ℝ := (2^32)⁻¹
  have hz : 0 < z := Real.exp_pos _
  have hzc : z ≤ c := exp_neg_le_inv_pow (by norm_num)
  have hec : Real.exp (-80) ≤ c := exp_neg_le_inv_pow (by norm_num)
  have he : Real.exp 48 * z = Real.exp (-80) := by
    dsimp [z]
    rw [← Real.exp_add]
    norm_num
  have hfactor : (3 + Real.exp 48) * z ≤ 4 * c := by
    rw [add_mul, he]
    linarith
  have hinv : 1 / z = Real.exp 128 := by
    simp [z, Real.exp_neg]
  have hlog : Real.log (1 + 80 / z) ≤ 208 := by
    have hle : 1 + 80 / z ≤ 81 * Real.exp 128 := by
      rw [div_eq_mul_inv, ← one_div, hinv]
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 128)]
    have h := Real.log_le_log (by positivity : 0 < 1 + 80 / z) hle
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 81)]
  have hproduct : (3 + Real.exp 48) * z * (1 + Real.log (1 + 80 / z)) ≤
      4 * c * 209 :=
    mul_le_mul hfactor (by linarith) (by
      have h : 1 ≤ 1 + 80 / z := le_add_of_nonneg_right (by positivity)
      linarith [Real.log_nonneg h]) (by positivity)
  have hsmall : (10^6 * c + 4 * c * 209 / 160) ≤ (1 / 144 : ℝ) := by
    norm_num [c]
  have hln : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  change converseBound z ≤ Real.log 2 * (z / 72)
  calc
    converseBound z = z * (10^6 * z + (3 + Real.exp 48) * z *
        (1 + Real.log (1 + 80 / z)) / 160) := by unfold converseBound; ring
    _ ≤ z * (1 / 144) := by
      apply mul_le_mul_of_nonneg_left _ hz.le
      exact (add_le_add (mul_le_mul_of_nonneg_left hzc (by norm_num))
        (div_le_div_of_nonneg_right hproduct (by norm_num))).trans hsmall
    _ ≤ Real.log 2 * (z / 72) := by
      nlinarith only [mul_le_mul_of_nonneg_right hln hz.le]

/-- Under the two family estimates, every positive block length has a qubit
channel with capacity gap at least `exp(-128) / (72k)` bits per use. -/
theorem exists_gap (h : FamilyBounds) {k : ℕ} (hk : 0 < k) :
    ∃ N : QuantumChannel 2 2,
      Real.exp (-128) / (72 * (k : ℝ)) ≤ quantumCapacity N - coherentInfoRegN N k := by
  let z := Real.exp (-128)
  have hz : 0 < z := Real.exp_pos _
  have hzk : z ≤ 1 / 4 := (exp_neg_le_inv_pow (by norm_num)).trans (by norm_num)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let δ := Real.sqrt (z / (4 * (k : ℝ)))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδsmall : δ ≤ 1 / 4 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    rw [div_le_iff₀ (by positivity : 0 < 4 * (k : ℝ))]
    nlinarith only [hzk, hk1]
  have hδsq : δ^2 = z / (4 * (k : ℝ)) := Real.sq_sqrt (by positivity)
  have hzδ : 4 * (k : ℝ) * δ^2 = z := by
    rw [hδsq]
    field_simp
  obtain ⟨N, hcapacity, hreg⟩ := h δ hδ hδsmall
  have hbound := hreg k hk (by rw [hzδ]; linarith)
  rw [hzδ] at hbound
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hregle : (k : ℝ) * coherentInfoRegN N k ≤ z / 72 := by
    apply (mul_le_mul_iff_of_pos_left hln).mp
    rw [← mul_assoc]
    exact hbound.trans converseBound_at_exp_neg
  have hregle' : coherentInfoRegN N k ≤ z / (72 * (k : ℝ)) := by
    rw [← div_div]
    exact (le_div_iff₀ hkR).2 (by simpa only [mul_comm] using hregle)
  have hcap : z / (36 * (k : ℝ)) ≤ quantumCapacity N := by
    convert hcapacity using 1
    rw [hδsq]
    ring
  exact ⟨N, by linarith only [hregle', hcap, show
    z / (36 * (k : ℝ)) = 2 * (z / (72 * (k : ℝ))) by ring]⟩

/-- A positive block length with uniform error strictly below `η` must
exceed `exp(-128)/(72η)`. -/
theorem horizon_gt_inverse_error (h : FamilyBounds) {k : ℕ} (hk : 0 < k)
    {η : ℝ} (hη : 0 < η)
    (happrox : ∀ N : QuantumChannel 2 2, quantumCapacity N - coherentInfoRegN N k < η) :
    Real.exp (-128) / (72 * η) < (k : ℝ) := by
  obtain ⟨N, hgap⟩ := exists_gap h hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := (div_lt_iff₀ (by positivity : 0 < 72 * (k : ℝ))).1 (hgap.trans_lt (happrox N))
  exact (div_lt_iff₀ (by positivity)).2 (by linarith only [h])

/-- The two family estimates imply the negation of the frozen statement. -/
theorem not_statement (h : FamilyBounds) :
    ¬ InfoTheory.Problems.QuantumCapacitySingleLetter.Statement := by
  intro hs
  obtain ⟨k, hk, hreg⟩ := hs 2 2 (by decide) (by decide)
  obtain ⟨N, hgap⟩ := exists_gap h hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < Real.exp (-128) / (72 * (k : ℝ)) := by positivity
  rw [hreg N, sub_self] at hgap
  exact (not_le_of_gt hpos) hgap

end InfoTheory.PaperProofs.QubitUniformHorizon

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QubitUniformHorizon.exists_gap,
      ``InfoTheory.PaperProofs.QubitUniformHorizon.horizon_gt_inverse_error,
      ``InfoTheory.PaperProofs.QubitUniformHorizon.not_statement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
