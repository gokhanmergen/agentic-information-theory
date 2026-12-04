import InfoTheory.Solutions.GaussianMultipleDescriptions3Support.Correlation

/-! The simultaneous three-reconstruction inequality at the separating distortions. -/

open MeasureTheory
open scoped BigOperators ENNReal
namespace InfoTheory.GaussianMD3Converse

variable {n M : ℕ}

noncomputable def integralEnergy (a : (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  ∫ x, blockEnergy (a x) ∂blockLaw n
noncomputable def integralCross (a b : (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  ∫ x, blockDot (a x) (b x) ∂blockLaw n
noncomputable def reconstruction (f : (Fin n → ℝ) → Fin M) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun x => blockCellMean f (f x)
variable {f g h : (Fin n → ℝ) → Fin M}

lemma integrable_reconstruction_energy (hf : Measurable f) :
    Integrable (fun x => blockEnergy (reconstruction f x)) (blockLaw n) :=
  integrable_cellSelected (blockLaw n) hf (g := fun a _ => blockEnergy (blockCellMean f a))
    (fun _ => integrable_const _)

lemma integrable_reconstruction_dot (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => blockDot (reconstruction f x) (reconstruction g x)) (blockLaw n) :=
  integrable_cellSelected (blockLaw n) (hf.prodMk hg)
    (g := fun ab _ => blockDot (blockCellMean f ab.1) (blockCellMean g ab.2))
    (fun _ => integrable_const _)

lemma integrable_reconstruction_input (hf : Measurable f) :
    Integrable (fun x => blockDot (reconstruction f x) x) (blockLaw n) :=
  integrable_cellSelected (blockLaw n) hf (g := fun a => blockDot (blockCellMean f a))
    (fun a => integrable_blockDot (blockCellMean f a))

lemma block_energy_sq_sum {n : ℕ} (a b c x : Fin n → ℝ) :
    blockEnergy (fun j => a j + b j + c j - (7 / 5) * x j) =
      (((blockEnergy a + blockEnergy b + blockEnergy c) + (49 / 25) * blockEnergy x) +
        2 * (blockDot a b + blockDot a c + blockDot b c)) -
          (14 / 5) * (blockDot a x + blockDot b x + blockDot c x) := by
  simp only [blockEnergy, blockDot, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

set_option maxHeartbeats 1000000 in
lemma total_cross (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    (9 / 5) * (integralEnergy (reconstruction f) + integralEnergy (reconstruction g)
      + integralEnergy (reconstruction h)) - (49 / 25) * (n : ℝ) ≤
      2 * (integralCross (reconstruction f) (reconstruction g) +
        integralCross (reconstruction f) (reconstruction h) +
        integralCross (reconstruction g) (reconstruction h)) := by
  let a := reconstruction f
  let b := reconstruction g
  let c := reconstruction h
  have hnon : 0 ≤ ∫ x, blockEnergy (fun j => a x j + b x j + c x j - (7 / 5) * x j)
      ∂blockLaw n := by
    exact integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp_rw [block_energy_sq_sum] at hnon
  have hae := integrable_reconstruction_energy hf
  have hbe := integrable_reconstruction_energy hg
  have hce := integrable_reconstruction_energy hh
  have he := integrable_blockEnergy (n := n)
  have hab := integrable_reconstruction_dot hf hg
  have hac := integrable_reconstruction_dot hf hh
  have hbc := integrable_reconstruction_dot hg hh
  have hax := integrable_reconstruction_input hf
  have hbx := integrable_reconstruction_input hg
  have hcx := integrable_reconstruction_input hh
  have hI := integral_sub ((((hae.add hbe).add hce).add (he.const_mul (49/25))).add
      (((hab.add hac).add hbc).const_mul 2))
    (((hax.add hbx).add hcx).const_mul (14/5))
  have hIsum := integral_add (((hae.add hbe).add hce).add (he.const_mul (49/25)))
    (((hab.add hac).add hbc).const_mul 2)
  have hEn := integral_add ((hae.add hbe).add hce) (he.const_mul (49/25))
  have hEs := integral_add (hae.add hbe) hce
  have hEab := integral_add hae hbe
  have hCs := integral_add (hab.add hac) hbc
  have hCab := integral_add hab hac
  have hXs := integral_add (hax.add hbx) hcx
  have hXab := integral_add hax hbx
  simp only [Pi.add_apply] at hI hIsum hEn hEs hEab hCs hCab hXs hXab
  dsimp only [a, b, c] at hnon
  rw [hI, hIsum, hEn, hEs, hEab, integral_const_mul, integral_const_mul,
    hCs, hCab, integral_const_mul, hXs, hXab, integral_blockEnergy] at hnon
  change 0 ≤ ((integralEnergy a + integralEnergy b + integralEnergy c) + 49/25 * (n:ℝ)) +
    2 * (integralCross a b + integralCross a c + integralCross b c) -
    14/5 * ((∫ x, blockDot (blockCellMean f (f x)) x ∂blockLaw n) +
      (∫ x, blockDot (blockCellMean g (g x)) x ∂blockLaw n) +
      (∫ x, blockDot (blockCellMean h (h x)) x ∂blockLaw n)) at hnon
  rw [integral_cellMean_dot_input hf, integral_cellMean_dot_input hg,
    integral_cellMean_dot_input hh] at hnon
  change 0 ≤ ((integralEnergy a + integralEnergy b + integralEnergy c) + 49/25 * (n:ℝ)) +
    2 * (integralCross a b + integralCross a c + integralCross b c) -
    14/5 * (integralEnergy a + integralEnergy b + integralEnergy c) at hnon
  linarith

set_option maxHeartbeats 1000000 in
lemma pair_mutual_upper (hf : Measurable f) (hg : Measurable g)
    (d : Fin M × Fin M → Fin n → ℝ) :
    mutualInfo (pairLaw (blockLaw n) hf hg) * Real.log 2 ≤
      2 * Real.log M - (n : ℝ) * Real.log 4 -
        ((n : ℝ) - 16 * decodedEnergy (fun x => (f x, g x)) d) / 2 := by
  let : Nonempty (Fin M) := ⟨f 0⟩
  let μ := blockLaw n
  let J := pairLaw μ hf hg
  have hfcard := Bridge.shannonEntropy_le_log2_card (sourceLaw μ hf)
  have hgcard := Bridge.shannonEntropy_le_log2_card (sourceLaw μ hg)
  have hln : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [Fintype.card_fin, log2, le_div_iff₀ hln] at hfcard hgcard
  have hrd := finite_rd (hf.prodMk hg) d
  change (n : ℝ) * Real.log 4 +
    ((n : ℝ) - 16 * decodedEnergy (fun x => (f x, g x)) d) / 2 ≤ shannonEntropy J * Real.log 2 at hrd
  unfold mutualInfo
  rw [pairLaw_fst μ hf hg, pairLaw_snd μ hf hg]
  linarith


set_option maxHeartbeats 1500000 in
lemma fixed_block_bound {ε : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (d₁ d₂ d₃ : Fin M → Fin n → ℝ) (d₁₂ d₁₃ d₂₃ : Fin M × Fin M → Fin n → ℝ)
    (h₁ : decodedEnergy f d₁ ≤ (n : ℝ) * (17 / 32 + ε))
    (h₂ : decodedEnergy g d₂ ≤ (n : ℝ) * (17 / 32 + ε))
    (h₃ : decodedEnergy h d₃ ≤ (n : ℝ) * (17 / 32 + ε))
    (h₁₂ : decodedEnergy (fun x => (f x, g x)) d₁₂ ≤ (n : ℝ) * (1 / 16 + ε))
    (h₁₃ : decodedEnergy (fun x => (f x, h x)) d₁₃ ≤ (n : ℝ) * (1 / 16 + ε))
    (h₂₃ : decodedEnergy (fun x => (g x, h x)) d₂₃ ≤ (n : ℝ) * (1 / 16 + ε)) :
    (n : ℝ) * (((9 / 5) * (3 * (1 - (17 / 32 + ε))) - 49 / 25) / 96 - 1 / 510) ≤
      2 * Real.log M - (n : ℝ) * Real.log 4 + 8 * (n : ℝ) * ε := by
  let E₁ := integralEnergy (reconstruction f)
  let E₂ := integralEnergy (reconstruction g)
  let E₃ := integralEnergy (reconstruction h)
  let q₁₂ := integralCross (reconstruction f) (reconstruction g)
  let q₁₃ := integralCross (reconstruction f) (reconstruction h)
  let q₂₃ := integralCross (reconstruction g) (reconstruction h)
  have he₁ : (n : ℝ) - decodedEnergy f d₁ ≤ E₁ := cellMean_energy_lower hf d₁
  have he₂ : (n : ℝ) - decodedEnergy g d₂ ≤ E₂ := cellMean_energy_lower hg d₂
  have he₃ : (n : ℝ) - decodedEnergy h d₃ ≤ E₃ := cellMean_energy_lower hh d₃
  have hc : (9 / 5) * (E₁ + E₂ + E₃) - (49 / 25) * (n : ℝ) ≤
      2 * (q₁₂ + q₁₃ + q₂₃) := total_cross hf hg hh
  have hu (f g : (Fin n → ℝ) → Fin M) (hf : Measurable f) (hg : Measurable g)
      (d : Fin M × Fin M → Fin n → ℝ) (hd : decodedEnergy (fun x => (f x, g x)) d ≤ (n : ℝ) * (1 / 16 + ε)) :
      integralCross (reconstruction f) (reconstruction g) / 16 - (n : ℝ) / 510 ≤
        2 * Real.log M - (n : ℝ) * Real.log 4 + 8 * (n : ℝ) * ε := by
    have hi : integralCross (reconstruction f) (reconstruction g) / 16 - (n : ℝ) / 510 ≤
        mutualInfo (pairLaw (blockLaw n) hf hg) * Real.log 2 := pair_correlation hf hg
    have hup := pair_mutual_upper hf hg d
    linarith
  have hq₁₂ : q₁₂ / 16 - (n : ℝ) / 510 ≤ _ := hu f g hf hg d₁₂ h₁₂
  have hq₁₃ : q₁₃ / 16 - (n : ℝ) / 510 ≤ _ := hu f h hf hh d₁₃ h₁₃
  have hq₂₃ : q₂₃ / 16 - (n : ℝ) / 510 ≤ _ := hu g h hg hh d₂₃ h₂₃
  linarith only [h₁, h₂, h₃, he₁, he₂, he₃, hc, hq₁₂, hq₁₃, hq₂₃]

end InfoTheory.GaussianMD3Converse
