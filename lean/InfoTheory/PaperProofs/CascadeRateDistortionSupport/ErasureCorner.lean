import InfoTheory.PaperProofs.CascadeRateDistortionSupport.Scalar

open Set InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

/-- Binary-erasure Wyner--Ziv curve in bits, with the rate zero beyond
distortion `ε/2`. -/
def becWzRate (ε d : ℝ) : ℝ := ε * (1 - binaryEntropy (min (d / ε) (1 / 2)))

/-- Derivative of the binary entropy in bits at the interior point `q`. -/
def becEntropySlope (q : ℝ) : ℝ := log2 ((1 - q) / q)

private theorem binary_entropy_strict_tangent {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (hne : p ≠ q) :
    binaryEntropy p < binaryEntropy q + becEntropySlope q * (p - q) := by
  have hq : q ∈ Icc (0 : ℝ) 1 := ⟨hq₀.le, hq₁.le⟩
  have hd := Real.hasDerivAt_binEntropy hq₀.ne' (ne_of_lt hq₁)
  have hp0 := hp.1
  have hp1 := hp.2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Real.binEntropy p <
      Real.binEntropy q + (Real.log (1 - q) - Real.log q) * (p - q) := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hs := Real.strictConcave_binEntropy.deriv_lt_slope hp hq h hd.differentiableAt
      rw [slope_def_field, Real.deriv_binEntropy] at hs
      have hm := (lt_div_iff₀ (sub_pos.mpr h)).mp hs
      linarith
    · have hs := Real.strictConcave_binEntropy.slope_lt_deriv hq hp h hd.differentiableAt
      rw [slope_def_field, Real.deriv_binEntropy] at hs
      have hm := (div_lt_iff₀ (sub_pos.mpr h)).mp hs
      linarith
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy hp0 hp1,
    InfoTheory.Known.binaryEntropy_eq_binEntropy hq₀.le hq₁.le]
  unfold becEntropySlope log2
  rw [Real.log_div (sub_pos.mpr hq₁).ne' hq₀.ne', div_mul_eq_mul_div, ← add_div]
  exact (div_lt_div_iff_of_pos_right hl).mpr ht

/-- At the erasure corner, the scalar distortion and information inequalities
force zero non-erased error, erased error `q`, and equality of both
erased-branch informations. -/
theorem bec_corner_distortion_and_information_eq {ε q d₀ d₁ full erased : ℝ}
    (he : 0 < ε) (he' : ε < 1) (hq : 0 < q) (hq' : q < 1 / 2)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (hDist : (1 - ε) * d₀ + ε * d₁ ≤ ε * q)
    (hFull : full ≤ 1 - binaryEntropy q) (hData : erased ≤ full)
    (hErased : 1 - binaryEntropy d₁ ≤ erased) :
    d₀ = 0 ∧ d₁ = q ∧ full = 1 - binaryEntropy q ∧ erased = 1 - binaryEntropy q := by
  have hd₁_le : d₁ ≤ q := by
    apply (mul_le_mul_iff_right₀ he).mp
    linarith [mul_nonneg (sub_nonneg.mpr he'.le) hd₀]
  have hEnt : binaryEntropy q ≤ binaryEntropy d₁ := by linarith
  have hd₁_eq : d₁ = q := by
    by_contra hne
    have hlt := lt_of_le_of_ne hd₁_le hne
    have := InfoTheory.Bridge.binaryEntropy_strictMonoOn
      ⟨hd₁, hd₁_le.trans hq'.le⟩ ⟨hq.le, hq'.le⟩ hlt
    linarith
  rw [hd₁_eq] at hDist hErased
  have hd₀_eq : d₀ = 0 := by
    by_contra hne
    linarith [mul_pos (sub_pos.mpr he') (lt_of_le_of_ne hd₀ (Ne.symm hne))]
  exact ⟨hd₀_eq, hd₁_eq, le_antisymm hFull (hErased.trans hData),
    le_antisymm (hData.trans hFull) hErased⟩

/-- Equality in the binary conditional-entropy bound makes the reverse error
probability constant on every positive-weight reconstruction fiber. -/
theorem bec_reverse_error_constant {B : Type*} [Fintype B] (w p : B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hmean : ∑ i, w i * p i = q)
    (hentropy : ∑ i, w i * binaryEntropy (p i) = binaryEntropy q) :
    ∀ i, 0 < w i → p i = q := by
  classical
  let gap i := binaryEntropy q + becEntropySlope q * (p i - q) - binaryEntropy (p i)
  have hgap i : 0 ≤ gap i := by
    by_cases he : p i = q
    · simp [gap, he]
    · exact sub_nonneg.mpr (binary_entropy_strict_tangent (hp i) hq₀ hq₁ he).le
  have hsum : ∑ i, w i * gap i = 0 := by
    have hconst : ∑ i, w i * binaryEntropy q = binaryEntropy q := by
      rw [← Finset.sum_mul, hs, one_mul]
    have hlin : ∑ i, w i * (becEntropySlope q * (p i - q)) = 0 := by
      calc
        _ = becEntropySlope q * ∑ i, (w i * p i - w i * q) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [Finset.sum_sub_distrib, hmean, ← Finset.sum_mul, hs]; ring
    calc
      _ = ∑ i, (w i * binaryEntropy q + w i * (becEntropySlope q * (p i - q)) -
          w i * binaryEntropy (p i)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold gap
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hconst, hlin, hentropy, add_zero, sub_self]
  intro i hi
  by_contra hne
  have hstrict : 0 < gap i := sub_pos.mpr (binary_entropy_strict_tangent (hp i) hq₀ hq₁ hne)
  have hbound := Finset.single_le_sum (f := fun j => w j * gap j)
    (fun j _ => mul_nonneg (hw j) (hgap j)) (Finset.mem_univ i)
  linarith [mul_pos hi hstrict]


/-- For arbitrary finite reconstruction fibers, equality of the conditional
entropy and binary entropy of the average error identifies every positive-weight
reverse kernel exactly as a BSC with crossover `q`. -/
theorem bec_reverse_bsc_from_entropy_eq {B : Type*} [Fintype B]
    (w : ProbDist B) (K : B → ProbDist Bool) (g : B → Bool)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (herror : ∑ i, w.pmf i * (K i).pmf (!(g i)) = q)
    (hentropy : ∑ i, w.pmf i * shannonEntropy (K i) = binaryEntropy q) :
    ∀ i, 0 < w.pmf i → ∀ x, (K i).pmf x = (bsc q hq₀.le hq₁.le).trans (g i) x := by
  let p (i : B) := (K i).pmf (!(g i))
  have hsum (i : B) : (K i).pmf false + (K i).pmf true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using (K i).sum_one
  have hH (i : B) : shannonEntropy (K i) = binaryEntropy (p i) := by
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool]
    cases hg : g i
    · simp only [p, hg, Bool.not_false]
      rw [show 1 - (K i).pmf true = (K i).pmf false by linarith [hsum i]]
    · simp only [p, hg, Bool.not_true]
      rw [show 1 - (K i).pmf false = (K i).pmf true by linarith [hsum i]]
      ring
  have hp (i : B) : p i ∈ Icc (0 : ℝ) 1 :=
    ⟨(K i).nonneg _, InfoTheory.Bridge.pmf_le_one (K i) _⟩
  have hconst := bec_reverse_error_constant w.pmf p w.nonneg w.sum_one hp hq₀ hq₁ herror
    (by simpa only [← hH] using hentropy)
  intro i hi x
  have h := hconst i hi
  have hmass := hsum i
  cases hg : g i <;> cases x <;> simp [p, hg, bsc] at h ⊢ <;> linarith

private theorem becEntropySlope_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    0 < becEntropySlope q := by
  unfold becEntropySlope log2
  have h := (lt_div_iff₀ hq).2 (show (1 : ℝ) * q < 1 - q by linarith)
  exact div_pos (Real.log_pos h) (Real.log_pos (by norm_num))

private theorem bec_wz_rate_at_corner {ε q : ℝ} (he : 0 < ε) (hq : q < 1 / 2) :
    becWzRate ε (ε * q) = ε * (1 - binaryEntropy q) := by
  unfold becWzRate
  have heq : ε * q / ε = q := by field_simp
  rw [heq, min_eq_left hq.le]

private theorem bec_wz_strict_tangent {ε q d : ℝ} (he : 0 < ε) (hq : 0 < q)
    (hq' : q < 1 / 2) (hd : 0 ≤ d) (hdq : d ≠ ε * q) :
    becWzRate ε (ε * q) - becEntropySlope q * (d - ε * q) < becWzRate ε d := by
  let p := min (d / ε) (1 / 2)
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (div_nonneg hd he.le) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hne : p ≠ q := by
    intro ht
    rcases min_choice (d / ε) (1 / 2) with e | e
    · have ht' : d / ε = q := e.symm.trans ht
      have := (div_eq_iff he.ne').mp ht'
      exact hdq (this.trans (mul_comm _ _))
    · have : (1 / 2 : ℝ) = q := e.symm.trans ht
      linarith
  have hstrict := binary_entropy_strict_tangent hp hq (by linarith) hne
  have hpos := becEntropySlope_pos hq hq'
  have hp_le : ε * p ≤ d := by
    calc
      ε * p ≤ ε * (d / ε) := mul_le_mul_of_nonneg_left (min_le_left _ _) he.le
      _ = d := by field_simp
  rw [bec_wz_rate_at_corner he hq']
  change ε * (1 - binaryEntropy q) - becEntropySlope q * (d - ε * q) <
    ε * (1 - binaryEntropy p)
  have hle := mul_le_mul_of_nonneg_left hp_le hpos.le
  have hlt := mul_lt_mul_of_pos_left hstrict he
  nlinarith only [hle, hlt]

/-- Strict supporting line at the WZ corner forces every positive-weight
time-sharing component to have exactly the corner distortion and first rate. -/
theorem bec_corner_time_sharing {B : Type*} [Fintype B] (w R d : B → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hd : ∀ i, 0 ≤ d i)
    {ε q : ℝ} (he : 0 < ε) (hq : 0 < q) (hq' : q < 1 / 2)
    (hindividual : ∀ i, becWzRate ε (d i) ≤ R i)
    (hDist : ∑ i, w i * d i ≤ ε * q)
    (hRate : ∑ i, w i * R i ≤ becWzRate ε (ε * q)) :
    ∀ i, 0 < w i → d i = ε * q ∧ R i = becWzRate ε (ε * q) := by
  classical
  let base := becWzRate ε (ε * q)
  let slope := becEntropySlope q
  let line (t : ℝ) := base - slope * (t - ε * q)
  have hLower i : line (d i) ≤ R i := by
    by_cases h : d i = ε * q
    · simpa [line, base, h] using hindividual i
    · exact (bec_wz_strict_tangent he hq hq' (hd i) h).le.trans (hindividual i)
  have hline_sum : base ≤ ∑ i, w i * line (d i) := by
    have heq : ∑ i, w i * line (d i) = base - slope * ((∑ i, w i * d i) - ε * q) := by
      calc
        _ = ∑ i, (w i * base - slope * (w i * d i - w i * (ε * q))) := by
          apply Finset.sum_congr rfl
          intro i _
          unfold line
          ring
        _ = _ := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    rw [heq]
    linarith [mul_nonneg (becEntropySlope_pos hq hq').le (sub_nonneg.mpr hDist)]
  have hgap : ∑ j, w j * (R j - line (d j)) ≤ 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  intro i hi
  have h := Finset.single_le_sum (f := fun j => w j * (R j - line (d j)))
    (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (hLower j))) (Finset.mem_univ i)
  have heq : R i = line (d i) := by
    apply le_antisymm _ (hLower i)
    apply le_of_not_gt
    intro hc
    linarith [mul_pos hi (sub_pos.mpr hc)]
  have hdi : d i = ε * q := by
    by_contra hne
    have := bec_wz_strict_tangent he hq hq' (hd i) hne
    exact (not_lt_of_ge ((hindividual i).trans_eq heq)) this
  exact ⟨hdi, by simpa [line, base, hdi] using heq⟩

end

end InfoTheory.PaperProofs.CascadeRateDistortion
