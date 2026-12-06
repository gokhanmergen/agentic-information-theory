import InfoTheory.PaperProofs.BscUndetectedZeroRateSqrtSupport.Noise

/-! A variance estimate for functions with unit coordinate differences. -/

namespace InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt

open scoped BigOperators

def UnitDifferences {n : ℕ} (f : Word n → ℝ) : Prop :=
  ∀ (k : Fin n) (z z' : Word n), (∀ i, i ≠ k → z i = z' i) → |f z - f z'| ≤ 1

def noiseVariance {n : ℕ} (p : ℝ) (f : Word n → ℝ) : ℝ :=
  noiseMean p (fun z => (f z - noiseMean p f) ^ 2)

private theorem noiseVariance_eq {n : ℕ} (p : ℝ) (f : Word n → ℝ) :
    noiseVariance p f = noiseMean p (fun z => f z ^ 2) - (noiseMean p f) ^ 2 := by
  unfold noiseVariance
  have hf : (fun z => (f z - noiseMean p f) ^ 2) =
      fun z => (f z ^ 2 - (2 * noiseMean p f) * f z) + (noiseMean p f) ^ 2 := by
    funext z; ring
  rw [hf, noiseMean_add, noiseMean_sub, noiseMean_smul, noiseMean_const]
  ring

/-- Variance is at most `n` for independent binary coordinates and unit differences. -/
theorem noiseVariance_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (f : Word n → ℝ) (hf : UnitDifferences f) : noiseVariance p f ≤ n := by
  induction n with
  | zero =>
    have he : ∀ z : Word 0, f z = f (fun i => i.elim0) := by
      intro z
      congr 1
      funext i
      exact i.elim0
    have hfconst : f = fun _ => f (fun i => i.elim0) := funext he
    rw [hfconst]
    simp [noiseVariance, noiseMean_const]
  | succ n IH =>
    let l (b : Bool) (z : Word n) := f (Fin.cons b z)
    have hl (b : Bool) : UnitDifferences (l b) := by
      intro k z z' hz
      apply hf k.succ
      intro i hi
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        exact hz i (fun e => hi (congrArg Fin.succ e))
    have habs : |noiseMean p (l true) - noiseMean p (l false)| ≤ 1 := by
      rw [← noiseMean_sub, abs_le]
      have hd (z : Word n) := hf 0 (Fin.cons true z) (Fin.cons false z) (by
        intro i hi
        cases i using Fin.cases with
        | zero => contradiction
        | succ i => rfl)
      constructor
      · rw [← noiseMean_const p (n := n) (-1)]
        exact noiseMean_mono hp hp₁ (fun z => (abs_le.mp (hd z)).1)
      · rw [← noiseMean_const p (n := n) 1]
        exact noiseMean_mono hp hp₁ (fun z => (abs_le.mp (hd z)).2)
    have hsplit : noiseVariance p f = (1 - p) * noiseVariance p (l false) +
        p * noiseVariance p (l true) +
        p * (1 - p) * (noiseMean p (l true) - noiseMean p (l false)) ^ 2 := by
      simp only [noiseVariance_eq]
      rw [noiseMean_cons p f, noiseMean_cons p (fun z => f z ^ 2)]
      change _ = (1 - p) * (noiseMean p (fun z => l false z ^ 2) - _) +
        p * (noiseMean p (fun z => l true z ^ 2) - _) + _
      simp only [l]
      ring
    have hv : (noiseMean p (l true) - noiseMean p (l false)) ^ 2 ≤ 1 := by
      calc
        _ = |noiseMean p (l true) - noiseMean p (l false)| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = 1 := one_pow _
    have hweight : p * (1 - p) ≤ 1 := by nlinarith
    rw [hsplit, Nat.cast_succ]
    calc
      _ ≤ (1 - p) * (n : ℝ) + p * n + p * (1 - p) * 1 := by
        gcongr
        · exact IH (l false) (hl false)
        · exact IH (l true) (hl true)
      _ ≤ _ := by linarith

theorem noiseProb_le_of_unitDifferences {n : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) {f : Word n → ℝ}
    (hf : UnitDifferences f) {u : ℝ} (hu : 0 < u) {A : Word n → Prop}
    (hA : ∀ z, A z → u ≤ |f z - noiseMean p f|) :
    noiseProb p A ≤ (n : ℝ) / u ^ 2 := by
  apply (le_div_iff₀ (by positivity : 0 < u ^ 2)).mpr
  rw [mul_comm]
  apply (noiseProb_mul_le_mean hp hp₁ (f := fun z => (f z - noiseMean p f) ^ 2)
    (a := u ^ 2) (fun z => sq_nonneg _) ?_).trans (noiseVariance_le hp hp₁ f hf)
  intro z hz
  simpa only [sq_abs] using pow_le_pow_left₀ hu.le (hA z hz) 2

theorem noiseScore_unitDifferences {n : ℕ} (p : ℝ) (S : Finset (Fin n)) :
    UnitDifferences (noiseScore p S) := by
  classical
  intro k z z' hz
  unfold noiseScore
  rw [← Finset.sum_sub_distrib]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k]
    · cases z k <;> cases z' k <;> simp [bit] <;> (apply abs_le.mpr; constructor <;> linarith)
    · intro i _ hi
      rw [hz i hi, sub_self]
    · exact fun h => (h hk).elim
  · rw [Finset.sum_eq_zero (fun i hi => by
      have hne : i ≠ k := fun h => hk (h ▸ hi)
      rw [hz i hne, sub_self])]
    simp

end InfoTheory.PaperProofs.BscUndetectedZeroRateSqrt
