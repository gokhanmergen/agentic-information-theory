import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Linear telescopes on the MAN-centered Shannon inequalities. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.CodedCachingAnalyticT1

/-- The centered coordinates and the elemental inequalities used by the analytic converse.
All indices outside the indicated domains are immaterial. -/
structure Centered (N K : ℕ) where
  x : ℕ → ℕ → ℝ
  g : ℕ → ℕ → ℕ → ℝ
  xzero : ∀ f ≤ N, x 0 f = 0
  xfull : ∀ a ≤ K, x a N = 0
  xall : ∀ f ≤ N, x K f ≤ 0
  gfull : ∀ a ≤ K, g a K (N - K) = 0
  iwxr : ∀ a m r, a ≤ m → m ≤ K → r < N - K →
    g a m (r + 1) + x a (m + r) ≤ g a m r + x a (m + r + 1)
  iwxd : ∀ m r, m < K → r ≤ N - K →
    g m (m + 1) r + x m (m + r) ≤ g m m r + x m (m + r + 1)
  izx : ∀ a m r, a ≤ m → m < K → r ≤ N - K →
    g (a + 1) (m + 1) r + x a (m + r) ≤ g a m r + x (a + 1) (m + r)
  izzoo : ∀ a m r, a + 2 ≤ m → m ≤ K → r ≤ N - K →
    g a m r + g (a + 2) m r ≤ 2 * g (a + 1) m r
  izzon : ∀ a m r, a + 1 ≤ m → m < K → r ≤ N - K →
    g a m r + g (a + 2) (m + 1) r ≤ g (a + 1) m r + g (a + 1) (m + 1) r
  xww : ∀ a f, a ≤ K → f + 2 ≤ N →
    x a f + x a (f + 2) ≤ 2 * x a (f + 1)
  xzz : ∀ a f, a + 2 ≤ K → f ≤ N →
    x a f + x (a + 2) f ≤ 2 * x (a + 1) f

variable {N K : ℕ}

private theorem telescoping {a b : ℕ} {f t : ℕ → ℝ}
    (hab : a ≤ b) (step : ∀ i, a ≤ i → i < b → f (i+1) + t i ≤ f i) :
    f b + ∑ i ∈ Ico a b, t i ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have h := ih (fun i hi hj => step i hi (by omega))
    linarith [step b hab (by omega)]

theorem Centered.shift (H : Centered N K) {a m s r : ℕ}
    (ha : a ≤ m) (hm : m ≤ K) (hs : s ≤ r) (hr : r ≤ N - K) :
    H.g a m r + H.x a (m+s) ≤ H.g a m s + H.x a (m+r) := by
  induction r, hs using Nat.le_induction with
  | base => rfl
  | succ r hs ih =>
    have t := H.iwxr a m r ha hm (by omega)
    have u := ih (by omega)
    simpa [Nat.add_assoc] using (show H.g a m (r+1) + H.x a (m+s) ≤
      H.g a m s + H.x a (m+r+1) by linarith)

theorem Centered.terminal (H : Centered N K) (hKN : K ≤ N)
    {a r : ℕ} (ha : a ≤ K) (hr : r ≤ N-K) : H.x a (K+r) ≤ H.g a K r := by
  have h := H.shift ha le_rfl hr le_rfl
  rw [show K + (N - K) = N by omega, H.gfull a ha, H.xfull a ha] at h
  simpa using h

theorem Centered.diagonalWalk (H : Centered N K) {d a b r : ℕ}
    (hd : d ≤ a) (hab : a ≤ b) (hb : b ≤ K) (hr : r ≤ N-K) :
    H.g (b-d) b r + ∑ j ∈ Ico a b, (H.x (j-d) (j+r) - H.x (j-d+1) (j+r))
      ≤ H.g (a-d) a r := by
  apply telescoping (f := fun j => H.g (j-d) j r) hab
  intro i hi hj
  have h := H.izx (i-d) i r (by omega) (by omega) hr
  rw [show i+1-d = i-d+1 by omega]
  linarith

theorem Centered.B₁ (H : Centered N K) (hKN : K ≤ N) :
    H.x K K + ∑ j ∈ range K, (H.x j j - H.x (j+1) j) ≤ H.g 0 0 0 := by
  have h := H.diagonalWalk (d := 0) (a := 0) (b := K) (r := 0)
    (by omega) (by omega) le_rfl (by omega)
  have ht := H.terminal hKN (a := K) (r := 0) le_rfl (by omega)
  have h' : H.g K K 0 + ∑ j ∈ range K, (H.x j j - H.x (j+1) j) ≤ H.g 0 0 0 := by
    simpa using h
  have ht' : H.x K K ≤ H.g K K 0 := by simpa using ht
  exact (add_le_add_left ht' _).trans h'

/-- A concave sequence dominates the secant from its first to its last entry. -/
theorem secant_last (f : ℕ → ℝ) (s d : ℕ) (hd : 1 ≤ d)
    (step : ∀ i < d-1, f (s+i) + f (s+i+2) ≤ 2 * f (s+i+1)) :
    f s + ((d : ℝ)-1) * f (s+d) ≤ d * f (s+d-1) := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have h := ih (fun i hi => step i (by omega))
    have t := step (d-1) (by omega)
    rw [show s+(d-1)+2 = s+(d+1) by omega, show s+(d-1)+1 = s+d by omega] at t
    rw [show s+(d-1) = s+d-1 by omega] at t
    push_cast
    rw [show s+(d+1)-1 = s+d by omega]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hdR)]

private theorem Centered.prefix (H : Centered N K) (useV : Bool) {b : ℕ}
    (hb : 1 ≤ b) (hbK : b ≤ K) :
    H.g b b 0 + ∑ j ∈ Ico 1 b,
      (if useV then H.x j j - H.x (j+1) j else H.x (j-1) j - H.x j j)
      ≤ H.g 1 1 0 := by
  apply telescoping (f := fun j => H.g j j 0) hb
  intro i hi hj
  cases useV
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := H.izx (i-1) i 0 (by omega) (by omega) (by omega)
    have t := H.izzon (i-1) i 0 (by omega) (by omega) (by omega)
    simp only [Nat.add_zero] at h
    rw [show i-1+1 = i by omega] at h t
    rw [show i-1+2 = i+1 by omega] at t
    linarith
  · simp
    have h := H.izx i i 0 le_rfl (by omega) (by omega)
    simp only [Nat.add_zero] at h
    linarith

/-- The geometric telescope, in both prefix variants. -/
theorem Centered.G (H : Centered N K) (hKN : K ≤ N) (useV : Bool)
    {d k r : ℕ} (hd : 2 ≤ d) (hdk : d-1 ≤ k) (hk : k < K) (hr : r ≤ N-K) :
    let ρ : ℝ := ((d : ℝ)-1)/d
    (∑ j ∈ Ico 1 k, (if useV then H.x j j - H.x (j+1) j else H.x (j-1) j - H.x j j))
      + (H.x k k - H.x k (k+1+r))
      + (ρ^(K-1-k) * H.x (K-1) (K+r) + (1-ρ^(K-1-k)) * H.x (K-d) (K+r))
      + ∑ j ∈ Ico (k+1) K,
          ((1-ρ^(j-k)) * (H.x (j-d) (j+r) - H.x (j-d+1) (j+r)) +
            ρ^(j-k) * (H.x j (j+r) - H.x j (j+1+r)))
      ≤ H.g 1 1 0 := by
  dsimp only
  let ρ : ℝ := ((d : ℝ)-1)/d
  change _ ≤ H.g 1 1 0
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have ρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have ρ₁ : ρ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (d : ℝ))).2
    linarith
  let A (j : ℕ) := H.g (j-1) j r
  let B (j : ℕ) := H.g (j-d) j r
  let X (j : ℕ) := H.x (j-d) (j+r) - H.x (j-d+1) (j+r)
  let Y (j : ℕ) := H.x j (j+r) - H.x j (j+1+r)
  have hstep : ∀ j, k+1 ≤ j → j < K →
      (1-ρ^(j-k))*B (j+1) + ρ^(j-k)*A (j+1)
        + ((1-ρ^(j-k))*X j + ρ^(j-k)*Y j)
      ≤ (1-ρ^(j-1-k))*B j + ρ^(j-1-k)*A j := by
    intro j hj hjK
    have hc := secant_last (fun a => H.g a j r) (j-d) d (by omega)
      (fun i hi => by
        simpa [Nat.add_assoc] using H.izzoo (j-d+i) j r (by omega) (by omega) hr)
    rw [show j-d+d = j by omega] at hc
    have conc : (1-ρ) * B j + ρ * H.g j j r ≤ A j := by
      dsimp [ρ, A, B]
      apply (le_of_sub_nonneg)
      have hdpos : 0 < (d : ℝ) := by positivity
      apply nonneg_of_mul_nonneg_left _ hdpos
      calc
        _ = (d : ℝ) * H.g (j-1) j r -
            (H.g (j-d) j r + ((d : ℝ)-1) * H.g j j r) := by field_simp; ring
        _ ≥ 0 := sub_nonneg.mpr hc
    have bx : B (j+1) + X j ≤ B j := by
      dsimp [B, X]
      rw [show j+1-d = j-d+1 by omega]
      linarith [H.izx (j-d) j r (by omega) hjK hr]
    have ay : A (j+1) + Y j ≤ H.g j j r := by
      dsimp [A, Y]
      rw [show j+1+r = j+r+1 by omega]
      linarith [H.iwxd j r hjK hr]
    have hpow : ρ^(j-k) = ρ^(j-1-k)*ρ := by
      rw [show j-k = j-1-k+1 by omega, pow_succ]
    have bpart := mul_le_mul_of_nonneg_left bx
      (sub_nonneg.mpr (pow_le_one₀ ρ₀ ρ₁ : ρ^(j-k) ≤ 1))
    have apart := mul_le_mul_of_nonneg_left ay (pow_nonneg ρ₀ (j-k))
    have cpart := mul_le_mul_of_nonneg_left conc (pow_nonneg ρ₀ (j-1-k))
    rw [hpow] at bpart apart ⊢
    linear_combination bpart + apart + cpart
  let state (j : ℕ) := (1-ρ^(j-1-k))*B j + ρ^(j-1-k)*A j
  have hwalk := telescoping (a := k+1) (b := K) (f := state)
    (t := fun j => (1-ρ^(j-k))*X j + ρ^(j-k)*Y j) (by omega)
    (fun i hi hj => by
      simpa only [state, Nat.add_sub_cancel] using hstep i hi hj)
  have hstate : state (k+1) = H.g k (k+1) r := by simp [state, A]
  rw [hstate] at hwalk
  have hterm : ρ^(K-1-k)*H.x (K-1) (K+r)
      + (1-ρ^(K-1-k))*H.x (K-d) (K+r) ≤ state K := by
    unfold state
    have h₁ := H.terminal hKN (a := K-1) (r := r) (by omega) hr
    have h₂ := H.terminal hKN (a := K-d) (r := r) (by omega) hr
    rw [add_comm]
    exact add_le_add
      (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (pow_le_one₀ ρ₀ ρ₁)))
      (mul_le_mul_of_nonneg_left h₁ (pow_nonneg ρ₀ _))
  have hp := H.prefix useV (b := k) (by omega) (by omega)
  have hs := H.shift (a := k) (m := k) (s := 0) (r := r) le_rfl (by omega) (by omega) hr
  have he := H.iwxd k r hk hr
  change _ + _ + (ρ ^ (K - 1 - k) * _ + (1 - ρ ^ (K - 1 - k)) * _) +
      (∑ j ∈ Ico (k+1) K, ((1-ρ^(j-k))*X j + ρ^(j-k)*Y j)) ≤ _
  simp only [Nat.add_zero] at hs
  rw [show k+r+1 = k+1+r by omega] at he
  linarith

end InfoTheory.PaperProofs.CodedCachingAnalyticT1
