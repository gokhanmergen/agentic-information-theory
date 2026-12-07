import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Channel
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Comparator

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

/-- Pointwise two-valued comparator associated with an indicator. -/
noncomputable def comparator {A : Type*} (r p : ℝ) (F : A → ℝ) (x : A) : ℝ :=
  p + r * (F x - p)

theorem avg_comparator_phi {A : Type*} [Fintype A] [Nonempty A]
    (r : ℝ) {F : A → ℝ} (hF : ∀ x, F x = 0 ∨ F x = 1) :
    avg (fun x => phi (avg F) (comparator r (avg F) F x)) = G r (avg F) := by
  let p := avg F
  let a := phi p (p * (1 - r))
  let b := phi p (p + r * (1 - p))
  have h (x : A) : phi p (comparator r p F x) = a + (b - a) * F x := by
    rcases hF x with h | h
    · simp [comparator, h, a, show p + -(r * p) = p * (1 - r) by ring]
    · simp [comparator, h, b]
  calc
    _ = avg (fun x => a + (b - a) * F x) := congrArg avg (funext h)
    _ = _ := by rw [avg_add, avg_const, avg_mul_left]; change a + (b - a) * p = _
                unfold G; change _ = p * b + (1 - p) * a; ring

/-- Entropy part of the large-fiber deficit. The moment hypotheses are stated
in terms of the comparator error so they can be supplied by the product-space estimates. -/
theorem deficit_of_moments {A : Type*} [Fintype A] [Nonempty A]
    {r ε : ℝ} {F P : A → ℝ} (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hp0 : 0 < avg F) (hp1 : avg F ≤ 1) (hr : 0 < r) (hrp : r ≤ avg F / 256)
    (hε : 0 ≤ ε) (hP : ∀ x, 0 ≤ P x)
    (hmean : avg (fun x => P x - comparator r (avg F) F x) = 0)
    (hlin : r * (1 - r) * ε ≤ -avg (fun x => F x * (P x - comparator r (avg F) F x)))
    (hsq : avg (fun x => (P x - comparator r (avg F) F x)^2) ≤
      r * -avg (fun x => F x * (P x - comparator r (avg F) F x)))
    (hcube : avg (fun x => |P x - comparator r (avg F) F x|^3) ≤ 125 * r^3 * ε) :
    r^2 * ε / (6 * avg F) ≤ G r (avg F) - avg (fun x => phi (avg F) (P x)) := by
  let p := avg F
  let Q := comparator r p F
  let H := fun x => P x - Q x
  let B := -avg (fun x => F x * H x)
  let m := (255 / 256 : ℝ) * p
  let L := Real.log ((p + r * (1 - p)) / p) - Real.log ((p * (1 - r)) / p)
  have hr1 : r ≤ 1 / 256 := by linarith
  have h1r : (255 / 256 : ℝ) ≤ 1 - r := by linarith
  have hm : 0 < m := by dsimp [m, p]; positivity
  have hq : ∀ x, m ≤ Q x := by
    intro x
    have hf : 0 ≤ F x := by rcases hF x with h | h <;> rw [h] <;> norm_num
    have hmul := mul_nonneg hr.le hf
    have hadd := mul_le_mul_of_nonneg_right h1r hp0.le
    dsimp [Q, comparator, m, p] at *
    linarith only [hmul, hadd]
  have hB : 0 ≤ B := le_trans (by positivity) hlin
  have hb : r^2 * (255 / 256) * ε ≤ r * B := by
    have h := mul_le_mul_of_nonneg_right h1r (show 0 ≤ r^2 * ε by positivity)
    have h' := mul_le_mul_of_nonneg_left hlin hr.le
    dsimp [B, H, Q, p]
    nlinarith only [h, h']
  have hL : (99 / 100 : ℝ) * (r / p) ≤ L := by
    have hupper : p + r * (1 - p) ≤ (257 / 256) * p := by
      change r ≤ p / 256 at hrp
      nlinarith [mul_nonneg hr.le hp0.le]
    have hpos : 0 < p + r * (1 - p) := by
      exact add_pos_of_pos_of_nonneg hp0 (mul_nonneg hr.le (sub_nonneg.mpr hp1))
    calc
      _ ≤ r / ((257 / 256 : ℝ) * p) := by
        rw [show r / ((257 / 256 : ℝ) * p) = (256 / 257 : ℝ) * (r / p) by
          have : p ≠ 0 := hp0.ne'; field_simp]
        exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hr.le hp0.le)
      _ ≤ r / (p + r * (1 - p)) := div_le_div_of_nonneg_left hr.le hpos hupper
      _ ≤ L := comparator_log_gap hp0 hr.le (by linarith)
  have hlinear : avg (fun x => Real.log (Q x / p) * H x) = -(L * B) := by
    have hf (x : A) : Real.log (Q x / p) * H x =
        Real.log ((p * (1 - r)) / p) * H x + L * (F x * H x) := by
      rcases hF x with h | h
      · simp [Q, comparator, h, show p + -(r * p) = p * (1 - r) by ring]
      · simp [Q, comparator, h, L]; ring
    rw [show (fun x => Real.log (Q x / p) * H x) = _ from funext hf,
      avg_add, avg_mul_left, avg_mul_left]
    change avg H = 0 at hmean
    rw [hmean]
    dsimp [B]
    ring
  have hbreg : avg (fun x => phi p (P x)) - G r p - -(L * B) ≤
      (1 / (2 * m)) * avg (fun x => (H x)^2) +
      (1 / (2 * m^2)) * avg (fun x => |H x|^3) := by
    rw [← hlinear, ← avg_comparator_phi r hF, ← avg_sub, ← avg_sub, ← avg_mul_left,
      ← avg_mul_left, ← avg_add]
    apply avg_mono
    intro x
    have hqpos := hm.trans_le (hq x)
    have hsqle := div_le_div_of_nonneg_left (sq_nonneg (H x)) (by positivity : 0 < 2 * m)
      (mul_le_mul_of_nonneg_left (hq x) (by norm_num : (0 : ℝ) ≤ 2))
    have hcubele : |H x|^3 / (2 * Q x^2) ≤ |H x|^3 / (2 * m^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact hq x)
    exact (phi_bregman_le hp0 hqpos (hP x)).trans
      (by simpa only [one_div_mul_eq_div] using add_le_add hsqle hcubele)
  have hsq' : (1 / (2 * m)) * avg (fun x => (H x)^2) ≤ (51 / 100) * (r * B / p) := by
    calc
      _ ≤ (1 / (2 * m)) * (r * B) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (128 / 255) * (r * B / p) := by
        have : p ≠ 0 := hp0.ne'
        dsimp [m]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hBcube : avg (fun x => |H x|^3) ≤ 126 * r^2 * B := by
    refine hcube.trans ?_
    have hsmall := mul_le_mul_of_nonneg_right
      (show (125 : ℝ) ≤ 126 * (255 / 256) by norm_num)
      (show 0 ≤ r^3 * ε by positivity)
    have hlarge := mul_le_mul_of_nonneg_right hb (show 0 ≤ 126 * r by positivity)
    nlinarith only [hsmall, hlarge]
  have hcube' : (1 / (2 * m^2)) * avg (fun x => |H x|^3) ≤ (1 / 4) * (r * B / p) := by
    have hratio : r / p ≤ 1 / 256 := (div_le_iff₀ hp0).mpr (by linarith [hrp])
    calc
      _ ≤ (1 / (2 * m^2)) * (126 * r^2 * B) := mul_le_mul_of_nonneg_left hBcube (by positivity)
      _ = (63 / (255 / 256)^2) * (r / p) * (r * B / p) := by
        have : p ≠ 0 := hp0.ne'
        dsimp [m]
        field_simp
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (63 / (255 / 256)^2) * (1 / 256) := mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ ≤ _ := by norm_num
  have hmain : (1 / 5) * (r * B / p) ≤ G r p - avg (fun x => phi p (P x)) := by
    have h := mul_le_mul_of_nonneg_right hL hB
    have hz : 0 ≤ r * B / p := by positivity
    rw [show (99 / 100 : ℝ) * (r / p) * B = 99 / 100 * (r * B / p) by ring] at h
    linarith only [h, hbreg, hsq', hcube', hz]
  refine le_trans ?_ hmain
  change r^2 * ε / (6 * p) ≤ _
  have hp : 0 < p := hp0
  rw [show r^2 * ε / (6 * p) = ((1 / 6) * (r^2 * ε)) / p by field_simp,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  have hh := mul_le_mul_of_nonneg_right
    (show (1 / 6 : ℝ) ≤ (1 / 5) * (255 / 256) by norm_num)
    (show 0 ≤ r^2 * ε by positivity)
  have hh' := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 / 5 by norm_num)
  nlinarith only [hh, hh']

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise
