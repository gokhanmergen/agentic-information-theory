import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Achievability
import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.CodeRank
import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Coordinates
import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Signs

/-! # An analytic converse at the `t = 1` Maddah-Ali–Niesen corner

The argument uses a single distinct demand in a file- and user-symmetric Shannon
polymatroid. Its geometric telescope is proved for every allowed width and offset.
The width-two telescope and the diagonal chain bound give the operational converse. -/

namespace InfoTheory.PaperProofs.CodedCachingAnalyticT1

open InfoTheory.Problems.CodedCachingExactTradeoff
open InfoTheory.Known.Certificates.CodedCachingExactTradeoff

/-- All integer file counts in the analytic range, including the two small exceptions. -/
def InRange (N K : ℕ) : Prop :=
  (7 ≤ K ∧ (K-1)^2 ≤ 2*N ∧ N ≤ K.choose 2) ∨
    (N = 5 ∧ K = 4) ∨ (N = 13 ∧ K = 6)

noncomputable def slope (N K : ℕ) : ℝ :=
  ((K : ℝ)*((K : ℝ)-2)+(K : ℝ)*(1/2 : ℝ)^(K-3))/(2*N)

noncomputable def intercept (K : ℕ) : ℝ := (K : ℝ)-3/2+(1/2 : ℝ)^(K-2)

private theorem range_signs {N K : ℕ} (h : InRange N K) :
    2 ≤ K-2 ∧ K < N ∧ CreditSigns N (K-2) := by
  rcases h with ⟨hK, hNl, hNu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hK₁ : 1 ≤ K := by omega
    have hK₂ : 2 ≤ K := by omega
    have hNl' : ((K : ℝ)-1)^2 ≤ 2*N := by
      exact_mod_cast (show (((K-1)^2 : ℕ) : ℝ) ≤ ((2*N : ℕ) : ℝ) by exact_mod_cast hNl)
    have hb : 5 ≤ K-2 := by omega
    have hchoose : 2*K.choose 2 = K*(K-1) := by
      rw [Nat.choose_two_right]
      have h_even : 2 ∣ K * (K-1) := by
        rcases Nat.even_or_odd K with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
        · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
      exact Nat.mul_div_cancel' h_even
    have hNu' : (2 : ℝ)*N ≤ (K : ℝ)*((K : ℝ)-1) := by
      have hnat : 2*N ≤ K*(K-1) := hchoose ▸ Nat.mul_le_mul_left 2 hNu
      exact_mod_cast hnat
    obtain ⟨hN, hS⟩ := creditSigns_general (N := N) hb (by push_cast [Nat.cast_sub hK₂]; nlinarith)
      (by push_cast [Nat.cast_sub hK₂]; nlinarith)
    exact ⟨by omega, by omega, hS⟩
  · exact ⟨by decide, by decide, creditSigns_five_four⟩
  · exact ⟨by decide, by decide, creditSigns_thirteen_six⟩

private theorem slope_pos {N K : ℕ} (hN : 0 < N) (hK : 2 ≤ K) : 0 < slope N K := by
  have hk : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hk₀ : 0 < (K : ℝ) := by linarith
  apply div_pos _ (by positivity)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hk₀.le (sub_nonneg.mpr hk)) (by positivity)

private theorem intercept_eq {N K : ℕ} (hN : 0 < N) (hK : 3 ≤ K) :
    intercept K = ((K : ℝ)-1)/2 + slope N K*((N : ℝ)/K) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hk : (K : ℝ) ≠ 0 := by positivity
  unfold intercept slope
  rw [show K-2 = K-3+1 by omega, pow_succ]
  field_simp
  ring

private theorem converse_rank {N K : ℕ} {M R : ℝ} (hrange : InRange N K)
    (H : CachingRank N K M R) : intercept K ≤ R + slope N K*M := by
  obtain ⟨hb, hN, hS⟩ := range_signs hrange
  have hK : 3 ≤ K := by omega
  have hN₀ : 0 < N := by omega
  let T := centered H.average H.average_symmetric (by omega) hN.le
  have hc := centered_cache_le H.average H.average_symmetric (by omega) hN.le
  have hr := centered_broadcast_le H.average H.average_symmetric (by omega) hN.le
  have hcode : 0 ≤ T.g 0 0 0 + slope N K*T.x 1 0 := by
    let b := K-2
    have hKb : K = b+2 := by dsimp [b]; omega
    clear_value T
    change 2 ≤ b at hb
    change CreditSigns N b at hS
    clear_value b
    subst K
    have h := T.closedForm hb hN hS
    have e : slope N (b+2) = ((b+2 : ℝ)*b+(b+2 : ℝ)*beta (b+1))/(2*N) := by
      simp only [slope, beta, Nat.cast_add, Nat.cast_ofNat, show b+2-3 = b+1-2 by omega]
      ring
    simpa only [e] using h
  have hm := mul_le_mul_of_nonneg_left hc (slope_pos (K := K) hN₀ (by omega)).le
  change T.g 0 0 0 ≤ R-((K : ℝ)-1)/2 at hr
  change slope N K*T.x 1 0 ≤ slope N K*(M-(N : ℝ)/K) at hm
  rw [intercept_eq hN₀ hK]
  linarith only [hcode, hm, hr]

/-- The analytic tradeoff for arbitrary zero-error coded placement and delivery. -/
theorem analytic_converse {N K : ℕ} {M R : ℝ} (hrange : InRange N K)
    (h : IsCodedCachingAchievable N K M R) :
    (K : ℝ)-3/2+(1/2 : ℝ)^(K-2) ≤
      R + ((K : ℝ)*((K : ℝ)-2)+(K : ℝ)*(1/2 : ℝ)^(K-3))/(2*N)*M := by
  change intercept K ≤ R + slope N K*M
  obtain ⟨hb, hN, -⟩ := range_signs hrange
  have hslope := slope_pos (N := N) (K := K) (by omega) (by omega)
  by_contra! hh
  let ε := (intercept K-(R+slope N K*M))/(2*(1+slope N K))
  have hε : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  obtain ⟨F, C, B, hF, hC, hB, hM, hR, place, deliver, dec, hdec⟩ := h.2.2 ε hε
  have hc := converse_rank hrange (code_to_rank hF hC hB place deliver dec hdec hM hR)
  have he : 2*(1+slope N K)*ε = intercept K-(R+slope N K*M) := by
    dsimp [ε]
    field_simp
  nlinarith only [hh, hc, he]

/-- Exact operational MAN rate at `t = 1` throughout the analytic range. -/
theorem exact_corner {N K : ℕ} (hrange : InRange N K) :
    codedCachingOptimalRate N K ((N : ℝ)/K) = ((K : ℝ)-1)/2 := by
  obtain ⟨hb, hN, -⟩ := range_signs hrange
  have hK : 0 < K := by omega
  have hM : 0 ≤ (N : ℝ)/K := by positivity
  apply le_antisymm
  · exact csInf_le (rateSet_bddBelow N K _) (man_achievable N K hK)
  · apply le_csInf (rateSet_nonempty N K hM)
    intro R hR
    have hc := analytic_converse hrange hR
    change intercept K ≤ R + slope N K*((N : ℝ)/K) at hc
    rw [intercept_eq (N := N) (by omega) (by omega)] at hc
    linarith only [hc]

theorem exact_corner_general {N K : ℕ} (hK : 7 ≤ K) (hlo : (K-1)^2 ≤ 2*N)
    (hhi : N ≤ K.choose 2) : codedCachingOptimalRate N K ((N : ℝ)/K) = ((K : ℝ)-1)/2 :=
  exact_corner (Or.inl ⟨hK, hlo, hhi⟩)

theorem exact_corner_five_four : codedCachingOptimalRate 5 4 (5/4) = 3/2 := by
  convert exact_corner (N := 5) (K := 4) (Or.inr (Or.inl ⟨rfl, rfl⟩)) using 1
  all_goals norm_num

theorem exact_corner_thirteen_six : codedCachingOptimalRate 13 6 (13/6) = 5/2 := by
  convert exact_corner (N := 13) (K := 6) (Or.inr (Or.inr ⟨rfl, rfl⟩)) using 1
  all_goals norm_num

run_cmd do
  for result in #[``CachingRank.average_symmetric, ``centered, ``Centered.B₁, ``Centered.G,
      ``analytic_converse, ``exact_corner, ``exact_corner_general, ``exact_corner_five_four, ``exact_corner_thirteen_six] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CodedCachingAnalyticT1
