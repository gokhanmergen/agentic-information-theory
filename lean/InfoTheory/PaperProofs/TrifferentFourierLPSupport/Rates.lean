import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Spectral
import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Monomial
import InfoTheory.PaperProofs.TrifferentFourierLPSupport.Profile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset Filter
open scoped BigOperators Topology Classical

namespace InfoTheory.PaperProofs.TrifferentFourierLP

/-- A sequence of nonempty trifferent codes translated into their affine
direction spaces. One may also use larger parent subspaces. -/
structure CodeFamily where
  code : (n : ℕ) → Finset (Word n)
  parent : (n : ℕ) → Submodule (ZMod 3) (Word n)
  nonempty : ∀ n, (code n).Nonempty
  trifferent : ∀ n, Trifferent (code n)
  contained : ∀ n, ∀ x ∈ code n, x ∈ parent n

noncomputable def CodeFamily.rate (F : CodeFamily) (n : ℕ) : ℝ :=
  Real.log (F.code n).card / (n : ℝ) / Real.log 3

noncomputable def CodeFamily.relativeDimension (F : CodeFamily) (n : ℕ) : ℝ :=
  (Module.finrank (ZMod 3) (F.parent n) : ℝ) / n

noncomputable def CodeFamily.densityDefect (F : CodeFamily) (n : ℕ) : ℝ :=
  (F.relativeDimension n - F.rate n) * Real.log 3

private lemma CodeFamily.parent_card (F : CodeFamily) (n : ℕ) :
    Fintype.card (F.parent n).toAddSubgroup = 3 ^ Module.finrank (ZMod 3) (F.parent n) := by
  change Fintype.card (F.parent n) = _
  rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]

/-- The normalized density defect equals the logarithm of the inverse affine
density divided by blocklength. -/
theorem CodeFamily.densityDefect_eq (F : CodeFamily) {n : ℕ} (hn : 0 < n) :
    F.densityDefect n = -Real.log (density (F.code n) (F.parent n).toAddSubgroup) / n := by
  have hc : (0 : ℝ) < (F.code n).card := Nat.cast_pos.mpr (F.nonempty n).card_pos
  have hp : (0 : ℝ) < Fintype.card (F.parent n).toAddSubgroup := by positivity
  unfold CodeFamily.densityDefect CodeFamily.rate CodeFamily.relativeDimension density
  rw [Real.log_div hc.ne' hp.ne', F.parent_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne',
    (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  ring

theorem CodeFamily.densityDefect_le_of_exp_le (F : CodeFamily) {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hs : Real.exp (-s * n) ≤ density (F.code n) (F.parent n).toAddSubgroup) :
    F.densityDefect n ≤ s := by
  have h := Real.log_le_log (Real.exp_pos _) hs
  rw [Real.log_exp] at h
  rw [F.densityDefect_eq hn, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  linarith

set_option maxHeartbeats 1200000 in
/-- Normalize the discrete Rayleigh bounds at a fixed relative radius. -/
theorem hamming_ball_eventual_witness {b θ : ℝ} (hb : 0 < b) (hbn : b < 1)
    (hθ : θ < b + 2 * Real.sqrt (2 * (1 - b) * b)) :
    ∀ᶠ n : ℕ in atTop, ∃ h : Word n → ℝ, h ≠ 0 ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x, ⌊b * n⌋₊ < weight x → h x = 0) ∧
      ∀ x, (θ * n) * h x ≤ adjacency h x := by
  let fn (n : ℕ) : ℕ := ⌊b * n⌋₊
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfn : Tendsto (fun n : ℕ => (fn n : ℝ) / n) atTop (𝓝 b) :=
    (tendsto_nat_floor_mul_div_atTop hb.le).comp hn
  have hfl : Tendsto fn atTop atTop := tendsto_nat_floor_atTop.comp (hn.const_mul_atTop hb)
  have hL : Tendsto (fun L : ℕ => b + 2 * (L : ℝ) / (L + 1) * Real.sqrt (2 * (1 - b) * b))
      atTop (𝓝 (b + 2 * Real.sqrt (2 * (1 - b) * b))) := by
    have hden := hn.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have hvan : Tendsto (fun L : ℕ => (1 : ℝ) / ((L : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have he (L : ℕ) : 2 * (L : ℝ) / (L + 1) = 2 * (1 - 1 / (L + 1)) := by
      field_simp
      ring
    have hsub : Tendsto (fun L : ℕ => (1 : ℝ) - 1 / ((L : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hvan
    have htest := (tendsto_const_nhds (x := b)).add
      ((hsub.const_mul (2 : ℝ)).mul_const (Real.sqrt (2 * (1 - b) * b)))
    rw [mul_one] at htest
    refine htest.congr fun L => ?_
    rw [he]
  obtain ⟨L, hL⟩ := (hL.eventually (lt_mem_nhds hθ)).exists
  let an (n : ℕ) := fn n - L
  have hF : ∀ᶠ n in atTop, L ≤ fn n := hfl.eventually_ge_atTop L
  have ha : Tendsto (fun n : ℕ => (an n : ℝ) / n) atTop (𝓝 b) := by
    refine (show Tendsto (fun n => (fn n : ℝ) / n - (L : ℝ) / n) atTop (𝓝 b) from
      by simpa using hfn.sub (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ))).congr' ?_
    filter_upwards [hF] with n hn
    dsimp [an]
    rw [Nat.cast_sub hn, sub_div]
  have hp (n : ℕ) : fn n ≤ n := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (by positivity : 0 ≤ b * (n : ℝ))).mpr
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hscale : Tendsto (fun n : ℕ => (an n : ℝ) / n +
      2 * (L : ℝ) / (L + 1) *
        Real.sqrt (2 * (1 - (fn n : ℝ) / n) * ((an n : ℝ) / n + 1 / n)))
      atTop (𝓝 (b + 2 * (L : ℝ) / (L + 1) * Real.sqrt (2 * (1 - b) * b))) := by
    refine ha.add (Tendsto.const_mul _ (Filter.Tendsto.sqrt ?_))
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.sub hfn)).mul
      (ha.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)))
  filter_upwards [hF, eventually_gt_atTop 0, hscale.eventually (lt_mem_nhds hL)] with n hfn hn hmargin
  obtain ⟨eigenvalue, h, hne, hp', hs, he, hlow⟩ := hamming_ball_eigenvalue_lower_bound
    (hp n) (Nat.sub_le (fn n) L)
  have hdiff : fn n - an n = L := by dsimp [an]; omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcoeff : θ * n ≤ eigenvalue := by
    apply le_trans _ hlow
    rw [show fn n - (fn n - L) = L by exact hdiff]
    have hroot :
        Real.sqrt (2 * (1 - (fn n : ℝ) / n) * ((an n : ℝ) / n + 1 / n)) * n =
          Real.sqrt (2 * ((n : ℝ) - fn n) * (an n + 1)) := by
      have hnon : 0 ≤ 1 - (fn n : ℝ) / n := by
        exact sub_nonneg.mpr ((div_le_one hn').mpr (Nat.cast_le.mpr (hp n)))
      calc
        _ = Real.sqrt (2 * (1 - (fn n : ℝ) / n) * ((an n : ℝ) / n + 1 / n)) *
            Real.sqrt ((n : ℝ) ^ 2) := by rw [Real.sqrt_sq hn'.le]
        _ = _ := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp <;> ring
    have hm := mul_le_mul_of_nonneg_right hmargin.le hn'.le
    rwa [add_mul, mul_assoc, hroot, div_mul_cancel₀ _ hn'.ne'] at hm
  exact ⟨h, hne, hp', hs, fun x => (mul_le_mul_of_nonneg_right hcoeff (hp' x)).trans (he x)⟩

private theorem CodeFamily.rate_le_ball (F : CodeFamily) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {R δ b : ℝ}
    (hR : Tendsto F.rate l (𝓝 R)) (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ 2 / 3)
    (hspec : 2 - 3 * δ < b + 2 * Real.sqrt (2 * (1 - b) * b))
    (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hshort : ∀ᶠ n in l, ∀ u ∈ F.parent n, u ≠ 0 → (weight u : ℝ) < δ * n →
      overlap (F.code n) (F.parent n).toAddSubgroup u ≤ η n)
    (hvan : Tendsto (fun n => η n / density (F.code n) (F.parent n).toAddSubgroup ^ 2)
      l (𝓝 0)) :
    R ≤ ternaryEntropy b := by
  let β := b + 2 * Real.sqrt (2 * (1 - b) * b)
  let c := (β - (2 - 3 * δ)) / 6
  let θ := 2 - 3 * δ + 3 * c
  have hc : 0 < c := by dsimp [c, β]; linarith
  have hθ : θ < β := by dsimp [θ, c]; linarith
  have hηe := hvan.eventually (gt_mem_nhds (show (0 : ℝ) < c / (2 * δ) by positivity))
  have hs := (hamming_ball_eventual_witness hb (by linarith) hθ).filter_mono hl
  have hM : 0 < 2 * δ / c := by positivity
  have hevent : ∀ᶠ n in l, F.rate n ≤ ternaryEntropy b +
      Real.log (2 * δ / c) / (n : ℝ) / Real.log 3 := by
    filter_upwards [(eventually_gt_atTop 0).filter_mono hl, hshort, hηe, hs] with n hn hshort hηe hs
    obtain ⟨h, hh, hp, hsup, hhA⟩ := hs
    let C := F.code n
    let V := (F.parent n).toAddSubgroup
    let ρ := density C V
    have hρ : 0 < ρ := div_pos (Nat.cast_pos.mpr (F.nonempty n).card_pos) (by positivity)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hgap : δ * n * η n < c * n * ρ ^ 2 / 2 := by
      have he : η n < c / (2 * δ) * ρ ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hρ)).mp hηe
      rw [div_mul_eq_mul_div] at he
      have he' := (lt_div_iff₀ (show 0 < 2 * δ by positivity)).mp he
      nlinarith only [mul_lt_mul_of_pos_right he' hn']
    have hcρ : 0 < c * n * ρ ^ 2 := mul_pos (mul_pos hc hn') (sq_pos_of_pos hρ)
    have hstrict : δ * n * η n < c * n * ρ ^ 2 :=
      hgap.trans (half_lt_self hcρ)
    have heq : (θ * n - 2 * n + 3 * (δ * n)) / 3 = c * n := by dsimp [θ]; ring
    have hbound := fourier_overlap_bound C V (F.nonempty n) (F.contained n)
      h hh hp (mul_pos hδ hn') (hη n) hhA hshort (by rw [heq]; exact hstrict)
    rw [heq] at hbound
    have hcoeff : δ * n * ρ ^ 2 / (c * n * ρ ^ 2 - δ * n * η n) ≤ 2 * δ / c := by
      rw [div_le_div_iff₀ (sub_pos.mpr hstrict) hc]
      nlinarith only [mul_lt_mul_of_pos_right hgap hδ]
    have hcard : (C.card : ℝ) ≤ 2 * δ / c * (3 : ℝ) ^ ((n : ℝ) * ternaryEntropy b) := by
      refine hbound.trans ((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans ?_)
      apply mul_le_mul_of_nonneg_left _ hM.le
      refine (Nat.cast_le.mpr (card_le_card ?_)).trans
        (hamming_ball_card_le hb hb' (Nat.floor_le (by positivity)))
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, not_lt.mp (fun hlt => (mem_filter.mp hx).2 (hsup x hlt))⟩
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (F.nonempty n).card_pos) hcard
    rw [Real.log_mul hM.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num)] at hlog
    dsimp [rate, C] at *
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mpr
    apply (div_le_iff₀ hn').mpr
    convert hlog using 1
    field_simp
    ring
  have hlim := (tendsto_const_nhds (x := ternaryEntropy b)).add
    (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (2 * δ / c))).div_const (Real.log 3)).mono_left hl)
  exact le_of_tendsto_of_tendsto hR (by simpa using hlim) hevent

private lemma exp_rate_sub (F : CodeFamily) {n : ℕ} (hn : 0 < n)
    (B : ℝ) :
    Real.exp ((n : ℝ) * (B + (F.relativeDimension n - 2 * F.rate n) * Real.log 3)) =
      Real.exp ((n : ℝ) * B) * (Fintype.card (F.parent n).toAddSubgroup : ℝ) / (F.code n).card ^ 2 := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h₃ : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have he : (n : ℝ) * (B + (F.relativeDimension n - 2 * F.rate n) * Real.log 3) =
      n * B + Module.finrank (ZMod 3) (F.parent n) * Real.log 3 - 2 * Real.log (F.code n).card := by
    unfold CodeFamily.relativeDimension CodeFamily.rate
    field_simp
    ring
  have hl : Real.exp (2 * Real.log (F.code n).card) = ((F.code n).card : ℝ) ^ 2 := by
    simpa [Real.exp_log (Nat.cast_pos.mpr (F.nonempty n).card_pos)] using
      Real.exp_nat_mul (Real.log (F.code n).card) 2
  rw [he, Real.exp_sub, Real.exp_add, hl, Real.exp_nat_mul (Real.log 3), Real.exp_log (by norm_num),
    F.parent_card, Nat.cast_pow, Nat.cast_ofNat]

private lemma exp_negative_rate {l : Filter ℕ} (hl : l ≤ atTop) {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a l (𝓝 L)) (hL : L < 0) :
    Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * a n)) l (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have hu := ha.eventually (gt_mem_nhds (show L < L / 2 by linarith))
  have hv : Tendsto (fun n : ℕ => L / 2 * (n : ℝ)) l atBot :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)).mono_left hl
  refine tendsto_atBot_mono' _ ?_ hv
  filter_upwards [hu] with n hu
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α := ℝ) n)

/-- The support-rank cutoff yields the first-LP bound at every admissible
ball radius. Rates and dimensions are normalized per ternary coordinate. -/
theorem rate_le_ball_of_dimension_along (F : CodeFamily) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {R κ δ b : ℝ}
    (hR : Tendsto F.rate l (𝓝 R))
    (hκ : Tendsto F.relativeDimension l (𝓝 κ))
    (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ 2 / 3)
    (hspec : 2 - 3 * δ < b + 2 * Real.sqrt (2 * (1 - b) * b))
    (hcut : δ * Real.log 2 < (2 * R - κ) * Real.log 3) :
    R ≤ ternaryEntropy b := by
  let η (n : ℕ) : ℝ := (3 / 2) * (2 : ℝ) ^ (δ * n) /
    Fintype.card (F.parent n).toAddSubgroup
  have hη (n : ℕ) : 0 ≤ η n := by unfold η; positivity
  have hshort (n : ℕ) (u : Word n) (_hu : u ∈ F.parent n) (hne : u ≠ 0)
      (hw : (weight u : ℝ) < δ * n) :
      overlap (F.code n) (F.parent n).toAddSubgroup u ≤ η n := by
    unfold overlap η
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hr := repeated_card_odd (F.trifferent n) hne
    have hr' : 2 * ((repeated (F.code n) u).card : ℝ) ≤ 3 * (2 : ℝ) ^ weight u := by
      exact_mod_cast hr
    have he : (2 : ℝ) ^ weight u ≤ (2 : ℝ) ^ (δ * n) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw.le
    linarith
  refine F.rate_le_ball hl hR hδ hb hb' hspec η hη (Eventually.of_forall hshort) ?_
  have hlim : Tendsto (fun n => δ * Real.log 2 +
      (F.relativeDimension n - 2 * F.rate n) * Real.log 3) l
      (𝓝 (δ * Real.log 2 + (κ - 2 * R) * Real.log 3)) :=
    tendsto_const_nhds.add ((hκ.sub (hR.const_mul 2)).mul_const _)
  have hneg : δ * Real.log 2 + (κ - 2 * R) * Real.log 3 < 0 := by linarith
  have hconv := (exp_negative_rate hl hlim hneg).const_mul (3 / 2 : ℝ)
  rw [mul_zero] at hconv
  refine hconv.congr' ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
  rw [exp_rate_sub F hn]
  dsimp [η, density]
  rw [Real.rpow_def_of_pos (by norm_num),
    show (n : ℝ) * (δ * Real.log 2) = Real.log 2 * (δ * n) by ring]
  have hm : (F.code n).card ≠ 0 := (F.nonempty n).card_ne_zero
  have hN : Fintype.card (F.parent n).toAddSubgroup ≠ 0 := Fintype.card_ne_zero
  field_simp [Nat.cast_ne_zero.mpr hm, Nat.cast_ne_zero.mpr hN] <;> ring

/-- The monomial cutoff yields the stronger first-LP bound close to full density. -/
theorem rate_le_ball_of_monomials_along (F : CodeFamily) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {R κ δ b t : ℝ}
    (hR : Tendsto F.rate l (𝓝 R))
    (hκ : Tendsto F.relativeDimension l (𝓝 κ))
    (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ 2 / 3)
    (hspec : 2 - 3 * δ < b + 2 * Real.sqrt (2 * (1 - b) * b))
    (ht : 0 < t) (ht' : t < 1)
    (hcut : κ * (Real.log (1 + t + t ^ 2) + Real.log 3) - δ / 2 * Real.log t <
      (2 * Real.log 3) * R) :
    R ≤ ternaryEntropy b := by
  let k (n : ℕ) := Module.finrank (ZMod 3) (F.parent n)
  let η (n : ℕ) : ℝ := 3 * (1 + t + t ^ 2) ^ k n * t ^ (-(δ * n) / 2) /
    Fintype.card (F.parent n).toAddSubgroup
  have hη (n : ℕ) : 0 ≤ η n := by unfold η; positivity
  have hshort (n : ℕ) (u : Word n) (_hu : u ∈ F.parent n) (hne : u ≠ 0)
      (hw : (weight u : ℝ) < δ * n) :
      overlap (F.code n) (F.parent n).toAddSubgroup u ≤ η n := by
    unfold overlap η
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hr := repeated_card_subspace (F.trifferent n) hne (F.parent n)
      (F.contained n) (Module.finBasis (ZMod 3) (F.parent n))
    have hr' : ((repeated (F.code n) u).card : ℝ) ≤
        3 * (monomCount (k n) (weight u / 2) : ℝ) := by exact_mod_cast hr
    refine hr'.trans ?_
    have hh := monomCount_le_weighted (k n) (weight u / 2) ht ht'.le
    rw [div_eq_mul_inv, ← Real.rpow_natCast t (weight u / 2), ← Real.rpow_neg ht.le] at hh
    have hdeg : (2 : ℝ) * ((weight u / 2 : ℕ) : ℝ) ≤ (weight u : ℝ) := by
      exact_mod_cast (show 2 * (weight u / 2) ≤ weight u by omega)
    rw [mul_assoc]
    gcongr
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht'.le (by linarith)) (by positivity))
  refine F.rate_le_ball hl hR hδ hb hb' hspec η hη (Eventually.of_forall hshort) ?_
  have hcert : Tendsto (fun n => F.relativeDimension n * (Real.log (1 + t + t ^ 2) + Real.log 3) -
      (2 * Real.log 3) * F.rate n - δ / 2 * Real.log t) l
      (𝓝 (κ * (Real.log (1 + t + t ^ 2) + Real.log 3) - (2 * Real.log 3) * R -
        δ / 2 * Real.log t)) :=
    ((hκ.mul_const _).sub (hR.const_mul _)).sub tendsto_const_nhds
  have hneg : κ * (Real.log (1 + t + t ^ 2) + Real.log 3) -
      (2 * Real.log 3) * R - δ / 2 * Real.log t < 0 := by linarith
  have hconv := (exp_negative_rate hl hcert hneg).const_mul (3 : ℝ)
  rw [mul_zero] at hconv
  refine hconv.congr' ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono hl] with n hn
  let B := F.relativeDimension n * Real.log (1 + t + t ^ 2) - δ / 2 * Real.log t
  have he : F.relativeDimension n * (Real.log (1 + t + t ^ 2) + Real.log 3) -
      (2 * Real.log 3) * F.rate n - δ / 2 * Real.log t =
      B + (F.relativeDimension n - 2 * F.rate n) * Real.log 3 := by
    unfold B
    ring
  have hB : Real.exp ((n : ℝ) * B) =
      (1 + t + t ^ 2) ^ k n * t ^ (-(δ * n) / 2) := by
    have he : (n : ℝ) * B =
        (k n : ℝ) * Real.log (1 + t + t ^ 2) + (-(δ * n) / 2) * Real.log t := by
      unfold B CodeFamily.relativeDimension k
      field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
      ring
    rw [he, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity),
      Real.rpow_def_of_pos ht, mul_comm (-(δ * n) / 2) (Real.log t)]
  rw [he, exp_rate_sub F hn, hB]
  dsimp [η, density]
  have hm : (F.code n).card ≠ 0 := (F.nonempty n).card_ne_zero
  have hN : Fintype.card (F.parent n).toAddSubgroup ≠ 0 := Fintype.card_ne_zero
  field_simp [Nat.cast_ne_zero.mpr hm, Nat.cast_ne_zero.mpr hN] <;> ring

/-- The dimension cutoff for sequences with a limiting rate and dimension. -/
theorem rate_le_ball_of_dimension (F : CodeFamily) {R κ δ b : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R))
    (hκ : Tendsto F.relativeDimension atTop (𝓝 κ))
    (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ 2 / 3)
    (hspec : 2 - 3 * δ < ballProfile b)
    (hcut : δ * Real.log 2 < (2 * R - κ) * Real.log 3) :
    R ≤ ternaryEntropy b :=
  rate_le_ball_of_dimension_along F le_rfl hR hκ hδ hb hb' hspec hcut

private lemma le_M3_of_le_entropy {R δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (2 / 3))
    (h : ∀ b, 0 < b → b ≤ 2 / 3 → 2 - 3 * δ < ballProfile b → R ≤ ternaryEntropy b) :
    R ≤ M3 δ := by
  obtain ⟨hb, hp⟩ := radius_profile ⟨hδ.1.le, hδ.2.le⟩
  have hb' : firstLPRadius δ < 2 / 3 := by
    refine lt_of_le_of_ne hb.2 ?_
    intro he
    rw [he, ballProfile] at hp
    have hs : Real.sqrt (2 * (1 - (2 / 3 : ℝ)) * (2 / 3)) = 2 / 3 := by
      rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    rw [hs] at hp
    linarith [hδ.1]
  apply ge_of_tendsto (continuous_ternaryEntropy.continuousWithinAt (s := Set.Ioi (firstLPRadius δ)))
  filter_upwards [Ioo_mem_nhdsGT hb'] with b hb''
  apply h b (hb.1.trans_lt hb''.1) hb''.2.le
  rw [← hp]
  exact ballProfile_strictMonoOn hb ⟨hb.1.trans hb''.1.le, hb''.2.le⟩ hb''.1

private lemma rate_le_one (F : CodeFamily) {R : ℝ} (hR : Tendsto F.rate atTop (𝓝 R)) :
    R ≤ 1 := by
  apply le_of_tendsto hR
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc := Finset.card_le_univ (F.code n)
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  have hl := Real.log_le_log (Nat.cast_pos.mpr (F.nonempty n).card_pos)
    (show ((F.code n).card : ℝ) ≤ (3 : ℝ) ^ n by exact_mod_cast hc)
  rw [Real.log_pow] at hl
  unfold CodeFamily.rate
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3)),
    div_le_iff₀ (Nat.cast_pos.mpr hn), one_mul, mul_comm]
  exact hl

/-- Affine-dimension first-LP bound for a convergent family. -/
theorem rate_le_M3_of_dimension (F : CodeFamily) {R κ : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hκ : Tendsto F.relativeDimension atTop (𝓝 κ)) :
    R ≤ M3 (max 0 (min (2 / 3) ((2 * R - κ) * (Real.log 3 / Real.log 2)))) := by
  let L := min (2 / 3) ((2 * R - κ) * (Real.log 3 / Real.log 2))
  by_cases hL : 0 < L
  · rw [max_eq_right hL.le]
    apply ge_of_tendsto (continuous_M3.continuousWithinAt (x := L) (s := Set.Iio L))
    filter_upwards [Ioo_mem_nhdsLT hL] with δ hδ
    have hδ₁ : δ < 2 / 3 := hδ.2.trans_le (min_le_left _ _)
    have hδ₂ : δ < (2 * R - κ) * (Real.log 3 / Real.log 2) := hδ.2.trans_le (min_le_right _ _)
    apply le_M3_of_le_entropy ⟨hδ.1, hδ₁⟩
    intro b hb hb' hs
    apply rate_le_ball_of_dimension F hR hκ hδ.1 hb hb' hs
    exact (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
      (by simpa only [← mul_div_assoc] using hδ₂)
  · rw [max_eq_left (le_of_not_gt hL), M3_zero]
    exact rate_le_one F hR

private lemma dense_cutoff {R δ : ℝ} (hδ : 0 < δ) (h : δ < 2 * R) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      R * (Real.log (1 + t + t ^ 2) + Real.log 3) - δ / 2 * Real.log t <
        (2 * Real.log 3) * R := by
  let ε := (R - δ / 2) / (2 * R)
  let t := 1 - ε
  have hR : 0 < R := by linarith
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hε' : ε < 1 / 2 := by
    unfold ε
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hscale : 0 < (1 - t) ^ 2 / (3 * t) + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hscale
  have he : ((1 - t) ^ 2 / (3 * t) + 1) = (1 + t + t ^ 2) / (3 * t) := by
    field_simp
    ring
  rw [he, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) ht.ne',
    ← he, add_sub_cancel_right] at hlog
  have htlog := Real.log_le_sub_one_of_pos ht
  have heq : R * (1 - t) = (R - δ / 2) / 2 := by
    dsimp [t, ε]
    field_simp
    ring
  have hsmall : R * ((1 - t) ^ 2 / (3 * t)) < (R - δ / 2) * (1 - t) := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have ht₁ : 1 / 2 < t := by unfold t; linarith
    have hc : R - δ / 2 > 0 := by linarith
    have hmul : 0 < (1 - t) * (R - δ / 2) * (3 * t - 1 / 2) := by
      apply mul_pos (mul_pos (sub_pos.mpr ht') hc)
      linarith
    nlinarith [congrArg (fun x : ℝ => x * (1 - t)) heq]
  refine ⟨t, ht, ht', ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hlog hR.le
  have hh := mul_le_mul_of_nonneg_left htlog (show 0 ≤ R - δ / 2 by linarith)
  linarith

/-- At subexponential inverse density the limiting rate is at most the
unique fixed point of `R ↦ M3 (2 * R)` in `(0,1/3)`. -/
theorem rate_le_denseFixedPoint_along (F : CodeFamily) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {R : ℝ}
    (hR : Tendsto F.rate l (𝓝 R)) (hσ : Tendsto F.densityDefect l (𝓝 0)) :
    R ≤ denseFixedPoint := by
  have hκ : Tendsto F.relativeDimension l (𝓝 R) := by
    refine (show Tendsto (fun n => F.densityDefect n / Real.log 3 + F.rate n) l (𝓝 R)
      from by simpa using (hσ.div_const (Real.log 3)).add hR).congr fun n => ?_
    unfold CodeFamily.densityDefect
    rw [mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
    ring
  have hf (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 (2 / 3)) (hcut : δ < 2 * R) : R ≤ M3 δ := by
    obtain ⟨t, ht, ht', hcut'⟩ := dense_cutoff hδ.1 hcut
    apply le_M3_of_le_entropy hδ
    intro b hb hb' hs
    exact rate_le_ball_of_monomials_along F hl hR hκ hδ.1 hb hb' hs ht ht' hcut'
  by_contra! h
  have hspec := denseFixedPoint_spec
  have hδ : 2 * denseFixedPoint ∈ Set.Ioo 0 (2 / 3) :=
    ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩
  have H := hf _ hδ (by linarith)
  linarith [hspec.2]

theorem rate_le_denseFixedPoint (F : CodeFamily) {R : ℝ}
    (hR : Tendsto F.rate atTop (𝓝 R)) (hσ : Tendsto F.densityDefect atTop (𝓝 0)) :
    R ≤ denseFixedPoint :=
  rate_le_denseFixedPoint_along F le_rfl hR hσ

end InfoTheory.PaperProofs.TrifferentFourierLP
