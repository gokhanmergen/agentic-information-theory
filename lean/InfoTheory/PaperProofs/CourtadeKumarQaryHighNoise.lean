import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Projection
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Cubic
import InfoTheory.PaperProofs.CourtadeKumarQaryHighNoiseSupport.Equality

/-! Analytic and finite product-space ingredients for the high-noise q-ary comparison. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

/-- Fiberwise Bregman deficit from the cubic estimate on the comparator error.
The bound is expressed using the actual orthogonal degree-at-least-two energy. -/
theorem fiber_deficit_of_cubic {q n : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r)
    {F : (Fin n → Fin q) → ℝ} (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hp : 0 < avg F) (hrp : r ≤ avg F / 256)
    (hcube : avg (fun x => |noise r F x - comparator r (avg F) F x|^3) ≤
      125 * r^3 * highEnergy F) :
    r^2 * highEnergy F / (6 * avg F) ≤
      G r (avg F) - avg (fun x => phi (avg F) (noise r F x)) := by
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have hnon (x) : 0 ≤ F x := (hF x).elim (fun h => h ▸ le_rfl) (fun h => h ▸ zero_le_one)
  have hle (x) : F x ≤ 1 := (hF x).elim (fun h => h ▸ zero_le_one) (fun h => h ▸ le_rfl)
  have hp1 : avg F ≤ 1 := by simpa only [avg_const] using avg_mono hle
  have hr1 : r ≤ 1 := by linarith
  have hmean : avg (fun x => noise r F x - comparator r (avg F) F x) = 0 := by
    simp [comparator, avg_sub, avg_add, avg_mul_left, avg_noise, avg_const]
  have hspec := noise_comparator_second_moments hr.le hr1 F
  dsimp only at hspec
  have hlin : (avg fun x => F x * ((avg F + r * (F x - avg F)) - noise r F x)) =
      -avg (fun x => F x * (noise r F x - comparator r (avg F) F x)) := by
    simp_rw [show ∀ x, F x * (avg F + r * (F x - avg F) - noise r F x) =
      (-1) * (F x * (noise r F x - comparator r (avg F) F x)) from fun _ => by
        unfold comparator; ring, avg_mul_left, neg_one_mul]
  have hsq (x) : (avg F + r * (F x - avg F) - noise r F x)^2 =
      (noise r F x - comparator r (avg F) F x)^2 := by unfold comparator; ring
  rw [hlin] at hspec
  simp_rw [hsq] at hspec
  exact deficit_of_moments hF hp hp1 hr hrp (highEnergy_nonneg F)
    (noise_nonneg hr.le hr1 hnon) hmean hspec.1 hspec.2 hcube

/-- The fiber deficit appearing in the sum. The rare fiber term includes empty labels. -/
noncomputable def fiberPenalty {q n : ℕ} (r : ℝ) (F : (Fin n → Fin q) → ℝ) : ℝ :=
  if avg F < (1 / 512 : ℝ) / q then r^2 / 80 else r^2 * highEnergy F / (6 * avg F)

/-- Quantitative mutual-information comparison with a projection, conditional only
on the cubic estimate for fibers above the mass threshold. The deficit is in nats. -/
theorem mutualInfoQSC_deficit_of_cubic {q n : ℕ} (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (i : Fin n) (f : (Fin n → Fin q) → Fin q)
    (r : ℝ) (hrdef : r = 1 - (q : ℝ) / (q - 1) * α)
    (hr : 0 < r) (hrq : r ≤ (1 / 131072 : ℝ) / q)
    (hcube : ∀ z, (1 / 512 : ℝ) / q ≤ avg (fiber f z) →
      avg (fun x => |noise r (fiber f z) x -
        comparator r (avg (fiber f z)) (fiber f z) x|^3) ≤ 125 * r^3 * highEnergy (fiber f z)) :
    (∑ z : Fin q, fiberPenalty r (fiber f z)) ≤
      Real.log 2 * (mutualInfoQSC q n hq α h0 h1 (fun x => x i) -
        mutualInfoQSC q n hq α h0 h1 f) := by
  letI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let s : ℝ := 1 / q
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hr1 : r < 1 := by
    have hh := (le_div_iff₀ hq0).mp hrq
    nlinarith only [hh, mul_le_mul_of_nonneg_left hq2 hr.le]
  have hs : 0 < s := by dsimp [s]; positivity
  have hf (z : Fin q) (x : Fin n → Fin q) : fiber f z x = 0 ∨ fiber f z x = 1 := by
    unfold fiber
    split_ifs <;> simp
  have hsum : ∑ z, avg (fiber f z) = 1 := by
    rw [← avg_sum]
    simpa [fiber, avg_const]
  have hline : ∑ z, tangent r s (avg (fiber f z)) = q * G r s := by
    simp only [tangent, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum]
    rw [show (q : ℝ) * s = 1 from mul_one_div_cancel hq0.ne', sub_self, zero_mul, add_zero]
  have hpoint (z : Fin q) : fiberPenalty r (fiber f z) ≤
      tangent r s (avg (fiber f z)) -
        avg (fun x => phi (avg (fiber f z)) (noise r (fiber f z) x)) := by
    by_cases h : avg (fiber f z) < (1 / 512 : ℝ) / q
    · simp only [fiberPenalty, h, ite_true]
      exact small_fiber_gap hq hr hrq (hf z) h
    · have h' := le_of_not_gt h
      have hp : 0 < avg (fiber f z) := lt_of_lt_of_le (by positivity) h'
      have hrp : r ≤ avg (fiber f z) / 256 := by
        have hh := div_le_div_of_nonneg_right h' (by norm_num : 0 ≤ (256 : ℝ))
        exact hrq.trans (by convert hh using 1 <;> ring)
      have hG : G r (avg (fiber f z)) ≤ tangent r s (avg (fiber f z)) := by
        by_cases he : avg (fiber f z) = s
        · simp [he, tangent]
        · exact (G_lt_tangent hr hr1 hs hp he).le
      simp only [fiberPenalty, h, ite_false]
      exact (fiber_deficit_of_cubic hq hr (hf z) hp hrp (hcube z h')).trans
        (sub_le_sub_right hG _)
  have hh := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpoint z)
  rw [Finset.sum_sub_distrib, hline] at hh
  rw [mul_sub, mutualInfoQSC_eq_fiber_scores q n hq α h0 h1 f, ← hrdef]
  have hproj := mutualInfoQSC_projection_nats hq α h0 h1 i (Equiv.refl (Fin q))
  rw [← hrdef] at hproj
  rw [show Real.log 2 * mutualInfoQSC q n hq α h0 h1 (fun x => x i) = q * G r s from hproj]
  exact hh

/-- The degree-at-least-two deficit for each positive-mass fiber. -/
theorem fiber_deficit {q n : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r)
    {F : (Fin n → Fin q) → ℝ} (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hp : 0 < avg F) (hrp : r ≤ avg F / 256) (hret : r ≤ 1 / (4 * Real.sqrt q)) :
    r^2 * highEnergy F / (6 * avg F) ≤
      G r (avg F) - avg (fun x => phi (avg F) (noise r F x)) :=
  fiber_deficit_of_cubic hq hr hF hp hrp (comparator_cubic_moment hq hr hret hF)

/-- Quantitative information deficit in nats for the frozen symmetric channel. -/
theorem mutualInfoQSC_high_noise_deficit {q n : ℕ} (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (i : Fin n) (f : (Fin n → Fin q) → Fin q)
    (r : ℝ) (hrdef : r = 1 - (q : ℝ) / (q - 1) * α)
    (hr : 0 < r) (hrq : r ≤ (1 / 131072 : ℝ) / q) :
    (∑ z : Fin q, fiberPenalty r (fiber f z)) ≤
      Real.log 2 * (mutualInfoQSC q n hq α h0 h1 (fun x => x i) -
        mutualInfoQSC q n hq α h0 h1 f) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hsq : Real.sqrt (q : ℝ) ≤ q := (Real.sqrt_le_left hq0.le).mpr (by nlinarith)
  have hret : r ≤ 1 / (4 * Real.sqrt q) := hrq.trans (by
    rw [div_le_div_iff₀ hq0 (by positivity)]
    linarith)
  apply mutualInfoQSC_deficit_of_cubic hq α h0 h1 i f r hrdef hr hrq
  intro z _
  exact comparator_cubic_moment hq hr hret (fun x => by by_cases hx : f x = z <;> simp [fiber, hx])

private theorem fiberPenalty_nonneg {q n : ℕ} (hq : 2 ≤ q) (r : ℝ)
    (F : (Fin n → Fin q) → ℝ) : 0 ≤ fiberPenalty r F := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  unfold fiberPenalty
  split_ifs with h
  · positivity
  · have hp : 0 < avg F := lt_of_lt_of_le (by positivity) (le_of_not_gt h)
    exact div_nonneg (mul_nonneg (sq_nonneg r) (highEnergy_nonneg F)) (by positivity)

/-- High-noise q-ary Courtade–Kumar, with equality exactly for relabeled projections. -/
theorem mutualInfoQSC_high_noise {q n : ℕ} (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (i : Fin n) (f : (Fin n → Fin q) → Fin q)
    (r : ℝ) (hrdef : r = 1 - (q : ℝ) / (q - 1) * α)
    (hr : 0 < r) (hrq : r ≤ (1 / 131072 : ℝ) / q) :
    mutualInfoQSC q n hq α h0 h1 f ≤ mutualInfoQSC q 1 hq α h0 h1 (fun x => x 0) ∧
    (mutualInfoQSC q n hq α h0 h1 f = mutualInfoQSC q 1 hq α h0 h1 (fun x => x 0) ↔
      ∃ (j : Fin n) (π : Equiv.Perm (Fin q)), ∀ x, f x = π (x j)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbench (j : Fin n) (π : Equiv.Perm (Fin q)) :
      mutualInfoQSC q n hq α h0 h1 (fun x => π (x j)) =
        mutualInfoQSC q 1 hq α h0 h1 (fun x => x 0) := by
    apply mul_left_cancel₀ hl.ne'
    exact (mutualInfoQSC_projection_nats hq α h0 h1 j π).trans
      (mutualInfoQSC_projection_nats hq α h0 h1 (0 : Fin 1) (Equiv.refl (Fin q))).symm
  have hdef := mutualInfoQSC_high_noise_deficit hq α h0 h1 i f r hrdef hr hrq
  rw [show mutualInfoQSC q n hq α h0 h1 (fun x => x i) =
      mutualInfoQSC q 1 hq α h0 h1 (fun x => x 0) from hbench i (Equiv.refl (Fin q))] at hdef
  have hnon : ∀ z, 0 ≤ fiberPenalty r (fiber f z) := fun z => fiberPenalty_nonneg hq r _
  have hsum : 0 ≤ ∑ z, fiberPenalty r (fiber f z) := Finset.sum_nonneg fun z _ => hnon z
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (hsum.trans hdef) hl), ?_⟩
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at hdef
    have hz (z : Fin q) : fiberPenalty r (fiber f z) = 0 :=
      le_antisymm ((Finset.single_le_sum (fun z _ => hnon z) (Finset.mem_univ z)).trans hdef) (hnon z)
    have hmass (z : Fin q) : (1 / 512 : ℝ) / q ≤ avg (fiber f z) := by
      by_contra! h
      have hh := hz z
      simp only [fiberPenalty, h, ite_true] at hh
      exact (div_pos (sq_pos_of_pos hr) (by norm_num : (0 : ℝ) < 80)).ne' hh
    have hp (z : Fin q) : 0 < avg (fiber f z) := lt_of_lt_of_le (by positivity) (hmass z)
    have hE (z : Fin q) : highEnergy (fiber f z) = 0 := by
      have hh := hz z
      simp only [fiberPenalty, not_lt.mpr (hmass z), ite_false] at hh
      apply (mul_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (by
        have := hp z
        positivity))).resolve_left (sq_pos_of_pos hr).ne'
    exact projection_of_zero_highEnergy hq i f hp hE
  · rintro ⟨j, π, h⟩
    rw [show f = fun x => π (x j) from funext h]
    exact hbench j π

/-- The frozen catalog inequality restricted to inverse-alphabet high noise. -/
theorem frozen_inequality_high_noise (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (f : (Fin n → Fin q) → Fin q)
    (hr : 0 < 1 - (q : ℝ) / (q - 1) * α)
    (hrq : 1 - (q : ℝ) / (q - 1) * α ≤ (1 / 131072 : ℝ) / q) :
    mutualInfoQSC q n hq α h0 h1 f ≤
      log2 (q : ℝ) - binaryEntropy α - α * log2 ((q : ℝ) - 1) := by
  let i : Fin n := ⟨0, by omega⟩
  let r := 1 - (q : ℝ) / (q - 1) * α
  have hh := (mutualInfoQSC_high_noise hq α h0 h1 i f r rfl hr hrq).1
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hα0 : 0 < α := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero, le_div_iff₀ hq0] at hrq
      linarith
    · exact h
  have hα1 : α < 1 := by
    have hc : 1 ≤ (q : ℝ) / (q - 1) := (le_div_iff₀ hqm).mpr (by linarith)
    refine lt_of_le_of_lt (le_mul_of_one_le_left h0 hc) ?_
    linarith
  have hnats := mutualInfoQSC_projection_nats hq α h0 h1 (0 : Fin 1) (Equiv.refl (Fin q))
  rw [q_mul_G_eq_frozen_rhs hq hα0 hα1] at hnats
  have hbits := mul_left_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hnats
  exact hh.trans hbits.le

end InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.mutualInfoQSC_eq_fiber_scores,
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.mutualInfoQSC_projection_nats,
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.small_fiber_gap,
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.fiber_deficit_of_cubic,
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.mutualInfoQSC_deficit_of_cubic,
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.fiber_deficit,
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.mutualInfoQSC_high_noise_deficit,
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.mutualInfoQSC_high_noise,
      ``InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise.frozen_inequality_high_noise] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
