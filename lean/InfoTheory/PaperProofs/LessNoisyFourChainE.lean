import Mathlib

/-!
# Finite certificates for two four-receiver less-noisy chains outside known sufficient classes

Chains (binary input; `EBSC(e,r)` outputs the input noiselessly w.p. `1-e` and through a BSC(r)
w.p. `e`, with the flag revealed):

* `E  = (EBSC(7/20, 1/3),   BEC(7/20),  BSC(1/10), BSC(21/200))`
* `E' = (EBSC(16/25, 12/25), BEC(16/25), BSC(1/5),  BSC(119/500))`

The non-interleavability argument (attempt file
`attempts/less-noisy-bc-four-receivers/2026-12-08-claude-opus-5-5-open-bms-instance.md`, Claim 3)
reduces to two finite facts per chain, which are proved here:

1. the dual function `F(d) = A_τ(d) - λ d² + κ d²/(1-d²)` is nonnegative on `[0,1)`, where
   `A_τ(d) = d²` for `d < τ` and `2 d τ - τ²` otherwise;
2. the dual value `m (1-τ)² + λ c₄ - κ κ₃` strictly exceeds `E_{Y1}[d²] = (1-e) + e c_r`,
   with `m = 1-e`, `c_j = (1-2p_j)²`, `κ₃ = c₃/(1-c₃)`, `c_r = (1-2r)²`;

together with the elementary parameter inequalities (less-noisy chain, non-degraded middle pair).
The measure-theoretic weak-duality step that turns these facts into non-interleavability is
proved on paper only.  Strict positivity of the quartic numerator of `F` on `[τ,1]` is proved
piecewise from exact Bernstein expansions (the hints are the Bernstein basis products).
-/

namespace InfoTheory.PaperProofs.LessNoisyFourChainE

/-- Quartic numerator of the dual function on `[τ, 1]`. -/
def quartic (τ l k d : ℝ) : ℝ := (2*τ*d - τ^2 - l*d^2)*(1-d^2) + k*d^2

/-- The dual function `F` of the interleavability weak-duality bound. -/
noncomputable def dualF (τ l k d : ℝ) : ℝ :=
  (if d < τ then d^2 else 2*d*τ - τ^2) - l*d^2 + k*d^2/(1-d^2)

/-- Dual value `m (1-τ)² + λ c₄ - κ κ₃` for the chain parameters `(e, p₃, p₄)`. -/
noncomputable def dualValue (e p3 p4 τ l k : ℝ) : ℝ :=
  (1-e)*(1-τ)^2 + l*(1-2*p4)^2 - k*((1-2*p3)^2/(1-(1-2*p3)^2))

/-- `E_{Y1}[d²]` for `Y1 = EBSC(e, r)`. -/
def topMoment (e r : ℝ) : ℝ := (1-e) + e*(1-2*r)^2

lemma dualF_nonneg_of_quartic {τ l k : ℝ} (hl1 : l ≤ 1) (hk : 0 ≤ k)
    (hq : ∀ d, τ ≤ d → d ≤ 1 → 0 < quartic τ l k d) :
    ∀ d, 0 ≤ d → d < 1 → 0 ≤ dualF τ l k d := by
  intro d hd0 hd1
  have hden : 0 < 1 - d^2 := by nlinarith
  unfold dualF
  split_ifs with h
  · have : 0 ≤ k*d^2/(1-d^2) := div_nonneg (by positivity) hden.le
    nlinarith [sq_nonneg d]
  · rw [not_lt] at h
    have hq' := hq d h hd1.le
    unfold quartic at hq'
    have key : (2*d*τ - τ^2) - l*d^2 + k*d^2/(1-d^2)
        = ((2*τ*d - τ^2 - l*d^2)*(1-d^2) + k*d^2) / (1-d^2) := by
      field_simp
    rw [key]
    exact (div_pos hq' hden).le

lemma quartic_pos_E_piece0 (d : ℝ) (h0 : (2/5 : ℝ) ≤ d) (h1 : d ≤ (7/10 : ℝ)) :
    0 < quartic (2/5 : ℝ) (22/25 : ℝ) (47/1000 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (2/5 : ℝ) := by linarith
  have t1 : 0 ≤ (7/10 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E_piece1 (d : ℝ) (h0 : (7/10 : ℝ) ≤ d) (h1 : d ≤ (31/40 : ℝ)) :
    0 < quartic (2/5 : ℝ) (22/25 : ℝ) (47/1000 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (7/10 : ℝ) := by linarith
  have t1 : 0 ≤ (31/40 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E_piece2 (d : ℝ) (h0 : (31/40 : ℝ) ≤ d) (h1 : d ≤ (13/16 : ℝ)) :
    0 < quartic (2/5 : ℝ) (22/25 : ℝ) (47/1000 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (31/40 : ℝ) := by linarith
  have t1 : 0 ≤ (13/16 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E_piece3 (d : ℝ) (h0 : (13/16 : ℝ) ≤ d) (h1 : d ≤ (17/20 : ℝ)) :
    0 < quartic (2/5 : ℝ) (22/25 : ℝ) (47/1000 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (13/16 : ℝ) := by linarith
  have t1 : 0 ≤ (17/20 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E_piece4 (d : ℝ) (h0 : (17/20 : ℝ) ≤ d) (h1 : d ≤ (1 : ℝ)) :
    0 < quartic (2/5 : ℝ) (22/25 : ℝ) (47/1000 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (17/20 : ℝ) := by linarith
  have t1 : 0 ≤ (1 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

theorem quartic_pos_E (d : ℝ) (h0 : (2/5 : ℝ) ≤ d) (h1 : d ≤ 1) :
    0 < quartic (2/5 : ℝ) (22/25 : ℝ) (47/1000 : ℝ) d := by
  rcases le_total d (7/10 : ℝ) with h | h
  · exact quartic_pos_E_piece0 d (by linarith) h
  rcases le_total d (31/40 : ℝ) with h | h
  · exact quartic_pos_E_piece1 d (by linarith) h
  rcases le_total d (13/16 : ℝ) with h | h
  · exact quartic_pos_E_piece2 d (by linarith) h
  rcases le_total d (17/20 : ℝ) with h | h
  · exact quartic_pos_E_piece3 d (by linarith) h
  exact quartic_pos_E_piece4 d (by linarith) h1

/-- Chain E: the dual function is nonnegative on `[0,1)`. -/
theorem dualF_nonneg_E (d : ℝ) (h0 : 0 ≤ d) (h1 : d < 1) :
    0 ≤ dualF (2/5 : ℝ) (22/25 : ℝ) (47/1000 : ℝ) d :=
  dualF_nonneg_of_quartic (by norm_num) (by norm_num)
    (fun d h0 h1 => quartic_pos_E d h0 h1) d h0 h1

/-- Chain E: the dual value beats `E_{Y1}[d²]`, so the chain is not interleavable. -/
theorem dualValue_gt_E :
    topMoment (7/20 : ℝ) (1/3 : ℝ) < dualValue (7/20 : ℝ) (1/10 : ℝ) (21/200 : ℝ) (2/5 : ℝ) (22/25 : ℝ) (47/1000 : ℝ) := by
  unfold topMoment dualValue; norm_num

/-- Chain E parameters: less-noisy chain `BEC(e) ⪰ BSC(p₃)` (`e ≤ 4p₃(1-p₃)`), `p₃ < p₄ < 1/2`,
non-degraded middle pair (`e > 2p₃`), and `Y3` not degraded from `Y1` via case (b) (`e r > p₃`). -/
theorem params_E :
    (7/20 : ℝ) ≤ 4*(1/10 : ℝ)*(1-(1/10 : ℝ)) ∧ (1/10 : ℝ) < (21/200 : ℝ) ∧ (21/200 : ℝ) < 1/2 ∧ 2*(1/10 : ℝ) < (7/20 : ℝ) ∧ (1/10 : ℝ) < (7/20 : ℝ)*(1/3 : ℝ) := by
  norm_num

lemma quartic_pos_E2_piece0 (d : ℝ) (h0 : (55/408 : ℝ) ≤ d) (h1 : d ≤ (463/816 : ℝ)) :
    0 < quartic (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (55/408 : ℝ) := by linarith
  have t1 : 0 ≤ (463/816 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E2_piece1 (d : ℝ) (h0 : (463/816 : ℝ) ≤ d) (h1 : d ≤ (735/1088 : ℝ)) :
    0 < quartic (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (463/816 : ℝ) := by linarith
  have t1 : 0 ≤ (735/1088 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E2_piece2 (d : ℝ) (h0 : (735/1088 : ℝ) ≤ d) (h1 : d ≤ (9173/13056 : ℝ)) :
    0 < quartic (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (735/1088 : ℝ) := by linarith
  have t1 : 0 ≤ (9173/13056 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E2_piece3 (d : ℝ) (h0 : (9173/13056 : ℝ) ≤ d) (h1 : d ≤ (6233/8704 : ℝ)) :
    0 < quartic (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (9173/13056 : ℝ) := by linarith
  have t1 : 0 ≤ (6233/8704 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E2_piece4 (d : ℝ) (h0 : (6233/8704 : ℝ) ≤ d) (h1 : d ≤ (4763/6528 : ℝ)) :
    0 < quartic (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (6233/8704 : ℝ) := by linarith
  have t1 : 0 ≤ (4763/6528 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E2_piece5 (d : ℝ) (h0 : (4763/6528 : ℝ) ≤ d) (h1 : d ≤ (1279/1632 : ℝ)) :
    0 < quartic (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (4763/6528 : ℝ) := by linarith
  have t1 : 0 ≤ (1279/1632 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

lemma quartic_pos_E2_piece6 (d : ℝ) (h0 : (1279/1632 : ℝ) ≤ d) (h1 : d ≤ (1 : ℝ)) :
    0 < quartic (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d := by
  unfold quartic
  have t0 : 0 ≤ d - (1279/1632 : ℝ) := by linarith
  have t1 : 0 ≤ (1 : ℝ) - d := by linarith
  nlinarith [mul_nonneg (pow_nonneg t0 0) (pow_nonneg t1 4), mul_nonneg (pow_nonneg t0 1) (pow_nonneg t1 3), mul_nonneg (pow_nonneg t0 2) (pow_nonneg t1 2), mul_nonneg (pow_nonneg t0 3) (pow_nonneg t1 1), mul_nonneg (pow_nonneg t0 4) (pow_nonneg t1 0)]

theorem quartic_pos_E2 (d : ℝ) (h0 : (55/408 : ℝ) ≤ d) (h1 : d ≤ 1) :
    0 < quartic (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d := by
  rcases le_total d (463/816 : ℝ) with h | h
  · exact quartic_pos_E2_piece0 d (by linarith) h
  rcases le_total d (735/1088 : ℝ) with h | h
  · exact quartic_pos_E2_piece1 d (by linarith) h
  rcases le_total d (9173/13056 : ℝ) with h | h
  · exact quartic_pos_E2_piece2 d (by linarith) h
  rcases le_total d (6233/8704 : ℝ) with h | h
  · exact quartic_pos_E2_piece3 d (by linarith) h
  rcases le_total d (4763/6528 : ℝ) with h | h
  · exact quartic_pos_E2_piece4 d (by linarith) h
  rcases le_total d (1279/1632 : ℝ) with h | h
  · exact quartic_pos_E2_piece5 d (by linarith) h
  exact quartic_pos_E2_piece6 d (by linarith) h1

/-- Chain E': the dual function is nonnegative on `[0,1)`. -/
theorem dualF_nonneg_E2 (d : ℝ) (h0 : 0 ≤ d) (h1 : d < 1) :
    0 ≤ dualF (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) d :=
  dualF_nonneg_of_quartic (by norm_num) (by norm_num)
    (fun d h0 h1 => quartic_pos_E2 d h0 h1) d h0 h1

/-- Chain E': the dual value beats `E_{Y1}[d²]`, so the chain is not interleavable. -/
theorem dualValue_gt_E2 :
    topMoment (16/25 : ℝ) (12/25 : ℝ) < dualValue (16/25 : ℝ) (1/5 : ℝ) (119/500 : ℝ) (55/408 : ℝ) (474/973 : ℝ) (62/871 : ℝ) := by
  unfold topMoment dualValue; norm_num

/-- Chain E' parameters: less-noisy chain `BEC(e) ⪰ BSC(p₃)` (`e ≤ 4p₃(1-p₃)`), `p₃ < p₄ < 1/2`,
non-degraded middle pair (`e > 2p₃`), and `Y3` not degraded from `Y1` via case (b) (`e r > p₃`). -/
theorem params_E2 :
    (16/25 : ℝ) ≤ 4*(1/5 : ℝ)*(1-(1/5 : ℝ)) ∧ (1/5 : ℝ) < (119/500 : ℝ) ∧ (119/500 : ℝ) < 1/2 ∧ 2*(1/5 : ℝ) < (16/25 : ℝ) ∧ (1/5 : ℝ) < (16/25 : ℝ)*(12/25 : ℝ) := by
  norm_num

run_cmd do
  for result in #[``InfoTheory.PaperProofs.LessNoisyFourChainE.dualF_nonneg_of_quartic, ``InfoTheory.PaperProofs.LessNoisyFourChainE.quartic_pos_E, ``InfoTheory.PaperProofs.LessNoisyFourChainE.dualF_nonneg_E, ``InfoTheory.PaperProofs.LessNoisyFourChainE.dualValue_gt_E, ``InfoTheory.PaperProofs.LessNoisyFourChainE.params_E, ``InfoTheory.PaperProofs.LessNoisyFourChainE.quartic_pos_E2, ``InfoTheory.PaperProofs.LessNoisyFourChainE.dualF_nonneg_E2, ``InfoTheory.PaperProofs.LessNoisyFourChainE.dualValue_gt_E2, ``InfoTheory.PaperProofs.LessNoisyFourChainE.params_E2] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LessNoisyFourChainE
