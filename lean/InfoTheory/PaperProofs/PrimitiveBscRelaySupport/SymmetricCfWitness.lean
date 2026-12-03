import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.Lagrangian

/-! The uniform-input binary symmetric test used for the initial CF slopes. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Binary symmetric compression with crossover probability q. -/
def cfSymmetricTest (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : DMC Bool (Fin 2) where
  trans z u := if u = (if z then 1 else 0) then 1 - q else q
  nonneg _ _ := by split_ifs <;> linarith
  sum_one z := by cases z <;> simp [Fin.sum_univ_two]

/-- Binary entropy at a Bernoulli law with bias x. -/
noncomputable def biasEntropy (x : ℝ) : ℝ := binaryEntropy ((1 - x) / 2)

/-- The pipe cost of the symmetric test of bias ξ. -/
noncomputable def symmetricCfBudget (p ξ : ℝ) : ℝ :=
  biasEntropy ((1 - 2 * p)^2 * ξ) - biasEntropy ξ

/-- The conditional information gain of the symmetric test of bias ξ. -/
noncomputable def symmetricCfGain (p ξ : ℝ) : ℝ :=
  biasEntropy ((1 - 2 * p)^2 * ξ) - biasEntropy ((1 - 2 * p) * ξ)

private lemma uniform_bool_mass (x : Bool) : (ProbDist.uniform : ProbDist Bool).pmf x = 1 / 2 := by
  simp [ProbDist.uniform]

private lemma symmetric_pair_entropy {P : ProbDist (Bool × Fin 2)} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hU : ∀ u, P.snd.pmf u = 1 / 2)
    (htrue : ∀ u, P.pmf (true, u) = (1 / 2) * (if u = 0 then q else 1 - q)) :
    shannonEntropy P = shannonEntropy P.snd + binaryEntropy q := by
  let r : Fin 2 → ℝ := fun u => if u = 0 then q else 1 - q
  have hr0 (u : Fin 2) : 0 ≤ r u := by dsimp [r]; split_ifs <;> linarith
  have hr1 (u : Fin 2) : r u ≤ 1 := by dsimp [r]; split_ifs <;> linarith
  have ht (u : Fin 2) : P.pmf (true, u) = P.snd.pmf u * r u := by
    rw [hU, htrue]
  have hf (u : Fin 2) : P.pmf (false, u) = P.snd.pmf u * (1 - r u) := by
    have hs : P.snd.pmf u = P.pmf (true, u) + P.pmf (false, u) := by
      dsimp only [ProbDist.snd]
      rw [Fintype.sum_bool]
    linarith only [hs, ht u, mul_sub (P.snd.pmf u) 1 (r u), mul_one (P.snd.pmf u)]
  have h := shannonEntropy_bool_pair_sub P r hr0 hr1 ht hf
  rw [Fin.sum_univ_two, hU, hU] at h
  simp [r, ← binaryEntropy_symm q] at h
  linarith only [h]

/-- The two conditional information quantities of the symmetric CF test, and its
single-letter CF rate lower bound at exactly its own pipe cost. -/
theorem symmetricCf_witness {p ξ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    let θ := (1 - ξ) / 2
    let Q := cfSymmetricTest θ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    let J := cfJoint p hp0.le (by linarith) ProbDist.uniform Q
    condMutualInfo (J.map (fun t => (t.2.2, t.1, t.2.1.1))) = symmetricCfGain p ξ ∧
    condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, t.2.1.1))) = symmetricCfBudget p ξ ∧
    1 - binaryEntropy p + symmetricCfGain p ξ ≤
      primitiveBscCFRate p p hp0.le (by linarith) hp0.le (by linarith) (symmetricCfBudget p ξ) := by
  classical
  dsimp only
  have hp : p ≤ 1 := by linarith
  set k := 1 - 2 * p
  set θ := (1 - ξ) / 2
  set qx := (1 - k * ξ) / 2
  set qy := (1 - k^2 * ξ) / 2
  let Px : ProbDist Bool := ProbDist.uniform
  set Q := cfSymmetricTest θ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
  set J := cfJoint p hp0.le hp Px Q
  set PZU := J.map (fun t => (t.2.1.2, t.2.2))
  set PXU := J.map (fun t => (t.1, t.2.2))
  set PYU := J.map (fun t => (t.2.1.1, t.2.2))
  set PU := J.map (fun t => t.2.2)
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hk1 : k ≤ 1 := by dsimp [k]; linarith
  have hk2 : k^2 ≤ 1 := by nlinarith only [mul_nonneg hk (sub_nonneg.mpr hk1), hk1]
  have hqx : 0 ≤ qx ∧ qx ≤ 1 := by
    have h := mul_le_mul hk1 hξ1 hξ0 zero_le_one
    have hn := mul_nonneg hk hξ0
    dsimp [qx]; constructor <;> linarith only [h, hn]
  have hqy : 0 ≤ qy ∧ qy ≤ 1 := by
    have h := mul_le_mul hk2 hξ1 hξ0 zero_le_one
    have hn := mul_nonneg (sq_nonneg k) hξ0
    dsimp [qy]; constructor <;> linarith only [h, hn]
  have hZU (z : Bool) (u : Fin 2) :
      PZU.pmf (z,u) = (1/2) * Q.trans z u := by
    rw [cfJoint_map_yru_pmf hp0.le hp Px Q, show Px.pmf true = 1/2 from uniform_bool_mass true]
    cases z
    · change (1 - (p + (1-2*p) * (1/2))) * _ = _
      ring
    · change (p + (1-2*p) * (1/2)) * _ = _
      ring
  have hsndZ : PZU.snd = PU := map_snd_eq J _ _
  have hsndX : PXU.snd = PU := map_snd_eq J _ _
  have hsndY : PYU.snd = PU := map_snd_eq J _ _
  have hU (u : Fin 2) : PU.pmf u = 1/2 := by
    rw [← hsndZ]
    simp only [ProbDist.snd, Fintype.sum_bool, hZU]
    fin_cases u <;> simp [Q, cfSymmetricTest] <;> ring
  have hX (x : Bool) (u : Fin 2) :
      PXU.pmf (x, u) = (1/2) * (if u = (if x then 1 else 0) then 1-qx else qx) := by
    rw [cfJoint_map_xu_pmf hp0.le hp Px Q x u,
      show Px.pmf x = 1/2 from uniform_bool_mass x]
    cases x <;> fin_cases u <;> simp [Q, cfSymmetricTest, qx, θ, k] <;> ring
  have hY (u : Fin 2) :
      PYU.pmf (true, u) = (1/2) * (if u = 0 then qy else 1-qy) := by
    rw [cfJoint_map_yu_pmf hp0.le hp Px Q, hX, hX]
    fin_cases u <;> simp [qy, qx, k] <;> ring
  have hHZ := symmetric_pair_entropy (P := PZU) (q := θ)
    (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    (by rw [hsndZ]; exact hU) (fun u => by rw [hZU]; fin_cases u <;> simp [Q, cfSymmetricTest])
  have hHX := symmetric_pair_entropy (P := PXU) hqx.1 hqx.2
    (by rw [hsndX]; exact hU) (fun u => by rw [hX]; fin_cases u <;> simp)
  have hHY := symmetric_pair_entropy (P := PYU) hqy.1 hqy.2 (by rw [hsndY]; exact hU) hY
  rw [hsndZ] at hHZ
  rw [hsndX] at hHX
  rw [hsndY] at hHY
  set PXY := J.map (fun t => (t.1, t.2.1.1))
  set PXYU := J.map (fun t => (t.1, (t.2.1.1, t.2.2)))
  set PUZXY := J.map (fun t => (t.2.2, t.2.1.2, (t.1, t.2.1.1)))
  set G := symmetricCfGain p ξ
  set B := symmetricCfBudget p ξ
  have hPX : shannonEntropy Px = 1 := by
    rw [shannonEntropy_uniform, log2_card_bool]
  have hPXY_fst : PXY.fst = Px := (map_fst_eq J _ _).trans (cfJoint_map_x hp0.le hp Px Q)
  have hPXYU_fst : PXYU.fst = Px := (map_fst_eq J _ _).trans (cfJoint_map_x hp0.le hp Px Q)
  have hPXYU_snd : PXYU.snd = PYU := map_snd_eq J _ _
  have hmatchYZ : PXY.snd = PZU.fst := by
    rw [map_snd_eq, map_fst_eq]
    exact probDist_ext fun y => (cfJoint_map_y_pmf hp0.le hp Px Q y).trans
      (cfJoint_map_yr_pmf hp0.le hp Px Q y).symm
  have hdirect : mutualInfo PXY = 1 - binaryEntropy p := by
    suffices binaryEntropy (p + k * Px.pmf true) = 1 by
      rw [show mutualInfo PXY = binaryEntropy (p + k * Px.pmf true) - binaryEntropy p from
        cf_direct_info hp0.le hp Px Q, this]
    rw [show Px.pmf true = 1/2 from uniform_bool_mass true, show p+k*(1/2)=1/2 by dsimp [k]; ring]
    exact binaryEntropy_half
  have hcomp : shannonEntropy PXYU = shannonEntropy PXU + binaryEntropy p :=
    cfJoint_H_PXYU hp0.le hp Px Q
  have hb1 : mutualInfo PXYU = 1 - binaryEntropy p + G := by
    unfold mutualInfo
    rw [hPXYU_fst, hPXYU_snd, hcomp, hPX, hHY, hHX]
    change _ = 1 - binaryEntropy p + (binaryEntropy qy - binaryEntropy qx)
    ring
  have hXY : PUZXY.map (fun t => t.2.2) = PXY := by rw [map_comp_eq]; rfl
  have hUXY : shannonEntropy (PUZXY.map (fun t => (t.1, t.2.2))) = shannonEntropy PXYU := by
    let e : Fin 2 × (Bool × Bool) ≃ Bool × Bool × Fin 2 :=
      ⟨fun t => (t.2.1, t.2.2, t.1), fun t => (t.2.2, t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩
    rw [← shannonEntropy_map_equiv e, map_comp_eq, map_comp_eq]
    rfl
  have hMarkov := cfJoint_markov_Q hp0.le hp Px Q
  have hb2 : mutualInfo PXY - condMutualInfo PUZXY = 1 - binaryEntropy p + G - B := by
    unfold mutualInfo condMutualInfo
    dsimp only
    rw [hPXY_fst, hUXY, hXY, hcomp, hPX, hHX, hmatchYZ]
    change shannonEntropy (PUZXY.map fun t => (t.2.1,t.2.2)) - shannonEntropy PUZXY =
      shannonEntropy PZU.fst - shannonEntropy PZU at hMarkov
    change _ = (1 - binaryEntropy p + (binaryEntropy qy - binaryEntropy qx)) -
      (binaryEntropy qy - binaryEntropy θ)
    linarith only [hMarkov, hHZ]
  have hd := cf_rates_decomp hp0.le hp Px Q
  dsimp only at hd
  change mutualInfo PXYU = mutualInfo PXY + _ ∧ _ = _ + condMutualInfo PUZXY at hd
  have hgain :
      condMutualInfo (J.map (fun t => (t.2.2, t.1, t.2.1.1))) = G := by
    linarith only [hd.1, hdirect, hb1]
  have hcost :
      condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, t.2.1.1))) = B := by
    linarith only [hd.2, hgain, hb2, hdirect]
  refine ⟨hgain, hcost, ?_⟩
  unfold primitiveBscCFRate
  apply le_csSup_of_le (b := min (mutualInfo PXYU) (mutualInfo PXY + B - condMutualInfo PUZXY))
  · refine ⟨1, fun r hr => ?_⟩
    obtain ⟨m, P, K, rfl⟩ := hr
    exact min_le_of_left_le ((mutualInfo_le_entropy_fst _).trans
      ((shannonEntropy_le_log2_card _).trans (le_of_eq log2_card_bool)))
  · exact ⟨2, Px, Q, rfl⟩
  · rw [le_min_iff]
    constructor <;> linarith only [hb1, hb2]

end InfoTheory.PaperProofs.PrimitiveBscRelay
