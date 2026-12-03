import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RateCeiling
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TestEntropy

/-! The mutual-information form of the CF Lagrangian and the conditional SDPI. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

/-- Theorem 1(a). The input law is arbitrary and the auxiliary is generated
from the relay output by a finite test channel. -/
theorem cf_lagrangian_ceiling {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    let J := cfJoint p hp0.le (by linarith) Px Q
    mutualInfo (J.map (fun t => (t.1, (t.2.1.1, t.2.2)))) -
      cfSlope p * condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, t.2.1.1))) ≤
      1 - binaryEntropy p := by
  have h := cf_weighted_ceiling hp0 hp1 kU Px Q
  have hd := cf_rates_decomp hp0.le (show p ≤ 1 by linarith) Px Q
  dsimp only at h hd ⊢
  rw [hd.1] at h ⊢
  rw [hd.2]
  linarith only [h]

/-- The direct link's mutual information under the prior of the relay test.
The destination marginal of the compound channel is a BSC. -/
lemma cf_direct_info {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    mutualInfo ((cfJoint p hp0 hp1 Px Q).map (fun t => (t.1, t.2.1.1))) =
      binaryEntropy (p + (1 - 2*p) * Px.pmf true) - binaryEntropy p := by
  classical
  set J := cfJoint p hp0 hp1 Px Q
  set PXY := J.map (fun t => (t.1, t.2.1.1))
  have hxy : PXY = (bsc p hp0 hp1).joint Px := by
    refine probDist_ext ?_
    rintro ⟨x, y⟩
    simp only [PXY, J, ProbDist.map, cfJoint, DMC.joint, Fintype.sum_prod_type, Fintype.sum_bool]
    have hQ := Q.sum_one
    cases x <;> cases y <;> simp [bscRelayBroadcast, bsc, ← Finset.mul_sum, hQ] <;> ring
  calc mutualInfo PXY = (bsc p hp0 hp1).mutualInfo Px := by rw [hxy]; rfl
    _ = shannonEntropy ((bsc p hp0 hp1).joint Px).snd - binaryEntropy p :=
      bsc_mutualInfo hp0 hp1 Px
    _ = _ := by
      rw [← hxy, map_snd_eq]
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_bool, cfJoint_map_y_pmf hp0 hp1 Px Q false,
        cfJoint_map_y_pmf hp0 hp1 Px Q true]
      simp

/-- Theorem 1(b), conditional SDPI for the cubic threshold in (k=1-2p). -/
theorem cf_conditional_sdpi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hk3 : (1 - 2*p)^3 + (1 - 2*p)^2 ≤ 1)
    {kU : ℕ} (Px : ProbDist Bool) (Q : DMC Bool (Fin kU)) :
    let J := cfJoint p hp0.le (by linarith) Px Q
    condMutualInfo (J.map (fun t => (t.2.2, t.1, t.2.1.1))) ≤
      cfSlope p * condMutualInfo (J.map (fun t => (t.2.2, t.2.1.2, t.2.1.1))) := by
  have h := cf_weighted_bound hp0 hp1 kU Px Q (L := 0) le_rfl
    (fun hπ0 hπ1 θ hθ => by
      simpa using cfGnat_nonpos hp0 hp1 hk3 hπ0 hπ1 hθ.1 hθ.2)
  have hd := cf_rates_decomp hp0.le (show p ≤ 1 by linarith) Px Q
  have hside := cf_direct_info hp0.le (show p ≤ 1 by linarith) Px Q
  dsimp only at h hd ⊢
  rw [hd.1, ← hside] at h
  rw [hd.2]
  linarith only [h]

private lemma cf_threshold_mono :
    StrictMonoOn (fun k : ℝ => k^3 + k^2) (Set.Ici 0) := by
  intro a ha b hb hab
  have h2 := pow_lt_pow_left₀ hab ha (by norm_num : 2 ≠ 0)
  have h3 := pow_le_pow_left₀ ha hab.le 3
  linarith only [h2, h3]

/-- The positive root specifying the threshold is unique. -/
theorem cf_threshold_root :
    ∃! k : ℝ, k ∈ Set.Ioo 0 1 ∧ k^3 + k^2 = 1 := by
  let f := fun k : ℝ => k^3 + k^2
  have hf : Continuous f := by fun_prop
  have h0 : (0 : ℝ) ≤ 1 := by norm_num
  have hmem : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := by norm_num [f]
  obtain ⟨k, hk, hfk⟩ := intermediate_value_Icc h0 hf.continuousOn hmem
  have hk0 : 0 < k := by
    rcases lt_or_eq_of_le hk.1 with h | h
    · exact h
    · norm_num [← h, f] at hfk
  have hk1 : k < 1 := by
    rcases lt_or_eq_of_le hk.2 with h | h
    · exact h
    · norm_num [h, f] at hfk
  refine ⟨k, ⟨⟨hk0, hk1⟩, hfk⟩, ?_⟩
  intro x hx
  exact cf_threshold_mono.injOn hx.1.1.le hk.1 (hx.2.trans hfk.symm)

/-- The crossover condition and six-digit location of its endpoint in Theorem 1(b). -/
theorem cf_threshold_iff {p k₀ : ℝ} (_hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hk₀ : k₀ ∈ Set.Ioo 0 1) (hroot : k₀^3 + k₀^2 = 1) :
    ((1 - 2*p)^3 + (1 - 2*p)^2 ≤ 1 ↔ (1 - k₀)/2 ≤ p) ∧
      ((0.1225605 : ℝ) < (1 - k₀)/2 ∧ (1 - k₀)/2 < 0.1225615) := by
  have hk : 0 ≤ 1 - 2*p := by linarith
  have hiff : ((1 - 2*p)^3 + (1 - 2*p)^2 ≤ 1 ↔ (1 - k₀)/2 ≤ p) := by
    calc
      ((1 - 2*p)^3 + (1 - 2*p)^2 ≤ 1) ↔
          ((1 - 2*p)^3 + (1 - 2*p)^2 ≤ k₀^3 + k₀^2) := by rw [hroot]
      _ ↔ _ := by
        rw [cf_threshold_mono.le_iff_le hk hk₀.1.le]
        constructor <;> intro h <;> linarith
  refine ⟨hiff, ?_, ?_⟩
  · let x : ℝ := 1-2*0.1225605
    have hx : 0 ≤ x := by norm_num [x]
    have hnum : k₀^3 + k₀^2 < x^3 + x^2 := by rw [hroot]; norm_num [x]
    have h := (cf_threshold_mono.lt_iff_lt hk₀.1.le hx).mp hnum
    dsimp [x] at h
    linarith
  · let x : ℝ := 1-2*0.1225615
    have hx : 0 ≤ x := by norm_num [x]
    have hnum : x^3 + x^2 < k₀^3 + k₀^2 := by rw [hroot]; norm_num [x]
    have h := (cf_threshold_mono.lt_iff_lt hx hk₀.1.le).mp hnum
    dsimp [x] at h
    linarith

end InfoTheory.PaperProofs.PrimitiveBscRelay
