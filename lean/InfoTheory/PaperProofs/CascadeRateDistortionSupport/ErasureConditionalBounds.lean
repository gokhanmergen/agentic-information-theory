import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureAveraging
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureComponentBounds

open InfoTheory InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

variable {V : Type*} [Fintype V]

/-- Probability of the true bit in a conditional fiber. Its value on a
null fiber is zero and only the positive-mass values enter the entropy. -/
def cornerTrueProbability (P : ProbDist (Bool × V)) (v : V) : ℝ :=
  P.pmf (true,v) / P.snd.pmf v

private theorem cornerTrueProbability_eq (P : ProbDist (Bool × V)) (v : V) :
    cornerTrueProbability P v = P.pmf (true,v) / P.snd.pmf v := rfl

theorem corner_trueProbability_mem_Icc (P : ProbDist (Bool × V)) (v : V) :
    cornerTrueProbability P v ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (P.nonneg _) (P.snd.nonneg _), ?_⟩
  by_cases h : 0 < P.snd.pmf v
  · apply (div_le_iff₀ h).mpr
    rw [one_mul]
    exact Finset.single_le_sum (fun a _ => P.nonneg (a,v)) (Finset.mem_univ true)
  · rw [cornerTrueProbability, le_antisymm (le_of_not_gt h) (P.snd.nonneg v), div_zero]
    exact zero_le_one

private theorem flagged_joint_bit_entropy (P₀ P₁ : ProbDist (Bool × V))
    {ε : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) :
    condEntropy ((flaggedMixture P₀ P₁ ε he₀.le he₁.le).map
      (fun t => (t.1.1,t.2,t.1.2))) = (1-ε)*condEntropy P₀ + ε*condEntropy P₁ := by
  classical
  let J := flaggedMixture P₀ P₁ ε he₀.le he₁.le
  let K := J.map (fun t => (t.1.1,t.2,t.1.2))
  let branch (e : Bool) := if e then P₁ else P₀
  let scale (e : Bool) := if e then ε else 1-ε
  have hK (a e : Bool) (v : V) : K.pmf (a,e,v) = scale e * (branch e).pmf (a,v) := by
    have hi : Function.Injective (fun t : (Bool × V) × Bool => (t.1.1,t.2,t.1.2)) := by
      rintro ⟨⟨a,v⟩,e⟩ ⟨⟨a',v'⟩,e'⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
    change (J.map (fun t => (t.1.1,t.2,t.1.2))).pmf
      ((fun t : (Bool × V) × Bool => (t.1.1,t.2,t.1.2)) ((a,v),e)) = _
    rw [map_pmf_apply_of_injective J hi]
    cases e <;> rfl
  have hKm (e : Bool) (v : V) :
      K.snd.pmf (e,v) = scale e * (branch e).snd.pmf v := by
    change (∑ a : Bool, K.pmf (a,e,v)) = scale e * ∑ a : Bool, (branch e).pmf (a,v)
    simp_rw [hK, Finset.mul_sum]
  have hscale (e : Bool) : scale e ≠ 0 := by
    cases e
    · exact (sub_pos.mpr he₁).ne'
    · exact he₀.ne'
  change condEntropy K = _
  rw [corner_condEntropy_bool, corner_condEntropy_bool P₀, corner_condEntropy_bool P₁]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hK, hKm,
    mul_div_mul_left _ _ (hscale _), scale, branch, Bool.false_eq_true, ite_false, ite_true]
  conv_lhs => rw [add_comm]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro v _ <;> ring

private theorem flagged_bit_mixture_pmf (P₀ P₁ : ProbDist (Bool × V)) {ε : ℝ}
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (a : Bool) (v : V) :
    ((flaggedMixture P₀ P₁ ε he₀ he₁).map Prod.fst).pmf (a,v) =
      (1-ε)*P₀.pmf (a,v) + ε*P₁.pmf (a,v) := by
  rw [project_fst]
  change (∑ e : Bool, (flaggedMixture P₀ P₁ ε he₀ he₁).pmf ((a,v),e)) = _
  simp only [flaggedMixture, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The manuscript's flag-information lower bound for the actual
finite two-branch law once the reverse BSC yields the posterior relation.
A shared forwarded marginal expresses independence of the erasure
flag and the forwarded letter. -/
theorem bec_flag_information_of_conditional_laws (P₀ P₁ : ProbDist (Bool × V))
    {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hcommon : P₀.snd = P₁.snd)
    (hposterior : ∀ v, 0 < P₀.snd.pmf v →
      cornerTrueProbability P₀ v = becNoise q (cornerTrueProbability P₁ v)) :
    becGapCoefficient ε q * (1 - condEntropy P₀) ≤
      condMutualInfo ((flaggedMixture P₀ P₁ ε he₀.le he₁.le).map
        (fun t => (t.2,t.1.1,t.1.2))) := by
  let J := flaggedMixture P₀ P₁ ε he₀.le he₁.le
  let M := J.map Prod.fst
  change _ ≤ condMutualInfo (J.map (fun t => (t.2,t.1.1,t.1.2)))
  rw [corner_condMutualInfo_eq_entropies J (fun t => t.2) (fun t => t.1.1) (fun t => t.1.2)]
  change _ ≤ condEntropy M - condEntropy (J.map (fun t => (t.1.1,t.2,t.1.2)))
  rw [flagged_joint_bit_entropy P₀ P₁ he₀ he₁]
  have hMarginal (v : V) : M.snd.pmf v = P₀.snd.pmf v := by
    change (∑ a : Bool, M.pmf (a,v)) = _
    simp_rw [M, J, flagged_bit_mixture_pmf, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (1-ε)*P₀.snd.pmf v + ε*P₁.snd.pmf v = _
    rw [← hcommon]
    ring
  simp only [corner_condEntropy_bool, ← cornerTrueProbability_eq, hMarginal, ← hcommon]
  have hOne : 1 - ∑ v, P₀.snd.pmf v * binaryEntropy (cornerTrueProbability P₀ v) =
      ∑ v, P₀.snd.pmf v * (1 - binaryEntropy (cornerTrueProbability P₀ v)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, P₀.snd.sum_one]
  rw [hOne, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hp : 0 < P₀.snd.pmf v
  · have hm : cornerTrueProbability M v = (1-ε)*cornerTrueProbability P₀ v +
        ε*cornerTrueProbability P₁ v := by
      simp only [cornerTrueProbability, hMarginal, ← hcommon, M, J, flagged_bit_mixture_pmf,
        add_div, mul_div_assoc]
    have hm' : M.pmf (true,v) / P₀.snd.pmf v =
        (1-ε)*cornerTrueProbability P₀ v + ε*cornerTrueProbability P₁ v := by
      simpa only [cornerTrueProbability_eq M v, hMarginal] using hm
    have hp' : P₁.pmf (true,v) / P₀.snd.pmf v = cornerTrueProbability P₁ v := by
      rw [cornerTrueProbability_eq, hcommon]
    rw [hm', hp']
    have hb := bec_flag_information_lower he₀.le he₁.le hq₀ hq₁
      (corner_trueProbability_mem_Icc P₁ v)
    dsimp only at hb
    rw [← hposterior v hp] at hb
    have hh := mul_le_mul_of_nonneg_left hb (P₀.snd.nonneg v)
    linarith only [hh]
  · have hzero : P₀.snd.pmf v = 0 := le_antisymm (le_of_not_gt hp) (P₀.snd.nonneg v)
    simp [hzero]

section ConditionalFibers

variable {U : Type*} [Fintype U]

/-- Normalized conditional law on a positive-mass fiber. The default
probability law on a zero-mass fiber is multiplied by zero in all formulas. -/
def cornerFiniteFiber (W : ProbDist (U × V)) (v : V) : ProbDist U :=
  if h : 0 < W.snd.pmf v then cornerConditionalSlice W v h else W.fst

theorem corner_fiber_reweight (W : ProbDist (U × V)) (u : U) (v : V) :
    W.snd.pmf v * (cornerFiniteFiber W v).pmf u = W.pmf (u,v) := by
  unfold cornerFiniteFiber
  by_cases h : 0 < W.snd.pmf v
  · rw [dite_eq_left h]
    change W.snd.pmf v * (W.pmf (u,v)/W.snd.pmf v) = _
    rw [mul_div_cancel₀ _ h.ne']
  · rw [dite_eq_right h]
    have hsum : W.pmf (u,v) ≤ W.snd.pmf v :=
      Finset.single_le_sum (fun u' _ => W.nonneg (u',v)) (Finset.mem_univ u)
    have hz : W.snd.pmf v = 0 := le_antisymm (le_of_not_gt h) (W.snd.nonneg v)
    rw [hz, zero_mul]
    exact (le_antisymm (hsum.trans_eq hz) (W.nonneg _)).symm

private theorem bit_u_v_marginal (P : ProbDist (Bool × U × V)) :
    (P.map (fun a => (a.1,a.2))).snd = P.map Prod.snd := by
  rw [← project_snd, map_comp_eq]
  rfl

/-- The actual conditional information as the nested finite average of
binary entropy differences. The parameters \(r(u,v)\) only need to match
the true conditional probabilities on positive-mass fibers. -/
theorem corner_condMutualInfo_bool_nested (P : ProbDist (Bool × U × V))
    (r : V → U → ℝ)
    (hr : ∀ v u, 0 < (P.map Prod.snd).pmf (u,v) →
      r v u = cornerTrueProbability (P.map (fun a => (a.1,a.2))) (u,v)) :
    let W := P.map Prod.snd
    condMutualInfo (P.map (fun a => (a.2.1,a.1,a.2.2))) =
      ∑ v, W.snd.pmf v *
        (binaryEntropy (∑ u, (cornerFiniteFiber W v).pmf u * r v u) -
          ∑ u, (cornerFiniteFiber W v).pmf u * binaryEntropy (r v u)) := by
  classical
  let W := P.map Prod.snd
  let PX := P.map (fun a => (a.1,a.2.2))
  let PXUV := P.map (fun a => (a.1,(a.2.1,a.2.2)))
  have hPXUV : PXUV.snd = W := bit_u_v_marginal P
  have hPX : PX.snd = W.snd := by
    rw [← project_snd, ← project_snd, map_comp_eq, map_comp_eq]
    rfl
  have hpmf : ∀ x uv, PXUV.pmf (x,uv) = P.pmf (x,uv) := by
    intro x uv
    exact map_pmf_apply_of_injective P
      (show Function.Injective (fun a : Bool × U × V => (a.1,(a.2.1,a.2.2))) from
        fun _ _ h => h) (x,uv)
  change condMutualInfo (P.map (fun a => (a.2.1,a.1,a.2.2))) = _
  rw [corner_condMutualInfo_eq_entropies P (fun a => a.2.1) (fun a => a.1) (fun a => a.2.2)]
  change condEntropy PX - condEntropy PXUV = _
  rw [corner_condEntropy_bool, corner_condEntropy_bool]
  simp only [hPX, hPXUV, Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcell (u : U) : W.pmf (u,v) * cornerTrueProbability PXUV (u,v) =
      PXUV.pmf (true,u,v) := by
    rw [cornerTrueProbability, hPXUV]
    by_cases hh : 0 < W.pmf (u,v)
    · rw [mul_div_cancel₀ _ hh.ne']
    · have hz := le_antisymm (le_of_not_gt hh) (W.nonneg (u,v))
      have hle : PXUV.pmf (true,u,v) ≤ W.pmf (u,v) := by
        rw [← hPXUV]
        exact Finset.single_le_sum (fun x _ => PXUV.nonneg (x,u,v)) (Finset.mem_univ true)
      rw [hz, zero_mul]
      exact (le_antisymm (hle.trans_eq hz) (PXUV.nonneg _)).symm
  have hreweight (u : U) : W.pmf (u,v) * r v u = PXUV.pmf (true,u,v) := by
    by_cases hh : 0 < W.pmf (u,v)
    · rw [hr v u hh, hcell]
    · have hz := le_antisymm (le_of_not_gt hh) (W.nonneg (u,v))
      have hc := hcell u
      simpa only [hz, zero_mul] using hc
  have hreweight_entropy (u : U) :
      W.pmf (u,v) * binaryEntropy (r v u) =
        W.pmf (u,v) * binaryEntropy (cornerTrueProbability PXUV (u,v)) := by
    by_cases hh : 0 < W.pmf (u,v)
    · rw [hr v u hh]
    · rw [le_antisymm (le_of_not_gt hh) (W.nonneg (u,v)), zero_mul, zero_mul]
  have hh (hv : 0 < W.snd.pmf v) : cornerTrueProbability PX v =
        ∑ u, (cornerFiniteFiber W v).pmf u * r v u := by
    rw [cornerTrueProbability, hPX, div_eq_iff hv.ne', Finset.sum_mul]
    calc
      _ = ∑ u, P.pmf (true,u,v) := map_pmf_xz P true v
      _ = _ := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← hpmf true (u,v), ← hreweight u, ← corner_fiber_reweight W u v]
        ring
  have hs : W.snd.pmf v * ∑ u, (cornerFiniteFiber W v).pmf u * binaryEntropy (r v u) =
      ∑ u, W.pmf (u,v) * binaryEntropy (cornerTrueProbability PXUV (u,v)) := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, corner_fiber_reweight, hreweight_entropy]
  simp only [cornerTrueProbability_eq, hPX, hPXUV] at hh hs
  rw [mul_sub, hs]
  by_cases hv : 0 < W.snd.pmf v
  · rw [hh hv]
  · rw [le_antisymm (le_of_not_gt hv) (W.snd.nonneg v), zero_mul, zero_mul]

/-- The BSC contraction for the conditional information of two actual
finite joint laws, with the same \((U,V)\) marginal and the posterior
BSC relation on each positive-mass fiber. -/
theorem bec_bsc_contraction_of_conditional_laws (PX PZ : ProbDist (Bool × U × V))
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (hcommon : PX.map Prod.snd = PZ.map Prod.snd)
    (hposterior : ∀ u v, 0 < (PX.map Prod.snd).pmf (u,v) →
      cornerTrueProbability (PX.map (fun a => (a.1,a.2))) (u,v) =
        becNoise q (cornerTrueProbability (PZ.map (fun a => (a.1,a.2))) (u,v))) :
    condMutualInfo (PX.map (fun a => (a.2.1,a.1,a.2.2))) ≤
      (1-2*q)^2 * condMutualInfo (PZ.map (fun a => (a.2.1,a.1,a.2.2))) := by
  let r (v : V) (u : U) := cornerTrueProbability (PZ.map (fun a => (a.1,a.2))) (u,v)
  rw [corner_condMutualInfo_bool_nested PX (fun v u => becNoise q (r v u))
      (fun v u h => (hposterior u v h).symm),
    corner_condMutualInfo_bool_nested PZ r (fun _ _ _ => rfl), hcommon]
  exact bec_bsc_entropy_contraction_average hq₀ hq₁
    (PZ.map Prod.snd).snd (cornerFiniteFiber (PZ.map Prod.snd)) r
    (fun v u => corner_trueProbability_mem_Icc _ _)

/-- Equality of the conditional entropy and the binary entropy of the
Hamming error identifies the reverse channel on every fiber, including
zero-mass fibers after multiplying by their probabilities. -/
theorem bec_reverse_bsc_factor_of_entropy_eq (P : ProbDist (Bool × V))
    (z : V → Bool) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (herror : estErrorProb P z = q) (hentropy : condEntropy P = binaryEntropy q) :
    ∀ x v, P.pmf (x,v) = P.snd.pmf v * (bsc q hq₀.le hq₁.le).trans (z v) x := by
  classical
  have hErrSum : ∑ v, P.snd.pmf v * (cornerFiniteFiber P v).pmf (!(z v)) = q := by
    rw [← herror, estErrorProb, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [corner_fiber_reweight, Fintype.sum_bool]
    cases z v <;> simp
  have hEntropySum : ∑ v, P.snd.pmf v * shannonEntropy (cornerFiniteFiber P v) =
      binaryEntropy q := by
    rw [← hentropy, corner_condEntropy_eq_slice_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 0 < P.snd.pmf v
    · rw [dite_eq_left hv, cornerFiniteFiber, dite_eq_left hv]
    · rw [dite_eq_right hv, le_antisymm (le_of_not_gt hv) (P.snd.nonneg v), zero_mul]
  intro x v
  have h := corner_fiber_reweight P x v
  by_cases hv : 0 < P.snd.pmf v
  · rw [← h, bec_reverse_bsc_from_entropy_eq P.snd (cornerFiniteFiber P) z
      hq₀ hq₁ hErrSum hEntropySum v hv x]
  · rw [← h, le_antisymm (le_of_not_gt hv) (P.snd.nonneg v), zero_mul, zero_mul]

/-- A reverse BSC stays the same BSC after retaining any function of
the conditioning tuple. In particular both the \((U,V)\) and the \(V\)
posteriors obey the same affine relation. -/
theorem bec_posterior_map_of_reverse_bsc (P : ProbDist (Bool × V))
    {C : Type*} [Fintype C] (z : V → Bool) (c : V → C)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hfactor : ∀ x v, P.pmf (x,v) = P.snd.pmf v * (bsc q hq₀ hq₁).trans (z v) x) :
    let PX := P.map (fun a => (a.1,c a.2))
    let PZ := P.map (fun a => (z a.2,c a.2))
    PX.snd = PZ.snd ∧
      ∀ k, 0 < PX.snd.pmf k → cornerTrueProbability PX k =
        becNoise q (cornerTrueProbability PZ k) := by
  classical
  let PX := P.map (fun a => (a.1,c a.2))
  let PZ := P.map (fun a => (z a.2,c a.2))
  have hcommon : PX.snd = PZ.snd := by
    rw [← project_snd, ← project_snd, map_comp_eq, map_comp_eq]
    rfl
  refine ⟨hcommon, ?_⟩
  intro k hk
  have hkX : PX.pmf (true,k) =
      ∑ v, if c v = k then P.snd.pmf v * (bsc q hq₀ hq₁).trans (z v) true else 0 := by
    rw [map_pmf_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hfactor]
  have hkZ : PZ.pmf (true,k) =
      ∑ v, if z v = true ∧ c v = k then P.snd.pmf v else 0 := by
    rw [map_pmf_apply, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro v _
    change (∑ x : Bool, if (z v,c v) = (true,k) then P.pmf (x,v) else 0) = _
    by_cases hv : z v = true ∧ c v = k <;> simp [hv, Prod.mk.injEq, ProbDist.snd]
  have hkM : PX.snd.pmf k = ∑ v, if c v = k then P.snd.pmf v else 0 := by
    rw [← project_snd, map_comp_eq, map_pmf_apply, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : c v = k <;> simp [hv, ProbDist.snd]
  have hcalc : PX.pmf (true,k) = q * PX.snd.pmf k + (1-2*q)*PZ.pmf (true,k) := by
    rw [hkX, hkM, hkZ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hz : z v <;> by_cases hc : c v = k <;>
      simp [hc, bsc] <;> ring
  rw [cornerTrueProbability, becNoise, cornerTrueProbability, ← hcommon]
  exact (div_eq_iff hk.ne').mpr (by
    rw [hcalc, add_mul, mul_assoc, div_mul_cancel₀ _ hk.ne'])

end ConditionalFibers

end

end InfoTheory.PaperProofs.CascadeRateDistortion
