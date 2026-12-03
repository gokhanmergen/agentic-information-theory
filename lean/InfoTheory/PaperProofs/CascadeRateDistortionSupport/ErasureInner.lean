import InfoTheory.PaperProofs.CascadeRateDistortionSupport.ErasureTheorem

open InfoTheory InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CascadeRateDistortion

noncomputable section

/-- A finite weak-inequality Cuff--Su--El Gamal witness for the binary
erasure source. Equation (3) in Cuff, Su, and El Gamal, IEEE ISIT 2009
names the forwarded auxiliary U, which is denoted V here. The laws
and objectives below encode the single-letter expression only. -/
structure BecInnerWitness where
  U : Type
  V : Type
  [finiteU : Fintype U]
  [finiteV : Fintype V]
  W : Bool → ProbDist (U × V)
  K : U × V → Option Bool → ProbDist Bool

attribute [instance] BecInnerWitness.finiteU BecInnerWitness.finiteV

def BecInnerWitness.law (w : BecInnerWitness) (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) :
    ProbDist ((Bool × w.U × w.V × Bool) × Bool) :=
  flaggedMixture (productErasureBranch w.W w.K false) (productErasureBranch w.W w.K true)
    ε he₀ he₁

def BecInnerWitness.firstRate (w : BecInnerWitness) (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) : ℝ :=
  condMutualInfo ((w.law ε he₀ he₁).map
    (fun t => (t.1.1,(t.1.2.1,t.1.2.2.1),cornerObservation t)))

def BecInnerWitness.secondRate (w : BecInnerWitness) (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) : ℝ :=
  mutualInfo ((w.law ε he₀ he₁).map (fun t => (t.1.1,t.1.2.2.1))) +
    condMutualInfo ((w.law ε he₀ he₁).map
      (fun t => ((t.1.2.1,cornerObservation t),t.1.2.2.2,t.1.2.2.1)))

def BecInnerWitness.distortion (w : BecInnerWitness) (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) : ℝ :=
  estErrorProb ((w.law ε he₀ he₁).map (fun t => (t.1.1,t.1.2.2.2))) id

/-- The manuscript's weak-inequality inner region at fixed distortion:
finite time-sharing mixtures of the single-letter witnesses. Any finite
indexing set for a convex combination can be reindexed by a finite ordinal. -/
def becInnerRegion (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (D : ℝ) : Set (ℝ × ℝ) :=
  { r | ∃ (m : ℕ) (s : ProbDist (Fin m)) (w : Fin m → BecInnerWitness) (r₁ r₂ : Fin m → ℝ),
    (∀ i, (w i).firstRate ε he₀ he₁ ≤ r₁ i ∧ (w i).secondRate ε he₀ he₁ ≤ r₂ i ∧
      (w i).distortion ε he₀ he₁ ≤ D) ∧
    (∑ i, s.pmf i * r₁ i) = r.1 ∧ (∑ i, s.pmf i * r₂ i) = r.2 }

/-- The lower bound at the corner is stable under all finite time-sharing
mixtures, even if only the average distortion is constrained. -/
theorem bec_finite_time_sharing_gap {I : Type*} [Fintype I]
    (s : ProbDist I) (w : I → BecInnerWitness) (r₁ r₂ : I → ℝ)
    {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1) (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (h₁ : ∀ i, (w i).firstRate ε he₀.le he₁.le ≤ r₁ i)
    (h₂ : ∀ i, (w i).secondRate ε he₀.le he₁.le ≤ r₂ i)
    (hRate : (∑ i, s.pmf i * r₁ i) ≤ ε*(1-binaryEntropy q))
    (hDist : (∑ i, s.pmf i * (w i).distortion ε he₀.le he₁.le) ≤ ε*q) :
    0 < becGapCoefficient ε q * (1 - binaryEntropy q) ∧
    becGapCoefficient ε q * (1 - binaryEntropy q) ≤
      (∑ i, s.pmf i * r₂ i) - becOuterRate ε q := by
  let d i := (w i).distortion ε he₀.le he₁.le
  let c := becGapCoefficient ε q * (1 - binaryEntropy q)
  have heq := bec_wz_rate_at_corner he₀ hq₁
  have hWz i : becWzRate ε (d i) ≤ r₁ i :=
    (bec_product_first_rate_ge (w i).W (w i).K he₀ he₁.le le_rfl).trans (h₁ i)
  have hsatur := bec_corner_time_sharing s.pmf r₁ d s.nonneg s.sum_one
    (fun i => estErrorProb_nonneg _ _) he₀ hq₀ hq₁ hWz hDist (hRate.trans_eq heq.symm)
  have hEach (i : I) (hi : 0 < s.pmf i) :
      0 < c ∧ c + becOuterRate ε q ≤ r₂ i := by
    obtain ⟨hDi, hRi⟩ := hsatur i hi
    have hOne := h₁ i
    rw [hRi, heq] at hOne
    have hHere := bec_product_corner_gap (w i).W (w i).K he₀ he₁ hq₀ hq₁ hOne hDi.le
    change 0 < c ∧ c ≤ (w i).secondRate ε he₀.le he₁.le - becOuterRate ε q at hHere
    exact ⟨hHere.1, (le_sub_iff_add_le.mp hHere.2).trans (h₂ i)⟩
  have hpos : ∃ i, 0 < s.pmf i := by
    by_contra! h
    have hz i : s.pmf i = 0 := le_antisymm (h i) (s.nonneg i)
    simpa only [hz, Finset.sum_const_zero, zero_ne_one] using s.sum_one
  obtain ⟨i, hi⟩ := hpos
  refine ⟨(hEach i hi).1, ?_⟩
  apply le_sub_iff_add_le.mpr
  calc
    _ = ∑ j, s.pmf j * (c + becOuterRate ε q) := by
      rw [← Finset.sum_mul, s.sum_one, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : 0 < s.pmf j
      · exact mul_le_mul_of_nonneg_left (hEach j hj).2 (s.nonneg j)
      · rw [le_antisymm (le_of_not_gt hj) (s.nonneg j), zero_mul, zero_mul]

/-- Theorem 4(3), universal strict separation over the manuscript's
entire inner region at the binary-erasure corner. -/
theorem bec_inner_region_strict_gap {ε q R₂ : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1/2)
    (h : (ε*(1-binaryEntropy q),R₂) ∈ becInnerRegion ε he₀.le he₁.le (ε*q)) :
    0 < becGapCoefficient ε q * (1 - binaryEntropy q) ∧
    becGapCoefficient ε q * (1 - binaryEntropy q) ≤ R₂ - becOuterRate ε q := by
  obtain ⟨m,s,w,r₁,r₂,hw,hr₁,hr₂⟩ := h
  change (∑ i, s.pmf i*r₁ i) = ε*(1-binaryEntropy q) at hr₁
  change (∑ i, s.pmf i*r₂ i) = R₂ at hr₂
  have hDist : (∑ i, s.pmf i * (w i).distortion ε he₀.le he₁.le) ≤ ε*q := by
    calc
      _ ≤ ∑ i, s.pmf i * (ε*q) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i).2.2 (s.nonneg i)
      _ = _ := by rw [← Finset.sum_mul, s.sum_one, one_mul]
  have hs := bec_finite_time_sharing_gap s w r₁ r₂ he₀ he₁ hq₀ hq₁
    (fun i => (hw i).1) (fun i => (hw i).2.1) hr₁.le hDist
  rwa [hr₂] at hs

private theorem bec_inner_region_of_single {ε r₁ r₂ D : ℝ}
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (w : BecInnerWitness)
    (h₁ : w.firstRate ε he₀ he₁ ≤ r₁) (h₂ : w.secondRate ε he₀ he₁ ≤ r₂)
    (hd : w.distortion ε he₀ he₁ ≤ D) :
    (r₁,r₂) ∈ becInnerRegion ε he₀ he₁ D := by
  refine ⟨1,ProbDist.uniform,fun _ => w,fun _ => r₁,fun _ => r₂,fun _ => ⟨h₁,h₂,hd⟩,?_,?_⟩
  all_goals rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]

private def deterministicBit (b : Bool) : ProbDist Bool where
  pmf a := if a = b then 1 else 0
  nonneg a := by split_ifs <;> norm_num
  sum_one := by cases b <;> simp

@[reducible] private def becExtremeWitness {U V : Type} [Fintype U] [Fintype V]
    (e : U × V ≃ Bool) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : BecInnerWitness where
  U := U
  V := V
  finiteU := inferInstance
  finiteV := inferInstance
  W := fun x => (dmcRow (bsc q hq₀ hq₁) x).map e.symm
  K := fun uv y => deterministicBit (becCornerDecode (e uv) y)

private def becWitnessObservation (t : Bool × Bool × Option Bool) : Option Bool :=
  if t.2.2.isNone then none else some t.1

private theorem bec_witness_observation_map {A : Type*} [Fintype A]
    {ε q : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (f : (Bool × Bool × Option Bool) → Option Bool → A) :
    let T := becCornerWitnessLaw ε q he₀ he₁ hq₀ hq₁
    T.map (fun t => f t (becWitnessObservation t)) = T.map (fun t => f t t.2.2) := by
  classical
  dsimp only
  apply probability_dist_ext
  intro a
  rw [map_pmf_apply, map_pmf_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases t with ⟨x,b,_ | y⟩
  · rfl
  · by_cases h : x = y
    · subst y
      rfl
    · simp [becCornerWitnessLaw_pmf, bec, h]

private theorem bec_extreme_law {U V : Type} [Fintype U] [Fintype V]
    (e : U × V ≃ Bool) {ε q : ℝ}
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (becExtremeWitness e q hq₀ hq₁).law ε he₀ he₁ =
      (becCornerWitnessLaw ε q he₀ he₁ hq₀ hq₁).map (fun t =>
        ((t.1,(e.symm t.2.1).1,(e.symm t.2.1).2,becCornerDecode t.2.1 t.2.2),t.2.2.isNone)) := by
  classical
  let W : Bool → ProbDist (U × V) := fun a => (dmcRow (bsc q hq₀ hq₁) a).map e.symm
  let K : U × V → Option Bool → ProbDist Bool :=
    fun uv y => deterministicBit (becCornerDecode (e uv) y)
  change flaggedMixture (productErasureBranch W K false) (productErasureBranch W K true)
    ε he₀ he₁ = _
  apply probability_dist_ext
  rintro ⟨⟨x,u,v,z⟩,flag⟩
  rw [map_pmf_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (e (u,v))]
    · have hw :
          (W x).pmf (u,v) = (bsc q hq₀ hq₁).trans x (e (u,v)) := by
        have h := map_pmf_apply_of_injective (dmcRow (bsc q hq₀ hq₁) x)
          e.symm.injective (e (u,v))
        simpa only [W, e.symm_apply_apply, dmcRow] using h
      simp only [e.symm_apply_apply]
      cases x <;> cases z <;> cases flag <;> cases hb : e (u,v) <;>
        simp [flaggedMixture, productErasureBranch_pmf, Fintype.sum_option, deterministicBit,
          becCornerWitnessLaw_pmf, becCornerDecode, bec, bsc, hw, hb, K] <;> ring
    · intro b _ hb
      refine Finset.sum_eq_zero fun y _ => ?_
      apply ite_eq_right_iff.mpr
      intro h
      have he := congrArg (fun a : (Bool × U × V × Bool) × Bool => (a.1.2.1,a.1.2.2.1)) h
      exact (hb (by simpa only [e.apply_symm_apply] using congrArg e he)).elim
    · simp
  · intro a _ hx
    refine Finset.sum_eq_zero fun t _ => ?_
    apply ite_eq_right_iff.mpr
    intro h
    exact (hx (congrArg (fun t : (Bool × U × V × Bool) × Bool => t.1.1) h)).elim
  · simp

private theorem becExtreme_first_and_error {U V : Type} [Fintype U] [Fintype V]
    (e : U × V ≃ Bool) {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1/2) :
    let w := becExtremeWitness e q hq₀.le (by linarith)
    w.firstRate ε he₀.le he₁.le = ε*(1-binaryEntropy q) ∧
      w.distortion ε he₀.le he₁.le = ε*q := by
  let T := becCornerWitnessLaw ε q he₀.le he₁.le hq₀.le (by linarith : q ≤ 1)
  obtain ⟨hf,hd,_,_,_⟩ := bec_corner_witness_rates he₀ he₁ hq₀ hq₁
  dsimp only
  unfold BecInnerWitness.firstRate BecInnerWitness.distortion
  rw [bec_extreme_law, map_comp_eq, map_comp_eq]
  refine ⟨?_,hd⟩
  have hobs (t : Bool × Bool × Option Bool) :
      cornerObservation ((t.1,(e.symm t.2.1).1,(e.symm t.2.1).2,
        becCornerDecode t.2.1 t.2.2),t.2.2.isNone) = becWitnessObservation t := rfl
  simp only [Function.comp_def, hobs]
  change condMutualInfo (T.map (fun t => (t.1,e.symm t.2.1,becWitnessObservation t))) = _
  have hmap := bec_witness_observation_map he₀.le he₁.le hq₀.le (by linarith : q ≤ 1)
    (fun t y => (t.1,e.symm t.2.1,y))
  rw [hmap, cmi_relabel_second T e.symm]
  exact hf

private theorem entropy_const_unit {A : Type*} [Fintype A] (P : ProbDist A) :
    shannonEntropy (P.map (fun _ => ())) = 0 := by
  simp [shannonEntropy, ProbDist.map, P.sum_one, negPLogP, log2]

private theorem cmi_const_unit {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist A) (f : A → B) (g : A → C) :
    condMutualInfo (P.map (fun t => (f t,g t,()))) =
      mutualInfo (P.map (fun t => (f t,g t))) := by
  rw [corner_condMutualInfo_eq_entropies, corner_mutualInfo_eq_entropies,
    conditional_entropy_relabel P g f (fun a => (a,())) (fun _ _ h => congrArg Prod.fst h)]
  unfold condEntropy
  rw [← project_snd, map_comp_eq]
  change shannonEntropy (P.map (fun a => (g a,()))) -
    shannonEntropy (P.map (fun _ => ())) - _ = _
  rw [entropy_const_unit]
  rw [show P.map (fun a => (g a,())) = (P.map g).map (fun a => (a,())) from
    (map_comp_eq P g (fun a => (a,()))).symm]
  rw [entropy_injective_projection _ _ (fun _ _ h => congrArg Prod.fst h), sub_zero]

/-- The pure-recompression product law has the BSC on the auxiliary
available only to the relay, and a constant forwarded auxiliary. -/
@[reducible] def becRecompressionWitness (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : BecInnerWitness :=
  becExtremeWitness
    (⟨Prod.fst, fun b => (b,()), by rintro ⟨b,c⟩; cases c; rfl, fun _ => rfl⟩ : Bool × Unit ≃ Bool)
    q hq₀ hq₁

/-- The pure-relaying product law puts the BSC on the forwarded word
and uses a constant recompression auxiliary. -/
@[reducible] def becRelayingWitness (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : BecInnerWitness :=
  becExtremeWitness
    (⟨Prod.snd, fun b => ((),b), by rintro ⟨c,b⟩; cases c; rfl, fun _ => rfl⟩ : Unit × Bool ≃ Bool)
    q hq₀ hq₁

/-- The exact rates and distortion of the two stated singleton-auxiliary
witnesses, calculated on their actual product laws. -/
theorem bec_inner_extreme_exact_witnesses {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1/2) :
    let wR := becRecompressionWitness q hq₀.le (by linarith)
    let wL := becRelayingWitness q hq₀.le (by linarith)
    wR.firstRate ε he₀.le he₁.le = ε*(1-binaryEntropy q) ∧
    wR.distortion ε he₀.le he₁.le = ε*q ∧
    wR.secondRate ε he₀.le he₁.le = 1 ∧
    wL.firstRate ε he₀.le he₁.le = ε*(1-binaryEntropy q) ∧
    wL.distortion ε he₀.le he₁.le = ε*q ∧
    wL.secondRate ε he₀.le he₁.le = becRelayRate ε q := by
  let hq₁' : q ≤ 1 := by linarith
  let T := becCornerWitnessLaw ε q he₀.le he₁.le hq₀.le hq₁'
  let eR : Bool × Unit ≃ Bool :=
    ⟨Prod.fst, fun b => (b,()), by rintro ⟨b,c⟩; cases c; rfl, fun _ => rfl⟩
  let eL : Unit × Bool ≃ Bool :=
    ⟨Prod.snd, fun b => ((),b), by rintro ⟨c,b⟩; cases c; rfl, fun _ => rfl⟩
  let wR := becExtremeWitness eR q hq₀.le hq₁'
  let wL := becExtremeWitness eL q hq₀.le hq₁'
  obtain ⟨hR₁,hRd⟩ := becExtreme_first_and_error eR he₀ he₁ hq₀ hq₁
  obtain ⟨hL₁,hLd⟩ := becExtreme_first_and_error eL he₀ he₁ hq₀ hq₁
  obtain ⟨_,_,_,hR₂,hL₂⟩ := bec_corner_witness_rates he₀ he₁ hq₀ hq₁
  change wR.firstRate ε he₀.le he₁.le = _ ∧
    wR.distortion ε he₀.le he₁.le = _ ∧ wR.secondRate ε he₀.le he₁.le = _ ∧
    wL.firstRate ε he₀.le he₁.le = _ ∧
    wL.distortion ε he₀.le he₁.le = _ ∧ wL.secondRate ε he₀.le he₁.le = _
  refine ⟨hR₁,hRd,?_,hL₁,hLd,?_⟩
  · unfold wR BecInnerWitness.secondRate
    rw [bec_extreme_law, map_comp_eq, map_comp_eq]
    have hobs (t : Bool × Bool × Option Bool) :
        cornerObservation ((t.1,t.2.1,(),becCornerDecode t.2.1 t.2.2),t.2.2.isNone) =
          becWitnessObservation t := rfl
    change mutualInfo (T.map (fun t => (t.1,()))) +
      condMutualInfo (T.map (fun t =>
        ((t.2.1,cornerObservation ((t.1,t.2.1,(),becCornerDecode t.2.1 t.2.2),t.2.2.isNone)),
          becCornerDecode t.2.1 t.2.2,()))) = _
    simp only [hobs, cmi_const_unit]
    rw [bec_witness_observation_map he₀.le he₁.le hq₀.le hq₁'
      (fun t y => ((t.2.1,y),becCornerDecode t.2.1 t.2.2))]
    have hzero : mutualInfo (T.map (fun t => (t.1,()))) = 0 := by
      rw [corner_mutualInfo_eq_entropies, entropy_const_unit,
        corner_condEntropy_deterministic T Prod.fst (fun _ => ()), sub_zero]
    rw [hzero, zero_add]
    exact hR₂
  · unfold wL BecInnerWitness.secondRate
    rw [bec_extreme_law, map_comp_eq, map_comp_eq]
    have hobs (t : Bool × Bool × Option Bool) :
        cornerObservation ((t.1,(),t.2.1,becCornerDecode t.2.1 t.2.2),t.2.2.isNone) =
          becWitnessObservation t := rfl
    change mutualInfo (T.map (fun t => (t.1,t.2.1))) +
      condMutualInfo (T.map (fun t =>
        (((),cornerObservation ((t.1,(),t.2.1,becCornerDecode t.2.1 t.2.2),t.2.2.isNone)),
          becCornerDecode t.2.1 t.2.2,t.2.1))) = _
    simp only [hobs]
    rw [bec_witness_observation_map he₀.le he₁.le hq₀.le hq₁'
      (fun t y => (((),y),becCornerDecode t.2.1 t.2.2,t.2.1)),
      corner_condMutualInfo_eq_entropies]
    have hi : Function.Injective (fun t : Option Bool × Bool => (((),t.1),t.2)) := by
      intro a b h
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2
    rw [conditional_entropy_relabel T (fun t => becCornerDecode t.2.1 t.2.2)
      (fun t => (t.2.2,t.2.1)) (fun t => (((),t.1),t.2)) hi,
      ← corner_condMutualInfo_eq_entropies T (fun t => t.2.2)
        (fun t => becCornerDecode t.2.1 t.2.2) (fun t => t.2.1)]
    exact hL₂

/-- Theorem 4(2), membership at the stated rates of the recompression
and relaying witnesses, and the strict relaying versus outer gap. -/
theorem bec_inner_extreme_memberships {ε q : ℝ} (he₀ : 0 < ε) (he₁ : ε < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1/2) :
    (ε*(1-binaryEntropy q),1) ∈ becInnerRegion ε he₀.le he₁.le (ε*q) ∧
    (ε*(1-binaryEntropy q),becRelayRate ε q) ∈ becInnerRegion ε he₀.le he₁.le (ε*q) ∧
    becOuterRate ε q < becRelayRate ε q := by
  obtain ⟨hR₁,hRd,hR₂,hL₁,hLd,hL₂⟩ := bec_inner_extreme_exact_witnesses he₀ he₁ hq₀ hq₁
  exact ⟨bec_inner_region_of_single he₀.le he₁.le _ hR₁.le hR₂.le hRd.le,
    bec_inner_region_of_single he₀.le he₁.le _ hL₁.le hL₂.le hLd.le,
    bec_relay_strict he₀ he₁ hq₀ hq₁⟩

set_option maxHeartbeats 1000000 in
/-- Full statement of Theorem 4 for the binary erasure side-information
source. The loose and strict constraints are the manuscript's weak inner
region and its exact rate separation at the Wyner--Ziv corner. -/
theorem binary_erasure_wyner_ziv_corner {ε D : ℝ}
    (he₀ : 0 < ε) (he₁ : ε < 1) (hD₀ : 0 < D) (hD₁ : D < ε/2) :
    let q := D/ε
    let R₁ := ε*(1-binaryEntropy q)
    R₁ = becWzRate ε D ∧
    (R₁,becOuterRate ε q) ∈
      InfoTheory.Problems.CascadeRateDistortionSideInfo.cascadeOuterBound
        ((bec ε he₀.le he₁.le).joint ProbDist.uniform)
        InfoTheory.Problems.MultiterminalSourceCoding.binHamming D ∧
    (R₁,1) ∈ becInnerRegion ε he₀.le he₁.le D ∧
    (R₁,becRelayRate ε q) ∈ becInnerRegion ε he₀.le he₁.le D ∧
    becOuterRate ε q < becRelayRate ε q ∧
    (∀ w : BecInnerWitness, w.firstRate ε he₀.le he₁.le ≤ R₁ →
      w.distortion ε he₀.le he₁.le ≤ D →
      let J := w.law ε he₀.le he₁.le
      w.secondRate ε he₀.le he₁.le - becOuterRate ε q =
        condMutualInfo (J.map (fun t => (t.2,t.1.2.2.2,t.1.2.2.1))) +
        ε * condMutualInfo ((productErasureBranch w.W w.K true).map
          (fun a => (a.2.1,a.2.2.2,(a.1,a.2.2.1))))) ∧
    (∀ R₂, (R₁,R₂) ∈ becInnerRegion ε he₀.le he₁.le D →
      0 < becGapCoefficient ε q * (1 - binaryEntropy q) ∧
      becGapCoefficient ε q * (1 - binaryEntropy q) ≤ R₂ - becOuterRate ε q) := by
  let q := D/ε
  have hq₀ : 0 < q := div_pos hD₀ he₀
  have hq₁ : q < 1/2 := (div_lt_iff₀ he₀).mpr (by linarith)
  have hD : ε*q = D := mul_div_cancel₀ D he₀.ne'
  obtain ⟨hR,hL,hs⟩ := bec_inner_extreme_memberships he₀ he₁ hq₀ hq₁
  dsimp only
  change _ = becWzRate ε D ∧
    (ε*(1-binaryEntropy q),becOuterRate ε q) ∈ _ ∧
    (ε*(1-binaryEntropy q),1) ∈ becInnerRegion ε he₀.le he₁.le D ∧
    (ε*(1-binaryEntropy q),becRelayRate ε q) ∈ becInnerRegion ε he₀.le he₁.le D ∧
    becOuterRate ε q < becRelayRate ε q ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_,hs,?_,?_⟩
  · have hEq : becWzRate ε (ε*q) = ε*(1-binaryEntropy q) := bec_wz_rate_at_corner he₀ hq₁
    exact hEq.symm.trans (congrArg (becWzRate ε) hD)
  · exact hD ▸ bec_corner_outer_membership he₀ he₁ hq₀ hq₁
  · exact hD ▸ hR
  · exact hD ▸ hL
  · intro w h₁ hd
    exact erasure_corner_information_gap_of_product_form w.W w.K he₀ he₁ hq₀ hq₁
      h₁ (hd.trans_eq hD.symm)
  · intro R₂ h
    exact bec_inner_region_strict_gap he₀ he₁ hq₀ hq₁ (hD.symm ▸ h)

end

end InfoTheory.PaperProofs.CascadeRateDistortion
