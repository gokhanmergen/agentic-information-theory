import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventHit
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventEntropy

/-! The threshold-erasure decoder and the two normalized laws of the selected
codeword, conditioned on a hit or a miss at the relay. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open scoped BigOperators

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

abbrev RelayWord (n : ℕ) := Fin n → Bool
abbrev RelayCodebook (n M : ℕ) := Fin M → RelayWord n
abbrev RelayTrial (n M : ℕ) := ((Fin M × RelayCodebook n M) × RelayWord n) × RelayWord n

/-- Decode the unique codebook label in the ball, or erase. Distinct labels
remain distinct when codewords coincide. -/
noncomputable def thresholdErasureDecoder {n M : ℕ} (C : RelayCodebook n M) (w : ℕ)
    (z : RelayWord n) : Option (Fin M) := by
  classical
  exact if h : ∃! m, hammingDistVec z (C m) ≤ w then some h.exists.choose else none

/-- The deterministic decoder has the prescribed output whenever there is no
competing hit. -/
theorem thresholdErasureDecoder_eq_if_no_competitor {n M : ℕ} (C : RelayCodebook n M)
    (w : ℕ) (z : RelayWord n) (m : Fin M)
    (hno : ¬ ∃ i, i ≠ m ∧ hammingDistVec z (C i) ≤ w) :
    thresholdErasureDecoder C w z = if hammingDistVec z (C m) ≤ w then some m else none := by
  classical
  have huniq (i : Fin M) (hi : hammingDistVec z (C i) ≤ w) : i = m := by
    by_contra h
    exact hno ⟨i,h,hi⟩
  unfold thresholdErasureDecoder
  by_cases hm : hammingDistVec z (C m) ≤ w
  · let h : ∃! i, hammingDistVec z (C i) ≤ w := ⟨m,hm,huniq⟩
    rw [dite_eq_left h, ite_eq_left hm, huniq _ h.exists.choose_spec]
  · have hnone : ¬ ∃! i, hammingDistVec z (C i) ≤ w := by
      rintro ⟨i,hi,_⟩
      exact hm (huniq i hi ▸ hi)
    rw [dite_eq_right hnone, ite_eq_right hm]

private lemma bscRow_mass_on_branch {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n w : ℕ} (hw : w < n) (x : RelayWord n) (b : Bool) :
    let W := (bsc p hp.le hp'.le).power n
    (∑ z, if decide (hammingDistVec x z ≤ w) = b then W.trans x z else 0) =
      (if b then bscHitMass p n w else 1-bscHitMass p n w) := by
  classical
  dsimp only
  let W := (bsc p hp.le hp'.le).power n
  have hhit : (∑ z, if hammingDistVec x z ≤ w then W.trans x z else 0) = bscHitMass p n w := by
    have h := bsc_block_hamming_weight_expectation hp.le hp'.le x
      (fun i => if i ≤ w then (1 : ℝ) else 0)
    change (∑ z, W.trans x z * (if hammingDistVec x z ≤ w then 1 else 0)) =
      ∑ j ∈ Finset.range (n+1), bernoulliWeight p n j * (if j ≤ w then 1 else 0) at h
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h, bscHitMass, ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  cases b
  · have h := W.sum_one x
    have hsplit : (∑ z, W.trans x z) =
        (∑ z, if hammingDistVec x z ≤ w then W.trans x z else 0) +
          (∑ z, if ¬hammingDistVec x z ≤ w then W.trans x z else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by by_cases hz : hammingDistVec x z ≤ w <;> simp [hz]
    rw [h,hhit] at hsplit
    simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
    linarith only [hsplit]
  · simpa only [ite_true, decide_eq_true_eq] using hhit

/-- Channel obtained by conditioning every BSC row on a hit or miss. The
normalization is the same for every input word. -/
noncomputable def bscBranchChannel {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n w : ℕ} (hw : w < n) (b : Bool) : DMC (RelayWord n) (RelayWord n) := by
  classical
  let W := (bsc p hp.le hp'.le).power n
  let mass := if b then bscHitMass p n w else 1-bscHitMass p n w
  have hm : 0 < mass := by
    cases b
    · exact sub_pos.mpr (bscHitMass_lt_one hp hp' hw)
    · exact bscHitMass_pos hp hp' n w
  refine ⟨fun x z => (if decide (hammingDistVec x z ≤ w) = b then W.trans x z else 0)/mass,
    fun x z => div_nonneg (by split_ifs; exact W.nonneg _ _; exact le_rfl) hm.le, ?_⟩
  intro x
  rw [← Finset.sum_div, bscRow_mass_on_branch hp hp' hw x b]
  exact div_self hm.ne'

private lemma bscBranchChannel_trans {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n w : ℕ} (hw : w < n) (b : Bool) (x z : RelayWord n) :
    (bscBranchChannel hp hp' hw b).trans x z =
      (if decide (hammingDistVec x z ≤ w) = b then ((bsc p hp.le hp'.le).power n).trans x z else 0) /
        (if b then bscHitMass p n w else 1-bscHitMass p n w) := by
  unfold bscBranchChannel
  congr 1

private noncomputable def relayBasePrior (n M : ℕ) [Nonempty (Fin M)] :
    ProbDist (Fin M × RelayCodebook n M) :=
  (ProbDist.uniform : ProbDist (Fin M)).prod (iidDist
    (ProbDist.uniform : ProbDist (RelayWord n)) M)

private noncomputable def relaySideLaw {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (n M : ℕ) [Nonempty (Fin M)] : ProbDist ((Fin M × RelayCodebook n M) × RelayWord n) :=
  (testAt ((bsc p hp.le hp'.le).power n) (fun mC : Fin M × RelayCodebook n M =>
    mC.2 mC.1)).joint (relayBasePrior n M)

/-- The full trial law with a BSC destination and any relay row indexed by the
selected codeword. -/
noncomputable def relayTrialLaw {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n M : ℕ} [Nonempty (Fin M)] (Q : DMC (RelayWord n) (RelayWord n)) : ProbDist (RelayTrial n M) :=
  (testAt Q (fun t : (Fin M × RelayCodebook n M) × RelayWord n => t.1.2 t.1.1)).joint
    (relaySideLaw hp hp' n M)

private lemma relayTrialLaw_side {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n M : ℕ} [Nonempty (Fin M)] (Q : DMC (RelayWord n) (RelayWord n)) :
    (relayTrialLaw hp hp' (M := M) Q).map Prod.fst = relaySideLaw hp hp' n M := by
  rw [InfoTheory.Known.Operational.map_fst_eq_fst]
  exact dmc_joint_fst _ _

private lemma relayTrialLaw_project_relay {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n M : ℕ} [Nonempty (Fin M)] (Q : DMC (RelayWord n) (RelayWord n)) :
    (relayTrialLaw hp hp' (M := M) Q).map (fun x => (x.1.1,x.2)) =
      (testAt Q (fun mC : Fin M × RelayCodebook n M => mC.2 mC.1)).joint (relayBasePrior n M) := by
  calc
    _ = (testAt Q (fun mC : Fin M × RelayCodebook n M => mC.2 mC.1)).joint
        ((relaySideLaw hp hp' n M).map Prod.fst) :=
      test_joint_map (relaySideLaw hp hp' n M) Q Prod.fst (fun mC => mC.2 mC.1)
    _ = _ := by
      rw [InfoTheory.Known.Operational.map_fst_eq_fst, relaySideLaw, dmc_joint_fst]

/-- The true-hit flag leaves the full side law unchanged on both branches. -/
theorem relayTrialLaw_branch_side {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n M w : ℕ} [Nonempty (Fin M)] (hw : w < n) :
    (relayTrialLaw hp hp' (M := M) (bscBranchChannel hp hp' hw true)).map Prod.fst =
    (relayTrialLaw hp hp' (M := M) (bscBranchChannel hp hp' hw false)).map Prod.fst := by
  rw [relayTrialLaw_side, relayTrialLaw_side]

private noncomputable def bscBranchIndicator (w : ℕ) (b : Bool) (i : ℕ) : ℝ :=
  if decide (i ≤ w) = b then 1 else 0

private lemma bscBranchIndicator_expectation {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n w : ℕ} (hw : w < n) (b : Bool) :
    (∑ i ∈ Finset.range (n+1), bernoulliWeight p n i * bscBranchIndicator w b i) =
      (if b then bscHitMass p n w else 1-bscHitMass p n w) := by
  let x : RelayWord n := fun _ => false
  rw [← bsc_block_hamming_weight_expectation hp.le hp'.le x]
  simpa only [bscBranchIndicator, mul_ite, mul_one, mul_zero] using
    bscRow_mass_on_branch hp hp' hw x b

private lemma relayEventMass_pushforward {Ω A : Type} [Fintype Ω] [Fintype A]
    (P : ProbDist Ω) (f : Ω → A) (e : A → Prop) :
    relayEventMass P (e ∘ f) = relayEventMass (P.map f) e := by
  classical
  unfold relayEventMass
  let g := fun x : A => if e x then (1 : ℝ) else 0
  calc
    _ = ∑ x, P.pmf x * g (f x) := by
      exact Finset.sum_congr rfl fun x _ => by by_cases h : e (f x) <;> simp [g,h]
    _ = ∑ x, (P.map f).pmf x * g x := sum_pmf_mul_comp _ _ _
    _ = _ := by
      exact Finset.sum_congr rfl fun x _ => by by_cases h : e x <;> simp [g,h]

/-- A codebook label other than the transmitted label lies in the decoding ball. -/
def competingRelayHit {n M : ℕ} (w : ℕ) (m : Fin M) (C : RelayCodebook n M)
    (z : RelayWord n) : Prop :=
  ∃ i, i ≠ m ∧ hammingDistVec z (C i) ≤ w

private lemma relayTrialLaw_competing_mass {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n M : ℕ} [Nonempty (Fin M)] (Q : DMC (RelayWord n) (RelayWord n)) (w : ℕ) :
    relayEventMass (relayTrialLaw hp hp' (M := M) Q)
      (fun x => competingRelayHit w x.1.1.1 x.1.1.2 x.2) =
    ∑ m : Fin M, ProbDist.uniform.pmf m *
      ∑ C : RelayCodebook n M, (iidDist ProbDist.uniform M).pmf C *
        ∑ z, if ∃ i : Fin M, i ≠ m ∧ hammingDistVec z (C i) ≤ w then Q.trans (C m) z else 0 := by
  classical
  rw [show (fun x : RelayTrial n M => competingRelayHit w x.1.1.1 x.1.1.2 x.2) =
      ((fun y : (Fin M × RelayCodebook n M) × RelayWord n =>
        competingRelayHit w y.1.1 y.1.2 y.2) ∘ (fun x => (x.1.1,x.2))) from rfl,
    relayEventMass_pushforward, relayTrialLaw_project_relay]
  unfold relayEventMass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [competingRelayHit, DMC.joint, ProbDist.prod, testAt, relayBasePrior, Finset.mul_sum, mul_assoc, mul_ite,
    mul_zero]

/-- Conditioned on either true-hit value, the actual probability of a competitor
is bounded by the same rare-event factor. -/
theorem relayTrialLaw_branch_competing_mass_le {p δ : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M w K : ℕ} [Nonempty (Fin M)] (hw : w < n) (b : Bool)
    (hM : (M:ℝ) ≤ (2:ℝ)^((n:ℝ)*(1-binaryEntropy p+δ)))
    (hthreshold : (w:ℝ)+K ≤ n*(p-δ/log2 ((1-p)/p))) :
    relayEventMass (relayTrialLaw hp (by linarith : p < 1) (M := M)
      (bscBranchChannel hp (by linarith : p < 1) hw b))
      (fun x => competingRelayHit w x.1.1.1 x.1.1.2 x.2) ≤
      (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))*bscHitMass p n w := by
  classical
  have hp1 : p < 1 := by linarith
  let W := (bsc p hp.le hp1.le).power n
  let a := bscHitMass p n w
  let η := (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))
  let mass := if b then a else 1-a
  have hmass : 0 < mass := by
    cases b
    · exact sub_pos.mpr (bscHitMass_lt_one hp hp1 hw)
    · exact bscHitMass_pos hp hp1 n w
  rw [relayTrialLaw_competing_mass]
  change _ ≤ η*a
  calc
    _ = (∑ m : Fin M, ProbDist.uniform.pmf m *
        ∑ C : RelayCodebook n M, (iidDist ProbDist.uniform M).pmf C *
          ∑ z, W.trans (C m) z * bscBranchIndicator w b (hammingDistVec (C m) z) *
            (if ∃ i : Fin M, i ≠ m ∧ hammingDistVec z (C i) ≤ w then 1 else 0))/mass := by
      have hpoint (m : Fin M) (C : RelayCodebook n M) (z : RelayWord n) :
          (if ∃ i : Fin M, i ≠ m ∧ hammingDistVec z (C i) ≤ w then
            (bscBranchChannel hp (by linarith : p < 1) hw b).trans (C m) z else 0) =
          (W.trans (C m) z * bscBranchIndicator w b (hammingDistVec (C m) z) *
            (if ∃ i : Fin M, i ≠ m ∧ hammingDistVec z (C i) ≤ w then 1 else 0))/mass := by
        rw [bscBranchChannel_trans]
        unfold bscBranchIndicator
        by_cases h : ∃ i : Fin M, i ≠ m ∧ hammingDistVec z (C i) ≤ w <;>
          by_cases h' : decide (hammingDistVec (C m) z ≤ w) = b <;>
            simp [h,h',W,mass,a]
      simp_rw [hpoint, ← Finset.sum_div, ← mul_div_assoc,
        ← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div]
    _ ≤ (∑ m : Fin M, ProbDist.uniform.pmf m * ((η*a)*mass))/mass := by
      apply div_le_div_of_nonneg_right _ hmass.le
      apply Finset.sum_le_sum
      intro m _
      apply mul_le_mul_of_nonneg_left _ (ProbDist.uniform.nonneg m)
      have h := bsc_codebook_false_alarm_exponent hp hp' m hw.le (bscBranchIndicator w b)
        (fun i => by unfold bscBranchIndicator; split_ifs <;> norm_num) hM hthreshold
      simpa only [bscBranchIndicator_expectation hp hp1 hw b, bscHitMass,
        W, mass, a, η] using h
    _ = _ := by rw [← Finset.sum_mul, ProbDist.sum_one, one_mul, mul_div_cancel_right₀ _ hmass.ne']

private lemma bscBranch_event_le_competitor {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n M w : ℕ} [Nonempty (Fin M)] (hw : w < n) (b : Bool) (event : RelayTrial n M → Prop)
    (h : ∀ x : RelayTrial n M, decide (hammingDistVec (x.1.1.2 x.1.1.1) x.2 ≤ w) = b →
      event x → competingRelayHit w x.1.1.1 x.1.1.2 x.2) :
    let P := relayTrialLaw hp hp' (M := M) (bscBranchChannel hp hp' hw b)
    relayEventMass P event ≤ relayEventMass P
      (fun x => competingRelayHit w x.1.1.1 x.1.1.2 x.2) := by
  classical
  dsimp only
  unfold relayEventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : decide (hammingDistVec (x.1.1.2 x.1.1.1) x.2 ≤ w) = b
  · by_cases he : event x
    · simp [he,h x hx he]
    · simp only [he, ↓reduceIte]
      split_ifs
      · exact (relayTrialLaw _ _ _).nonneg _
      · exact le_rfl
  · have hz : (relayTrialLaw hp hp' (M := M) (bscBranchChannel hp hp' hw b)).pmf x = 0 := by
      simp [relayTrialLaw, DMC.joint, testAt, bscBranchChannel_trans, hx]
    simp [hz]

private lemma relayFlaggedLaw_eventMass {Ω : Type} [Fintype Ω] (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hit miss : ProbDist Ω) (e : Ω × Bool → Prop) :
    relayEventMass (relayFlaggedLaw a ha ha' hit miss) e =
      a*relayEventMass hit (fun x => e (x,true)) +
        (1-a)*relayEventMass miss (fun x => e (x,false)) := by
  classical
  unfold relayEventMass
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [relayFlaggedLaw, Bool.false_eq_true, ite_false, ite_true, Finset.mul_sum, mul_ite, mul_zero]

/-- The law of the ordinary BSC relay trial with its true-hit bit recorded. -/
theorem relayTrialLaw_flag_eq {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n M w : ℕ} [Nonempty (Fin M)] (hw : w < n) :
    let a := bscHitMass p n w
    let hit := relayTrialLaw hp hp' (M := M) (bscBranchChannel hp hp' hw true)
    let miss := relayTrialLaw hp hp' (M := M) (bscBranchChannel hp hp' hw false)
    relayFlaggedLaw a (bscHitMass_pos hp hp' n w).le (bscHitMass_lt_one hp hp' hw).le hit miss =
      (relayTrialLaw hp hp' (M := M) ((bsc p hp.le hp'.le).power n)).map
        (fun x => (x,decide (hammingDistVec (x.1.1.2 x.1.1.1) x.2 ≤ w))) := by
  classical
  dsimp only
  apply InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.probDist_ext
  rintro ⟨x,b⟩
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single x]
  · have hm : 0 < bscHitMass p n w := bscHitMass_pos hp hp' n w
    have hm' : 0 < 1-bscHitMass p n w := sub_pos.mpr (bscHitMass_lt_one hp hp' hw)
    cases b <;> by_cases hh : hammingDistVec (x.1.1.2 x.1.1.1) x.2 ≤ w <;>
      simp [hh, relayFlaggedLaw, relayTrialLaw, testAt, DMC.joint, bscBranchChannel_trans] <;>
      field_simp [hm.ne',hm'.ne']
    rw [ite_eq_left (Nat.lt_of_not_ge hh)]
  · intro y _ hxy
    simp [hxy]
  · simp

/-- The conditional Fano inequalities for the actual BSC decoder ensemble.
The entropy of the transmitted label given the destination and codebook is
retained as the exact side-law entropy. -/
theorem bsc_threshold_relay_fano {p δ : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    {n M w K : ℕ} [Nonempty (Fin M)] (hw : w < n)
    (hM : (M:ℝ) ≤ (2:ℝ)^((n:ℝ)*(1-binaryEntropy p+δ)))
    (hthreshold : (w:ℝ)+K ≤ n*(p-δ/log2 ((1-p)/p)))
    (hη : (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ)) ≤ 1/2) :
    let P := relayTrialLaw hp (by linarith : p < 1) (M := M) ((bsc p hp.le (by linarith)).power n)
    let u : RelayTrial n M → Fin M := fun x => x.1.1.1
    let j : RelayTrial n M → Option (Fin M) := fun x => thresholdErasureDecoder x.1.1.2 w x.2
    let d : RelayTrial n M → RelayWord n × RelayCodebook n M := fun x => (x.1.2,x.1.1.2)
    let H := relayConditionalEntropy P u d
    let η := (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))
    let a := bscHitMass p n w
    let L := log2 (M:ℝ)
    a*(H-binaryEntropy η-η*L)-binaryEntropy (η*a) ≤
      condMutualInfo (P.map (fun x => (u x,j x,d x))) ∧
    relayConditionalEntropy P j d ≤ binaryEntropy a + a*(H+binaryEntropy η+η*L) +
      (1-a)*(binaryEntropy (η*a)+η*a*L) := by
  classical
  dsimp only
  have hp1 : p < 1 := by linarith
  let W := (bsc p hp.le hp1.le).power n
  let P := relayTrialLaw hp hp1 (M := M) W
  let hit := relayTrialLaw hp hp1 (M := M) (bscBranchChannel hp hp1 hw true)
  let miss := relayTrialLaw hp hp1 (M := M) (bscBranchChannel hp hp1 hw false)
  let u : RelayTrial n M → Fin M := fun x => x.1.1.1
  let j : RelayTrial n M → Option (Fin M) := fun x => thresholdErasureDecoder x.1.1.2 w x.2
  let d : RelayTrial n M → RelayWord n × RelayCodebook n M := fun x => (x.1.2,x.1.1.2)
  let η := (2:ℝ)^(-log2 ((1-p)/p)*(K:ℝ))
  let a := bscHitMass p n w
  have ha : 0 ≤ a := (bscHitMass_pos hp hp1 n w).le
  have ha' : a ≤ 1 := (bscHitMass_lt_one hp hp1 hw).le
  let F := relayFlaggedLaw a ha ha' hit miss
  have alarm (b : Bool) := relayTrialLaw_branch_competing_mass_le hp hp' hw b hM hthreshold
  have hout (x : RelayTrial n M) (b : Bool)
      (hb : decide (hammingDistVec (x.1.1.2 x.1.1.1) x.2 ≤ w) = b)
      (hc : ¬competingRelayHit w (u x) x.1.1.2 x.2) :
      j x = if b then some (u x) else none := by
    unfold j
    rw [thresholdErasureDecoder_eq_if_no_competitor _ w _ (u x) hc]
    have hsym := hammingDistVec_comm x.2 (x.1.1.2 x.1.1.1)
    change hammingDistVec x.2 (x.1.1.2 (u x)) = _ at hsym
    rw [hsym]
    cases b <;> simp_all [u]
  have hhit : relayEventMass hit (fun x => j x ≠ some (u x)) ≤ η*a := by
    apply le_trans ?_ (alarm true)
    apply bscBranch_event_le_competitor
    intro x hb he
    by_contra hc
    exact he (hout x true hb hc)
  have hmiss : relayEventMass miss (fun x => j x ≠ none) ≤ η*a := by
    apply le_trans ?_ (alarm false)
    apply bscBranch_event_le_competitor
    intro x hb he
    by_contra hc
    exact he (hout x false hb hc)
  have hflag : relayEventMass F (fun x => (j x.1).isSome ≠ x.2) ≤ η*a := by
    have hf (b : Bool) : relayEventMass
        (relayTrialLaw hp hp1 (M := M) (bscBranchChannel hp hp1 hw b))
        (fun x => (j x).isSome ≠ b) ≤ η*a := by
      apply le_trans ?_ (alarm b)
      apply bscBranch_event_le_competitor
      intro x hb he
      by_contra hc
      cases b <;> simp [hout x _ hb hc] at he
    unfold F
    rw [relayFlaggedLaw_eventMass]
    linarith only [mul_le_mul_of_nonneg_left (hf true) ha,
      mul_le_mul_of_nonneg_left (hf false) (sub_nonneg.mpr ha')]
  let g := fun x : ((Fin M × RelayCodebook n M) × RelayWord n) => (x.1.1,(x.2,x.1.2))
  have hside (Q : DMC (RelayWord n) (RelayWord n)) :
      (relayTrialLaw hp hp1 (M := M) Q).map (fun x => (u x,d x)) =
        (relaySideLaw hp hp1 n M).map g := by
    rw [← relayTrialLaw_side hp hp1 Q, map_comp_eq]
    rfl
  have hUD : hit.map (fun x => (u x,d x)) = miss.map (fun x => (u x,d x)) :=
    (hside _).trans (hside _).symm
  have hCCE (Q : ProbDist (RelayTrial n M)) :
      relayConditionalEntropy Q u d = condEntropy (Q.map (fun x => (u x,d x))) := by
    unfold relayConditionalEntropy condEntropy
    rw [← InfoTheory.Known.Operational.map_snd_eq_snd, map_comp_eq]
    rfl
  have hH : relayConditionalEntropy hit u d = relayConditionalEntropy P u d := by
    rw [hCCE, hCCE]
    exact congrArg condEntropy ((hside _).trans (hside _).symm)
  have hsplit := rareEvent_conditional_fano_bounds a η ha ha' (show 0 ≤ η by positivity) hη
    hit miss u j d hUD hflag (hhit.trans (mul_le_of_le_one_right (by positivity) ha')) hmiss
  dsimp only at hsplit
  have hF : F = P.map (fun x => (x,decide (hammingDistVec (x.1.1.2 x.1.1.1) x.2 ≤ w))) :=
    relayTrialLaw_flag_eq hp hp1 hw
  rw [hH, Fintype.card_fin] at hsplit
  change _ ≤ condMutualInfo (F.map (fun x => (u x.1,j x.1,d x.1))) ∧
     relayConditionalEntropy F (j ∘ Prod.fst) (d ∘ Prod.fst) ≤ _ at hsplit
  rw [hF, map_comp_eq] at hsplit
  have hj : relayConditionalEntropy
       (P.map (fun x => (x,decide (hammingDistVec (x.1.1.2 x.1.1.1) x.2 ≤ w))))
       (j ∘ Prod.fst) (d ∘ Prod.fst) = relayConditionalEntropy P j d := by
    unfold relayConditionalEntropy
    rw [map_comp_eq, map_comp_eq]
    rfl
  rw [hj] at hsplit
  exact hsplit

private lemma bsc_power_row_entropy {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n : ℕ} (x : RelayWord n) :
    shannonEntropy (dmcRow ((bsc p hp.le hp'.le).power n) x) = n * binaryEntropy p := by
  let W := bsc p hp.le hp'.le
  have hrow (b : Bool) : shannonEntropy (dmcRow W b) = binaryEntropy p := by
    cases b <;> simp [shannonEntropy, dmcRow, W, bsc, binaryEntropy, add_comm]
  change shannonEntropy (piProdDist (fun i : Fin n => dmcRow W (x i))) = _
  rw [shannonEntropy_piProdDist]
  simp [hrow, nsmul_eq_mul]

private noncomputable def relayOutputAtCodebook {n M : ℕ} [Nonempty (Fin M)]
    (W : DMC (RelayWord n) (RelayWord n)) : DMC (RelayCodebook n M) (RelayWord n) where
  trans C y := ((dmcPrecomp W C).joint ProbDist.uniform).snd.pmf y
  nonneg C := ((dmcPrecomp W C).joint ProbDist.uniform).snd.nonneg
  sum_one C := ((dmcPrecomp W C).joint ProbDist.uniform).snd.sum_one

private lemma relaySideLaw_codebook_output {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (n M : ℕ) [Nonempty (Fin M)] :
    (relaySideLaw hp hp' n M).map (fun x => (x.1.2,x.2)) =
      (relayOutputAtCodebook ((bsc p hp.le hp'.le).power n)).joint
        (iidDist ProbDist.uniform M) := by
  classical
  apply InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.probDist_ext
  rintro ⟨C,y⟩
  change _ = (iidDist ProbDist.uniform M).pmf C *
    ∑ m : Fin M, ProbDist.uniform.pmf m * ((bsc p hp.le hp'.le).power n).trans (C m) y
  simp only [ProbDist.map, relaySideLaw, DMC.joint, relayBasePrior, ProbDist.prod, testAt,
    Fintype.sum_prod_type, Prod.mk.injEq]
  have hsum (m : Fin M) (B : RelayCodebook n M) :
      (∑ z : RelayWord n, if B = C ∧ z = y then
        ProbDist.uniform.pmf m * (iidDist ProbDist.uniform M).pmf B *
          ((bsc p hp.le hp'.le).power n).trans (B m) z else 0) =
      if B = C then ProbDist.uniform.pmf m * (iidDist ProbDist.uniform M).pmf B *
          ((bsc p hp.le hp'.le).power n).trans (B m) y else 0 := by
    by_cases h : B = C
    · simp [h]
    · simp [h]
  simp_rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by
    simp only [Finset.mem_univ, ite_true]
    ring

/-- The exact label entropy given the codebook and destination equals the input
rate minus direct-link capacity, plus the mean output divergence from uniform. -/
theorem relayTrialLaw_label_conditionalEntropy {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {n M : ℕ} [Nonempty (Fin M)] (Q : DMC (RelayWord n) (RelayWord n)) :
    let W := (bsc p hp.le hp'.le).power n
    relayConditionalEntropy (relayTrialLaw hp hp' (M := M) Q)
      (fun x => x.1.1.1) (fun x => (x.1.2,x.1.1.2)) =
      log2 (M:ℝ) - n*(1-binaryEntropy p) +
        ∑ C : RelayCodebook n M, (iidDist ProbDist.uniform M).pmf C *
          klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd ProbDist.uniform := by
  classical
  dsimp only
  let W := (bsc p hp.le hp'.le).power n
  let S := relaySideLaw hp hp' n M
  let P := relayTrialLaw hp hp' (M := M) Q
  let e : ((Fin M × RelayCodebook n M) × RelayWord n) ≃ Fin M × (RelayWord n × RelayCodebook n M) :=
    { toFun x := (x.1.1,(x.2,x.1.2))
      invFun x := ((x.1,x.2.2),x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl }
  let f : (Fin M × RelayCodebook n M) × RelayWord n → RelayCodebook n M × RelayWord n :=
    fun x => (x.1.2,x.2)
  let s := Equiv.prodComm (RelayCodebook n M) (RelayWord n)
  have hfull : shannonEntropy S = log2 (M:ℝ) +
      shannonEntropy (iidDist (ProbDist.uniform : ProbDist (RelayWord n)) M) +
        n * binaryEntropy p := by
    unfold S relaySideLaw
    rw [dmc_joint_shannonEntropy, relayBasePrior, shannonEntropy_prod, shannonEntropy_uniform,
      Fintype.card_fin]
    have hrow (x : Fin M × RelayCodebook n M) :
        shannonEntropy (dmcRow (testAt W (fun mC : Fin M × RelayCodebook n M => mC.2 mC.1)) x) =
          n * binaryEntropy p :=
      bsc_power_row_entropy hp hp' (x.2 x.1)
    congr 1
    let B := relayBasePrior n M
    change (∑ x : Fin M × RelayCodebook n M, B.pmf x *
      shannonEntropy (dmcRow (testAt W (fun mC : Fin M × RelayCodebook n M =>
        mC.2 mC.1)) x)) = _
    simp_rw [hrow]
    rw [← Finset.sum_mul, B.sum_one, one_mul]
  have hcode : log2 (Fintype.card (RelayWord n) : ℝ) = n := by
    simp only [RelayWord, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    unfold log2
    rw [Real.log_pow, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne', mul_one]
  have hw (C : RelayCodebook n M) :
      shannonEntropy (dmcRow (relayOutputAtCodebook W) C) =
        n - klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd ProbDist.uniform := by
    change shannonEntropy ((dmcPrecomp W C).joint ProbDist.uniform).snd = _
    rw [klDivergence_uniform, hcode, sub_sub_cancel]
  have hS : P.map Prod.fst = S := relayTrialLaw_side hp hp' Q
  have hf : P.map (fun x => (x.1.1.1,(x.1.2,x.1.1.2))) = S.map e := by
    rw [← hS, map_comp_eq]
    rfl
  have hs : P.map (fun x => (x.1.2,x.1.1.2)) = (S.map f).map s := by
    rw [← hS, map_comp_eq, map_comp_eq]
    rfl
  change relayConditionalEntropy P _ _ = _
  unfold relayConditionalEntropy
  rw [hf, hs, shannonEntropy_map_equiv e, shannonEntropy_map_equiv s, hfull,
    show S.map f = _ from relaySideLaw_codebook_output hp hp' n M,
    dmc_joint_shannonEntropy]
  have houtput :
      (∑ C : RelayCodebook n M, (iidDist ProbDist.uniform M).pmf C *
        shannonEntropy (dmcRow (relayOutputAtCodebook W) C)) =
      n - ∑ C : RelayCodebook n M, (iidDist ProbDist.uniform M).pmf C *
        klDivergence ((dmcPrecomp W C).joint ProbDist.uniform).snd ProbDist.uniform := by
    simp_rw [hw, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
  rw [houtput]
  ring

end InfoTheory.PaperProofs.PrimitiveBscRelay
