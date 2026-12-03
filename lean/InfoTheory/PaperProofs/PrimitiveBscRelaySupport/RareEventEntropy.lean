import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.TestEntropy
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Bridge.RateDistortion

/-! The entropy estimates for a rare-event relay, separated from the analysis
of the codebook law. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Known.MarkovSource
open scoped BigOperators

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

section FiniteVariables

variable {Ω A D J B : Type} [Fintype Ω] [Fintype A] [Fintype D] [Fintype J] [Fintype B]

/-- Probability of an event in a finite law. -/
noncomputable def relayEventMass (P : ProbDist Ω) (e : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if e x then P.pmf x else 0

private lemma relayErrorProb_map (P : ProbDist Ω) (u : Ω → A) (j : Ω → J) (g : J → A) :
    estErrorProb (P.map (fun x => (u x,j x))) g =
      relayEventMass P (fun x => g (j x) ≠ u x) := by
  classical
  symm
  unfold relayEventMass estErrorProb
  let f := fun x : A × J => if g x.2 ≠ x.1 then (1 : ℝ) else 0
  calc
    _ = ∑ x, P.pmf x * f (u x,j x) := by
      exact Finset.sum_congr rfl fun x _ => by by_cases h : g (j x) ≠ u x <;> simp [f,h]
    _ = ∑ x, (P.map (fun t => (u t,j t))).pmf x * f x := sum_pmf_mul_comp _ _ _
    _ = _ := by
      exact Finset.sum_congr rfl fun x _ => by by_cases h : g x.2 ≠ x.1 <;> simp [f,h]

/-- Conditional entropy of two finite random variables on a common space. -/
noncomputable def relayConditionalEntropy (P : ProbDist Ω) (u : Ω → A) (d : Ω → D) : ℝ :=
  shannonEntropy (P.map (fun x => (u x,d x))) - shannonEntropy (P.map d)

private lemma relayConditionalEntropy_eq (P : ProbDist Ω) (u : Ω → A) (d : Ω → D) :
    relayConditionalEntropy P u d = condEntropy (P.map (fun x => (u x,d x))) := by
  unfold relayConditionalEntropy condEntropy
  rw [← InfoTheory.Known.Operational.map_snd_eq_snd, map_comp_eq]
  rfl

private lemma relayConditionalEntropy_dataProcessing (P : ProbDist Ω)
    (u : Ω → A) (d : Ω → D) (f : D → B) :
    relayConditionalEntropy P u d ≤ relayConditionalEntropy P u (f ∘ d) := by
  rw [relayConditionalEntropy_eq, relayConditionalEntropy_eq]
  simpa only [map_comp_eq, Function.comp_def, Prod.map_apply, id_eq] using condEntropy_le_map_right (P.map (fun x => (u x,d x))) f

private lemma relayConditionalEntropy_le_entropy (P : ProbDist Ω) (u : Ω → A) (d : Ω → D) :
    relayConditionalEntropy P u d ≤ shannonEntropy (P.map u) := by
  rw [relayConditionalEntropy_eq]
  have h := condEntropy_le_shannonEntropy (P.map (fun x => (u x,d x)))
  rwa [← InfoTheory.Known.Operational.map_fst_eq_fst, map_comp_eq] at h

private lemma relayConditionalEntropy_adjoin_le (P : ProbDist Ω)
    (u : Ω → A) (d : Ω → D) (b : Ω → B) :
    relayConditionalEntropy P u d ≤
      relayConditionalEntropy P u (fun i => (d i,b i)) + relayConditionalEntropy P b d := by
  have h := shannonEntropy_map_le (fun x : A × D × B => (x.1,x.2.1))
    (P.map (fun x => (u x,d x,b x)))
  rw [map_comp_eq] at h
  have hswap := H_map_relabel P (fun x => (d x,b x)) (Equiv.prodComm D B)
  unfold relayConditionalEntropy
  change shannonEntropy (P.map (fun x => (u x,d x))) - shannonEntropy (P.map d) ≤
    shannonEntropy (P.map (fun x => (u x,d x,b x))) -
      shannonEntropy (P.map (fun x => (d x,b x))) +
        (shannonEntropy (P.map (fun x => (b x,d x))) - shannonEntropy (P.map d))
  change shannonEntropy (P.map (fun x => (b x,d x))) =
    shannonEntropy (P.map (fun x => (d x,b x))) at hswap
  change shannonEntropy (P.map (fun x => (u x,d x))) ≤
    shannonEntropy (P.map (fun x => (u x,d x,b x))) at h
  linarith only [hswap,h]

private lemma relayConditionalMI_eq_difference (P : ProbDist Ω)
    (u : Ω → A) (j : Ω → J) (d : Ω → D) :
    condMutualInfo (P.map (fun x => (u x,j x,d x))) =
      relayConditionalEntropy P u d - relayConditionalEntropy P u (fun x => (j x,d x)) := by
  unfold relayConditionalEntropy condMutualInfo
  simp only [map_comp_eq, Function.comp_def]
  ring

private lemma binaryEntropy_error_le {x e : ℝ} (hx : 0 ≤ x) (hxe : x ≤ e) (he : e ≤ 1/2)
    {L : ℝ} (hL : 0 ≤ L) :
    binaryEntropy x + x*L ≤ binaryEntropy e + e*L :=
  add_le_add (binaryEntropy_le_of_le hx hxe he) (mul_le_mul_of_nonneg_right hxe hL)

private lemma relayFano (P : ProbDist Ω) [Nonempty A] (u : Ω → A) (j : Ω → J)
    (g : J → A) {e : ℝ} (he : e ≤ 1/2)
    (he' : relayEventMass P (fun x => g (j x) ≠ u x) ≤ e) :
    relayConditionalEntropy P u j ≤ binaryEntropy e + e*log2 (Fintype.card A : ℝ) := by
  rw [relayConditionalEntropy_eq]
  have h := fano_inequality_card (P.map (fun x => (u x,j x))) g
  have hnonneg : 0 ≤ log2 (Fintype.card A : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A)))
      (Real.log_nonneg (by norm_num))
  exact h.trans (binaryEntropy_error_le (estErrorProb_nonneg _ _) (by rwa [relayErrorProb_map])
    he hnonneg)

private lemma relayFano_option (P : ProbDist Ω) [Nonempty A] (j : Ω → Option A) (d : Ω → D)
    (g : D → Option A) {e : ℝ} (he : e ≤ 1/2)
    (he' : relayEventMass P (fun x => g (d x) ≠ j x) ≤ e) :
    relayConditionalEntropy P j d ≤ binaryEntropy e + e*log2 (Fintype.card A : ℝ) := by
  rw [relayConditionalEntropy_eq]
  have hcard : 2 ≤ Fintype.card (Option A) := by
    rw [Fintype.card_option]
    have := Fintype.card_pos (α := A)
    omega
  have h := fano_inequality (P.map (fun x => (j x,d x))) g hcard
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
  have hnonneg : 0 ≤ log2 (Fintype.card A : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A)))
      (Real.log_nonneg (by norm_num))
  exact h.trans (binaryEntropy_error_le (estErrorProb_nonneg _ _) (by rwa [relayErrorProb_map])
    he hnonneg)

end FiniteVariables

section Flag

variable {Ω D A : Type} [Fintype Ω] [Fintype D] [Fintype A]

/-- A Bernoulli flag joined to its two normalized branches. -/
noncomputable def relayFlaggedLaw (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hit miss : ProbDist Ω) : ProbDist (Ω × Bool) where
  pmf x := if x.2 then a*hit.pmf x.1 else (1-a)*miss.pmf x.1
  nonneg x := by split_ifs
                 · exact mul_nonneg ha (hit.nonneg _)
                 · exact mul_nonneg (sub_nonneg.mpr ha') (miss.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    simp [← Finset.mul_sum, ProbDist.sum_one]

private lemma relayFlaggedLaw_map (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hit miss : ProbDist Ω) (f : Ω → D) :
    (relayFlaggedLaw a ha ha' hit miss).map (fun x => (f x.1,x.2)) =
      relayFlaggedLaw a ha ha' (hit.map f) (miss.map f) := by
  classical
  apply InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.probDist_ext
  rintro ⟨y,b⟩
  simp only [relayFlaggedLaw, ProbDist.map, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq]
  cases b <;> simp [Finset.mul_sum, mul_ite]

private lemma relayFlaggedLaw_entropy (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hit miss : ProbDist Ω) :
    shannonEntropy (relayFlaggedLaw a ha ha' hit miss) =
      binaryEntropy a + a*shannonEntropy hit + (1-a)*shannonEntropy miss := by
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [relayFlaggedLaw, Bool.false_eq_true, ite_false, ite_true]
  simp_rw [negPLogP_mul ha (hit.nonneg _), negPLogP_mul (sub_nonneg.mpr ha') (miss.nonneg _),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
  ring

private lemma relayFlaggedLaw_fst (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hit miss : ProbDist Ω) :
    (relayFlaggedLaw a ha ha' hit miss).map Prod.fst = probMix a ha ha' hit miss := by
  rw [InfoTheory.Known.Operational.map_fst_eq_fst]
  apply InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.probDist_ext
  intro x
  simp [ProbDist.fst, relayFlaggedLaw, probMix]

private lemma relayFlaggedLaw_snd (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hit miss : ProbDist Ω) :
    (relayFlaggedLaw a ha ha' hit miss).map Prod.snd = ProbDist.bernoulli a ha ha' := by
  rw [InfoTheory.Known.Operational.map_snd_eq_snd]
  apply InfoTheory.Solutions.PrimitiveRelayChannelBscSupport.probDist_ext
  intro b
  cases b <;> simp [ProbDist.snd, relayFlaggedLaw, ProbDist.bernoulli, ← Finset.mul_sum, ProbDist.sum_one]

private lemma relayConditionalEntropy_split (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hit miss : ProbDist Ω) (u : Ω → A) (d : Ω → D) :
    relayConditionalEntropy (relayFlaggedLaw a ha ha' hit miss) (u ∘ Prod.fst)
      (fun x => (d x.1,x.2)) =
        a * relayConditionalEntropy hit u d + (1-a) * relayConditionalEntropy miss u d := by
  unfold relayConditionalEntropy
  let f := fun x : Ω => (u x,d x)
  let F := relayFlaggedLaw a ha ha' hit miss
  have h := H_map_relabel F (fun q => (f q.1,q.2)) (Equiv.prodAssoc A D Bool)
  change shannonEntropy (F.map (fun x => (u x.1,d x.1,x.2))) =
    shannonEntropy (F.map (fun x => (f x.1,x.2))) at h
  change shannonEntropy (F.map (fun x => (u x.1,d x.1,x.2))) -
    shannonEntropy (F.map (fun x => (d x.1,x.2))) =
      a * (shannonEntropy (hit.map f) - shannonEntropy (hit.map d)) +
        (1-a)*(shannonEntropy (miss.map f) - shannonEntropy (miss.map d))
  rw [h]
  dsimp only [F]
  rw [relayFlaggedLaw_map, relayFlaggedLaw_map, relayFlaggedLaw_entropy, relayFlaggedLaw_entropy]
  ring

end Flag

section Bounds

variable {Ω A D : Type} [Fintype Ω] [Fintype A] [Fintype D] [Nonempty A]

/-- The finite conditional Fano bounds for the gain and pipe cost of the relay.
The two laws are the conditional hit and miss laws. The three error hypotheses
are, respectively, flag estimation, label estimation on a hit, and a nonerasure
on a miss. -/
theorem rareEvent_conditional_fano_bounds (a η : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hit miss : ProbDist Ω)
    (u : Ω → A) (j : Ω → Option A) (d : Ω → D)
    (hUD : hit.map (fun x => (u x,d x)) = miss.map (fun x => (u x,d x)))
    (hflag : relayEventMass (relayFlaggedLaw a ha ha' hit miss)
      (fun x => (j x.1).isSome ≠ x.2) ≤ η*a)
    (hhit : relayEventMass hit (fun x => j x ≠ some (u x)) ≤ η)
    (hmiss : relayEventMass miss (fun x => j x ≠ none) ≤ η*a) :
    let P := relayFlaggedLaw a ha ha' hit miss
    let L := log2 (Fintype.card A : ℝ)
    let H := relayConditionalEntropy hit u d
    a * (H - binaryEntropy η - η*L) - binaryEntropy (η*a) ≤
      condMutualInfo (P.map (fun x => (u x.1,j x.1,d x.1))) ∧
    relayConditionalEntropy P (j ∘ Prod.fst) (d ∘ Prod.fst) ≤
      binaryEntropy a + a*(H + binaryEntropy η + η*L) +
        (1-a)*(binaryEntropy (η*a) + η*a*L) := by
  classical
  dsimp only
  let P := relayFlaggedLaw a ha ha' hit miss
  let U := u ∘ (Prod.fst : Ω × Bool → Ω)
  let J := j ∘ (Prod.fst : Ω × Bool → Ω)
  let S := d ∘ (Prod.fst : Ω × Bool → Ω)
  let H := relayConditionalEntropy hit u d
  let L := log2 (Fintype.card A : ℝ)
  let b : Ω × Bool → Bool := Prod.snd
  let w : Ω → Option A × D := fun x => (j x,d x)
  let W : Ω × Bool → Option A × D := w ∘ Prod.fst
  have hηa : η*a ≤ 1/2 := (mul_le_of_le_one_right hη ha').trans hη'
  have hsame : relayConditionalEntropy miss u d = H := by
    rw [relayConditionalEntropy_eq, show H = relayConditionalEntropy hit u d from rfl,
      relayConditionalEntropy_eq, hUD]
  have hb : relayConditionalEntropy P b J ≤ binaryEntropy (η*a) := by
    rw [relayConditionalEntropy_eq]
    have hf := fano_inequality (P.map (fun x => (b x,J x))) Option.isSome
      (by simp : 2 ≤ Fintype.card Bool)
    simp only [Fintype.card_bool, Nat.cast_ofNat, show (2:ℝ)-1 = 1 by norm_num,
      show log2 1 = 0 by simp [log2], mul_zero, add_zero] at hf
    exact hf.trans (binaryEntropy_le_of_le (estErrorProb_nonneg _ _) (by rwa [relayErrorProb_map]) hηa)
  have hhitU : relayConditionalEntropy hit u w ≤ binaryEntropy η + η*L := by
    let g := fun x : Option A × D => x.1.getD (Classical.choice (inferInstance : Nonempty A))
    apply relayFano hit u w g hη'
    refine le_trans ?_ hhit
    unfold relayEventMass
    apply Finset.sum_le_sum
    intro x _
    by_cases h : j x = some (u x)
    · simp [g,w,h]
    · simp only [h, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact hit.nonneg _
  have hmissU : relayConditionalEntropy miss u w ≤ H :=
    (relayConditionalEntropy_dataProcessing miss u w Prod.snd).trans_eq hsame
  have hUDlower : H ≤ relayConditionalEntropy P U S := by
    have hs := relayConditionalEntropy_split a ha ha' hit miss u d
    change relayConditionalEntropy P U (fun x => (S x,b x)) = _ at hs
    rw [hsame] at hs
    have h := relayConditionalEntropy_dataProcessing P U (fun x => (S x,b x)) Prod.fst
    change _ ≤ relayConditionalEntropy P U S at h
    linarith only [h, hs]
  have hUupper : relayConditionalEntropy P U W ≤
      a*(binaryEntropy η + η*L) + (1-a)*H + binaryEntropy (η*a) := by
    have hs := relayConditionalEntropy_split a ha ha' hit miss u w
    change relayConditionalEntropy P U (fun x => (W x,b x)) = _ at hs
    have hd : relayConditionalEntropy P b W ≤ relayConditionalEntropy P b J :=
      relayConditionalEntropy_dataProcessing P b W Prod.fst
    have h := relayConditionalEntropy_adjoin_le P U W b
    rw [hs] at h
    linarith only [h, hd, hb, mul_le_mul_of_nonneg_left hhitU ha,
      mul_le_mul_of_nonneg_left hmissU (sub_nonneg.mpr ha')]
  constructor
  · change a*(H-binaryEntropy η-η*L)-binaryEntropy (η*a) ≤
      condMutualInfo (P.map (fun x => (U x,J x,S x)))
    rw [relayConditionalMI_eq_difference]
    change _ ≤ relayConditionalEntropy P U S - relayConditionalEntropy P U W
    linarith only [hUDlower, hUupper]
  · have hhitJ : relayConditionalEntropy hit j d ≤ H + binaryEntropy η + η*L := by
      have hf := relayFano_option hit j (fun x => (d x,u x)) (fun x => some x.2) hη' (by
        simpa only [ne_comm] using hhit)
      have h := relayConditionalEntropy_adjoin_le hit j d u
      linarith only [hf,h]
    have hmissJ : relayConditionalEntropy miss j d ≤ binaryEntropy (η*a) + η*a*L := by
      refine relayFano_option miss j d (fun _ => none) hηa ?_
      simpa only [ne_comm] using hmiss
    have hB : relayConditionalEntropy P b S ≤ binaryEntropy a := by
      have h := relayConditionalEntropy_le_entropy P b S
      change _ ≤ shannonEntropy (P.map Prod.snd) at h
      rw [relayFlaggedLaw_snd, InfoTheory.Known.shannonEntropy_bernoulli] at h
      exact h
    have hs := relayConditionalEntropy_split a ha ha' hit miss j d
    change relayConditionalEntropy P J (fun x => (S x,b x)) = _ at hs
    have h := relayConditionalEntropy_adjoin_le P J S b
    rw [hs] at h
    change relayConditionalEntropy P J S ≤ binaryEntropy a +
      a*(H+binaryEntropy η+η*L) + (1-a)*(binaryEntropy (η*a)+η*a*L)
    linarith only [h, hB, mul_le_mul_of_nonneg_left hhitJ ha,
      mul_le_mul_of_nonneg_left hmissJ (sub_nonneg.mpr ha')]

end Bounds

end InfoTheory.PaperProofs.PrimitiveBscRelay
