import InfoTheory.Known.Channels
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.BlockLaws
import InfoTheory.PaperProofs.CeoSymmetricExactRegionSupport.Distortion

namespace InfoTheory.PaperProofs.CeoSymmetricExactRegion

open Finset Bridge Known.Operational
open InfoTheory.Problems.CeoProblemGeneral
open Known.Certificates.CeoProblemGeneral (uniform_bool_pmf)

noncomputable section

variable {A B C M N T : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype M] [Fintype N] [Fintype T]

private theorem map_joinLaw_output (P : ProbDist A) (K : A → ProbDist B) (f : B → C) :
    (joinLaw P K).map (fun t => (t.1, f t.2)) = joinLaw P (fun a => (K a).map f) := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨a, c⟩
  simp only [ProbDist.map, Fintype.sum_prod_type, joinLaw_pmf]
  rw [sum_eq_single a]
  · simp_rw [Prod.mk.injEq, true_and, mul_sum, mul_ite, mul_zero]
  · intro x _ hx
    exact sum_eq_zero fun b _ => by simp [hx]
  · simp

private theorem map_joinLaw_input (P : ProbDist A) (f : A → B) (K : B → ProbDist C) :
    (joinLaw P (K ∘ f)).map (fun t => (f t.1, t.2)) = joinLaw (P.map f) K := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨b, c⟩
  simp only [ProbDist.map, Fintype.sum_prod_type, joinLaw_pmf, Function.comp_apply]
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases ha : f a = b
  · simp [ha]
  · simp [ha]

private theorem timeSharing_cmi (P : ProbDist T) (K : T → ProbDist (A × B)) :
    condMutualInfo ((joinLaw P K).map (fun t => (t.2.1, t.2.2, t.1))) =
      ∑ q, P.pmf q * mutualInfo (K q) := by
  let J := joinLaw P K
  let e₁ : T × A ≃ A × T := Equiv.prodComm _ _
  let e₂ : T × B ≃ B × T := Equiv.prodComm _ _
  let e₃ : T × (A × B) ≃ A × B × T :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)
  unfold condMutualInfo
  simp only [map_comp_eq, Function.comp_def]
  have h₁ : J.map (fun t => (t.2.1, t.1)) = (joinLaw P (fun q => (K q).fst)).map e₁ := by
    simp_rw [← map_fst_eq_fst]
    rw [← map_joinLaw_output, map_comp_eq]
    rfl
  have h₂ : J.map (fun t => (t.2.2, t.1)) = (joinLaw P (fun q => (K q).snd)).map e₂ := by
    simp_rw [← map_snd_eq_snd]
    rw [← map_joinLaw_output, map_comp_eq]
    rfl
  change shannonEntropy (J.map (fun t => (t.2.1, t.1))) +
    shannonEntropy (J.map (fun t => (t.2.2, t.1))) - shannonEntropy (J.map e₃) -
    shannonEntropy (J.map Prod.fst) = _
  rw [h₁, h₂, map_fst_eq_fst, shannonEntropy_map_equiv, shannonEntropy_map_equiv,
    shannonEntropy_map_equiv]
  dsimp only [J]
  rw [joinLaw_fst, shannonEntropy_joinLaw, shannonEntropy_joinLaw, shannonEntropy_joinLaw]
  simp only [mutualInfo, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

private theorem marginalize_middle (P : ProbDist A) (W : A → ProbDist B)
    (K : B → ProbDist C) :
    (joinLaw (joinLaw P W) (fun xy => K xy.2)).map (fun t => (t.1.1, t.2)) =
      joinLaw P (fun a => mixtureDist (W a) K) := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨a, c⟩
  simp only [ProbDist.map, Fintype.sum_prod_type, joinLaw_pmf, mixtureDist]
  rw [sum_eq_single a]
  · rw [mul_sum]
    apply sum_congr rfl
    intro b _
    simp [mul_assoc]
  · intro x _ hx
    exact sum_eq_zero fun b _ => sum_eq_zero fun z _ => by simp [hx]
  · simp

private def phaseObs (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q) (hq₁ : q ≤ 1) :
    ProbDist (Bool × Bool × Bool) :=
  joinLaw ProbDist.uniform (fun x => (bscRow p hp hp₁ x).prod (bscRow q hq hq₁ x))

private def phaseJoint (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (K : Bool → ProbDist M) (L : Bool → ProbDist N) : ProbDist ((Bool × Bool × Bool) × (M × N)) :=
  joinLaw (phaseObs p q hp hp₁ hq hq₁) (fun t => (K t.2.1).prod (L t.2.2))

private theorem description_mixture_product
    (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (K : Bool → ProbDist M) (L : Bool → ProbDist N) (x : Bool) :
    mixtureDist ((bscRow p hp hp₁ x).prod (bscRow q hq hq₁ x)) (fun t => (K t.1).prod (L t.2)) =
      (descriptionLaw p hp hp₁ K x).prod (descriptionLaw q hq hq₁ L x) := by
  rw [descriptionLaw_eq_mixture, descriptionLaw_eq_mixture]
  apply probDist_eq_of_pmf
  rintro ⟨u,v⟩
  simp only [mixtureDist, ProbDist.prod, Fintype.sum_prod_type]
  simp_rw [sum_mul, mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

private theorem phaseJoint_map_XU (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (K : Bool → ProbDist M) (L : Bool → ProbDist N) :
    (phaseJoint p q hp hp₁ hq hq₁ K L).map (fun t => (t.1.1, t.2)) =
      joinLaw ProbDist.uniform (fun x =>
        (descriptionLaw p hp hp₁ K x).prod (descriptionLaw q hq hq₁ L x)) := by
  unfold phaseJoint phaseObs
  rw [marginalize_middle (ProbDist.uniform : ProbDist Bool)
    (fun x => (bscRow p hp hp₁ x).prod (bscRow q hq hq₁ x)) (fun y => (K y.1).prod (L y.2))]
  simp_rw [description_mixture_product]

private theorem phaseJoint_map_YU (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (K : Bool → ProbDist M) (L : Bool → ProbDist N) :
    (phaseJoint p q hp hp₁ hq hq₁ K L).map (fun t => (t.1.2, t.2)) =
      joinLaw ((phaseObs p q hp hp₁ hq hq₁).snd) (fun y => (K y.1).prod (L y.2)) := by
  exact (map_joinLaw_input (phaseObs p q hp hp₁ hq hq₁) Prod.snd
    (fun y => (K y.1).prod (L y.2))).trans (by rw [map_snd_eq_snd])

private theorem phaseObs_fst (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) : (phaseObs p q hp hp₁ hq hq₁).snd.fst = ProbDist.uniform := by
  apply probDist_eq_of_pmf
  intro a
  cases a <;> simp [phaseObs, joinLaw, DMC.joint, ProbDist.fst, ProbDist.snd, ProbDist.prod,
    uniform_bool_pmf, bscRow, bsc] <;> ring

private theorem phaseObs_snd (p q : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) : (phaseObs p q hp hp₁ hq hq₁).snd.snd = ProbDist.uniform := by
  apply probDist_eq_of_pmf
  intro b
  cases b <;> simp [phaseObs, joinLaw, DMC.joint, ProbDist.snd, ProbDist.prod,
    uniform_bool_pmf, bscRow, bsc] <;> ring

private theorem phaseDescription_error
    (L : Bool → ProbDist M) (R : Bool → ProbDist N) (g : M × N → Bool) :
    estErrorProb (joinLaw ProbDist.uniform (fun x => (L x).prod (R x))) g =
      descriptionError L R g := by
  classical
  unfold estErrorProb descriptionError
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, joinLaw_pmf, ProbDist.prod, uniform_bool_pmf]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rcases Bool.eq_false_or_eq_true (g (u,v)) with h | h <;> simp [h] <;> ring

private theorem mutualInfo_join_any (P : ProbDist A) (K : A → ProbDist B) :
    mutualInfo (joinLaw P K) = shannonEntropy (joinLaw P K).snd -
      ∑ a, P.pmf a * shannonEntropy (K a) := by
  unfold mutualInfo
  rw [joinLaw_fst, shannonEntropy_joinLaw]
  ring

private theorem phase_sum_lower {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1 / 2)
    (K : Bool → ProbDist M) (L : Bool → ProbDist N) (g : M × N → Bool) :
    let P := phaseJoint p q hp.le (by linarith) (hp.le.trans hpq) (by linarith) K L
    let d := estErrorProb (P.map (fun t => (t.1.1, t.2))) g
    p ≤ d ∧ 1 - binaryEntropy d + distortionCost p d ≤
      mutualInfo (P.map (fun t => (t.1.2, t.2))) := by
  dsimp only
  have hp₁ : p ≤ 1 := by linarith
  have hq₁ : q ≤ 1 := by linarith
  have hq₀ := hp.le.trans hpq
  let O := phaseObs p q hp.le hp₁ hq₀ hq₁
  let P := phaseJoint p q hp.le hp₁ hq₀ hq₁ K L
  let J := P.map (fun t => (t.1.1, t.2))
  let S := P.map (fun t => (t.1.2, t.2))
  let d := estErrorProb J g
  let K' := descriptionLaw p hp.le hp₁ K
  let L' := descriptionLaw q hq₀ hq₁ L
  have hJ : J = joinLaw ProbDist.uniform (fun x => (K' x).prod (L' x)) :=
    phaseJoint_map_XU p q hp.le hp₁ hq₀ hq₁ K L
  have hS : S = joinLaw O.snd (fun y => (K y.1).prod (L y.2)) :=
    phaseJoint_map_YU p q hp.le hp₁ hq₀ hq₁ K L
  have hD : d = descriptionError K' L' g := by unfold d; rw [hJ, phaseDescription_error]
  have hl := single_letter_converse hp hpq hq K L g
  change p ≤ descriptionError K' L' g ∧ _ at hl
  change p ≤ d ∧ 1 - binaryEntropy d + distortionCost p d ≤ mutualInfo S
  refine ⟨hD ▸ hl.1, ?_⟩
  have hcost : distortionCost p d ≤ descriptionCost p hp.le hp₁ K + descriptionCost q hq₀ hq₁ L := by
    rw [hD]
    exact hl.2
  have hcond := fano_inequality J g (by decide)
  norm_num [Fintype.card_bool, log2] at hcond
  have hUniform : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
    rw [Known.shannonEntropy_uniform, Fintype.card_bool]
    norm_num [log2, (Real.log_pos one_lt_two).ne']
  have hHJ : shannonEntropy J =
      1 + (shannonEntropy (K' true) + shannonEntropy (K' false)) / 2 +
        (shannonEntropy (L' true) + shannonEntropy (L' false)) / 2 := by
    rw [hJ, shannonEntropy_joinLaw, hUniform]
    simp only [Fintype.sum_bool, uniform_bool_pmf, shannonEntropy_prod]
    ring
  have hSame : S.snd = J.snd := by unfold S J; rw [snd_map_eq, snd_map_eq]
  have ho (f : Bool → ℝ) (g : Bool → ℝ) : (∑ y, O.snd.pmf y * (f y.1 + g y.2)) =
      (f true + f false) / 2 + (g true + g false) / 2 := by
    simp only [mul_add, sum_add_distrib]
    have hf : (∑ y, O.snd.pmf y * f y.1) = ∑ a, (O.snd.fst).pmf a * f a := by
      rw [← map_fst_eq_fst O.snd, sum_map_apply]
    have hg : (∑ y, O.snd.pmf y * g y.2) = ∑ a, (O.snd.snd).pmf a * g a := by
      rw [← map_snd_eq_snd O.snd, sum_map_apply]
    rw [hf, hg, phaseObs_fst, phaseObs_snd]
    simp only [Fintype.sum_bool, uniform_bool_pmf]
    ring
  have hMI : mutualInfo S = shannonEntropy J.snd -
      (shannonEntropy (K true) + shannonEntropy (K false)) / 2 -
      (shannonEntropy (L true) + shannonEntropy (L false)) / 2 := by
    conv_lhs => rw [hS, mutualInfo_join_any]
    rw [← hS, hSame]
    simp only [shannonEntropy_prod]
    rw [ho (fun y => shannonEntropy (K y)) (fun y => shannonEntropy (L y))]
    ring
  unfold condEntropy at hcond
  rw [hHJ] at hcond
  change _ ≤ binaryEntropy d at hcond
  rw [hMI]
  unfold descriptionCost at hcost
  change _ ≤ ((shannonEntropy (K' true) + shannonEntropy (K' false)) -
      (shannonEntropy (K true) + shannonEntropy (K false))) / 2 +
      ((shannonEntropy (L' true) + shannonEntropy (L' false)) -
      (shannonEntropy (L true) + shannonEntropy (L false))) / 2 at hcost
  linarith only [hcost, hcond]

private def toFrozenJoint (T M N : Type*) :
    (T × ((Bool × Bool × Bool) × (M × N))) ≃ (T × Bool × Bool × Bool × M × N) where
  toFun t := (t.1, t.2.1.1, t.2.1.2.1, t.2.1.2.2, t.2.2.1, t.2.2.2)
  invFun t := (t.1, (t.2.1, t.2.2.1, t.2.2.2.1), (t.2.2.2.2.1, t.2.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem estErrorProb_eq_sum {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (P : ProbDist (A × B)) (g : B → A) :
    estErrorProb P g = ∑ t, P.pmf t * (if t.1 = g t.2 then 0 else 1) := by
  classical
  unfold estErrorProb
  exact sum_congr rfl fun t _ => by
    by_cases h : t.1 = g t.2 <;> simp [h, eq_comm]

private theorem inner_witness_bounds {p q R₁ R₂ D : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1 / 2)
    (h : InCEOBergerTungInner ProbDist.uniform (bsc p hp.le (by linarith))
      (bsc q (hp.le.trans hpq) (by linarith)) ceoBinHamming R₁ R₂ D) :
    p ≤ D ∧ (D ≤ 1 / 2 → singleAgentRate p D ≤ R₁ + R₂) := by
  classical
  rcases h with ⟨_, _, kT, kM, kN, w, Q₁, Q₂, g, J, hJ, hd, h₁, h₂, hs⟩
  have hp₁ : p ≤ 1 := by linarith
  have hq₁ : q ≤ 1 := by linarith
  have hq₀ := hp.le.trans hpq
  let K (t : Fin kT) (y : Bool) := Q₁ (t,y)
  let L (t : Fin kT) (y : Bool) := Q₂ (t,y)
  let F (t : Fin kT) := phaseJoint p q hp.le hp₁ hq₀ hq₁ (K t) (L t)
  let G (t : Fin kT) (z : Fin kM × Fin kN) := g (z.1,z.2,t)
  let H (t : Fin kT) := (F t).map (fun z => (z.1.2, z.2))
  let e := toFrozenJoint (Fin kT) (Fin kM) (Fin kN)
  have hJe : J = (joinLaw w F).map e := by
    apply probDist_eq_of_pmf
    rintro ⟨t,x,y₁,y₂,u,v⟩
    rw [hJ, show (t, x, y₁, y₂, u, v) = e (t, ((x,y₁,y₂),u,v)) from rfl,
      Known.Certificates.CeoProblemGeneral.map_pmf_of_injective _ e.injective]
    simp only [joinLaw_pmf, F, phaseJoint, phaseObs, ProbDist.prod, bscRow, K, L]
    ring
  let d (t : Fin kT) := estErrorProb ((F t).map (fun z => (z.1.1,z.2))) (G t)
  let dbar := ∑ t, w.pmf t * d t
  have hD : dbar ≤ D := by
    have hh (t) : d t = ∑ z, (F t).pmf z * ceoBinHamming.dist z.1.1 (G t z.2) := by
      unfold d
      rw [estErrorProb_eq_sum, sum_map_apply]
      rfl
    rw [hJe, sum_map_apply, Fintype.sum_prod_type] at hd
    change (∑ t, ∑ z, w.pmf t * (F t).pmf z * ceoBinHamming.dist z.1.1 (G t z.2)) ≤ D at hd
    simpa only [mul_assoc, ← mul_sum, ← hh, dbar] using hd
  have hrates : (∑ t, w.pmf t * mutualInfo (H t)) ≤ R₁ + R₂ := by
    rw [hJe, map_comp_eq] at hs
    have hh : (joinLaw w F).map (fun z => (z.1,(z.2.1.2,z.2.2))) = joinLaw w H :=
      map_joinLaw_output w F (fun z => (z.1.2,z.2))
    have hmap : (joinLaw w F).map (fun z => (z.2.1.2,z.2.2,z.1)) =
        (joinLaw w H).map (fun z => (z.2.1,z.2.2,z.1)) := by rw [← hh, map_comp_eq]; rfl
    change condMutualInfo ((joinLaw w F).map (fun z => (z.2.1.2,z.2.2,z.1))) ≤ _ at hs
    rwa [hmap, timeSharing_cmi] at hs
  have hlocal (t : Fin kT) : p ≤ d t ∧
      1 - binaryEntropy (d t) + distortionCost p (d t) ≤ mutualInfo (H t) :=
    phase_sum_lower hp hpq hq (K t) (L t) (G t)
  have hfloor : p ≤ dbar := by
    unfold dbar
    rw [← one_mul p, ← w.sum_one, sum_mul]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hlocal t).1 (w.nonneg t)
  refine ⟨hfloor.trans hD, fun hD₁ => ?_⟩
  have hp' := hpq.trans_lt hq
  have hd₁ (t) : d t ≤ 1 := estErrorProb_le_one _ _
  have hc := (distortionCost_convexOn hp.le hp').map_sum_le (w := w.pmf) (p := d)
    (fun t _ => w.nonneg t) w.sum_one (fun t _ => ⟨(hlocal t).1, hd₁ t⟩)
  have hh := binaryEntropy_concave.le_map_sum (w := w.pmf) (p := d)
    (fun t _ => w.nonneg t) w.sum_one (fun t _ => ⟨hp.le.trans (hlocal t).1, hd₁ t⟩)
  simp only [smul_eq_mul] at hc hh
  change distortionCost p dbar ≤ _ at hc
  change _ ≤ binaryEntropy dbar at hh
  have hsum := sum_le_sum (s := (univ : Finset (Fin kT))) fun t _ =>
    mul_le_mul_of_nonneg_left (hlocal t).2 (w.nonneg t)
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, w.sum_one] at hsum
  have hDb := hD.trans hD₁
  have htotal : singleAgentRate p dbar ≤ R₁ + R₂ := by
    rw [← distortionCost_cancel hp' hDb]
    linarith only [hc, hh, hsum, hrates]
  exact ((singleAgentRate_antitoneOn hp')
    (show dbar ∈ Set.Icc p (1 / 2) from ⟨hfloor,hDb⟩)
    (show D ∈ Set.Icc p (1 / 2) from ⟨hfloor.trans hD,hD₁⟩) hD).trans htotal

open Filter Set
open scoped Topology

/-- Feasible points in the Berger–Tung closure obey the same Hamming distortion floor. -/
theorem berger_tung_distortion_floor {p q R₁ R₂ D : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q < 1 / 2)
    (h : InCEOBergerTungClosure ProbDist.uniform (bsc p hp.le (by linarith))
      (bsc q (hp.le.trans hpq) (by linarith)) ceoBinHamming R₁ R₂ D) :
    p ≤ D := by
  by_contra! hlt
  have hb := (inner_witness_bounds hp hpq hq (h ((p - D) / 2) (by linarith))).1
  linarith only [hb, hlt]

/-- The sharp single-sensor sum-rate lower bound on the Berger–Tung closure. -/
theorem berger_tung_sum_rate_converse {p q R₁ R₂ D : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q < 1 / 2) (hD : D ≤ 1 / 2)
    (h : InCEOBergerTungClosure ProbDist.uniform (bsc p hp.le (by linarith))
      (bsc q (hp.le.trans hpq) (by linarith)) ceoBinHamming R₁ R₂ D) :
    singleAgentRate p D ≤ R₁ + R₂ := by
  have hp' := hpq.trans_lt hq
  have hD₀ := berger_tung_distortion_floor hp hpq hq h
  rcases hD.eq_or_lt with he | he
  · subst D
    unfold singleAgentRate
    rw [show (1 / 2 - p) / (1 - 2 * p) = 1 / 2 by
      apply (div_eq_iff (show 1 - 2 * p ≠ 0 by linarith)).mpr; ring, Known.binaryEntropy_half]
    by_contra! hlt
    let ε := -(R₁ + R₂) / 4
    have hpε : 0 < ε := by unfold ε; linarith only [hlt]
    have hc := h ε hpε
    unfold ε at hc
    linarith only [hc.1, hc.2.1, hlt]
  have hsmall : Ioo (0 : ℝ) (1 / 2 - D) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by linarith)
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), D + ε ∈ Icc p (1 / 2) :=
    mem_of_superset hsmall fun ε hε => ⟨by linarith only [hD₀, hε.1], by linarith only [hε.2]⟩
  have hlim : Tendsto (fun ε : ℝ => singleAgentRate p (D + ε)) (𝓝[>] 0) (𝓝 (singleAgentRate p D)) := by
    have ha : ContinuousAt (fun ε : ℝ => D + ε) 0 := by fun_prop
    have hb : Tendsto (fun ε : ℝ => D + ε) (𝓝[>] 0) (𝓝 D) := by
      simpa using ha.tendsto.mono_left nhdsWithin_le_nhds
    exact (singleAgentRate_continuousOn hp' D ⟨hD₀, he.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb hmem)
  have hr : Tendsto (fun ε : ℝ => R₁ + R₂ + 2 * ε) (𝓝[>] 0) (𝓝 (R₁ + R₂)) := by
    have ha : ContinuousAt (fun ε : ℝ => R₁ + R₂ + 2 * ε) 0 := by fun_prop
    simpa using ha.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hlim hr
  filter_upwards [hsmall] with ε hε
  have hb := (inner_witness_bounds hp hpq hq (h ε hε.1)).2 (by linarith only [hε.2])
  linarith only [hb]

private theorem entropy_phase_map (P : ProbDist T) (K : T → ProbDist A) (f : A → B) :
    shannonEntropy ((joinLaw P K).map (fun t => (f t.2, t.1))) =
      shannonEntropy P + ∑ q, P.pmf q * shannonEntropy ((K q).map f) := by
  have h : (joinLaw P K).map (fun t => (f t.2, t.1)) =
      (joinLaw P (fun q => (K q).map f)).map (Equiv.prodComm T B) := by
    rw [← map_joinLaw_output P K f, map_comp_eq]
    rfl
  rw [h, shannonEntropy_map_equiv, shannonEntropy_joinLaw]

private theorem shannonEntropy_swap_joinLaw (P : ProbDist T) (K : T → ProbDist A) :
    shannonEntropy ((joinLaw P K).map (fun t => (t.2, t.1))) =
      shannonEntropy P + ∑ q, P.pmf q * shannonEntropy (K q) := by
  change shannonEntropy ((joinLaw P K).map (Equiv.prodComm T A)) = _
  rw [shannonEntropy_map_equiv, shannonEntropy_joinLaw]

private theorem timeSharing_ccmi (P : ProbDist T) (K : T → ProbDist (A × B × C)) :
    condMutualInfo ((joinLaw P K).map (fun t => (t.2.1, t.2.2.1, t.2.2.2, t.1))) =
      ∑ q, P.pmf q * condMutualInfo (K q) := by
  let J := joinLaw P K
  have h₁ : J.map (fun t => (t.2.1, t.2.2.2, t.1)) =
      (J.map (fun t => ((t.2.1,t.2.2.2),t.1))).map (Equiv.prodAssoc A C T) := by
    rw [map_comp_eq]; rfl
  have h₂ : J.map (fun t => (t.2.2.1, t.2.2.2, t.1)) =
      (J.map (fun t => ((t.2.2.1,t.2.2.2),t.1))).map (Equiv.prodAssoc B C T) := by
    rw [map_comp_eq]; rfl
  let e : ((A × B × C) × T) ≃ A × B × C × T :=
    (Equiv.prodAssoc A (B × C) T).trans
      (Equiv.prodCongr (Equiv.refl A) (Equiv.prodAssoc B C T))
  have h₃ : J.map (fun t => (t.2.1, t.2.2.1, t.2.2.2, t.1)) =
      (J.map (fun t => (t.2,t.1))).map e := by rw [map_comp_eq]; rfl
  unfold condMutualInfo
  simp only [map_comp_eq, Function.comp_def]
  change shannonEntropy (J.map (fun t => (t.2.1, t.2.2.2,t.1))) +
    shannonEntropy (J.map (fun t => (t.2.2.1, t.2.2.2,t.1))) -
    shannonEntropy (J.map (fun t => (t.2.1, t.2.2.1,t.2.2.2,t.1))) -
    shannonEntropy (J.map (fun t => (t.2.2.2,t.1))) = _
  rw [h₁,h₂,h₃,shannonEntropy_map_equiv,shannonEntropy_map_equiv,shannonEntropy_map_equiv]
  dsimp only [J]
  rw [entropy_phase_map P K (fun t => (t.1,t.2.2)), entropy_phase_map P K (fun t => (t.2.1,t.2.2)),
    shannonEntropy_swap_joinLaw P K, entropy_phase_map P K (fun t => t.2.2)]
  simp only [
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

private theorem mutualInfo_push_output (Q : ProbDist (A × B)) (f : B → C)
    (hf : Function.Injective f) :
    mutualInfo (Q.map (fun t => (t.1,f t.2))) = mutualInfo Q := by
  have hf' : Function.Injective (fun t : A × B => (t.1, f t.2)) := by
    intro a b h
    exact Prod.ext (Prod.mk.inj h).1 (hf (Prod.mk.inj h).2)
  unfold mutualInfo
  rw [fst_map_eq, snd_map_eq, ← map_fst_eq_fst Q, ← map_snd_eq_snd Q]
  change shannonEntropy (Q.map Prod.fst) + shannonEntropy (Q.map (f ∘ Prod.snd)) - _ = _
  rw [← map_comp_eq Q Prod.snd f, shannonEntropy_map_injective _ hf,
    shannonEntropy_map_injective _ hf']

private theorem mutualInfo_input_precomp (P : ProbDist A) (f : A → B) (K : B → ProbDist C) :
    mutualInfo (joinLaw P (K ∘ f)) = mutualInfo (joinLaw (P.map f) K) := by
  rw [mutualInfo_join_any, mutualInfo_join_any,
    show (joinLaw P (K ∘ f)).snd = (joinLaw (P.map f) K).snd by
      rw [← map_joinLaw_input P f K, snd_map_eq, map_snd_eq_snd],
    sum_map_apply]
  rfl

private def boolIndex : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)

private def basicTest (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (b : Bool) : ProbDist (Fin 2) :=
  (bscRow r hr hr₁ b).map boolIndex

private theorem basicTest_info (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    mutualInfo (joinLaw ProbDist.uniform (basicTest r hr hr₁)) = 1 - binaryEntropy r := by
  unfold basicTest
  rw [← map_joinLaw_output ProbDist.uniform (bscRow r hr hr₁) boolIndex,
    mutualInfo_push_output _ _ boolIndex.injective]
  change (bsc r hr hr₁).mutualInfo ProbDist.uniform = _
  rw [Known.bsc_mutualInfo]
  have he : ((bsc r hr hr₁).joint ProbDist.uniform).snd = ProbDist.uniform :=
    probDist_eq_of_pmf fun x => (Known.bsc_joint_uniform_snd_pmf hr hr₁ x).trans (uniform_bool_pmf x).symm
  rw [he, Known.shannonEntropy_uniform, Fintype.card_bool]
  norm_num [log2, (Real.log_pos one_lt_two).ne']

private theorem prod_dirac_eq_map (P : ProbDist A) [DecidableEq B] (b : B) :
    P.prod (diracDist b) = P.map (fun a => (a,b)) := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨x,y⟩
  simp only [ProbDist.prod, diracDist, ProbDist.map]
  by_cases h : y = b
  · subst y
    simp
  · simp [h, Ne.symm h]

private theorem dirac_prod_eq_map [DecidableEq A] (a : A) (Q : ProbDist B) :
    (diracDist a).prod Q = Q.map (fun b => (a,b)) := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨x,y⟩
  simp only [ProbDist.prod, diracDist, ProbDist.map]
  by_cases h : x = a
  · subst x
    simp
  · simp [h, Ne.symm h]

private theorem activeProjection1 (p r : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    let O := phaseObs p p hp hp₁ hp hp₁
    let K := basicTest r hr hr₁
    let V := joinLaw O (fun y => K y.2.1)
    V.map (fun t => (t.1.2.1,t.2)) = joinLaw ProbDist.uniform K := by
  dsimp only
  refine (map_joinLaw_input (phaseObs p p hp hp₁ hp hp₁) (fun y => y.2.1) (basicTest r hr hr₁)).trans ?_
  have h : (phaseObs p p hp hp₁ hp hp₁).map (fun t => t.2.1) = ProbDist.uniform := by
    change (phaseObs p p hp hp₁ hp hp₁).map (Prod.fst ∘ Prod.snd) = _
    rw [← map_comp_eq _ Prod.snd Prod.fst, map_snd_eq_snd, map_fst_eq_fst, phaseObs_fst]
  rw [h]

private theorem activeProjection2 (p r : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    let O := phaseObs p p hp hp₁ hp hp₁
    let K := basicTest r hr hr₁
    let V := joinLaw O (fun y => K y.2.2)
    V.map (fun t => (t.1.2.2,t.2)) = joinLaw ProbDist.uniform K := by
  dsimp only
  refine (map_joinLaw_input (phaseObs p p hp hp₁ hp hp₁) (fun y => y.2.2) (basicTest r hr hr₁)).trans ?_
  have h : (phaseObs p p hp hp₁ hp hp₁).map (fun t => t.2.2) = ProbDist.uniform := by
    change (phaseObs p p hp hp₁ hp hp₁).map (Prod.snd ∘ Prod.snd) = _
    rw [← map_comp_eq _ Prod.snd Prod.snd, map_snd_eq_snd, map_snd_eq_snd, phaseObs_snd]
  rw [h]

private theorem basicTest_description_pmf (p r : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (x b : Bool) :
    (descriptionLaw p hp hp₁ (basicTest r hr hr₁) x).pmf (boolIndex b) =
      if x = b then 1 - (p + (1 - 2 * p) * r) else p + (1 - 2 * p) * r := by
  rw [descriptionLaw_eq_mixture]
  simp only [mixtureDist, basicTest, Known.Certificates.CeoProblemGeneral.map_pmf_of_injective _
    boolIndex.injective, bscRow, bsc, Fintype.sum_bool]
  cases x <;> cases b <;> simp <;> ring

private theorem basicTest_error (p r : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (∑ u : Fin 2, (if boolIndex.symm u then
        (descriptionLaw p hp hp₁ (basicTest r hr hr₁) false).pmf u else
        (descriptionLaw p hp hp₁ (basicTest r hr hr₁) true).pmf u) / 2) =
      p + (1 - 2 * p) * r := by
  rw [← Fintype.sum_equiv boolIndex _ _ (fun _ => rfl)]
  simp only [boolIndex.symm_apply_apply, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    basicTest_description_pmf, Bool.true_eq_false]
  ring

private theorem descriptionLaw_dirac {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (b : Fin 2) (x : Bool) :
    descriptionLaw p hp hp₁ (fun _ => diracDist b) x = diracDist b := by
  rw [descriptionLaw_eq_mixture]
  apply probDist_eq_of_pmf
  intro u
  change (∑ y, (bscRow p hp hp₁ x).pmf y * (diracDist b).pmf u) = _
  rw [← sum_mul, (bscRow p hp hp₁ x).sum_one, one_mul]

private theorem activeDescription_error (p r : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (side : Bool) :
    let K := basicTest r hr hr₁
    let L := fun _ : Bool => diracDist (0 : Fin 2)
    let P := phaseJoint p p hp hp₁ hp hp₁ (if side then K else L) (if side then L else K)
    let g := fun m : Fin 2 × Fin 2 => boolIndex.symm (if side then m.1 else m.2)
    estErrorProb (P.map (fun t => (t.1.1,t.2))) g = p + (1 - 2 * p) * r := by
  cases side
  · dsimp only [Bool.false_eq_true, ite_false]
    rw [phaseJoint_map_XU, phaseDescription_error]
    change descriptionError (descriptionLaw p hp hp₁ (fun _ => diracDist (0 : Fin 2)))
      (descriptionLaw p hp hp₁ (basicTest r hr hr₁)) (fun m => boolIndex.symm m.2) = _
    have hL : descriptionLaw p hp hp₁ (fun _ => diracDist (0 : Fin 2)) =
        fun _ => diracDist (0 : Fin 2) := funext (descriptionLaw_dirac hp hp₁ 0)
    rw [hL]
    unfold descriptionError
    rw [sum_comm]
    convert basicTest_error p r hp hp₁ hr hr₁ using 1
    apply sum_congr rfl
    intro v _
    rw [← sum_div]
    congr 1
    split_ifs <;> rw [← sum_mul, (diracDist (0 : Fin 2)).sum_one, one_mul]
  · dsimp only [ite_true]
    rw [phaseJoint_map_XU, phaseDescription_error]
    change descriptionError (descriptionLaw p hp hp₁ (basicTest r hr hr₁))
      (descriptionLaw p hp hp₁ (fun _ => diracDist (0 : Fin 2))) (fun m => boolIndex.symm m.1) = _
    have hL : descriptionLaw p hp hp₁ (fun _ => diracDist (0 : Fin 2)) =
        fun _ => diracDist (0 : Fin 2) := funext (descriptionLaw_dirac hp hp₁ 0)
    rw [hL]
    unfold descriptionError
    convert basicTest_error p r hp hp₁ hr hr₁ using 1
    apply sum_congr rfl
    intro u _
    rw [← sum_div]
    congr 1
    split_ifs <;> rw [← mul_sum, (diracDist (0 : Fin 2)).sum_one, mul_one]

private theorem activeDescription_rates (p r : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) (side : Bool) :
    let K := basicTest r hr hr₁
    let L := fun _ : Bool => diracDist (0 : Fin 2)
    let P := phaseJoint p p hp hp₁ hp hp₁ (if side then K else L) (if side then L else K)
    let R := 1 - binaryEntropy r
    condMutualInfo (P.map (fun t => (t.1.2.1,t.2.1,t.2.2))) = (if side then R else 0) ∧
    condMutualInfo (P.map (fun t => (t.1.2.2,t.2.2,t.2.1))) = (if side then 0 else R) ∧
    mutualInfo (P.map (fun t => (t.1.2,t.2))) = R := by
  let O := phaseObs p p hp hp₁ hp hp₁
  let K := basicTest r hr hr₁
  let L := fun _ : Bool => diracDist (0 : Fin 2)
  let V := joinLaw O (fun y => K (if side then y.2.1 else y.2.2))
  let P := phaseJoint p p hp hp₁ hp hp₁ (if side then K else L) (if side then L else K)
  let put (m : Fin 2) : Fin 2 × Fin 2 := if side then (m,0) else (0,m)
  have hPut : Function.Injective put := by
    cases side
    · exact fun _ _ h => (Prod.mk.inj h).2
    · exact fun _ _ h => (Prod.mk.inj h).1
  have hP : P = V.map (fun t => (t.1,put t.2)) := by
    unfold P V phaseJoint
    rw [map_joinLaw_output O]
    cases side
    · exact congrArg (joinLaw O) (funext fun t => dirac_prod_eq_map 0 (K t.2.2))
    · exact congrArg (joinLaw O) (funext fun t => prod_dirac_eq_map (K t.2.1) 0)
  let f (b : Bool × Bool) := if side then b.1 else b.2
  have hUniform : O.snd.map f = ProbDist.uniform := by
    cases side
    · change O.snd.map Prod.snd = _
      rw [map_snd_eq_snd, phaseObs_snd]
    · change O.snd.map Prod.fst = _
      rw [map_fst_eq_fst, phaseObs_fst]
  have hsum : mutualInfo (P.map (fun t => (t.1.2,t.2))) = 1 - binaryEntropy r := by
    have hm : P.map (fun t => (t.1.2,t.2)) = (V.map (fun t => (t.1.2,t.2))).map
        (fun t => (t.1,put t.2)) := by
      rw [hP,map_comp_eq,map_comp_eq]
      rfl
    have hV : V.map (fun t => (t.1.2,t.2)) = joinLaw O.snd (K ∘ f) := by
      unfold V
      change (joinLaw O ((K ∘ f) ∘ Prod.snd)).map (fun t => (t.1.2,t.2)) = _
      rw [map_joinLaw_input O Prod.snd (K ∘ f), map_snd_eq_snd]
    rw [hm, mutualInfo_push_output _ _ hPut, hV, mutualInfo_input_precomp, hUniform]
    exact basicTest_info r hr hr₁
  have hact (y : Bool × Bool → Bool) :
      condMutualInfo (V.map (fun t => (y t.1.2,t.2,(0 : Fin 2)))) =
        mutualInfo (V.map (fun t => (y t.1.2,t.2))) := by
    rw [← condMutualInfo_map_const (V.map (fun t => (y t.1.2,t.2))) (0 : Fin 2), map_comp_eq]
    rfl
  have hzero (y : Bool × Bool → Bool) :
      condMutualInfo (V.map (fun t => (y t.1.2,(0 : Fin 2),t.2))) = 0 :=
    Known.Certificates.CeoProblemGeneral.condMutualInfo_map_const_snd V 0 (fun t => y t.1.2) Prod.snd
  change condMutualInfo (P.map (fun t => (t.1.2.1,t.2.1,t.2.2))) = _ ∧
    condMutualInfo (P.map (fun t => (t.1.2.2,t.2.2,t.2.1))) = _ ∧ _
  refine ⟨?_,?_,hsum⟩
  · rw [hP,map_comp_eq]
    cases side
    · exact hzero Prod.fst
    · exact (hact Prod.fst).trans (by
        have hV : V.map (fun t => (t.1.2.1,t.2)) = joinLaw ProbDist.uniform K :=
          activeProjection1 p r hp hp₁ hr hr₁
        rw [hV]
        exact basicTest_info r hr hr₁)
  · rw [hP,map_comp_eq]
    cases side
    · exact (hact Prod.snd).trans (by
        have hV : V.map (fun t => (t.1.2.2,t.2)) = joinLaw ProbDist.uniform K :=
          activeProjection2 p r hp hp₁ hr hr₁
        rw [hV]
        exact basicTest_info r hr hr₁)
    · exact hzero Prod.snd

private theorem mixing_weight {R R₁ R₂ : ℝ} (hR : 0 ≤ R) (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂)
    (h : R ≤ R₁ + R₂) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ a * R ≤ R₁ ∧ (1 - a) * R ≤ R₂ := by
  rcases hR.eq_or_lt with hR₀ | hR₀
  · exact ⟨0, le_rfl, zero_le_one, by simp [← hR₀,h₁], by simp [← hR₀,h₂]⟩
  by_cases hle : R ≤ R₁
  · exact ⟨1, zero_le_one, le_rfl, by simpa using hle, by simpa using h₂⟩
  refine ⟨R₁ / R, div_nonneg h₁ hR, (div_le_one hR₀).mpr (le_of_not_ge hle), ?_, ?_⟩
  · rw [div_mul_cancel₀ _ hR₀.ne']
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hR₀.ne']
    linarith only [h]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 3000 in
/-- Mixing the two one-sensor test channels fills the symmetric Berger–Tung inner bound
above the single-sensor sum rate. -/
theorem symmetric_berger_tung_inner {p D R₁ R₂ : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hD : p ≤ D) (hD' : D ≤ 1 / 2) (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂)
    (hR : singleAgentRate p D ≤ R₁ + R₂) :
    InCEOBergerTungInner ProbDist.uniform (bsc p hp.le (by linarith)) (bsc p hp.le (by linarith))
      ceoBinHamming R₁ R₂ D := by
  have hp₁ : p ≤ 1 := by linarith
  have hρ : 0 < 1 - 2 * p := by linarith
  let r := (D - p) / (1 - 2 * p)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hD) hρ.le
  have hr₁ : r ≤ 1 := (div_le_one hρ).mpr (by linarith)
  let R := 1 - binaryEntropy r
  have hR₀ : 0 ≤ R := sub_nonneg.mpr (Known.binaryEntropy_le_one hr hr₁)
  obtain ⟨a, ha, ha₁, har₁, har₂⟩ := mixing_weight hR₀ h₁ h₂ hR
  let w := (ProbDist.bernoulli a ha ha₁).map boolIndex
  let K (t : Fin 2) (y : Bool) := if boolIndex.symm t then basicTest r hr hr₁ y else diracDist 0
  let L (t : Fin 2) (y : Bool) := if boolIndex.symm t then diracDist 0 else basicTest r hr hr₁ y
  let F (t : Fin 2) := phaseJoint p p hp.le hp₁ hp.le hp₁ (K t) (L t)
  let G (u : Fin 2 × Fin 2) (t : Fin 2) := boolIndex.symm (if boolIndex.symm t then u.1 else u.2)
  let e := toFrozenJoint (Fin 2) (Fin 2) (Fin 2)
  let J := (joinLaw w F).map e
  have hmap (t : Fin 2) (x y₁ y₂ : Bool) (u v : Fin 2) :
      J.pmf (t,x,y₁,y₂,u,v) =
        w.pmf t * (ProbDist.uniform : ProbDist Bool).pmf x * (bsc p hp.le hp₁).trans x y₁ *
          (bsc p hp.le hp₁).trans x y₂ * (K t y₁).pmf u * (L t y₂).pmf v := by
    unfold J
    rw [show (t,x,y₁,y₂,u,v) = e (t, ((x,y₁,y₂),u,v)) from rfl,
      Known.Certificates.CeoProblemGeneral.map_pmf_of_injective _ e.injective]
    simp only [joinLaw_pmf,F,phaseJoint,phaseObs,ProbDist.prod,bscRow]
    ring
  have hK (t : Fin 2) : K t = if boolIndex.symm t then basicTest r hr hr₁ else fun _ => diracDist 0 := by
    by_cases h : boolIndex.symm t = true <;> simp [K,h]
  have hL (t : Fin 2) : L t = if boolIndex.symm t then (fun _ => diracDist 0) else basicTest r hr hr₁ := by
    by_cases h : boolIndex.symm t = true <;> simp [L,h]
  have hd (t : Fin 2) : estErrorProb ((F t).map (fun z => (z.1.1,z.2))) (fun u => G u t) = D := by
    unfold F
    rw [hK,hL]
    refine (activeDescription_error p r hp.le hp₁ hr hr₁ (boolIndex.symm t)).trans ?_
    unfold r
    rw [mul_div_cancel₀ _ hρ.ne', add_sub_cancel]
  have hinfo (t : Fin 2) :
      condMutualInfo ((F t).map (fun z => (z.1.2.1,z.2.1,z.2.2))) =
        (if boolIndex.symm t then R else 0) ∧
      condMutualInfo ((F t).map (fun z => (z.1.2.2,z.2.2,z.2.1))) =
        (if boolIndex.symm t then 0 else R) ∧
      mutualInfo ((F t).map (fun z => (z.1.2,z.2))) = R := by
    unfold F
    rw [hK,hL]
    exact activeDescription_rates p r hp.le hp₁ hr hr₁ (boolIndex.symm t)
  have hsum (f : Bool → ℝ) : (∑ t, w.pmf t * f (boolIndex.symm t)) = a * f true + (1 - a) * f false := by
    unfold w
    rw [sum_map_apply]
    simp [ProbDist.bernoulli]
  let f₁ (z : (Bool × Bool × Bool) × (Fin 2 × Fin 2)) := (z.1.2.1,z.2.1,z.2.2)
  let f₂ (z : (Bool × Bool × Bool) × (Fin 2 × Fin 2)) := (z.1.2.2,z.2.2,z.2.1)
  let f₁₂ (z : (Bool × Bool × Bool) × (Fin 2 × Fin 2)) := (z.1.2,z.2)
  refine ⟨h₁,h₂,2,2,2,w,fun t => K t.1 t.2,fun t => L t.1 t.2,
    fun z => G (z.1,z.2.1) z.2.2,J,hmap,?_,?_,?_,?_⟩
  · unfold J
    rw [sum_map_apply, Fintype.sum_prod_type]
    change (∑ t, ∑ z, w.pmf t * (F t).pmf z * ceoBinHamming.dist z.1.1 (G z.2 t)) ≤ D
    have he (t : Fin 2) : (∑ z, (F t).pmf z * ceoBinHamming.dist z.1.1 (G z.2 t)) = D := by
      have h := hd t
      rw [estErrorProb_eq_sum, sum_map_apply] at h
      exact h
    simp_rw [mul_assoc, ← mul_sum, he, ← sum_mul, w.sum_one, one_mul]
    exact le_rfl
  · have hh : J.map (fun t => (t.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2,t.1)) =
        (joinLaw w (fun q => (F q).map f₁)).map (fun t => (t.2.1,t.2.2.1,t.2.2.2,t.1)) := by
      unfold J
      rw [← map_joinLaw_output w F f₁, map_comp_eq,map_comp_eq]
      rfl
    change condMutualInfo (J.map (fun t => (t.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2,t.1))) ≤ R₁
    rw [hh,timeSharing_ccmi]
    have h (t : Fin 2) : condMutualInfo ((F t).map f₁) = if boolIndex.symm t then R else 0 := (hinfo t).1
    simp only [h]
    rw [hsum (fun b => if b then R else 0)]
    simpa using har₁
  · have hh : J.map (fun t => (t.2.2.2.1,t.2.2.2.2.2,t.2.2.2.2.1,t.1)) =
        (joinLaw w (fun q => (F q).map f₂)).map (fun t => (t.2.1,t.2.2.1,t.2.2.2,t.1)) := by
      unfold J
      rw [← map_joinLaw_output w F f₂, map_comp_eq,map_comp_eq]
      rfl
    change condMutualInfo (J.map (fun t => (t.2.2.2.1,t.2.2.2.2.2,t.2.2.2.2.1,t.1))) ≤ R₂
    rw [hh,timeSharing_ccmi]
    have h (t : Fin 2) : condMutualInfo ((F t).map f₂) = if boolIndex.symm t then 0 else R := (hinfo t).2.1
    simp only [h]
    rw [hsum (fun b => if b then 0 else R)]
    simpa using har₂
  · have hh : J.map (fun t => ((t.2.2.1,t.2.2.2.1),(t.2.2.2.2.1,t.2.2.2.2.2),t.1)) =
        (joinLaw w (fun q => (F q).map f₁₂)).map (fun t => (t.2.1,t.2.2,t.1)) := by
      unfold J
      rw [← map_joinLaw_output w F f₁₂, map_comp_eq,map_comp_eq]
      rfl
    rw [hh,timeSharing_cmi]
    have h (t : Fin 2) : mutualInfo ((F t).map f₁₂) = R := (hinfo t).2.2
    simp only [h, ← sum_mul, w.sum_one, one_mul]
    exact hR

end

end InfoTheory.PaperProofs.CeoSymmetricExactRegion
