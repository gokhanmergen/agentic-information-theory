import InfoTheory.Known.Certificates.WiretapChannelCompoundSecrecy
import InfoTheory.Bridge.CoverThomas

/-! A two-state counterexample to the compound wiretap single-letter formula.

Bob draws a fresh fair tag and sees the corresponding input coordinate. Eve
sees the coordinate selected by her fixed state. The one-letter objective is
nonpositive, and two repeats of a uniform pair yield positive secrecy rate. -/

open scoped BigOperators
open InfoTheory InfoTheory.ProbDist InfoTheory.Bridge

namespace InfoTheory.Solutions.WiretapChannelCompoundSecrecy

open InfoTheory.Problems.WiretapChannelCompoundSecrecy

section TaggedMixture

variable {A B V Z U : Type*} [Fintype A] [Fintype B] [Fintype V] [Fintype Z] [Fintype U]

private theorem probDist_ext {P Q : ProbDist A}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

/-- Draw a fair selector and then sample from its branch. -/
noncomputable def tagged (P : Fin 2 → ProbDist A) : ProbDist (Fin 2 × A) where
  pmf := fun p => (P p.1).pmf p.2 / 2
  nonneg := fun p => div_nonneg ((P p.1).nonneg p.2) (by norm_num)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div, ProbDist.sum_one, Fin.sum_univ_two]
    norm_num

theorem negPLogP_half (p : ℝ) (hp : 0 ≤ p) :
    negPLogP (p / 2) = (negPLogP p + p) / 2 := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, negPLogP]
  · have h₁ : ¬ p ≤ 0 := not_le.mpr h
    have h₂ : ¬ p / 2 ≤ 0 := not_le.mpr (by positivity)
    have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [negPLogP, ite_eq_right h₁, ite_eq_right h₂, log2]
    rw [Real.log_div h.ne' (by norm_num)]
    field_simp [hlog]
    ring

theorem entropy_tagged (P : Fin 2 → ProbDist A) :
    shannonEntropy (tagged P) =
      1 + (shannonEntropy (P 0) + shannonEntropy (P 1)) / 2 := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp only [tagged, negPLogP_half _ ((P _).nonneg _), ← Finset.sum_div,
    Finset.sum_add_distrib, ProbDist.sum_one, Fin.sum_univ_two]
  ring

theorem map_tagged (P : Fin 2 → ProbDist A) (f : Fin 2 → A → B) :
    (tagged P).map (fun p => (p.1, f p.1 p.2)) = tagged (fun s => (P s).map (f s)) := by
  classical
  apply probDist_ext
  intro p
  rcases p with ⟨j,b⟩
  simp only [ProbDist.map, tagged, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single j]
  · simp only [true_and, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all
  · intro i _ hi
    simp [hi]
  · simp

theorem map_tagged_forget (P : Fin 2 → ProbDist A) (f : A → B) (Q : ProbDist B)
    (h : ∀ i, (P i).map f = Q) :
    (tagged P).map (fun p => f p.2) = Q := by
  classical
  apply probDist_ext
  intro b
  calc
    _ = ∑ j : Fin 2, ((P j).map f).pmf b / 2 := by
      simp only [ProbDist.map, tagged, Fintype.sum_prod_type, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
    _ = _ := by
      simp [h]
      ring

/-- A branch tag is independent of the pair `(V,U)` if both branches
have the same `(V,U)` law. Under this hypothesis its conditional information
is exactly the average over the two branches. -/
theorem condMutualInfo_tagged
    (P : Fin 2 → ProbDist (V × Z × U)) (Q : ProbDist (V × U))
    (h : ∀ j, (P j).map (fun t => (t.1, t.2.2)) = Q) :
    condMutualInfo ((tagged P).map (fun p => (p.2.1, (p.1, p.2.2.1), p.2.2.2))) =
      (condMutualInfo (P 0) + condMutualInfo (P 1)) / 2 := by
  classical
  let e : (Fin 2 × (V × Z × U)) ≃ (V × (Fin 2 × Z) × U) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2.1), p.2.2.2)
      invFun := fun t => (t.2.1.1, t.1, t.2.1.2, t.2.2)
      left_inv := by rintro ⟨j,v,z,u⟩; rfl
      right_inv := by rintro ⟨v,⟨j,z⟩,u⟩; rfl }
  let E : (V × (Fin 2 × Z) × U) → (V × U) := fun t => (t.1, t.2.2)
  let F : (V × (Fin 2 × Z) × U) → ((Fin 2 × Z) × U) := fun t => (t.2.1, t.2.2)
  let G : (V × (Fin 2 × Z) × U) → U := fun t => t.2.2
  let f : (V × Z × U) → (Z × U) := fun t => t.2
  let g : (V × Z × U) → U := fun t => t.2.2
  let T := (tagged P).map e
  have h1 : T.map E = Q := by
    dsimp only [T]
    rw [map_comp_eq]
    exact map_tagged_forget P _ Q h
  let a : (Fin 2 × (Z × U)) ≃ ((Fin 2 × Z) × U) := (Equiv.prodAssoc _ _ _).symm
  have h2 : shannonEntropy (T.map F) =
      shannonEntropy (tagged (fun j => (P j).map f)) := by
    rw [← shannonEntropy_map_equiv a (tagged (fun j => (P j).map f)),
      ← map_tagged P (fun _ => f)]
    dsimp only [T]
    rw [map_comp_eq, map_comp_eq]
    rfl
  have hq (j) : (P j).map g = Q.map Prod.snd := by
    rw [← h j, map_comp_eq]
    rfl
  have h3 : T.map G = Q.map Prod.snd := by
    dsimp only [T]
    rw [map_comp_eq]
    exact map_tagged_forget P g _ hq
  have h4 : shannonEntropy T = shannonEntropy (tagged P) :=
    shannonEntropy_map_equiv e (tagged P)
  change shannonEntropy (T.map E) + shannonEntropy (T.map F) - shannonEntropy T -
    shannonEntropy (T.map G) = _
  rw [h1, h2, h3, h4, entropy_tagged, entropy_tagged]
  unfold condMutualInfo
  dsimp only
  rw [h 0, h 1, hq 0, hq 1]
  ring

/-- No difference against the worse of the two fixed branches can be
positive in a single use of the tagged mixture. -/
theorem tagged_single_letter_le_zero
    (P : Fin 2 → ProbDist (V × Z × U)) (Q : ProbDist (V × U))
    (h : ∀ j, (P j).map (fun t => (t.1, t.2.2)) = Q) :
    condMutualInfo ((tagged P).map (fun p => (p.2.1, (p.1, p.2.2.1), p.2.2.2))) -
      max (condMutualInfo (P 0)) (condMutualInfo (P 1)) ≤ 0 := by
  rw [condMutualInfo_tagged P Q h]
  linarith [le_max_left (condMutualInfo (P 0)) (condMutualInfo (P 1)),
    le_max_right (condMutualInfo (P 0)) (condMutualInfo (P 1))]

end TaggedMixture

section SingleLetter

variable {A B V U : Type*} [Fintype A] [Fintype B] [Fintype V] [Fintype U]

private def pairCode : (Fin 2 × Fin 2) ≃ Fin 4 := finProdFinEquiv

private def coord (x : Fin 4) (j : Fin 2) : Fin 2 :=
  if j = 0 then (pairCode.symm x).1 else (pairCode.symm x).2

private def bob (x : Fin 4) (j : Fin 2) : Fin 4 := pairCode (j, coord x j)

private noncomputable def W (s : Fin 2) : WiretapChannel (Fin 4) (Fin 4) (Fin 2) where
  trans x yz := (ProbDist.uniform.map (fun j : Fin 2 => (bob x j, coord x s))).pmf yz
  nonneg x yz := (ProbDist.uniform.map (fun j : Fin 2 => (bob x j, coord x s))).nonneg yz
  sum_one x := (ProbDist.uniform.map (fun j : Fin 2 => (bob x j, coord x s))).sum_one

private theorem graph_pmf (P : ProbDist A) (f : A → Fin 2 → B) (d : A) (t : B) :
    (((tagged fun _ => P).map fun p => (p.2, f p.2 p.1)).pmf (d,t)) =
      P.pmf d * (ProbDist.uniform.map (f d)).pmf t := by
  classical
  simp only [ProbDist.map, tagged, Fintype.sum_prod_type, Prod.mk.injEq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single d]
  · simp only [true_and, ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat]
    split <;> simp_all [div_eq_mul_inv]
  · intro a _ ha
    simp [ha]
  · simp

private theorem map_equiv_pmf' (Q : ProbDist A) (e : A ≃ B) (p : B) :
    (Q.map e).pmf p = Q.pmf (e.symm p) := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm p)]
  · simp
  · intro j _ hj
    have : e j ≠ p := by
      intro h
      exact hj (by rw [← h, e.symm_apply_apply])
    simp [this]
  · simp

private theorem condMutualInfo_equiv_middle (Q : ProbDist (V × A × U)) (e : A ≃ B) :
    condMutualInfo (Q.map (fun t => (t.1, e t.2.1, t.2.2))) = condMutualInfo Q := by
  classical
  let est := Equiv.prodCongr (Equiv.refl V) (Equiv.prodCongr e (Equiv.refl U))
  let es := Equiv.prodCongr e (Equiv.refl U)
  have h1 : (Q.map est).map (fun t => (t.1, t.2.2)) = Q.map (fun t => (t.1, t.2.2)) := by
    rw [map_comp_eq]
    rfl
  have h2 : (Q.map est).map Prod.snd = (Q.map Prod.snd).map es := by
    rw [map_comp_eq, map_comp_eq]
    rfl
  have h3 : (Q.map est).map (fun t => t.2.2) = Q.map (fun t => t.2.2) := by
    rw [map_comp_eq]
    rfl
  change condMutualInfo (Q.map est) = condMutualInfo Q
  unfold condMutualInfo
  dsimp only
  rw [h1, h2, h3, shannonEntropy_map_equiv, shannonEntropy_map_equiv]

private noncomputable def uvxOutput (P : ProbDist (U × V × Fin 4)) (s : Fin 2) :
    ProbDist (U × V × Fin 4 × (Fin 4 × Fin 2)) :=
  (tagged fun _ => P).map fun t => (t.2.1, t.2.2.1, t.2.2.2,
    bob t.2.2.2 t.1, coord t.2.2.2 s)

private theorem uvxOutput_pmf (P : ProbDist (U × V × Fin 4)) (s : Fin 2)
    (t : U × V × Fin 4 × (Fin 4 × Fin 2)) :
    (uvxOutput P s).pmf t = P.pmf (t.1,t.2.1,t.2.2.1) * (W s).trans t.2.2.1 t.2.2.2 := by
  obtain ⟨u,v,x,y,z⟩ := t
  let e : ((U × V × Fin 4) × (Fin 4 × Fin 2)) ≃ (U × V × Fin 4 × (Fin 4 × Fin 2)) :=
    { toFun := fun a => (a.1.1, a.1.2.1, a.1.2.2, a.2)
      invFun := fun a => ((a.1, a.2.1, a.2.2.1), a.2.2.2)
      left_inv := by rintro ⟨⟨_,_,_⟩,_,_⟩; rfl
      right_inv := by rintro ⟨_,_,_,_,_⟩; rfl }
  let f := fun (a : U × V × Fin 4) (j : Fin 2) => (bob a.2.2 j, coord a.2.2 s)
  have h : uvxOutput P s = ((tagged fun _ => P).map fun p => (p.2, f p.2 p.1)).map e := by
    rw [map_comp_eq]
    rfl
  rw [h, map_equiv_pmf']
  exact graph_pmf P f (u,v,x) (y,z)

private theorem lkps_upper : lkpsSingleLetterBound W ≤ 0 := by
  classical
  unfold lkpsSingleLetterBound
  refine Real.sSup_le (fun r hr => ?_) le_rfl
  obtain ⟨kU, kV, P, joint, hjoint, rfl⟩ := hr
  have hJ (s : Fin 2) : joint s = uvxOutput P s := by
    apply probDist_ext
    intro t
    rw [hjoint, uvxOutput_pmf]
  let E := fun j => P.map (fun t => (t.2.1, coord t.2.2 j, t.1))
  let Q := P.map (fun t => (t.2.1, t.1))
  have hE (j : Fin 2) : (E j).map (fun t => (t.1, t.2.2)) = Q := by
    dsimp only [E,Q]
    rw [map_comp_eq]
    rfl
  have heve (s : Fin 2) : (joint s).map (fun t => (t.2.1,t.2.2.2.2,t.1)) = E s := by
    rw [hJ, uvxOutput, map_comp_eq]
    exact map_tagged_forget (fun _ => P) _ (E s) (fun _ => rfl)
  let B := (tagged E).map (fun t => (t.2.1, (t.1,t.2.2.1), t.2.2.2))
  have hbob (s : Fin 2) : (joint s).map (fun t => (t.2.1,t.2.2.2.1,t.1)) =
      B.map (fun t => (t.1, pairCode t.2.1, t.2.2)) := by
    rw [hJ, uvxOutput, map_comp_eq]
    have he : tagged E = (tagged fun _ => P).map
        (fun t => (t.1,t.2.2.1,coord t.2.2.2 t.1,t.2.1)) :=
      (map_tagged (fun _ => P) (fun j t => (t.2.1,coord t.2.2 j,t.1))).symm
    dsimp only [B]
    rw [he, map_comp_eq, map_comp_eq]
    rfl
  have hB (s : Fin 2) : condMutualInfo ((joint s).map (fun t => (t.2.1,t.2.2.2.1,t.1))) =
      condMutualInfo B := by
    rw [hbob, condMutualInfo_equiv_middle]
  have hy : {a : ℝ | ∃ s : Fin 2,
      a = condMutualInfo ((joint s).map (fun t => (t.2.1,t.2.2.2.1,t.1)))} =
      {condMutualInfo B} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hB]
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩
  have hz : {b : ℝ | ∃ s : Fin 2,
      b = condMutualInfo ((joint s).map (fun t => (t.2.1,t.2.2.2.2,t.1)))} =
      {condMutualInfo (E 0),condMutualInfo (E 1)} := by
    ext b
    simp [heve, Fin.exists_fin_two]
  rw [hy, hz, csInf_singleton, csSup_pair]
  exact tagged_single_letter_le_zero E Q hE

end SingleLetter

section TwoLetter

private def secret (x : Fin 4) : Fin 2 := if coord x 0 = coord x 1 then 0 else 1

private def tags (j : Fin 2 × Fin 2) (i : Fin 2) : Fin 2 :=
  if i = 0 then j.1 else j.2

private def wordOut (s : Fin 2) (x : Fin 2 → Fin 4) (j : Fin 2 × Fin 2)
    (i : Fin 2) : Fin 4 × Fin 2 := (bob (x i) (tags j i), coord (x i) s)

private def inputWord (x : Fin 4) : Fin 2 × (Fin 2 → Fin 4) := (secret x, fun _ => x)

private noncomputable def Pinput : ProbDist (Fin 2 × (Fin 2 → Fin 4)) :=
  ProbDist.uniform.map inputWord

private noncomputable def J (s : Fin 2) : ProbDist (Fin 2 × (Fin 2 → Fin 4) × (Fin 2 → Fin 4 × Fin 2)) :=
  ProbDist.uniform.map fun (p : Fin 4 × (Fin 2 × Fin 2)) =>
    (secret p.1, fun _ => p.1, wordOut s (fun _ => p.1) p.2)

private theorem power_row (s : Fin 2) (x : Fin 2 → Fin 4) (y : Fin 2 → Fin 4 × Fin 2) :
    ((W s).power 2).trans x y = ∑ j : Fin 2 × Fin 2, if wordOut s x j = y then (1 : ℝ) / 4 else 0 := by
  classical
  simp only [DMC.power, Fin.prod_univ_two, W, ProbDist.map, ProbDist.uniform, Fintype.card_fin,
    Nat.cast_ofNat, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hw : wordOut s x (a,b) = y ↔
      (bob (x 0) a, coord (x 0) s) = y 0 ∧ (bob (x 1) b, coord (x 1) s) = y 1 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0,h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  rw [if_congr hw rfl rfl]
  split_ifs <;> norm_num <;> tauto

private theorem joint_factor (s : Fin 2) (t : Fin 2 × (Fin 2 → Fin 4) × (Fin 2 → Fin 4 × Fin 2)) :
    (J s).pmf t = Pinput.pmf (t.1,t.2.1) * ((W s).power 2).trans t.2.1 t.2.2 := by
  classical
  obtain ⟨v,x,y⟩ := t
  rw [power_row]
  simp only [J, Pinput, ProbDist.map, ProbDist.uniform, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_ofNat, Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : inputWord a = (v,x)
  · have hv : secret a = v := congrArg Prod.fst ha
    have hx : (fun (_ : Fin 2) => a) = x := congrArg Prod.snd ha
    simp only [ha, ite_true, hv, hx, true_and, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split <;> norm_num
  · have h (i j : Fin 2) : ¬ (secret a = v ∧ (fun (_ : Fin 2) => a) = x ∧
          wordOut s (fun _ => a) (i,j) = y) :=
      fun hn => ha (Prod.ext hn.1 hn.2.1)
    simp [ha, h]

private abbrev Seed := Fin 4 × (Fin 2 × Fin 2)

private def decode (y : Fin 2 → Fin 4) : Fin 3 :=
  let a := pairCode.symm (y 0)
  let b := pairCode.symm (y 1)
  if a.1 = b.1 then 2 else if a.2 = b.2 then 0 else 1

private def bobEnc (p : Seed) : Fin 2 × (Fin 2 → Fin 4) :=
  (secret p.1, fun i => bob p.1 (tags p.2 i))

private noncomputable def Bfull : ProbDist (Fin 2 × (Fin 2 → Fin 4)) :=
  ProbDist.uniform.map bobEnc

private noncomputable def Bdecoded := Bfull.map (Prod.map id decode)

private def eveEnc (s : Fin 2) (p : Seed) : Fin 2 × Fin 2 := (secret p.1, coord p.1 s)

private noncomputable def Eshort (s : Fin 2) : ProbDist (Fin 2 × Fin 2) :=
  (ProbDist.uniform (α := Seed)).map (eveEnc s)

private theorem uniform_map_count {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    [DecidableEq B] (f : A → B) (b : B) :
    (ProbDist.uniform.map f).pmf b =
      (↑(∑ a : A, if f a = b then (1 : ℕ) else 0) : ℝ) / (Fintype.card A : ℝ) := by
  classical
  simp only [ProbDist.map, ProbDist.uniform, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem bob_counts : ∀ t : Fin 2 × Fin 3,
    (∑ p : Seed, if Prod.map id decode (bobEnc p) = t then (1 : ℕ) else 0) =
      if t.2 = 2 ∨ t.2.val = t.1.val then 4 else 0 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem eve_counts : ∀ (s : Fin 2) (t : Fin 2 × Fin 2),
    (∑ p : Seed, if eveEnc s p = t then (1 : ℕ) else 0) = 4 := by decide

private theorem Bdecoded_pmf (t : Fin 2 × Fin 3) :
    Bdecoded.pmf t = if t.2 = 2 ∨ t.2.val = t.1.val then (1 : ℝ) / 4 else 0 := by
  rw [Bdecoded, Bfull, map_comp_eq, uniform_map_count]
  change (↑(∑ p : Seed, if Prod.map id decode (bobEnc p) = t then (1 : ℕ) else 0) : ℝ) / _ = _
  rw [bob_counts]
  split <;> norm_num [Seed, Fintype.card_prod, Fintype.card_fin]

private theorem Eshort_pmf (s : Fin 2) (t : Fin 2 × Fin 2) :
    (Eshort s).pmf t = (1 : ℝ) / 4 := by
  rw [Eshort, uniform_map_count, eve_counts]
  norm_num [Seed, Fintype.card_prod, Fintype.card_fin]

private theorem Eshort_info (s : Fin 2) : mutualInfo (Eshort s) = 0 := by
  rw [mutualInfo_eq_zero_iff_indep]
  apply probDist_ext
  rintro ⟨v,z⟩
  simp [Eshort_pmf, ProbDist.fst, ProbDist.snd, ProbDist.prod]
  norm_num

private theorem Bdecoded_fst (v : Fin 2) : Bdecoded.fst.pmf v = (1 : ℝ) / 2 := by
  fin_cases v <;>
    norm_num [ProbDist.fst, Bdecoded_pmf, Fin.sum_univ_succ, Fin.sum_univ_two]

private theorem Bdecoded_snd (k : Fin 3) :
    Bdecoded.snd.pmf k = if k = 2 then (1 : ℝ) / 2 else 1 / 4 := by
  fin_cases k <;>
    norm_num [ProbDist.snd, Bdecoded_pmf, Fin.sum_univ_two]

private theorem negPLogP_half' : negPLogP (1 / 2) = (1 : ℝ) / 2 := by
  have h := negPLogP_half 1 zero_le_one
  simpa [negPLogP, log2] using h

private theorem negPLogP_quarter : negPLogP (1 / 4) = (1 : ℝ) / 2 := by
  have h := negPLogP_half (1 / 2) (by norm_num)
  rw [negPLogP_half'] at h
  convert h using 1 <;> norm_num

private theorem Bdecoded_info : mutualInfo Bdecoded = (1 : ℝ) / 2 := by
  unfold mutualInfo shannonEntropy
  have hzero : negPLogP 0 = 0 := by simp [negPLogP]
  simp only [Bdecoded_fst, Bdecoded_snd, Bdecoded_pmf, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [negPLogP_half', negPLogP_quarter, hzero]

private theorem full_bob (s : Fin 2) :
    (J s).map (fun t => (t.1, fun i => (t.2.2 i).1)) = Bfull := by
  rw [J, Bfull, map_comp_eq]
  rfl

private theorem full_eve_zero (s : Fin 2) :
    mutualInfo ((J s).map (fun t => (t.1, fun i => (t.2.2 i).2))) = 0 := by
  have h : (J s).map (fun t => (t.1, fun i => (t.2.2 i).2)) =
      (Eshort s).map (Prod.map id (fun b (_ : Fin 2) => b)) := by
    rw [J, Eshort, map_comp_eq, map_comp_eq]
    rfl
  rw [h]
  apply le_antisymm _ (mutualInfo_nonneg _)
  exact (mutualInfo_map_right_le _ _).trans (Eshort_info s).le

private theorem capacity_lower : (1 : ℝ) / 4 ≤ compoundSecrecyCapacity W := by
  let r := mutualInfo Bfull
  have hr : (1 : ℝ) / 2 ≤ r := by
    rw [← Bdecoded_info]
    exact mutualInfo_map_right_le _ _
  have hb : {a : ℝ | ∃ s : Fin 2, a = mutualInfo ((J s).map
      (fun t => (t.1,fun i => (t.2.2 i).1)))} = {r} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, full_bob]
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩
  have he : {a : ℝ | ∃ s : Fin 2, a = mutualInfo ((J s).map
      (fun t => (t.1,fun i => (t.2.2 i).2)))} = {0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, full_eve_zero]
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩
  have hrate : r ≤ compoundWiretapRateN W 2 := by
    unfold compoundWiretapRateN
    apply le_csSup
    · refine ⟨log2 (Fintype.card (Fin 2 → Fin 4)), fun a ha => ?_⟩
      obtain ⟨kV, PV, Q, -, rfl⟩ := ha
      have hY : mutualInfo ((Q (0 : Fin 2)).map (fun t => (t.1,fun i => (t.2.2 i).1))) ≤
          log2 (Fintype.card (Fin 2 → Fin 4)) :=
        (InfoTheory.Known.mutualInfo_le_entropy_snd _).trans (shannonEntropy_le_log2_card _)
      have h1 := csInf_le_of_le
        (show BddBelow {a : ℝ | ∃ s : Fin 2,
          a = mutualInfo ((Q s).map (fun t => (t.1,fun i => (t.2.2 i).1)))} from
          ⟨0, fun a ⟨s,hs⟩ => hs ▸ mutualInfo_nonneg _⟩)
        ⟨0,rfl⟩ hY
      have h2 : 0 ≤ sSup {b : ℝ | ∃ s : Fin 2,
        b = mutualInfo ((Q s).map (fun t => (t.1,fun i => (t.2.2 i).2)))} :=
        Real.sSup_nonneg (fun b ⟨s,hs⟩ => hs ▸ mutualInfo_nonneg _)
      linarith
    · refine ⟨2, Pinput, J, joint_factor, ?_⟩
      rw [hb, he, csInf_singleton, csSup_singleton]
      simp
  have hcap : compoundWiretapRateN W 2 / 2 ≤ compoundSecrecyCapacity W := by
    unfold compoundSecrecyCapacity
    apply le_csSup
    · refine ⟨log2 (Fintype.card (Fin 4)), fun a ha => ?_⟩
      obtain ⟨n, hn, rfl⟩ := ha
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hnr]
      have h := InfoTheory.Known.Certificates.WiretapChannelCompoundSecrecy.compoundWiretapRateN_le
        (by decide : 0 < 2) W n
      rwa [mul_comm] at h
    · exact ⟨2, by decide, rfl⟩
  linarith

end TwoLetter

/-- The channel used in the counterexample. Its input is a pair of bits.
Bob gets a fresh fair tag and the indicated bit. Eve gets the bit indexed by
the fixed state. The pair and tagged-output alphabets are encoded as 'Fin 4'. -/
noncomputable def selectorChannel : Fin 2 → WiretapChannel (Fin 4) (Fin 4) (Fin 2) := W

/-- Finite witness bounds for reuse in source-form comparisons. -/
theorem selectorWitnessBounds :
    lkpsSingleLetterBound selectorChannel ≤ 0 ∧
      (1 : ℝ) / 4 ≤ compoundSecrecyCapacity selectorChannel :=
  ⟨lkps_upper, capacity_lower⟩

/-- The same two-bit input repeated in two uses separates Bob's independent
coordinate selectors from Eve's fixed coordinate. -/
theorem disproof : ¬ Statement := by
  intro h
  have heq := h 2 4 4 2 W (by decide) (by decide) (by decide) (by decide)
  linarith [lkps_upper, capacity_lower]

end InfoTheory.Solutions.WiretapChannelCompoundSecrecy
