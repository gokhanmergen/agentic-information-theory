import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorCoding

/-! Operational interpretation of the original repeated-pair construction. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Solutions.WiretapChannelCompoundSecrecy (selectorChannel pairCode coord bob)
open InfoTheory.Known.Certificates.WiretapChannelCompoundSecrecy (map_pmf_of_injective)
open InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport (boolEquivFin2)

namespace InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof

/-- Repeat one pair whose parity is the outer bit and whose first share is fair. -/
def selectorRepeatedPair (v : Bool) (a : Fin 2) : Fin 4 :=
  pairCode (a,a+boolEquivFin2 v)

/-- Decode both tagged outputs, erasing the parity when the tags agree. -/
def selectorPairRead (y : Fin 4 × Fin 4) : Option Bool :=
  let r := pairCode.symm y.1
  let t := pairCode.symm y.2
  if r.1 = t.1 then none else some (boolEquivFin2.symm (r.2+t.2))

private abbrev PairSeed := Fin 2 × (Fin 2 × Fin 2)

private def repeatedDecodeBit (v : Bool) (q : PairSeed) : Option Bool :=
  selectorPairRead (bob (selectorRepeatedPair v q.1) q.2.1,bob (selectorRepeatedPair v q.1) q.2.2)

private theorem repeatedDecodeBit_exact (v : Bool) (q : PairSeed) :
    repeatedDecodeBit v q = if q.2.1 = q.2.2 then none else some v := by
  obtain ⟨a,j,k⟩ := q
  cases v <;> fin_cases a <;> fin_cases j <;> fin_cases k <;> decide

private theorem repeatedDecodeBit_law (v : Bool) (e : Option Bool) :
    (ProbDist.uniform.map (repeatedDecodeBit v)).pmf e = halfErasure.trans v e := by
  classical
  cases e with
  | none =>
    simp only [ProbDist.map,repeatedDecodeBit_exact,ProbDist.uniform,Fintype.card_prod,
      Fintype.card_fin,Fintype.sum_prod_type,Fin.sum_univ_two]
    norm_num [halfErasure,bec]
  | some w =>
    cases v <;> cases w <;>
      simp only [ProbDist.map,repeatedDecodeBit_exact,ProbDist.uniform,Fintype.card_prod,
        Fintype.card_fin,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
      norm_num [halfErasure,bec]

private theorem selector_uniform_relabel {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (ProbDist.uniform.map e : ProbDist B) = ProbDist.uniform := by
  apply selector_dist_ext
  intro b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [map_pmf_of_injective e.injective]
  change (1:ℝ)/Fintype.card A = (1:ℝ)/Fintype.card B
  rw [Fintype.card_congr e]

private theorem uniform_words_product {A : Type*} [Fintype A] [Nonempty A] (n : ℕ) :
    (ProbDist.uniform : ProbDist (Fin n → A)) = piProdDist (fun _ => ProbDist.uniform) := by
  apply selector_dist_ext
  intro a
  change (1:ℝ)/Fintype.card (Fin n → A) = ∏ _i : Fin n, (1:ℝ)/Fintype.card A
  simp [one_div]

private theorem uniform_pairs_product {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] :
    (ProbDist.uniform : ProbDist (A × B)) = ProbDist.uniform.prod ProbDist.uniform := by
  apply selector_dist_ext
  intro p
  change (1:ℝ)/Fintype.card (A × B) = (1:ℝ)/Fintype.card A * (1/Fintype.card B)
  rw [Fintype.card_prod,Nat.cast_mul,one_div_mul_one_div]

private theorem pointwise_product_map {A B : Type*} [Fintype A] [Fintype B]
    {n : ℕ} (P : Fin n → ProbDist A) (f : Fin n → A → B) :
    (piProdDist P).map (fun a i => f i (a i)) = piProdDist (fun i => (P i).map (f i)) := by
  classical
  apply selector_dist_ext
  intro b
  simp only [piProdDist,ProbDist.map]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (fun i => f i (a i)) = b
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · have hh : ¬ ∀ i, f i (a i) = b i := fun h' => h (funext h')
    obtain ⟨i,hi⟩ := not_forall.mp hh
    rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

private theorem repeatedWord_decoded_law {n : ℕ} (v : Fin n → Bool) (e : Fin n → Option Bool) :
    (ProbDist.uniform.map (fun (q : Fin n → PairSeed) i => repeatedDecodeBit (v i) (q i))).pmf e =
      (halfErasure.power n).trans v e := by
  rw [uniform_words_product,pointwise_product_map]
  change (∏ i : Fin n, (ProbDist.uniform.map (repeatedDecodeBit (v i))).pmf (e i)) = _
  exact Finset.prod_congr rfl fun i _ => repeatedDecodeBit_law (v i) (e i)

private def pairPosition (n : ℕ) (i : Fin n) (j : Fin 2) : Fin (n*2) :=
  finProdFinEquiv (i,j)

private def pairSeedEquiv (n : ℕ) :
    ((Fin n → Fin 2) × (Fin (n*2) → Fin 2)) ≃ (Fin n → PairSeed) where
  toFun := fun t i => (t.1 i,t.2 (pairPosition n i 0),t.2 (pairPosition n i 1))
  invFun := fun q => (fun i => (q i).1,fun k =>
    let p : Fin n × Fin 2 := finProdFinEquiv.symm k
    if p.2 = 0 then (q p.1).2.1 else (q p.1).2.2)
  left_inv := by
    rintro ⟨a,j⟩
    refine Prod.ext rfl ?_
    funext k
    obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : (Fin n × Fin 2) ≃ Fin (n*2)).surjective k
    fin_cases b <;> simp [pairPosition]
  right_inv := by
    intro q
    funext i
    simp [pairPosition]

/-- The encoder picks one independent mask bit for each repeated pair. -/
def selectorRepeatedInput {M n : ℕ} (enc : Fin M → Fin n → Bool) (m : Fin M)
    (mask : Fin n → Fin 2) (k : Fin (n*2)) : Fin 4 :=
  let p : Fin n × Fin 2 := finProdFinEquiv.symm k
  selectorRepeatedPair (enc m p.1) (mask p.1)

/-- The common decoder applies the outer decoder to the recovered parities. -/
def selectorRepeatedDecode {M n : ℕ} (dec : (Fin n → Option Bool) → Fin M)
    (y : Fin (n*2) → Fin 4) : Fin M :=
  dec (fun i => selectorPairRead (y (pairPosition n i 0),y (pairPosition n i 1)))

/-- Joint message/input law of the original repeated-pair construction. -/
noncomputable def selectorRepeatedLaw {M n : ℕ} [NeZero M] (enc : Fin M → Fin n → Bool) :
    ProbDist (Fin M × (Fin (n*2) → Fin 4)) :=
  ((ProbDist.uniform : ProbDist (Fin M)).prod (ProbDist.uniform : ProbDist (Fin n → Fin 2))).map
    (fun t => (t.1,selectorRepeatedInput enc t.1 t.2))

/-- The actual repeated-pair code gives the outer decoder the exact half-erasure
channel law, for any codebook and either fixed state. -/
theorem selector_repeated_bob_outerLaw {M n : ℕ} [NeZero M]
    (enc : Fin M → Fin n → Bool) (s : Fin 2) :
    (selectorTrial (selectorRepeatedLaw enc) s).map (fun t =>
      (t.1,fun i => selectorPairRead ((t.2.2 (pairPosition n i 0)).1,(t.2.2 (pairPosition n i 1)).1))) =
    (dmcPrecomp (halfErasure.power n) enc).joint ProbDist.uniform := by
  let P : ProbDist (Fin M) := ProbDist.uniform
  let U : ProbDist (Fin n → Fin 2) := ProbDist.uniform
  let T : ProbDist (Fin (n*2) → Fin 2) := ProbDist.uniform
  let K : ProbDist (Fin n → PairSeed) := ProbDist.uniform
  let e : ((Fin M × (Fin n → Fin 2)) × (Fin (n*2) → Fin 2)) ≃ (Fin M × (Fin n → PairSeed)) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (pairSeedEquiv n))
  unfold selectorTrial selectorRepeatedLaw
  rw [map_comp_eq,← selector_map_id (ProbDist.uniform (α := Fin (n*2) → Fin 2)),
    ← selector_prod_map,map_comp_eq]
  have he : ((P.prod U).prod T).map e = P.prod K := by
    have hin : (P.prod U).prod T = ProbDist.uniform := by
      unfold P U T
      rw [← uniform_pairs_product, ← uniform_pairs_product]
    rw [hin,selector_uniform_relabel e]
    exact uniform_pairs_product
  let f (t : Fin M × (Fin n → PairSeed)) :=
    (t.1,fun i => repeatedDecodeBit (enc t.1 i) (t.2 i))
  have hf : (P.prod K).map f = (dmcPrecomp (halfErasure.power n) enc).joint P :=
    selector_noisy_joint P K (fun m q i => repeatedDecodeBit (enc m i) (q i)) _
      (fun m y => repeatedWord_decoded_law (enc m) y)
  change _ = (dmcPrecomp (halfErasure.power n) enc).joint P
  rw [← hf,← he,map_comp_eq]
  apply congrArg (fun g => ((P.prod U).prod T).map g)
  funext t
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  simp [f,e,selectorOutput,selectorRepeatedInput,pairPosition,pairSeedEquiv,repeatedDecodeBit]

private theorem selector_repeated_eve_bit (s : Fin 2) (v : Bool) (a : Fin 2) :
    coord (selectorRepeatedPair v a) s = if s = 0 then a else a+boolEquivFin2 v := by
  exact selector_coord_pair _ _ _

/-- The eavesdropper output of the original repeated-pair scheme is
independent of the message for every length, codebook, and fixed state. -/
theorem selector_repeated_zeroLeakage {M n : ℕ} [NeZero M]
    (enc : Fin M → Fin n → Bool) (s : Fin 2) :
    mutualInfo ((selectorTrial (selectorRepeatedLaw enc) s).map
        (fun t => (t.1,fun i => (t.2.2 i).2))) = 0 := by
  let P : ProbDist (Fin M) := ProbDist.uniform
  let U : ProbDist (Fin n → Fin 2) := ProbDist.uniform
  let T : ProbDist (Fin (n*2) → Fin 2) := ProbDist.uniform
  let A := selectorRepeatedLaw enc
  let f (t : Fin M × (Fin (n*2) → Fin 4)) := (t.1,fun i => coord (t.2 i) s)
  have hA : (selectorTrial A s).map (fun t => (t.1,fun i => (t.2.2 i).2)) = A.map f := by
    unfold selectorTrial
    rw [map_comp_eq, ← show ((A.prod T).map Prod.fst).map f =
      ((A.prod T).map ((fun t => (t.1,fun i => (t.2.2 i).2)) ∘
        (fun t => (t.1.1,t.1.2,selectorOutput s t.1.2 t.2)))) from by
          rw [map_comp_eq]; rfl, map_fst_eq_fst]
    congr 1
    apply selector_dist_ext
    intro a
    change (∑ j, A.pmf a*T.pmf j) = _
    rw [← Finset.mul_sum,T.sum_one,mul_one]
  let H (m : Fin M) (a : Fin n → Fin 2) : Fin n → Fin 2 :=
    fun i => if s = 0 then a i else a i + boolEquivFin2 (enc m i)
  have hu (m : Fin M) : U.map (H m) = U := by
    let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
      { toFun := H m
        invFun := fun b i => if s = 0 then b i else b i-boolEquivFin2 (enc m i)
        left_inv := fun a => by funext i; by_cases hs : s = 0 <;> simp [H,hs]
        right_inv := fun b => by funext i; by_cases hs : s = 0 <;> simp [H,hs] }
    exact selector_uniform_relabel e
  let W : DMC (Fin M) (Fin n → Fin 2) :=
    { trans := fun _ => U.pmf
      nonneg := fun _ => U.nonneg
      sum_one := fun _ => U.sum_one }
  have hprod : (P.prod U).map (fun t => (t.1,H t.1 t.2)) = P.prod U :=
    selector_noisy_joint P U H W (fun m a => congrArg (fun F => F.pmf a) (hu m))
  let rep (a : Fin n → Fin 2) (i : Fin (n*2)) := a (finProdFinEquiv.symm i).1
  have hr : A.map f = ((P.prod U).map (fun t => (t.1,H t.1 t.2))).map
      (fun t => (id t.1,rep t.2)) := by
    unfold A selectorRepeatedLaw
    rw [map_comp_eq,map_comp_eq]
    congr 1
    funext t
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    exact selector_repeated_eve_bit s _ _
  rw [hA,hr,hprod,selector_prod_map,selector_map_id,mutualInfo_prod]

/-- The original two-use construction preserves the outer code's average
error exactly and has exact secrecy, without a rate-loss or asymptotic premise. -/
theorem selector_repeated_error {M n : ℕ} [NeZero M]
    (enc : Fin M → Fin n → Bool) (dec : (Fin n → Option Bool) → Fin M) (s : Fin 2) :
    estErrorProb ((selectorTrial (selectorRepeatedLaw enc) s).map
      (fun t => (t.1,fun i => (t.2.2 i).1))) (selectorRepeatedDecode dec) =
        dmcAvgError halfErasure n M enc dec := by
  let R := selectorTrial (selectorRepeatedLaw enc) s
  let f (t : Fin M × (Fin (n*2) → Fin 4) × (Fin (n*2) → Fin 4 × Fin 2)) :=
    (t.1,fun i => (t.2.2 i).1)
  let g (t : Fin M × (Fin (n*2) → Fin 4) × (Fin (n*2) → Fin 4 × Fin 2)) :=
    (t.1,fun i => selectorPairRead ((t.2.2 (pairPosition n i 0)).1,(t.2.2 (pairPosition n i 1)).1))
  have hm : R.map g = (dmcPrecomp (halfErasure.power n) enc).joint ProbDist.uniform :=
    selector_repeated_bob_outerLaw enc s
  rw [selector_estError_event]
  change selectorEvent (R.map f) (fun t => selectorRepeatedDecode dec t.2 ≠ t.1) = _
  rw [selector_event_map]
  change selectorEvent R ((fun t : Fin M × (Fin n → Option Bool) => dec t.2 ≠ t.1) ∘ g) = _
  rw [← selector_event_map,hm, ← selector_estError_event]
  exact selector_estError_dmc enc dec

/-- For each rate below one quarter and every error tolerance, the repeated
scheme gives codes at all sufficiently large even physical lengths. -/
theorem selector_repeated_achievable {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1/4) :
    ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M := max 1 ⌊(2:ℝ)^((n:ℝ)*(2*r))⌋₊
      ∃ (hM : NeZero M) (enc : Fin M → Fin n → Bool) (dec : (Fin n → Option Bool) → Fin M),
        letI : NeZero M := hM
        let T := fun s => selectorTrial (selectorRepeatedLaw enc) s
        ∀ s : Fin 2,
          estErrorProb ((T s).map (fun t => (t.1,fun i => (t.2.2 i).1)))
                (selectorRepeatedDecode dec) ≤ δ ∧
            mutualInfo ((T s).map (fun t => (t.1,fun i => (t.2.2 i).2))) = 0 := by
  have hcap : halfErasure.capacity = (1:ℝ)/2 := by
    unfold halfErasure
    rw [bec_capacity]
    norm_num
  obtain ⟨_,ha⟩ := shannon_channel_coding_achievability halfErasure (2*r) (by linarith) (by
    rw [hcap]
    linarith)
  intro δ hδ
  obtain ⟨N,hN⟩ := ha δ hδ
  refine ⟨N,fun n hn => ?_⟩
  let M := max 1 ⌊(2:ℝ)^((n:ℝ)*(2*r))⌋₊
  letI : NeZero M := ⟨by dsimp [M]; omega⟩
  obtain ⟨enc,dec,herr⟩ := hN n hn
  exact ⟨inferInstance, enc, dec, fun s =>
    ⟨(selector_repeated_error enc dec s).le.trans herr,selector_repeated_zeroLeakage enc s⟩⟩

end InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof
