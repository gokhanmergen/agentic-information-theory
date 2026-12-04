import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorModel
import InfoTheory.Bridge.ChannelAchievability
import InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport.Channel

/-! Two erasure codes carry complementary shares in the two input coordinates. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Solutions.WiretapChannelCompoundSecrecy (selectorChannel pairCode coord bob)
open InfoTheory.Known.MarkovSource (sum_map_mul)
open InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport (boolEquivFin2)
open InfoTheory.Known.Certificates.WiretapChannelCompoundSecrecy (map_pmf_of_injective)

namespace InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof

/-- The fair binary erasure channel seen by one coded share. -/
noncomputable def halfErasure : DMC Bool (Option Bool) := bec (1/2) (by norm_num) (by norm_num)

/-- Extract the selected coordinate and erase all other coordinates. -/
def selectorRead {n : ℕ} (s : Fin 2) (y : Fin n → Fin 4) : Fin n → Option Bool :=
  fun i => if (pairCode.symm (y i)).1 = s then some (boolEquivFin2.symm (pairCode.symm (y i)).2)
    else none

private def erasedWord {n : ℕ} (s : Fin 2) (bits : Fin n → Bool) (tags : Fin n → Fin 2) :
    Fin n → Option Bool := fun i => if tags i = s then some (bits i) else none

private def erasedTags {n : ℕ} (s : Fin 2) (e : Fin n → Option Bool) : Fin n → Fin 2 :=
  fun i => if (e i).isSome then s else 1-s

private theorem erasedTags_left {n : ℕ} (s : Fin 2) (bits : Fin n → Bool)
    (tags : Fin n → Fin 2) : erasedTags s (erasedWord s bits tags) = tags := by
  funext i
  have he : (erasedTags s (erasedWord s bits tags)) i =
      if tags i = s then s else 1 - s := by
    by_cases h : tags i = s <;> simp [erasedTags,erasedWord,h]
  rw [he]
  generalize tags i = j
  fin_cases s <;> fin_cases j <;> decide

private theorem erasedMarginal_pmf_word {n : ℕ} (s : Fin 2) (bits : Fin n → Bool)
    (y : Fin n → Option Bool) :
    (ProbDist.uniform.map (erasedWord s bits)).pmf y = (halfErasure.power n).trans bits y := by
  classical
  let f := erasedWord s bits
  let w := erasedTags s y
  have hiff : f w = y ↔ ∀ i (b : Bool), y i = some b → bits i = b := by
    constructor
    · intro h i b hb
      have hi := congrFun h i
      change (if (if (y i).isSome then s else 1-s) = s then some (bits i) else none) = y i at hi
      simpa [hb] using hi
    · intro h
      funext i
      change (if (if (y i).isSome then s else 1-s) = s then some (bits i) else none) = y i
      have hs : 1-s ≠ s := by fin_cases s <;> decide
      cases hx : y i with
      | none => simp [hs]
      | some b => simpa using h i b hx
  have hstep (i : Fin n) : halfErasure.trans (bits i) (y i) =
      if ∀ b : Bool, y i = some b → bits i = b then (1:ℝ)/2 else 0 := by
    cases hy : y i with
    | none => norm_num [halfErasure,bec]
    | some b =>
      by_cases h : bits i = b <;> norm_num [halfErasure,bec,h]
  have hw : (halfErasure.power n).trans bits y = if f w = y then ((1:ℝ)/2)^n else 0 := by
    change (∏ i, halfErasure.trans (bits i) (y i)) = _
    simp_rw [hstep]
    by_cases h : f w = y
    · rw [ite_eq_left h,Finset.prod_congr rfl (fun i _ => ite_eq_left (hiff.mp h i))]
      simp
    · obtain ⟨i,hi⟩ := not_forall.mp (fun h' => h (hiff.mpr h'))
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  rw [hw]
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single w]
  · rw [selector_uniform_word]
    by_cases h : erasedWord s bits w = y <;> simp [f,h]
  · intro t _ ht
    apply ite_eq_right
    intro h
    exact ht ((erasedTags_left s bits t).symm.trans (congrArg (erasedTags s) h))
  · simp

variable {M n : ℕ}

/-- Two complementary shares of a message index. The key is uniform modulo
the message alphabet size. -/
def selectorShare (M : ℕ) [NeZero M] (s : Fin 2) (m k : Fin M) : Fin M :=
  if s = 0 then k else m+k

/-- The physical input words encode the two shares simultaneously. -/
def selectorParallelInput [NeZero M] (enc : Fin M → Fin n → Bool) (m k : Fin M) :
    Fin n → Fin 4 := fun i => pairCode (boolEquivFin2 (enc k i), boolEquivFin2 (enc (m+k) i))

/-- Decode both erasure streams and subtract the first decoded share. -/
def selectorParallelDecode [NeZero M] (dec : (Fin n → Option Bool) → Fin M)
    (y : Fin n → Fin 4) : Fin M :=
  dec (selectorRead 1 y)-dec (selectorRead 0 y)

private theorem selector_read_parallel [NeZero M] (enc : Fin M → Fin n → Bool)
    (m k : Fin M) (s : Fin 2) (tags : Fin n → Fin 2) :
    selectorRead s (fun i => bob (selectorParallelInput enc m k i) (tags i)) =
      erasedWord s (enc (selectorShare M s m k)) tags := by
  funext i
  unfold selectorRead erasedWord
  rw [selector_bob_tag,selector_bob_payload]
  by_cases h : tags i = s
  · simp [h, selectorParallelInput,selector_coord_pair,selectorShare]
    fin_cases s <;> simp
  · simp [h]

private theorem selector_coord_parallel [NeZero M] (enc : Fin M → Fin n → Bool)
    (s : Fin 2) (i : Fin n) (m k : Fin M) :
    coord (selectorParallelInput enc m k i) s = boolEquivFin2 (enc (selectorShare M s m k) i) := by
  unfold selectorParallelInput selectorShare
  rw [selector_coord_pair]
  split_ifs <;> rfl

private theorem selector_share_uniform [NeZero M] (s : Fin 2) :
    ((ProbDist.uniform : ProbDist (Fin M × Fin M)).map (fun t => (t.1,selectorShare M s t.1 t.2))) =
      ProbDist.uniform := by
  let f : Fin M × Fin M → Fin M × Fin M := fun t => (t.1,selectorShare M s t.1 t.2)
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have ha : a = c := congrArg Prod.fst h
    subst c
    have hb := congrArg Prod.snd h
    change selectorShare M s a b = selectorShare M s a d at hb
    unfold selectorShare at hb
    split_ifs at hb <;> simpa using hb
  apply selector_dist_ext
  intro v
  obtain ⟨p,rfl⟩ := (Finite.injective_iff_surjective.1 hf) v
  rw [map_pmf_of_injective hf]
  rfl

private theorem selector_uniform_pair [NeZero M] :
    (ProbDist.uniform : ProbDist (Fin M × Fin M)) =
      (ProbDist.uniform : ProbDist (Fin M)).prod ProbDist.uniform := by
  apply selector_dist_ext
  intro p
  change (1:ℝ)/Fintype.card (Fin M × Fin M) =
    (1:ℝ)/Fintype.card (Fin M) * ((1:ℝ)/Fintype.card (Fin M))
  rw [Fintype.card_prod,Nat.cast_mul,one_div_mul_one_div]

/-- The message and either coded share are independent for every codebook. -/
theorem selector_parallel_eve [NeZero M] (enc : Fin M → Fin n → Bool) (s : Fin 2) :
    (ProbDist.uniform : ProbDist (Fin M × Fin M)).map
      (fun p => (p.1, fun i => coord (selectorParallelInput enc p.1 p.2 i) s)) =
      (ProbDist.uniform : ProbDist (Fin M)).prod
        (ProbDist.uniform.map (fun k i => boolEquivFin2 (enc k i))) := by
  have hm := selector_share_uniform (M := M) s
  let g := fun k : Fin M => fun i => boolEquivFin2 (enc k i)
  have hmap : (ProbDist.uniform : ProbDist (Fin M × Fin M)).map
      (fun p => (p.1, fun i => coord (selectorParallelInput enc p.1 p.2 i) s)) =
        ((ProbDist.uniform : ProbDist (Fin M × Fin M)).map
          (fun p => (p.1,selectorShare M s p.1 p.2))).map (fun p => (id p.1,g p.2)) := by
    rw [map_comp_eq]
    simp only [selector_coord_parallel]
    rfl
  rw [hmap,hm,selector_uniform_pair,selector_prod_map,selector_map_id]

/-- Message-and-input law of the parallel-share code. -/
noncomputable def selectorParallelLaw [NeZero M] (enc : Fin M → Fin n → Bool) :
    ProbDist (Fin M × (Fin n → Fin 4)) :=
  ProbDist.uniform.map (fun p : Fin M × Fin M => (p.1,selectorParallelInput enc p.1 p.2))

/-- In either state, the explicit parallel code has exactly zero leakage. -/
theorem selector_parallel_zeroLeakage [NeZero M] (enc : Fin M → Fin n → Bool) (s : Fin 2) :
    mutualInfo ((selectorTrial (selectorParallelLaw enc) s).map
      (fun t => (t.1,fun i => (t.2.2 i).2))) = 0 := by
  let P := selectorParallelLaw enc
  let U : ProbDist (Fin n → Fin 2) := ProbDist.uniform
  let f (t : Fin M × (Fin n → Fin 4)) := (t.1,fun i => coord (t.2 i) s)
  have h : (selectorTrial P s).map (fun t => (t.1,fun i => (t.2.2 i).2)) = P.map f := by
    unfold selectorTrial
    rw [map_comp_eq]
    calc
      _ = ((P.prod U).map Prod.fst).map f := by rw [map_comp_eq]; rfl
      _ = _ := by
        rw [map_fst_eq_fst]
        congr 1
        apply selector_dist_ext
        intro x
        change (∑ j, P.pmf x * U.pmf j) = _
        rw [← Finset.mul_sum,U.sum_one,mul_one]
  rw [h]
  unfold P selectorParallelLaw
  rw [map_comp_eq]
  change mutualInfo ((ProbDist.uniform : ProbDist (Fin M × Fin M)).map
    (fun p => (p.1,fun i => coord (selectorParallelInput enc p.1 p.2 i) s))) = 0
  rw [selector_parallel_eve,mutualInfo_prod]

/-- Event mass in a finite experiment. -/
noncomputable def selectorEvent {A : Type*} [Fintype A] (P : ProbDist A) (p : A → Prop) : ℝ :=
  by classical exact ∑ a, if p a then P.pmf a else 0

theorem selector_estError_event {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (g : B → A) :
    estErrorProb P g = selectorEvent P (fun p => g p.2 ≠ p.1) := by
  classical
  unfold estErrorProb selectorEvent
  exact Finset.sum_congr rfl fun p _ => by
    by_cases h : g p.2 = p.1 <;> simp [h]

theorem selector_event_map {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (f : A → B) (p : B → Prop) :
    selectorEvent (P.map f) p = selectorEvent P (p ∘ f) := by
  classical
  have h (a : ℝ) (q : Prop) : (if q then a else 0) = a * (if q then 1 else 0) := by
    by_cases h : q <;> simp [h]
  unfold selectorEvent
  calc
    _ = ∑ b, (P.map f).pmf b * (if p b then 1 else 0) :=
      Finset.sum_congr rfl fun b _ => h _ _
    _ = ∑ a, P.pmf a * (if p (f a) then 1 else 0) :=
      sum_map_mul f P (fun x => if p x then 1 else 0)
    _ = _ := Finset.sum_congr rfl fun a _ => (h _ _).symm

theorem selector_event_union_le {A : Type*} [Fintype A]
    (P : ProbDist A) {p q r : A → Prop} (h : ∀ a, p a → q a ∨ r a) :
    selectorEvent P p ≤ selectorEvent P q + selectorEvent P r := by
  classical
  unfold selectorEvent
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases hq : q a <;> by_cases hr : r a
  · by_cases hp : p a <;> simp [hp,hq,hr,P.nonneg]
  · by_cases hp : p a <;> simp [hp,hq,hr,P.nonneg]
  · by_cases hp : p a <;> simp [hp,hq,hr,P.nonneg]
  · have hp : ¬p a := fun ha => (h a ha).elim hq hr
    simp [hp,hq,hr]

/-- If the same independent noise law drives every input, pushforward by the
deterministic noise realization gives the joint law of the induced channel. -/
theorem selector_noisy_joint {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist A) (T : ProbDist C) (f : A → C → B) (W : DMC A B)
    (hW : ∀ a b, (T.map (f a)).pmf b = W.trans a b) :
    (P.prod T).map (fun t => (t.1,f t.1 t.2)) = W.joint P := by
  classical
  apply selector_dist_ext
  rintro ⟨a,b⟩
  simp only [ProbDist.map,ProbDist.prod,DMC.joint,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · rw [← hW, ProbDist.map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : f a t = b <;> simp [h]
  · intro d _ hd
    simp [hd]
  · simp

private theorem selector_share_with_tags [NeZero M] (enc : Fin M → Fin n → Bool) (s : Fin 2) :
    ((ProbDist.uniform : ProbDist (Fin M × Fin M)).prod
      (ProbDist.uniform : ProbDist (Fin n → Fin 2))).map
        (fun t => (selectorShare M s t.1.1 t.1.2,
          erasedWord s (enc (selectorShare M s t.1.1 t.1.2)) t.2)) =
      (dmcPrecomp (halfErasure.power n) enc).joint ProbDist.uniform := by
  let U : ProbDist (Fin M × Fin M) := ProbDist.uniform
  let J : ProbDist (Fin n → Fin 2) := ProbDist.uniform
  let A : ProbDist (Fin M) := ProbDist.uniform
  let f (p : Fin M × Fin M) := (p.1,selectorShare M s p.1 p.2)
  have hs : U.map (fun p => selectorShare M s p.1 p.2) = A := by
    have hh := congrArg (fun Q : ProbDist (Fin M × Fin M) => Q.map Prod.snd)
      (selector_share_uniform (M := M) s)
    rw [map_comp_eq, map_snd_eq_snd] at hh
    have h' : (ProbDist.uniform : ProbDist (Fin M × Fin M)).snd = (A.prod A).snd :=
      congrArg ProbDist.snd (selector_uniform_pair (M := M))
    rw [h'] at hh
    have hU : (A.prod A).snd = A := by
      apply selector_dist_ext
      intro c
      change (∑ a, A.pmf a * A.pmf c) = _
      rw [← Finset.sum_mul,A.sum_one,one_mul]
    exact hh.trans hU
  change (U.prod J).map (fun p => (selectorShare M s p.1.1 p.1.2,
    erasedWord s (enc (selectorShare M s p.1.1 p.1.2)) p.2)) = _
  let share := fun p : Fin M × Fin M => selectorShare M s p.1 p.2
  let read := fun t : Fin M × (Fin n → Fin 2) => (t.1,erasedWord s (enc t.1) t.2)
  calc
    _ = ((U.map share).prod (J.map id)).map read := by
      rw [← selector_prod_map,map_comp_eq]
      rfl
    _ = _ := by
      rw [selector_map_id, show U.map share = A from hs]
      exact selector_noisy_joint A J (fun m => erasedWord s (enc m))
        (dmcPrecomp (halfErasure.power n) enc) (fun m b => erasedMarginal_pmf_word s (enc m) b)

theorem selector_estError_dmc [NeZero M] (enc : Fin M → Fin n → Bool)
    (dec : (Fin n → Option Bool) → Fin M) :
    estErrorProb ((dmcPrecomp (halfErasure.power n) enc).joint ProbDist.uniform) dec =
      dmcAvgError halfErasure n M enc dec := by
  classical
  unfold estErrorProb dmcAvgError
  rw [ite_eq_right (NeZero.ne M), Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : dec y = m <;> simp [h,DMC.joint,dmcPrecomp,ProbDist.uniform]

private theorem selector_parallel_bob_law [NeZero M] (enc : Fin M → Fin n → Bool) (s : Fin 2) :
    (selectorTrial (selectorParallelLaw enc) s).map (fun t => (t.1,fun i => (t.2.2 i).1)) =
      ((ProbDist.uniform : ProbDist (Fin M × Fin M)).prod
        (ProbDist.uniform : ProbDist (Fin n → Fin 2))).map
          (fun t => (t.1.1,fun i => bob (selectorParallelInput enc t.1.1 t.1.2 i) (t.2 i))) := by
  unfold selectorTrial selectorParallelLaw
  rw [map_comp_eq, ← selector_map_id (ProbDist.uniform (α := Fin n → Fin 2)),
    ← selector_prod_map, map_comp_eq, selector_map_id]
  rfl

theorem selector_parallel_message_uniform [NeZero M] (enc : Fin M → Fin n → Bool) (s : Fin 2) :
    ((selectorTrial (selectorParallelLaw enc) s).map
      (fun t => (t.1,fun i => (t.2.2 i).1))).fst = ProbDist.uniform := by
  rw [selector_parallel_bob_law, ← map_fst_eq_fst,map_comp_eq]
  let P : ProbDist (Fin M × Fin M) := ProbDist.uniform
  let J : ProbDist (Fin n → Fin 2) := ProbDist.uniform
  change (P.prod J).map (fun p => p.1.1) = _
  rw [← show ((P.prod J).map Prod.fst).map Prod.fst = (P.prod J).map (fun p => p.1.1) by
    rw [map_comp_eq]; rfl, map_fst_eq_fst,map_fst_eq_fst]
  have hprod {A B : Type} [Fintype A] [Fintype B] (R : ProbDist A) (S : ProbDist B) :
      (R.prod S).fst = R := by
    apply selector_dist_ext
    intro x
    change (∑ y, R.pmf x * S.pmf y) = _
    rw [← Finset.mul_sum,S.sum_one,mul_one]
  calc
    _ = P.fst := congrArg (fun R : ProbDist (Fin M × Fin M) => R.fst) (hprod P J)
    _ = _ := by
      unfold P
      rw [selector_uniform_pair (M := M)]
      exact hprod (ProbDist.uniform : ProbDist (Fin M)) (ProbDist.uniform : ProbDist (Fin M))

/-- The state-independent decoder has average error bounded by the sum of its
two outer erasure-code errors. This uses marginal laws and holds even though
the erasures of the two shares at each channel use are complementary. -/
theorem selector_parallel_error [NeZero M] (enc : Fin M → Fin n → Bool)
    (dec : (Fin n → Option Bool) → Fin M) (s : Fin 2) :
    estErrorProb ((selectorTrial (selectorParallelLaw enc) s).map
      (fun t => (t.1,fun i => (t.2.2 i).1))) (selectorParallelDecode dec) ≤
      2 * dmcAvgError halfErasure n M enc dec := by
  classical
  let Q := (ProbDist.uniform : ProbDist (Fin M × Fin M)).prod
      (ProbDist.uniform : ProbDist (Fin n → Fin 2))
  let y (t : (Fin M × Fin M) × (Fin n → Fin 2)) :=
    fun i => bob (selectorParallelInput enc t.1.1 t.1.2 i) (t.2 i)
  let p (t : (Fin M × Fin M) × (Fin n → Fin 2)) :=
    selectorParallelDecode dec (y t) ≠ t.1.1
  let bad (j : Fin 2) (t : (Fin M × Fin M) × (Fin n → Fin 2)) :=
    dec (selectorRead j (y t)) ≠ selectorShare M j t.1.1 t.1.2
  rw [selector_parallel_bob_law,selector_estError_event]
  change selectorEvent (Q.map (fun t => (t.1.1,y t))) (fun a => selectorParallelDecode dec a.2 ≠ a.1) ≤ _
  rw [selector_event_map]
  change selectorEvent Q p ≤ _
  have herr (j : Fin 2) : selectorEvent Q (bad j) = dmcAvgError halfErasure n M enc dec := by
    let f (t : (Fin M × Fin M) × (Fin n → Fin 2)) :=
      (selectorShare M j t.1.1 t.1.2,selectorRead j (y t))
    change selectorEvent Q ((fun a : Fin M × (Fin n → Option Bool) => dec a.2 ≠ a.1) ∘ f) = _
    rw [← selector_event_map]
    have hf : Q.map f = (dmcPrecomp (halfErasure.power n) enc).joint ProbDist.uniform := by
      unfold f y
      simp_rw [selector_read_parallel]
      exact selector_share_with_tags enc j
    rw [hf, ← selector_estError_event]
    exact selector_estError_dmc enc dec
  refine (selector_event_union_le Q (q := bad 0) (r := bad 1) ?_).trans_eq ?_
  · intro t ht
    by_contra hb
    have h0 : dec (selectorRead 0 (y t)) = selectorShare M 0 t.1.1 t.1.2 :=
      not_ne_iff.mp ((not_or.mp hb).1)
    have h1 : dec (selectorRead 1 (y t)) = selectorShare M 1 t.1.1 t.1.2 :=
      not_ne_iff.mp ((not_or.mp hb).2)
    apply ht
    change dec (selectorRead 1 (y t)) - dec (selectorRead 0 (y t)) = t.1.1
    rw [h0,h1]
    simpa [selectorShare,show (1 : Fin 2) ≠ 0 by decide] using
      add_sub_cancel_right t.1.1 t.1.2
  · rw [herr,herr]
    ring

end InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof
