import InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport.Erasure

open scoped BigOperators

namespace InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport

open Bridge Known.Operational

set_option maxHeartbeats 1000000

abbrev Encoder (n : ℕ) (M R : Type*) :=
  ∀ i : Fin n, M → R → (Fin i.val → Output) → Symbol

abbrev FeedbackSample (n : ℕ) (M R : Type*) := ((M × R) × Mask n) × Mask n

variable {n : ℕ} {M R : Type*} [Fintype M] [Fintype R]

noncomputable def source (P : ProbDist M) (Pr : ProbDist R) : ProbDist (FeedbackSample n M R) :=
  ((P.prod Pr).prod (fairMask n)).prod (fairMask n)

def input (enc : Encoder n M R) (mr : M × R) (b : Mask n) (i : Fin n) : Symbol :=
  enc i mr.1 mr.2 (fun j =>
    let k : Fin n := ⟨j.val, j.isLt.trans i.isLt⟩
    erase (input enc mr b k) (b k))
termination_by i.val

def message (s : FeedbackSample n M R) : M := s.1.1.1

def bobMask (s : FeedbackSample n M R) : Mask n := s.1.2

def eveMask (s : FeedbackSample n M R) : Mask n := s.2

def word (enc : Encoder n M R) (s : FeedbackSample n M R) : Fin n → Symbol :=
  input enc s.1.1 s.1.2

def bob (enc : Encoder n M R) (s : FeedbackSample n M R) : Fin n → Output :=
  eraseBlock (word enc s) (bobMask s)

def eve (enc : Encoder n M R) (s : FeedbackSample n M R) : Fin n → Output :=
  eraseBlock (word enc s) (eveMask s)

omit [Fintype M] [Fintype R] in
theorem word_step (enc : Encoder n M R) (s : FeedbackSample n M R) (i : Fin n) :
    word enc s i = enc i s.1.1.1 s.1.1.2 (history i (bob enc s)) := by
  unfold word
  rw [input]
  rfl

omit [Fintype M] [Fintype R] in
private theorem input_causal (enc : Encoder n M R) (mr : M × R) (b b' : Mask n)
    (i : Fin n) (h : ∀ j : Fin n, j < i → b j = b' j) :
    input enc mr b i = input enc mr b' i := by
  rw [input, input]
  congr 1
  funext j
  let k : Fin n := ⟨j.val, j.isLt.trans i.isLt⟩
  have hk : k < i := j.isLt
  change erase (input enc mr b k) (b k) = erase (input enc mr b' k) (b' k)
  rw [h k hk, input_causal enc mr b b' k (fun l hl => h l (hl.trans hk))]
termination_by i.val

/-- Independence of the current masks from every function of the message, private
randomness and past masks. -/
theorem fresh {C : Type*} [Fintype C] (P : ProbDist M) (Pr : ProbDist R) (i : Fin n)
    (u : FeedbackSample n M R → C)
    (hu : ∀ s t, s.1.1 = t.1.1 →
      (∀ j : Fin n, j < i → s.1.2 j = t.1.2 j ∧ s.2 j = t.2 j) → u s = u t) :
    (source P Pr).map (fun s => (u s, bobMask s i, eveMask s i)) =
      ((source P Pr).map u).prod (fair.prod fair) := by
  let Tail := {j : Fin n // j ≠ i} → Bool
  let cut : Mask n ≃ Bool × Tail := Equiv.funSplitAt i Bool
  let shuffle : Mask n × Mask n ≃ (Tail × Tail) × (Bool × Bool) :=
    (Equiv.prodCongr cut cut).trans
      ⟨fun p => ((p.1.2,p.2.2),(p.1.1,p.2.1)), fun p => ((p.2.1,p.1.1),(p.2.2,p.1.2)),
        fun _ => rfl, fun _ => rfl⟩
  let group : FeedbackSample n M R ≃ (M × R) × (Mask n × Mask n) := Equiv.prodAssoc _ _ _
  let split : FeedbackSample n M R ≃ ((M × R) × (Tail × Tail)) × (Bool × Bool) :=
    (group.trans (Equiv.prodCongr (Equiv.refl _) shuffle)).trans (Equiv.prodAssoc _ _ _).symm
  let S := source (n := n) P Pr
  let V := (P.prod Pr).prod (ProbDist.uniform : ProbDist (Tail × Tail))
  have hsplit : S.map split = V.prod (fair.prod fair) := by
    have hgroup : S.map group = (P.prod Pr).prod ((fairMask n).prod (fairMask n)) := by
      apply Known.Operational.probDist_eq_of_pmf
      rintro ⟨mr, b, e⟩
      rw [map_equiv_pmf]
      change (P.pmf mr.1 * Pr.pmf mr.2 * (fairMask n).pmf b) * (fairMask n).pmf e =
        (P.pmf mr.1 * Pr.pmf mr.2) * ((fairMask n).pmf b * (fairMask n).pmf e)
      ring
    change S.map ((Equiv.prodAssoc (M × R) (Tail × Tail) (Bool × Bool)).symm ∘
      (fun t => (id t.1, shuffle t.2)) ∘ group) = _
    rw [← map_comp_eq, ← map_comp_eq, hgroup, map_prod', map_id']
    rw [fairMask, prod_uniform, map_uniform_equiv, ← prod_uniform]
    have hf : (ProbDist.uniform : ProbDist (Bool × Bool)) = fair.prod fair := by
      rw [fair_uniform, prod_uniform]
    rw [hf]
    apply Known.Operational.probDist_eq_of_pmf
    rintro ⟨⟨mr, b, e⟩, b₀, e₀⟩
    rw [map_equiv_pmf]
    change (P.pmf mr.1 * Pr.pmf mr.2) *
      ((ProbDist.uniform : ProbDist (Tail × Tail)).pmf (b,e) * (fair.prod fair).pmf (b₀,e₀)) =
      (P.pmf mr.1 * Pr.pmf mr.2 * (ProbDist.uniform : ProbDist (Tail × Tail)).pmf (b,e)) *
        (fair.prod fair).pmf (b₀,e₀)
    ring
  let u' (a : (M × R) × (Tail × Tail)) : C := u (split.symm (a, false, false))
  have hu' : ∀ s : FeedbackSample n M R, u s = u' (split s).1 := by
    intro s
    apply hu
    · rfl
    · intro j hj
      have hji : j ≠ i := ne_of_lt hj
      constructor <;> simp [split, group, shuffle, cut, Equiv.funSplitAt, Equiv.piSplitAt, hji]
  have hg : ∀ s : FeedbackSample n M R, (split s).2 = (bobMask s i, eveMask s i) :=
    fun _ => rfl
  have hmap := congrArg (ProbDist.map (fun t => (u' t.1, id t.2))) hsplit
  rw [map_comp_eq, map_prod', map_id'] at hmap
  have hm : S.map u = V.map u' := by
    have := congrArg ProbDist.fst hmap
    simpa only [fst_map_pair, Function.comp_def, ← hu', prod_fst'] using this
  simpa only [Function.comp_def, ← hu', hg, id_eq, ← hm] using hmap

theorem fresh_word_history (P : ProbDist M) (Pr : ProbDist R) (enc : Encoder n M R)
    (i : Fin n) {C : Type*} [Fintype C]
    (context : M → (Fin i.val → Output) → (Fin i.val → Output) → C) :
    let S := source (n := n) P Pr
    let c := fun s => context (message s) (history i (bob enc s)) (history i (eve enc s))
    S.map (fun s => ((c s, word enc s i), bobMask s i, eveMask s i)) =
      (S.map (fun s => (c s, word enc s i))).prod (fair.prod fair) := by
  dsimp only
  apply fresh
  rintro ⟨⟨mr, b⟩, e⟩ ⟨⟨mr', b'⟩, e'⟩ heq he
  change mr = mr' at heq
  subst mr'
  change (∀ j : Fin n, j < i → b j = b' j ∧ e j = e' j) at he
  have hi (k : Fin n) (hk : k ≤ i) : input enc mr b k = input enc mr b' k :=
    input_causal enc mr b b' k (fun l hl => (he l (hl.trans_le hk)).1)
  have hY : history i (bob enc ((mr,b),e)) = history i (bob enc ((mr,b'),e')) := by
    funext j
    let k : Fin n := ⟨j.val, j.isLt.trans i.isLt⟩
    change erase (input enc mr b k) (b k) = erase (input enc mr b' k) (b' k)
    rw [hi k (le_of_lt j.isLt), (he k j.isLt).1]
  have hZ : history i (eve enc ((mr,b),e)) = history i (eve enc ((mr,b'),e')) := by
    funext j
    let k : Fin n := ⟨j.val, j.isLt.trans i.isLt⟩
    change erase (input enc mr b k) (e k) = erase (input enc mr b' k) (e' k)
    rw [hi k (le_of_lt j.isLt), (he k j.isLt).2]
  change (context mr.1 _ _, input enc mr b i) = (context mr.1 _ _, input enc mr b' i)
  rw [hY, hZ, hi i le_rfl]

theorem source_bobMask (P : ProbDist M) (Pr : ProbDist R) :
    (source (n := n) P Pr).map bobMask = fairMask n := by
  change (source (n := n) P Pr).map (Prod.snd ∘ Prod.fst) = _
  rw [← map_comp_eq, map_fst_eq_fst, source, prod_fst', map_snd_eq_snd, prod_snd']

theorem source_eveMask (P : ProbDist M) (Pr : ProbDist R) :
    (source (n := n) P Pr).map eveMask = fairMask n := by
  exact (map_snd_eq_snd _).trans (prod_snd' _ _)

theorem source_word_eveMask (P : ProbDist M) (Pr : ProbDist R) (enc : Encoder n M R) :
    (source P Pr).map (fun s => (word enc s, eveMask s)) =
      ((source P Pr).map (word enc)).prod (fairMask n) := by
  let f (a : (M × R) × Mask n) := input enc a.1 a.2
  change (source P Pr).map (fun s => (f s.1, id s.2)) = _
  rw [source, map_prod', map_id']
  change _ = ((((P.prod Pr).prod (fairMask n)).prod (fairMask n)).map (f ∘ Prod.fst)).prod _
  rw [← map_comp_eq, map_fst_eq_fst, prod_fst']

omit [Fintype M] [Fintype R] in
private theorem fixed_outputs (enc : Encoder n M R) (mr : M × R) (y z : Fin n → Output) :
    (bob enc ((mr, flags y), flags z) = y ∧ eve enc ((mr, flags y), flags z) = z) ↔
      ∀ i : Fin n, erase (enc i mr.1 mr.2 (history i y)) (flag (y i)) = y i ∧
        erase (enc i mr.1 mr.2 (history i y)) (flag (z i)) = z i := by
  constructor
  · rintro ⟨hy, hz⟩ i
    have hyi := congrFun hy i
    have hzi := congrFun hz i
    change erase (word enc ((mr, flags y), flags z) i) (flag (y i)) = y i at hyi
    change erase (word enc ((mr, flags y), flags z) i) (flag (z i)) = z i at hzi
    rw [word_step, hy] at hyi hzi
    exact ⟨hyi,hzi⟩
  · intro h
    have hyi (i : Fin n) : bob enc ((mr, flags y), flags z) i = y i := by
      refine (measure (fun j : Fin n => j.val)).wf.induction
        (C := fun j => bob enc ((mr, flags y), flags z) j = y j) i ?_
      intro i ih
      change erase (word enc ((mr, flags y), flags z) i) (flag (y i)) = y i
      rw [word_step]
      have hh : history i (bob enc ((mr, flags y), flags z)) = history i y := by
        funext j
        exact ih ⟨j.val, j.isLt.trans i.isLt⟩ j.isLt
      rw [hh]
      exact (h i).1
    have hy := funext hyi
    refine ⟨hy, funext fun i => ?_⟩
    change erase (word enc ((mr, flags y), flags z) i) (flag (z i)) = z i
    rw [word_step, hy]
    exact (h i).2

omit [Fintype M] [Fintype R] in
private theorem fixed_likelihood (enc : Encoder n M R) (mr : M × R) (y z : Fin n → Output) :
    (∏ i : Fin n, equalErasure.trans (enc i mr.1 mr.2 (history i y)) (y i,z i)) =
      if bob enc ((mr, flags y), flags z) = y ∧ eve enc ((mr, flags y), flags z) = z
      then (1 / 4 : ℝ) ^ n else 0 := by
  classical
  by_cases h : bob enc ((mr, flags y), flags z) = y ∧ eve enc ((mr, flags y), flags z) = z
  · rw [ite_eq_left h]
    have hh := (fixed_outputs enc mr y z).mp h
    simp [hh, equalErasure_trans, Finset.prod_const]
  · rw [ite_eq_right h]
    have hh := fun hv => h ((fixed_outputs enc mr y z).mpr hv)
    obtain ⟨i, hi⟩ := not_forall.mp hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [equalErasure_trans, ite_eq_right hi])

/-- The independent-mask sampling construction gives the frozen causal product law. -/
theorem source_joint (P : ProbDist M) (Pr : ProbDist R) (enc : Encoder n M R)
    (m : M) (y z : Fin n → Output) :
    ((source P Pr).map (fun s => (message s, bob enc s, eve enc s))).pmf (m,y,z) =
      P.pmf m * ∑ r, Pr.pmf r *
        ∏ i : Fin n, equalErasure.trans (enc i m r (history i y)) (y i,z i) := by
  classical
  simp only [ProbDist.map, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (flags y)]
    · rw [Finset.sum_eq_single (flags z)]
      · have hl := fixed_likelihood enc (m,r) y z
        dsimp only at hl
        rw [hl]
        simp only [message, Prod.mk.injEq, true_and]
        split_ifs
        · simp only [source, ProbDist.prod, fairMask_pmf, mul_assoc]
          rw [← mul_pow]
          norm_num
        · simp
      · intro e _ he
        apply ite_eq_right
        intro hh
        have hz := (Prod.mk.inj hh).2
        have hze := (Prod.mk.inj hz).2
        exact he (by simpa [eve, eveMask] using congrArg flags hze)
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun e _ => ite_eq_right ?_
      intro hh
      have hy := (Prod.mk.inj (Prod.mk.inj hh).2).1
      exact hb (by simpa [bob, bobMask] using congrArg flags hy)
    · simp
  · intro m' _ hm'
    simp [message, hm']
  · simp

/-- The message marginal of the operational law, by causal-product normalization. -/
theorem frozen_message_marginal (P : ProbDist M) (Pr : ProbDist R) (enc : Encoder n M R)
    (Q : ProbDist (M × (Fin n → Output) × (Fin n → Output)))
    (hQ : ∀ m y z, Q.pmf (m,y,z) = P.pmf m * ∑ r, Pr.pmf r *
      ∏ i : Fin n, equalErasure.trans (enc i m r (history i y)) (y i,z i)) :
    Q.fst = P := by
  classical
  apply Known.Operational.probDist_eq_of_pmf
  intro m
  change (∑ t : (Fin n → Output) × (Fin n → Output), Q.pmf (m,t)) = _
  simp_rw [hQ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hnorm (r : R) : (∑ t : (Fin n → Output) × (Fin n → Output),
    ∏ i : Fin n, equalErasure.trans (enc i m r (history i t.1)) (t.1 i,t.2 i)) = 1 := by
    let e : ((Fin n → Output) × (Fin n → Output)) ≃ (Fin n → Output × Output) :=
      ⟨fun p i => (p.1 i,p.2 i), fun w => (fun i => (w i).1, fun i => (w i).2),
        fun _ => rfl, fun _ => rfl⟩
    let K (i : Fin n) (h : Fin i.val → Output × Output) (v : Output × Output) : ℝ :=
      equalErasure.trans (enc i m r (fun j => (h j).1)) v
    let g (w : Fin n → Output × Output) : ℝ := ∏ i : Fin n, K i (history i w) (w i)
    change (∑ t, g (e t)) = 1
    rw [e.sum_comp g]
    have hK (i : Fin n) (h : Fin i.val → Output × Output) : ∑ v, K i h v = 1 :=
      equalErasure.sum_one (enc i m r (fun j => (h j).1))
    exact feedbackCausalProd_sum_one (β := Output × Output) n K hK
  calc
    _ = P.pmf m * (∑ r : R, Pr.pmf r * (∑ t : (Fin n → Output) × (Fin n → Output), ∏ i : Fin n,
        equalErasure.trans (enc i m r (history i t.1)) (t.1 i,t.2 i))) := by
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    _ = _ := by simp [hnorm, Pr.sum_one]

end InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport
