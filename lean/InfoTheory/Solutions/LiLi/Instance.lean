import InfoTheory.Solutions.LiLi.Glue
import InfoTheory.Solutions.LiLi.BitSound

/-!
# Li–Li disproof: the Braverman–He network in the Core models

* `bhNet : UndirectedMultipleUnicast (Fin 182)`: the 735-edge, 157-session Braverman–He
  network (unit capacities, `cap u v := [out u v ∨ out v u]`, symmetric by construction).
* `coding_fact : 19/20 ≤ undirectedCodingThroughput bhNet`: three parallel copies of the
  Braverman–He `𝔽₉` code, run as one causal linear code over `𝔽₉³` (729 ≤ 2¹⁰ symbols per
  edge use, `N = 10`, one round per vertex in the order `π`).
* `routing_fact : undirectedRoutingThroughput bhNet ≤ 147/157`: the potentials
  `φ_q = min(dist(s_q, ·), 5)` and `∑ cap = 2 · 735`.

All finite facts come from the kernel checks of `BHCheck` (`checkVertices`, `checkSessions`,
`numEdges_eq`), interpreted through the bit-slice soundness lemmas of `BitSound`.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.LiLi.BH

open InfoTheory InfoTheory.Solutions.LiLi

/-! ### Unpacking the kernel checks -/

theorem allIdx_spec {α : Type} (f : Nat → α → Bool) (fallback : α) :
    ∀ (l : List α) (i : Nat), allIdx f i l = true →
      ∀ j < l.length, f (i + j) (l.getD j fallback) = true
  | [], _, _, j, hj => absurd hj (by simp)
  | a :: l, i, h, j, hj => by
    simp only [allIdx, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := allIdx_spec f fallback l (i + 1) h.2 j (by simpa using hj)
      rw [show i + (j + 1) = i + 1 + j by omega]
      simpa using this

theorem vertex_ok {v : Nat} (hv : v < 182) : checkVertex v (getV v) = true := by
  have := allIdx_spec checkVertex default vdata 0 checkVertices v (by rw [vdata_length]; exact hv)
  simpa [getV] using this

theorem sess_ok {q : Nat} (hq : q < 157) : checkSess q (sessOf q) = true := by
  have := allIdx_spec checkSess (0, 0, 0) sess 0 checkSessions q (by rw [sess_length]; exact hq)
  simpa [sessOf] using this

theorem vertex_facts {v : Nat} (hv : v < 182) :
    rndOf v < 182 ∧
    (∀ p ∈ (getV v).outs, p.1 < 182 ∧ rndOf v < rndOf p.1) ∧
    nodupB ((getV v).outs.map (·.1)) = true ∧
    (∀ it ∈ (getV v).known, itemOk v it = true) ∧
    (∀ p ∈ (getV v).outs,
      wf9 p.2.2 = true ∧ p.2.2 = combo p.2.1 ((getV v).known.map (kv v))) := by
  have h := vertex_ok hv
  simp only [checkVertex, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem sess_facts {q : Nat} (hq : q < 157) :
    (sessOf q).1 < 182 ∧ (sessOf q).2.1 < 182 ∧ (sessOf q).1 ≠ (sessOf q).2.1 ∧
    decOk q (sessOf q).2.1 = true ∧
    phi (sessOf q).2.2 (sessOf q).1 = 0 ∧ phi (sessOf q).2.2 (sessOf q).2.1 = 5 ∧
    allIdx (fun u d => d.outs.all (fun p => lip (sessOf q).2.2 u p.1)) 0 vdata = true := by
  have h := sess_ok hq
  simp only [checkSess, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem lip_facts {q : Nat} (hq : q < 157) {u : Nat} (hu : u < 182) :
    ∀ p ∈ (getV u).outs, lip (sessOf q).2.2 u p.1 = true := by
  have := allIdx_spec _ default vdata 0 (sess_facts hq).2.2.2.2.2.2 u (by rw [vdata_length]; exact hu)
  simpa [getV, List.all_eq_true] using this

theorem isOut_iff {u w : Nat} : isOut u w = true ↔ ∃ p ∈ (getV u).outs, p.1 = w := by
  simp [isOut, List.any_eq_true]

theorem findOut_of_isOut {u w : Nat} (h : isOut u w = true) :
    ∃ p, findOut u w = some p ∧ p ∈ (getV u).outs := by
  unfold findOut
  cases hf : (getV u).outs.find? (fun p => p.1 == w) with
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨p, hp, hpw⟩ := List.any_eq_true.1 h
    exact absurd hpw (hf p hp)
  | some p => exact ⟨p, rfl, List.mem_of_find?_eq_some hf⟩

theorem gLookup_ok {u : Nat} (hu : u < 182) (w j : Nat) : ok9 (gLookup u w) j := by
  unfold gLookup
  cases hf : findOut u w with
  | none => exact (zeroV_spec j).1
  | some p =>
    have hp : p ∈ (getV u).outs := List.mem_of_find?_eq_some hf
    exact ok9_of_wf9 ((vertex_facts hu).2.2.2.2 p hp).1 j

/-! ### The network -/

def fin182 (a : Nat) : Fin 182 := ⟨a % 182, Nat.mod_lt _ (by decide)⟩
def fin157 (a : Nat) : Fin 157 := ⟨a % 157, Nat.mod_lt _ (by decide)⟩
theorem fin182_val {a : Nat} (h : a < 182) : (fin182 a).val = a := Nat.mod_eq_of_lt h
theorem fin157_val {a : Nat} (h : a < 157) : (fin157 a).val = a := Nat.mod_eq_of_lt h
theorem fin182_self (v : Fin 182) : fin182 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)

/-- `u` sends to `v` (an oriented physical edge, earlier to later in `π`). -/
def outR (u v : Fin 182) : Prop := isOut u.val v.val = true

instance : DecidableRel outR := fun u v => inferInstanceAs (Decidable (isOut u.val v.val = true))

/-- Round of a vertex: its position in `π`. -/
def roundF (u : Fin 182) : Fin 182 := fin182 (rndOf u.val)

theorem outR_round {u v : Fin 182} (h : outR u v) : rndOf u.val < rndOf v.val := by
  obtain ⟨p, hp, hpv⟩ := isOut_iff.1 h
  have := ((vertex_facts u.isLt).2.1 p hp).2
  rwa [hpv] at this

theorem outR_roundF {u v : Fin 182} (h : outR u v) : roundF u < roundF v := by
  rw [Fin.lt_def, roundF, roundF, fin182_val (vertex_facts u.isLt).1,
    fin182_val (vertex_facts v.isLt).1]
  exact outR_round h

theorem outR_irrefl (u : Fin 182) : ¬ outR u u := fun h => lt_irrefl _ (outR_round h)

theorem outR_asymm {u v : Fin 182} (h : outR u v) : ¬ outR v u :=
  fun h' => lt_asymm (outR_round h) (outR_round h')

/-- The Braverman–He network: 182 vertices, 735 unit-capacity edges, 157 sessions. -/
abbrev bhNet : UndirectedMultipleUnicast (Fin 182) where
  cap u v := if outR u v ∨ outR v u then 1 else 0
  symm u v := by
    by_cases h1 : outR u v <;> by_cases h2 : outR v u <;> simp [h1, h2]
  numPairs := 157
  src q := fin182 (sessOf q.val).1
  dst q := fin182 (sessOf q.val).2.1
  src_ne_dst q := by
    obtain ⟨h1, h2, h3, -⟩ := sess_facts q.isLt
    intro h
    apply h3
    have := congrArg Fin.val h
    rwa [fin182_val h1, fin182_val h2] at this

theorem bhNet_numPairs : bhNet.numPairs = 157 := rfl

theorem dst_val (q : Fin 157) : (bhNet.dst q).val = (sessOf q.val).2.1 :=
  fin182_val (sess_facts q.isLt).2.1

theorem src_val (q : Fin 157) : (bhNet.src q).val = (sessOf q.val).1 :=
  fin182_val (sess_facts q.isLt).1

/-! ### The code over `𝔽₉` -/

def toItem (it : Nat × Nat) : Item (Fin 182) 157 :=
  if it.1 = 0 then .edge (fin182 it.2) else if it.1 = 1 then .src (fin157 it.2) else .zero

def G9 (u v : Fin 182) (j : Fin 157) : F9 := toF9 (gLookup u.val v.val) j.val

def mkRule (cs : List Nat) (kn : List (Nat × Nat)) : List (Item (Fin 182) 157 × F9) :=
  (List.zip cs kn).map fun x => (toItem x.2, coefF9 x.1)

def rule9 (v w : Fin 182) : List (Item (Fin 182) 157 × F9) :=
  match findOut v.val w.val with
  | some p => mkRule p.2.1 (getV v.val).known
  | none => []

def decFind (q : Nat) : Option (Nat × List Nat) :=
  (getV (sessOf q).2.1).decs.find? (fun p => p.1 == q)

def dec9 (q : Fin 157) : List (Item (Fin 182) 157 × F9) :=
  match decFind q.val with
  | some p => mkRule p.2 (getV (sessOf q.val).2.1).known
  | none => []

theorem item_spec {v : Fin 182} {it : Nat × Nat} (hit : it ∈ (getV v.val).known)
    (j : Fin 157) :
    ok9 (kv v.val it) j.val ∧ Item.val G9 v j (toItem it) = toF9 (kv v.val it) j.val := by
  have hok := (vertex_facts v.isLt).2.2.2.1 it hit
  unfold itemOk at hok
  unfold kv toItem
  split_ifs at hok ⊢ with h0 h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨gLookup_ok hok.1 _ _, ?_⟩
    simp only [Item.val, G9, fin182_val hok.1]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    refine ⟨(unitV_spec _ _).1, ?_⟩
    rw [(unitV_spec _ _).2]
    simp only [Item.val, Fin.ext_iff, fin157_val hok.1]
  · exact ⟨(zeroV_spec _).1, by rw [(zeroV_spec _).2]; rfl⟩

theorem item_valid {v : Fin 182} {it : Nat × Nat} (hit : it ∈ (getV v.val).known) :
    Item.Valid outR roundF bhNet.src v (toItem it) := by
  have hok := (vertex_facts v.isLt).2.2.2.1 it hit
  unfold itemOk at hok
  unfold toItem
  split_ifs at hok ⊢ with h0 h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hout : outR (fin182 it.2) v := by
      show isOut (fin182 it.2).val v.val = true
      rw [fin182_val hok.1]; exact hok.2
    exact ⟨hout, outR_roundF hout⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    show fin182 (sessOf (fin157 it.2).val).1 = v
    rw [fin157_val hok.1, hok.2, fin182_self]
  · trivial

theorem mkRule_valid {v : Fin 182} {cs : List Nat} {p : Item (Fin 182) 157 × F9}
    (hp : p ∈ mkRule cs (getV v.val).known) : Item.Valid outR roundF bhNet.src v p.1 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  exact item_valid (List.of_mem_zip hx).2

theorem mkRule_spec (v : Fin 182) (cs : List Nat) (j : Fin 157) :
    toF9 (combo cs ((getV v.val).known.map (kv v.val))) j.val =
      ((mkRule cs (getV v.val).known).map fun p => p.2 * Item.val G9 v j p.1).sum := by
  rw [combo_spec j.isLt]
  · rw [mkRule, List.map_map, List.zip_map_right, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp, Prod.map, id]
    rw [(item_spec (List.of_mem_zip hx).2 j).2]
  · intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
    exact (item_spec hit j).1

theorem rule9_spec {v w : Fin 182} (h : outR v w) (j : Fin 157) :
    G9 v w j = ((rule9 v w).map fun p => p.2 * Item.val G9 v j p.1).sum := by
  obtain ⟨p, hf, hp⟩ := findOut_of_isOut h
  have hc := ((vertex_facts v.isLt).2.2.2.2 p hp).2
  simp only [G9, gLookup, rule9, hf]
  rw [hc]
  exact mkRule_spec v p.2.1 j

theorem rule9_valid {v w : Fin 182} (p) (hp : p ∈ rule9 v w) :
    Item.Valid outR roundF bhNet.src v p.1 := by
  unfold rule9 at hp
  cases hf : findOut v.val w.val with
  | none => simp [hf] at hp
  | some x =>
    simp only [hf] at hp
    exact mkRule_valid hp

theorem dec9_spec (q : Fin 157) (j : Fin 157) :
    (if j = q then (1 : F9) else 0) =
      ((dec9 q).map fun p => p.2 * Item.val G9 (bhNet.dst q) j p.1).sum := by
  have hdec := (sess_facts q.isLt).2.2.2.1
  unfold decOk at hdec
  unfold dec9
  have hd : (sessOf q.val).2.1 = (bhNet.dst q).val := (dst_val q).symm
  cases hf : decFind q.val with
  | none =>
    unfold decFind at hf
    rw [hf] at hdec
    exact absurd hdec (by simp)
  | some p =>
    unfold decFind at hf
    rw [hf, beq_iff_eq] at hdec
    simp only
    have h1 := congrArg (fun x => toF9 x j.val) hdec
    rw [(unitV_spec _ _).2] at h1
    rw [hd] at h1 ⊢
    rw [fin182_self]
    rw [← mkRule_spec (bhNet.dst q) p.2 j, ← h1]
    simp only [Fin.ext_iff]

theorem dec9_valid (q : Fin 157) (p) (hp : p ∈ dec9 q) :
    Item.Valid outR roundF bhNet.src (bhNet.dst q) p.1 := by
  unfold dec9 at hp
  cases hf : decFind q.val with
  | none => simp [hf] at hp
  | some x =>
    simp only [hf] at hp
    rw [show (sessOf q.val).2.1 = (bhNet.dst q).val from (dst_val q).symm] at hp
    exact mkRule_valid hp

/-! ### Three parallel copies: the code over `𝔽₉³` -/

instance : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3) (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm

theorem card_F9 : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0)]
  simp [ZMod.card]

abbrev R3 := Fin 3 → F9

theorem card_R3 : Fintype.card R3 = 729 := by
  simp [R3, card_F9]

def δ : F9 →+* R3 := Pi.constRingHom (Fin 3) F9

def Gc (u v : Fin 182) (j : Fin 157) : R3 := δ (G9 u v j)

def liftL (L : List (Item (Fin 182) 157 × F9)) : List (Item (Fin 182) 157 × R3) :=
  L.map fun p => (p.1, δ p.2)

theorem liftL_valid {v : Fin 182} {L : List (Item (Fin 182) 157 × F9)}
    (h : ∀ p ∈ L, Item.Valid outR roundF bhNet.src v p.1) :
    ∀ p ∈ liftL L, Item.Valid outR roundF bhNet.src v p.1 := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  exact h x hx

theorem rpow_bound : (2 : ℝ) ^ ((10 : ℝ) * (19 / 20)) ≤ 729 := by
  have h1 : (10 : ℝ) * (19 / 20) = (19 : ℝ) / 2 := by norm_num
  rw [h1]
  have hx0 : 0 ≤ (2 : ℝ) ^ ((19 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  have hx2 : ((2 : ℝ) ^ ((19 : ℝ) / 2)) ^ 2 = 2 ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith

/-- **Coding fact.** -/
theorem coding_fact : (19 / 20 : ℝ) ≤ undirectedCodingThroughput bhNet := by
  refine coding_ge_of_linear (R := R3) bhNet (by rw [bhNet_numPairs]; norm_num) 182
    (by norm_num) roundF outR Gc (fun v w => liftL (rule9 v w)) (fun q => liftL (dec9 q))
    outR_irrefl ?_ ?_ ?_ ?_ ?_ 10 (by norm_num) (by rw [card_R3]; norm_num) (19 / 20)
    (by norm_num) ?_
  · intro u v _
    show _ ≤ (if outR u v ∨ outR v u then 1 else 0)
    by_cases h1 : outR u v
    · simp [h1, outR_asymm h1]
    · by_cases h2 : outR v u <;> simp [h1, h2]
  · intro v w _ p hp
    exact liftL_valid (fun x hx => rule9_valid x hx) p hp
  · intro v w h j
    exact lift_rule δ G9 v (rule9 v w) (G9 v w) (rule9_spec h) j
  · intro q p hp
    exact liftL_valid (fun x hx => dec9_valid q x hx) p hp
  · intro q j
    have h := lift_rule δ G9 (bhNet.dst q) (dec9 q) (fun j => if j = q then (1 : F9) else 0)
      (dec9_spec q) j
    change (if j = q then (1 : R3) else 0) =
      ((liftL (dec9 q)).map fun p =>
        p.2 * Item.val (fun u v i => δ (G9 u v i)) (bhNet.dst q) j p.1).sum
    simpa only [liftL, apply_ite, map_one, map_zero] using h
  · rw [card_R3]
    have := rpow_bound
    push_cast
    linarith

/-! ### Routing -/

theorem count_any {α : Type} {n : ℕ} :
    ∀ (L : List (ℕ × α)), nodupB (L.map (·.1)) = true → (∀ p ∈ L, p.1 < n) →
      ∑ v : Fin n, (if (L.any fun p => p.1 == v.val) = true then 1 else 0 : ℕ) = L.length
  | [], _, _ => by simp
  | a :: L, hnd, hlt => by
    simp only [List.map_cons, nodupB, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    have ih := count_any L hnd.2 (fun p hp => hlt p (by simp [hp]))
    have ha := hlt a (by simp)
    have hsplit : ∀ v : Fin n,
        (if ((a :: L).any fun p => p.1 == v.val) = true then 1 else 0 : ℕ) =
        (if a.1 = v.val then 1 else 0) +
          (if (L.any fun p => p.1 == v.val) = true then 1 else 0) := by
      intro v
      by_cases hv : a.1 = v.val
      · have hno : (L.any fun p => p.1 == v.val) = false := by
          rw [← hv]
          rcases h : L.any (fun p => p.1 == a.1) with _ | _
          · rfl
          · exfalso
            obtain ⟨p, hp, hpa⟩ := List.any_eq_true.1 h
            have hmem : a.1 ∈ L.map (·.1) := List.mem_map.2 ⟨p, hp, by simpa using hpa⟩
            have : (L.map (·.1)).contains a.1 = true := by simpa using hmem
            rw [hnd.1] at this
            exact Bool.false_ne_true this
        simp [List.any_cons, hv, hno]
      · have hbeq : (a.1 == v.val) = false := beq_eq_false_iff_ne.mpr hv
        rw [List.any_cons, hbeq, Bool.false_or, ite_eq_right hv, zero_add]
    rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_add_distrib, ih]
    have h1 : ∑ v : Fin n, (if a.1 = v.val then 1 else 0 : ℕ) = 1 := by
      rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp
      · intro b _ hb
        simp only [ite_eq_right_iff]
        intro h
        exact absurd (Fin.ext h.symm) hb
      · simp
    rw [h1, List.length_cons]
    omega

theorem sum_outs : ∑ u : Fin 182, (getV u.val).outs.length = 735 := by
  rw [Fin.sum_univ_eq_sum_range (fun u => (getV u).outs.length) 182]
  exact numEdges_eq

theorem sum_out_row (u : Fin 182) :
    ∑ v : Fin 182, (if outR u v then 1 else 0 : ℕ) = (getV u.val).outs.length := by
  have := count_any (n := 182) (getV u.val).outs (vertex_facts u.isLt).2.2.1
    (fun p hp => ((vertex_facts u.isLt).2.1 p hp).1)
  rw [← this]
  rfl

theorem sum_cap : ∑ u : Fin 182, ∑ v : Fin 182, (bhNet.cap u v : ℝ) = 1470 := by
  have hcap : ∀ u v, bhNet.cap u v =
      (if outR u v then 1 else 0) + (if outR v u then 1 else 0) := by
    intro u v
    show (if outR u v ∨ outR v u then 1 else 0) = _
    by_cases h1 : outR u v
    · simp [h1, outR_asymm h1]
    · by_cases h2 : outR v u <;> simp [h1, h2]
  have hN : ∑ u : Fin 182, ∑ v : Fin 182, bhNet.cap u v = 1470 := by
    have hsum : ∑ u : Fin 182, ∑ v : Fin 182, bhNet.cap u v =
        ∑ u : Fin 182, ∑ v : Fin 182,
          ((if outR u v then 1 else 0) + (if outR v u then 1 else 0)) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hcap u v
    rw [hsum]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun u v => if outR v u then 1 else 0)]
    simp only [sum_out_row, sum_outs]
  exact_mod_cast hN

def φ (q : Fin 157) (v : Fin 182) : ℝ := (phi (sessOf q.val).2.2 v.val : ℝ)

theorem lip_le {q : Fin 157} {u v : Fin 182} (h : outR u v) :
    phi (sessOf q.val).2.2 v.val ≤ phi (sessOf q.val).2.2 u.val + 1 ∧
      phi (sessOf q.val).2.2 u.val ≤ phi (sessOf q.val).2.2 v.val + 1 := by
  obtain ⟨p, hp, hpv⟩ := isOut_iff.1 h
  have := lip_facts q.isLt u.isLt p hp
  rw [hpv] at this
  simp only [lip, Bool.and_eq_true, Nat.ble_eq] at this
  exact ⟨this.2, this.1⟩

/-- **Routing fact.** -/
theorem routing_fact : undirectedRoutingThroughput bhNet ≤ 147 / 157 := by
  have h := routing_mul_le_of_potential bhNet (by rw [bhNet_numPairs]; norm_num) 5
    (by norm_num) φ ?_ ?_ ?_
  · rw [sum_cap, bhNet_numPairs] at h
    push_cast at h
    linarith
  · intro q
    show (phi (sessOf q.val).2.2 (bhNet.src q).val : ℝ) = 0
    rw [src_val q, (sess_facts q.isLt).2.2.2.2.1]; simp
  · intro q
    show (phi (sessOf q.val).2.2 (bhNet.dst q).val : ℝ) = 5
    rw [dst_val q, (sess_facts q.isLt).2.2.2.2.2.1]; simp
  · intro q u v hc
    have hc' : outR u v ∨ outR v u := by
      by_contra hn
      exact hc (ite_eq_right hn)
    show (phi (sessOf q.val).2.2 v.val : ℝ) - phi (sessOf q.val).2.2 u.val ≤ 1
    rcases hc' with h | h
    · have := (lip_le (q := q) h).1
      have : (phi (sessOf q.val).2.2 v.val : ℝ) ≤ phi (sessOf q.val).2.2 u.val + 1 := by
        exact_mod_cast this
      linarith
    · have := (lip_le (q := q) h).2
      have : (phi (sessOf q.val).2.2 v.val : ℝ) ≤ phi (sessOf q.val).2.2 u.val + 1 := by
        exact_mod_cast this
      linarith

end InfoTheory.Solutions.LiLi.BH
