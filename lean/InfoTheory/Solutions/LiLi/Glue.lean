import InfoTheory.Problems.UndirectedNetworkCodingLiLi
import InfoTheory.Known.Certificates.UndirectedNetworkCodingLiLi

/-!
# Li–Li disproof: soundness glue for the Core models

Generic facts about the frozen Core definitions `undirectedRoutingThroughput` and
`undirectedCodingThroughput` (`InfoTheory/Core/Coding.lean`), used to refute
`InfoTheory.Problems.UndirectedNetworkCodingLiLi.Statement` on the Braverman–He instance.

* `not_statement_of_facts` — the top-level reduction: one network with
  `routing ≤ r < coding` refutes the Statement.
* `routing_mul_le_of_potential` — the distance/potential bound for fractional routing:
  if for every session `i` a potential `φ i` is `0` at `sᵢ`, `D` at `tᵢ` and increases by at
  most `1` across every edge of positive capacity, then
  `λ_route · (2 · D · k) ≤ ∑ᵤ ∑ᵥ c(u, v)` (the right side is twice the total capacity).
* `coding_ge_of_linear` — any causal *linear* network code over a finite commutative ring `R`,
  given by global coding vectors `G u v ∈ R^k` and local rules (each transmitted vector is an
  `R`-combination of the vectors a vertex already knows, each sink's unit vector is a combination
  of what the sink knows), yields `λ ≤ λ_code` whenever `|R| ≥ 2^{Nλ}` and `|R| ≤ 2^N`.
  The code is run with one round per vertex (`round`), each oriented edge used once.
* `lift_rule` — moves such local rules along a ring homomorphism (used to run three parallel
  copies of an `𝔽₉` code as one code over `𝔽₉³`).
-/

open scoped BigOperators

namespace InfoTheory.Solutions.LiLi

open InfoTheory
open InfoTheory.Known.Certificates.UndirectedNetworkCodingLiLi

/-! ### Top-level reduction -/

/-- One network with `λ_route ≤ r < λ_code` refutes the Li–Li Statement. -/
theorem not_statement_of_facts {n : ℕ} (net : UndirectedMultipleUnicast (Fin n))
    (hk : 0 < net.numPairs) (r : ℝ)
    (hcode : r < undirectedCodingThroughput net)
    (hroute : undirectedRoutingThroughput net ≤ r) :
    ¬ InfoTheory.Problems.UndirectedNetworkCodingLiLi.Statement := by
  intro h
  have := h n net hk net.src_ne_dst
  linarith

/-! ### Routing: the potential (distance) bound -/

theorem routing_mul_le_of_potential {V : Type*} [Fintype V] (net : UndirectedMultipleUnicast V)
    (hk : 0 < net.numPairs) (D : ℝ) (hD : 0 < D) (φ : Fin net.numPairs → V → ℝ)
    (hs : ∀ i, φ i (net.src i) = 0) (ht : ∀ i, φ i (net.dst i) = D)
    (hlip : ∀ i u v, net.cap u v ≠ 0 → φ i v - φ i u ≤ 1) :
    undirectedRoutingThroughput net * (2 * D * net.numPairs) ≤
      ∑ u : V, ∑ v : V, (net.cap u v : ℝ) := by
  have hkR : (0 : ℝ) < net.numPairs := by exact_mod_cast hk
  have hpos : (0 : ℝ) < 2 * D * net.numPairs := by positivity
  rw [← le_div_iff₀ hpos]
  apply csSup_le ⟨0, routing_set_zero_mem net⟩
  rintro lam ⟨-, flow, hnn, hcap, hcons, hsrc⟩
  rw [le_div_iff₀ hpos]
  have hzero : ∀ i u v, net.cap u v = 0 → flow i u v = 0 := by
    intro i u v h0
    have h1 := hcap u v
    rw [h0, Nat.cast_zero] at h1
    have h2 : flow i u v + flow i v u ≤ 0 :=
      le_trans (Finset.single_le_sum (f := fun j => flow j u v + flow j v u)
        (fun j _ => add_nonneg (hnn _ _ _) (hnn _ _ _)) (Finset.mem_univ i)) h1
    linarith [hnn i u v, hnn i v u]
  have hsess : ∀ i, D * lam ≤ ∑ u : V, ∑ v : V, flow i u v := by
    intro i
    set Δ : V → ℝ := fun v => ∑ u : V, flow i u v - ∑ u : V, flow i v u with hΔ
    have hne := net.src_ne_dst i
    have hΔ0 : ∀ v, v ≠ net.src i → v ≠ net.dst i → Δ v = 0 := fun v h1 h2 => by
      simp only [hΔ, hcons i v h1 h2, sub_self]
    have hΔs : Δ (net.src i) = -lam := by simp only [hΔ]; linarith [hsrc i]
    have hsum : ∑ v : V, Δ v = 0 := by
      simp only [hΔ, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      ring
    have hsplit : ∑ v : V, Δ v = Δ (net.src i) + Δ (net.dst i) :=
      Fintype.sum_eq_add _ _ hne (fun v hv => hΔ0 v hv.1 hv.2)
    have hΔt : Δ (net.dst i) = lam := by linarith
    have key : ∑ u : V, ∑ v : V, flow i u v * (φ i v - φ i u) = ∑ v : V, φ i v * Δ v := by
      simp only [hΔ, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun u v => flow i u v * φ i v)]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hsplit2 : ∑ v : V, φ i v * Δ v =
        φ i (net.src i) * Δ (net.src i) + φ i (net.dst i) * Δ (net.dst i) :=
      Fintype.sum_eq_add _ _ hne (fun v hv => by rw [hΔ0 v hv.1 hv.2, mul_zero])
    have hle : ∑ u : V, ∑ v : V, flow i u v * (φ i v - φ i u) ≤
        ∑ u : V, ∑ v : V, flow i u v := by
      apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro v _
      by_cases h0 : net.cap u v = 0
      · rw [hzero i u v h0]; simp
      · have := hlip i u v h0
        nlinarith [hnn i u v]
    rw [key, hsplit2, hs, ht, hΔt] at hle
    linarith
  have htot : (net.numPairs : ℝ) * (D * lam) ≤ ∑ i, ∑ u : V, ∑ v : V, flow i u v := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin net.numPairs))) =>
      hsess i)
    simpa using this
  have h1 : ∑ u : V, ∑ v : V, ∑ i, (flow i u v + flow i v u) ≤
      ∑ u : V, ∑ v : V, (net.cap u v : ℝ) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hcap u v
  have h2 : ∑ u : V, ∑ v : V, ∑ i, (flow i u v + flow i v u) =
      2 * ∑ i, ∑ u : V, ∑ v : V, flow i u v := by
    simp only [Finset.sum_add_distrib]
    have e1 : ∑ u : V, ∑ v : V, ∑ i, flow i v u = ∑ u : V, ∑ v : V, ∑ i, flow i u v := by
      rw [Finset.sum_comm]
    have e2 : ∑ u : V, ∑ v : V, ∑ i, flow i u v = ∑ i, ∑ u : V, ∑ v : V, flow i u v :=
      calc ∑ u : V, ∑ v : V, ∑ i, flow i u v = ∑ u : V, ∑ i, ∑ v : V, flow i u v :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i, ∑ u : V, ∑ v : V, flow i u v := Finset.sum_comm
    rw [e1, e2]; ring
  nlinarith

/-! ### Coding: causal linear codes over a finite commutative ring -/

/-- A value known at a vertex when it transmits: an incoming edge from `u`, an own source
    symbol `i`, or a public zero. -/
inductive Item (V : Type*) (k : ℕ) where
  | edge : V → Item V k
  | src : Fin k → Item V k
  | zero : Item V k

section Linear

variable {V : Type*} {k : ℕ} {R : Type*} [CommRing R]

/-- Coordinate `j` of the global coding vector of an item known at `v`. -/
def Item.val (G : V → V → Fin k → R) (v : V) (j : Fin k) : Item V k → R
  | .edge u => G u v j
  | .src i => if j = i then 1 else 0
  | .zero => 0

/-- Actual value of an item known at `v` under the message vector `m`. -/
def Item.eval (G : V → V → Fin k → R) (m : Fin k → R) (v : V) : Item V k → R
  | .edge u => ∑ j, G u v j * m j
  | .src i => m i
  | .zero => 0

/-- Validity of an item known at `v`: incoming edges come from earlier rounds, own sources
    are sessions whose source is `v`. -/
def Item.Valid (out : V → V → Prop) {T : ℕ} (round : V → Fin T) (src : Fin k → V) (v : V) :
    Item V k → Prop
  | .edge u => out u v ∧ round u < round v
  | .src i => src i = v
  | .zero => True

theorem Item.sum_val_mul (G : V → V → Fin k → R) (m : Fin k → R) (v : V) (it : Item V k) :
    ∑ j, Item.val G v j it * m j = Item.eval G m v it := by
  cases it with
  | edge u => rfl
  | src i => simp [Item.val, Item.eval, ite_mul]
  | zero => simp [Item.val, Item.eval]

/-- Linearity: evaluating a local combination of coding vectors. -/
theorem sum_combo_mul (G : V → V → Fin k → R) (m : Fin k → R) (v : V)
    (L : List (Item V k × R)) :
    ∑ j, (L.map fun p => p.2 * Item.val G v j p.1).sum * m j =
      (L.map fun p => p.2 * Item.eval G m v p.1).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    rw [← Item.sum_val_mul G m v p.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem combo_eval_congr (G : V → V → Fin k → R) (m₁ m₂ : Fin k → R) (v : V)
    (L : List (Item V k × R))
    (h : ∀ p ∈ L, Item.eval G m₁ v p.1 = Item.eval G m₂ v p.1) :
    (L.map fun p => p.2 * Item.eval G m₁ v p.1).sum =
      (L.map fun p => p.2 * Item.eval G m₂ v p.1).sum := by
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]

/-- Moving local rules along a ring homomorphism. -/
theorem lift_rule {S : Type*} [CommRing S] (δ : S →+* R) (G : V → V → Fin k → S) (v : V)
    (L : List (Item V k × S)) (g : Fin k → S)
    (h : ∀ j, g j = (L.map fun p => p.2 * Item.val G v j p.1).sum) (j : Fin k) :
    δ (g j) = ((L.map fun p => (p.1, δ p.2)).map
      fun p => p.2 * Item.val (fun a b c => δ (G a b c)) v j p.1).sum := by
  rw [h j, map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp, map_mul]
  congr 1
  cases p.1 with
  | edge u => rfl
  | src i => simp only [Item.val]; split_ifs <;> simp
  | zero => simp [Item.val]

end Linear

theorem sum_ite_and_eq {T : ℕ} (A : Prop) [Decidable A] (r : Fin T) (N : ℕ) :
    ∑ t : Fin T, (if A ∧ t = r then N else 0) = if A then N else 0 := by
  by_cases hA : A <;> simp [hA]

/-- **Causal linear codes achieve their rate in the Core coding model.** -/
theorem coding_ge_of_linear {V : Type*} [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] [Fintype R]
    (net : UndirectedMultipleUnicast V) (hk : 0 < net.numPairs)
    (T : ℕ) (hT : 0 < T) (round : V → Fin T) (out : V → V → Prop) [DecidableRel out]
    (G : V → V → Fin net.numPairs → R)
    (rule : V → V → List (Item V net.numPairs × R))
    (dec : Fin net.numPairs → List (Item V net.numPairs × R))
    (h_irrefl : ∀ u, ¬ out u u)
    (h_cap : ∀ u v, u ≠ v →
      (if out u v then 1 else 0) + (if out v u then 1 else 0) ≤ net.cap u v)
    (h_rule_valid : ∀ v w, out v w → ∀ p ∈ rule v w, Item.Valid out round net.src v p.1)
    (h_rule : ∀ v w, out v w → ∀ j,
      G v w j = ((rule v w).map fun p => p.2 * Item.val G v j p.1).sum)
    (h_dec_valid : ∀ q, ∀ p ∈ dec q, Item.Valid out round net.src (net.dst q) p.1)
    (h_dec : ∀ q j, (if j = q then (1 : R) else 0) =
      ((dec q).map fun p => p.2 * Item.val G (net.dst q) j p.1).sum)
    (N : ℕ) (hN : 0 < N) (hcardN : Fintype.card R ≤ 2 ^ N)
    (lam : ℝ) (hlam : 0 ≤ lam) (hM : (Fintype.card R : ℝ) ≥ (2 : ℝ) ^ ((N : ℝ) * lam)) :
    lam ≤ undirectedCodingThroughput net := by
  classical
  set M := Fintype.card R with hMdef
  let e : R ≃ Fin M := Fintype.equivFin R
  let msgR : (Fin net.numPairs → Fin M) → Fin net.numPairs → R := fun msg j => e.symm (msg j)
  let value : (Fin net.numPairs → Fin M) → V → V → R :=
    fun msg u v => ∑ j, G u v j * msgR msg j
  let bits : Fin T → V → V → ℕ := fun t u v => if out u v ∧ t = round u then N else 0
  let edgeVal : (Fin net.numPairs → Fin M) → Fin T → V → V → ℕ :=
    fun msg t u v => if out u v ∧ t = round u then (e (value msg u v)).val else 0
  -- incoming values received in earlier rounds are determined by the received symbols
  have hrecv : ∀ msg₁ msg₂ (w v : V), out w v →
      edgeVal msg₁ (round w) w v = edgeVal msg₂ (round w) w v →
      value msg₁ w v = value msg₂ w v := by
    intro msg₁ msg₂ w v hwv h
    simp only [edgeVal, hwv, true_and, ite_true] at h
    exact e.injective (Fin.ext h)
  unfold undirectedCodingThroughput
  refine le_csSup ⟨_, coding_set_bdd net ⟨0, hk⟩⟩
    ⟨hlam, N, T, M, hN, hT, hM, bits, edgeVal, ?_, ?_, ?_, ?_, ?_⟩
  · -- shared undirected capacity
    intro u v huv
    have hc := h_cap u v huv
    simp only [bits, Finset.sum_add_distrib, sum_ite_and_eq]
    by_cases h1 : out u v <;> by_cases h2 : out v u <;> simp [h1, h2] at hc ⊢ <;> nlinarith
  · intro t u; simp [bits, h_irrefl]
  · intro msg t u v
    simp only [edgeVal, bits]
    split_ifs
    · exact lt_of_lt_of_le (e _).isLt hcardN
    · simp
  · -- locality and causality
    intro msg₁ msg₂ t u hsrc hin v
    simp only [edgeVal]
    split_ifs with h
    · obtain ⟨huv, rfl⟩ := h
      suffices hv : value msg₁ u v = value msg₂ u v by rw [hv]
      have e1 : value msg₁ u v = ((rule u v).map
          fun p => p.2 * Item.eval G (msgR msg₁) u p.1).sum := by
        rw [← sum_combo_mul]; exact Finset.sum_congr rfl fun j _ => by rw [h_rule u v huv j]
      have e2 : value msg₂ u v = ((rule u v).map
          fun p => p.2 * Item.eval G (msgR msg₂) u p.1).sum := by
        rw [← sum_combo_mul]; exact Finset.sum_congr rfl fun j _ => by rw [h_rule u v huv j]
      rw [e1, e2]
      refine combo_eval_congr G _ _ u _ fun p hp => ?_
      have hval := h_rule_valid u v huv p hp
      revert hval
      cases p.1 with
      | edge w =>
        rintro ⟨hwu, hlt⟩
        exact hrecv msg₁ msg₂ w u hwu (hin (round w) w hlt)
      | src i =>
        intro hi
        simp only [Item.eval, msgR, hsrc i hi]
      | zero => intro; rfl
    · rfl
  · -- zero-error decoding at every sink
    intro i msg₁ msg₂ hsrc hin
    suffices hm : msgR msg₁ i = msgR msg₂ i from e.symm.injective hm
    have key : ∀ msg, msgR msg i = ((dec i).map
        fun p => p.2 * Item.eval G (msgR msg) (net.dst i) p.1).sum := by
      intro msg
      rw [← sum_combo_mul]
      rw [show msgR msg i = ∑ j, (if j = i then (1 : R) else 0) * msgR msg j by
        simp [ite_mul]]
      exact Finset.sum_congr rfl fun j _ => by rw [h_dec i j]
    rw [key msg₁, key msg₂]
    refine combo_eval_congr G _ _ _ _ fun p hp => ?_
    have hval := h_dec_valid i p hp
    revert hval
    cases p.1 with
    | edge w =>
      rintro ⟨hwu, -⟩
      exact hrecv msg₁ msg₂ w (net.dst i) hwu (hin (round w) w)
    | src j =>
      intro hj
      simp only [Item.eval, msgR, hsrc j hj]
    | zero => intro; rfl

end InfoTheory.Solutions.LiLi
