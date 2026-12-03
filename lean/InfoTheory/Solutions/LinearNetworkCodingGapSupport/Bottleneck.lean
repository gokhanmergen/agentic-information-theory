import InfoTheory.Known.Certificates.LinearNetworkCodingGap

/-! The middle edge of a simple four-stage index-coding network gives a
vector-linear index encoder in the exact frozen network model. -/

namespace InfoTheory.Solutions.LinearNetworkCodingGapSupport

open InfoTheory.Problems.LinearNetworkCodingGap

def source {n : ℕ} (i : Fin n) : Fin (2 * n + 2) :=
  ⟨i.val, by omega⟩

def sender (n : ℕ) : Fin (2 * n + 2) := ⟨n, by omega⟩

def relay (n : ℕ) : Fin (2 * n + 2) := ⟨n + 1, by omega⟩

def destination {n : ℕ} (i : Fin n) : Fin (2 * n + 2) :=
  ⟨n + 2 + i.val, by omega⟩

@[simp] theorem source_val {n : ℕ} (i : Fin n) : (source i).val = i.val := rfl
@[simp] theorem sender_val (n : ℕ) : (sender n).val = n := rfl
@[simp] theorem relay_val (n : ℕ) : (relay n).val = n + 1 := rfl
@[simp] theorem destination_val {n : ℕ} (i : Fin n) :
    (destination i).val = n + 2 + i.val := rfl

private theorem source_injective {n : ℕ} : Function.Injective (@source n) := by
  intro a b h
  have hv := congrArg Fin.val h
  exact Fin.ext hv

private theorem destination_injective {n : ℕ} : Function.Injective (@destination n) := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [destination_val] at hv
  omega

/-- The side-information argument is indexed by receiver, then source. -/
def Arc {n : ℕ} (side : Fin n → Fin n → Bool) (a b : Fin (2 * n + 2)) : Prop :=
  (∃ i, a = source i ∧ b = sender n) ∨
  (a = sender n ∧ b = relay n) ∨
  (∃ i, a = relay n ∧ b = destination i) ∨
  (∃ i j, a = source j ∧ b = destination i ∧ side i j = true)

noncomputable abbrev bottleneck {n : ℕ} (side : Fin n → Fin n → Bool) :
    DAGNetwork (2 * n + 2) := by
  classical
  exact {
    adj := fun a b => decide (Arc side a b)
    numSessions := n
    src := source
    dst := destination }

@[simp] theorem bottleneck_src {n : ℕ} (side : Fin n → Fin n → Bool) (i : Fin n) :
    (bottleneck side).src i = source i := rfl

@[simp] theorem bottleneck_dst {n : ℕ} (side : Fin n → Fin n → Bool) (i : Fin n) :
    (bottleneck side).dst i = destination i := rfl

@[simp] theorem bottleneck_adj {n : ℕ} (side : Fin n → Fin n → Bool)
    (a b : Fin (2 * n + 2)) : (bottleneck side).adj a b = true ↔ Arc side a b := by
  classical
  exact decide_eq_true_iff

theorem arc_forward {n : ℕ} {side : Fin n → Fin n → Bool}
    {a b : Fin (2 * n + 2)} (h : Arc side a b) : a.val < b.val := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, rfl, rfl, _⟩
  all_goals simp only [source_val, sender_val, relay_val, destination_val]
  all_goals omega

private theorem incoming_source {n : ℕ} {side : Fin n → Fin n → Bool}
    (a : Fin (2 * n + 2)) (j : Fin n) : ¬ Arc side a (source j) := by
  rintro (⟨i, _, hv⟩ | ⟨_, hv⟩ | ⟨i, _, hv⟩ | ⟨i, l, _, hv, _⟩)
  all_goals have h := congrArg Fin.val hv
  all_goals simp only [source_val, sender_val, relay_val, destination_val] at h
  all_goals omega

private theorem incoming_relay {n : ℕ} {side : Fin n → Fin n → Bool}
    {a : Fin (2 * n + 2)} (ha : Arc side a (relay n)) : a = sender n := by
  rcases ha with ⟨i, _, hv⟩ | ⟨h, _⟩ | ⟨i, _, hv⟩ | ⟨i, j, _, hv, _⟩
  · have h := congrArg Fin.val hv
    simp only [relay_val, sender_val] at h
    omega
  · exact h
  all_goals have h := congrArg Fin.val hv
  all_goals simp only [relay_val, destination_val] at h
  all_goals omega

private theorem incoming_destination {n : ℕ} {side : Fin n → Fin n → Bool}
    {a : Fin (2 * n + 2)} (i : Fin n) (ha : Arc side a (destination i)) :
    a = relay n ∨ ∃ j, a = source j ∧ side i j = true := by
  rcases ha with ⟨l, _, hv⟩ | ⟨_, hv⟩ | ⟨l, h, _⟩ | ⟨l, j, h, hv, hs⟩
  · have h := congrArg Fin.val hv
    simp only [destination_val, sender_val] at h
    omega
  · have h := congrArg Fin.val hv
    simp only [destination_val, relay_val] at h
    omega
  · exact Or.inl h
  · have : i = l := destination_injective hv
    subst l
    exact Or.inr ⟨j, h, hs⟩

/-- Zero-error recovery from the broadcast and the receiver's known messages. -/
def Decodes {α β : Type*} {n : ℕ} (side : Fin n → Fin n → Bool)
    (encode : (Fin n → α) → β) : Prop :=
  ∀ i x y, encode x = encode y →
    (∀ j, side i j = true → x j = y j) → x i = y i

private theorem source_not_relay {n : ℕ} (i : Fin n) : source i ≠ relay n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [source_val, relay_val] at hv
  omega

private theorem source_not_destination {n : ℕ} (i j : Fin n) :
    source i ≠ destination j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [source_val, destination_val] at hv
  omega

private theorem source_to_sender {n : ℕ} (side : Fin n → Fin n → Bool) (i : Fin n) :
    Arc side (source i) (sender n) :=
  Or.inl ⟨i, rfl, rfl⟩

private theorem sender_to_relay {n : ℕ} (side : Fin n → Fin n → Bool) :
    Arc side (sender n) (relay n) :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

private theorem relay_to_destination {n : ℕ} (side : Fin n → Fin n → Bool) (i : Fin n) :
    Arc side (relay n) (destination i) :=
  Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩))

private theorem source_to_destination {n : ℕ} {side : Fin n → Fin n → Bool}
    {i j : Fin n} (hij : side i j = true) : Arc side (source j) (destination i) :=
  Or.inr (Or.inr (Or.inr ⟨i, j, rfl, rfl, hij⟩))

theorem decodes_middle {α β : Type*} {n : ℕ} (side : Fin n → Fin n → Bool)
    (edgeVal : (Fin n → α) → Fin (2 * n + 2) → Fin (2 * n + 2) → β)
    (inactive : ∀ x y a b, ¬ Arc side a b → edgeVal x a b = edgeVal y a b)
    (causal : ∀ x y a, (∀ w, edgeVal x w a = edgeVal y w a) →
      (∀ j, source j = a → x j = y j) → ∀ b, edgeVal x a b = edgeVal y a b)
    (recover : ∀ i x y, (∀ w, edgeVal x w (destination i) = edgeVal y w (destination i)) →
      (∀ j, source j = destination i → x j = y j) → x i = y i) :
    Decodes side (fun x => edgeVal x (sender n) (relay n)) := by
  intro i x y hmiddle hside
  apply recover i x y
  · intro a
    by_cases ha : Arc side a (destination i)
    · rcases incoming_destination i ha with rfl | ⟨j, rfl, hj⟩
      · apply causal x y (relay n)
        · intro w
          by_cases hw : Arc side w (relay n)
          · rw [incoming_relay hw]
            exact hmiddle
          · exact inactive x y w (relay n) hw
        · intro j hj
          exact (source_not_relay j hj).elim
      · apply causal x y (source j)
        · intro w
          exact inactive x y w (source j) (incoming_source w j)
        · intro l hl
          rw [source_injective hl]
          exact hside j hj
    · exact inactive x y a (destination i) ha
  · intro j hj
    exact (source_not_destination j i hj).elim

theorem linear_rate_extract {F : Type} [Field F] [Fintype F] {n : ℕ}
    (side : Fin n → Fin n → Bool) {rate : ℝ}
    (h : HasLinearDAGRate F (bottleneck side) rate) :
    ∃ t k : ℕ, 0 < t ∧ rate ≤ (k : ℝ) / (t : ℝ) ∧
      ∃ e : (Fin n → Fin k → F) →ₗ[F] (Fin t → F), Decodes side e := by
  obtain ⟨_, t, k, ht, hk, edge, hzero, hlocal, hrecover⟩ := h
  let middle : (Fin n → Fin k → F) →ₗ[F] (Fin t → F) :=
    { toFun := fun x => edge x (sender n) (relay n)
      map_add' := by
        intro x y
        exact congrFun (congrFun (edge.map_add x y) (sender n)) (relay n)
      map_smul' := by
        intro c x
        exact congrFun (congrFun (edge.map_smul c x) (sender n)) (relay n) }
  refine ⟨t, k, ht, hk, middle, ?_⟩
  apply decodes_middle side (fun x => edge x)
  · intro x y a b hbad
    have hoff : ¬ (a.val < b.val ∧ (bottleneck side).adj a b = true) := by
      intro hab
      exact hbad ((bottleneck_adj side a b).mp hab.2)
    rw [hzero x a b hoff, hzero y a b hoff]
  · exact hlocal
  · exact hrecover

open InfoTheory.Known.Certificates.LinearNetworkCodingGap in
theorem linear_capacity_upper {n : ℕ} (side : Fin n → Fin n → Bool) {R : ℝ}
    (hbound : ∀ (F : Type) [Field F] [Fintype F] (t k : ℕ), 0 < t →
      ∀ e : (Fin n → Fin k → F) →ₗ[F] (Fin t → F),
        Decodes side e → (k : ℝ) / (t : ℝ) ≤ R) :
    dagLinearCapacity (bottleneck side) ≤ R := by
  apply csSup_le ⟨0, linSet_zero_mem _⟩
  rintro rate ⟨F, hF, hFin, hrate⟩
  let _ : Field F := hF
  let _ : Fintype F := hFin
  obtain ⟨t, k, ht, hrate', e, he⟩ := linear_rate_extract side hrate
  exact hrate'.trans (hbound F t k ht e he)

private noncomputable def labels {n M t : ℕ} (side : Fin n → Fin n → Bool)
    (hm : M ≤ 2 ^ t) (encode : (Fin n → Fin M) → Fin (2 ^ t))
    (x : Fin n → Fin M) (a b : Fin (2 * n + 2)) : Fin (2 ^ t) := by
  classical
  exact if Arc side a b then
    if hs : a.val < n then Fin.castLE hm (x ⟨a.val, hs⟩) else encode x
  else ⟨0, by positivity⟩

private theorem labels_source {n M t : ℕ} (side : Fin n → Fin n → Bool)
    (hm : M ≤ 2 ^ t) (encode : (Fin n → Fin M) → Fin (2 ^ t))
    (x : Fin n → Fin M) (j : Fin n) (b : Fin (2 * n + 2))
    (ha : Arc side (source j) b) :
    labels side hm encode x (source j) b = Fin.castLE hm (x j) := by
  classical
  simp [labels, ha, j.isLt]

private theorem labels_broadcast {n M t : ℕ} (side : Fin n → Fin n → Bool)
    (hm : M ≤ 2 ^ t) (encode : (Fin n → Fin M) → Fin (2 ^ t))
    (x : Fin n → Fin M) (a b : Fin (2 * n + 2))
    (ha : Arc side a b) (hs : ¬ a.val < n) :
    labels side hm encode x a b = encode x := by
  classical
  simp [labels, ha, hs]

open InfoTheory.Known.Certificates.LinearNetworkCodingGap in
theorem nonlinear_rate_realize {n M t : ℕ} (side : Fin n → Fin n → Bool)
    (hm : M ≤ 2 ^ t) (encode : (Fin n → Fin M) → Fin (2 ^ t)) (hdec : Decodes side encode)
    {rate : ℝ} (hrate : 0 ≤ rate) (ht : 0 < t) (hM : 0 < M)
    (hpow : (2 : ℝ) ^ ((t : ℝ) * rate) ≤ (M : ℝ)) :
    rate ∈ nlSet (bottleneck side) := by
  classical
  refine ⟨hrate, t, M, ht, hM, hpow, labels side hm encode, ?_, ?_, ?_⟩
  · intro x a b hab
    have ha : ¬ Arc side a b := fun h =>
      hab ⟨arc_forward h, (bottleneck_adj side a b).mpr h⟩
    simp [labels, ha]
  · intro x y a hinput hmsg b
    by_cases hab : Arc side a b
    · by_cases hs : a.val < n
      · let j : Fin n := ⟨a.val, hs⟩
        have hj : source j = a := Fin.ext rfl
        have hab' : Arc side (source j) b := by simpa only [hj] using hab
        have heq : labels side hm encode x (source j) b = labels side hm encode y (source j) b := by
          rw [labels_source side hm encode x j b hab', labels_source side hm encode y j b hab',
            hmsg j hj]
        simpa only [hj] using heq
      · rw [labels_broadcast side hm encode x a b hab hs,
          labels_broadcast side hm encode y a b hab hs]
        rcases hab with ⟨j, rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, rfl, _⟩ |
          ⟨i, j, rfl, _, _⟩
        · exact (hs j.isLt).elim
        · congr 1
          funext j
          have h := hinput (source j)
          rw [labels_source side hm encode x j _ (source_to_sender side j),
            labels_source side hm encode y j _ (source_to_sender side j)] at h
          have hv := congrArg Fin.val h
          exact Fin.ext hv
        · have ha := sender_to_relay side
          have h := hinput (sender n)
          rwa [labels_broadcast side hm encode x _ _ ha (by simp),
            labels_broadcast side hm encode y _ _ ha (by simp)] at h
        · exact (hs j.isLt).elim
    · simp [labels, hab]
  · intro i x y hinput _
    apply hdec i x y
    · have h := hinput (relay n)
      change labels side hm encode x (relay n) (destination i) =
        labels side hm encode y (relay n) (destination i) at h
      have ha := relay_to_destination side i
      rwa [labels_broadcast side hm encode x _ _ ha (by simp),
        labels_broadcast side hm encode y _ _ ha (by simp)] at h
    · intro j hij
      have h := hinput (source j)
      change labels side hm encode x (source j) (destination i) =
        labels side hm encode y (source j) (destination i) at h
      rw [labels_source side hm encode x j _ (source_to_destination hij),
        labels_source side hm encode y j _ (source_to_destination hij)] at h
      have hv := congrArg Fin.val h
      exact Fin.ext hv

open InfoTheory.Known.Certificates.LinearNetworkCodingGap in
theorem nonlinear_capacity_lower {n M t : ℕ} (side : Fin n → Fin n → Bool) (i : Fin n)
    (hm : M ≤ 2 ^ t) (encode : (Fin n → Fin M) → Fin (2 ^ t)) (hdec : Decodes side encode)
    {rate : ℝ} (hrate : 0 ≤ rate) (ht : 0 < t) (hM : 0 < M)
    (hpow : (2 : ℝ) ^ ((t : ℝ) * rate) ≤ (M : ℝ)) :
    rate ≤ dagNonlinearCapacity (bottleneck side) := by
  exact le_csSup ⟨_, nlSet_bdd (bottleneck side) i (source_not_destination i i)⟩
    (nonlinear_rate_realize side hm encode hdec hrate ht hM hpow)

#print axioms linear_capacity_upper
#print axioms nonlinear_capacity_lower

end InfoTheory.Solutions.LinearNetworkCodingGapSupport
