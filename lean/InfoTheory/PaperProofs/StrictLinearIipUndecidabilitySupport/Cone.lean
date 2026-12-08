import InfoTheory.Known.EntropyRegion
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Bridge.ChannelCoding

/-! The normalized almost-entropic slice and its minimum pairing with a coefficient vector. -/

open scoped BigOperators
open Set Filter Topology

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Known

abbrev Vector (n : ℕ) := Finset (Fin n) → ℝ

theorem almostEntropic_iff_mem_closure {n : ℕ} {h : Vector n} :
    InAlmostEntropicCone n h ↔ h ∈ closure {g | IsEntropicVector n g} := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro hh ε hε
    obtain ⟨g, hg, hd⟩ := hh (ε / 2) (by positivity)
    exact ⟨g, hg, lt_of_le_of_lt ((dist_pi_le_iff (show 0 ≤ ε / 2 by positivity)).2
      fun S => by rw [Real.dist_eq]; exact (hd S).le) (by linarith)⟩
  · intro hh ε hε
    obtain ⟨g, hg, hd⟩ := hh ε hε
    exact ⟨g, hg, fun S => (show |h S - g S| ≤ dist h g by
      rw [← Real.dist_eq]; exact dist_le_pi_dist h g S).trans_lt hd⟩

theorem entropic_almostEntropic {n : ℕ} {h : Vector n} (hh : IsEntropicVector n h) :
    InAlmostEntropicCone n h :=
  almostEntropic_iff_mem_closure.mpr (subset_closure hh)

/-- A law on any finite sample space realizes its subset entropies under the Core definition. -/
theorem entropic_of_rows {n k : ℕ} {Ω : Type*} [Fintype Ω] (P : ProbDist Ω)
    (f : Ω → Fin n → Fin k) :
    IsEntropicVector n (fun S => shannonEntropy (P.map (fun a (i : S) => f a i.1))) := by
  classical
  refine ⟨k, P.map f, fun S => ?_⟩
  unfold subsetEntropyVec
  rw [InfoTheory.Bridge.map_comp_eq]
  rfl

private theorem probDist_prod_map_prod {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist α) (Q : ProbDist β) (f : α → γ) (g : β → δ) :
    (P.prod Q).map (Prod.map f g) = (P.map f).prod (Q.map g) := by
  classical
  unfold ProbDist.map ProbDist.prod
  congr; funext ⟨c, d⟩; dsimp only [Prod.map]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : f a = c <;> by_cases h2 : g b = d <;> simp [h1, h2]

private theorem entropic_add {n : ℕ} {h g : Vector n}
    (hh : IsEntropicVector n h) (hg : IsEntropicVector n g) : IsEntropicVector n (h + g) := by
  classical
  obtain ⟨k, P, hP⟩ := hh
  obtain ⟨l, Q, hQ⟩ := hg
  let e := Fintype.equivFin (Fin k × Fin l)
  let f (a : (Fin n → Fin k) × (Fin n → Fin l)) (i : Fin n) := e (a.1 i, a.2 i)
  convert entropic_of_rows (P.prod Q) f using 1
  ext S
  rw [Pi.add_apply, hP, hQ]
  let r (a : Fin n → Fin k) (i : S) := a i.1
  let t (a : Fin n → Fin l) (i : S) := a i.1
  have he := MapEntropy.entropy_map_eq_of_ker (P.prod Q)
    (f := Prod.map r t) (g := fun a (i : S) => f a i.1) (fun a b => by
      simp only [Prod.map, Prod.mk.injEq, funext_iff, f, Equiv.apply_eq_iff_eq, r, t]
      exact forall_and.symm)
  rw [he, probDist_prod_map_prod, InfoTheory.Bridge.shannonEntropy_prod]
  rfl

theorem almostEntropic_add {n : ℕ} {h g : Vector n}
    (hh : InAlmostEntropicCone n h) (hg : InAlmostEntropicCone n g) :
    InAlmostEntropicCone n (h + g) := by
  intro ε hε
  obtain ⟨h', hh', dh⟩ := hh (ε / 2) (by positivity)
  obtain ⟨g', hg', dg⟩ := hg (ε / 2) (by positivity)
  refine ⟨h' + g', entropic_add hh' hg', fun S => ?_⟩
  change |h S + g S - (h' S + g' S)| < ε
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by linarith only [dh S, dg S])

private def flagged {α : Type*} [Fintype α] (P : ProbDist α) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ProbDist (α ⊕ Unit) where
  pmf a := a.elim (fun x => t * P.pmf x) (fun _ => 1 - t)
  nonneg a := by cases a <;> simp [mul_nonneg ht (P.nonneg _), sub_nonneg.mpr ht']
  sum_one := by simp [Fintype.sum_sum_type, ← Finset.mul_sum, P.sum_one]

private theorem map_flagged {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (f : α → β) :
    (flagged P ht ht').map (Sum.map f (id : Unit → Unit)) = flagged (P.map f) ht ht' := by
  classical
  unfold ProbDist.map flagged
  congr
  funext b
  cases b <;> simp only [Fintype.sum_sum_type, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Sum.elim_inl, Sum.elim_inr,
    ite_false, Finset.sum_const_zero, zero_add, add_zero, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  · simp

private theorem entropy_flagged {α : Type*} [Fintype α] (P : ProbDist α)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shannonEntropy (flagged P ht ht') = t * shannonEntropy P + binaryEntropy t := by
  classical
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_sum_type]
  simp only [flagged, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  simp_rw [InfoTheory.Bridge.negPLogP_mul ht (P.nonneg _)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P.sum_one, one_mul]
  ring

private theorem entropic_flagged {n : ℕ} {h : Vector n} (hh : IsEntropicVector n h)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsEntropicVector n (fun S => if S.Nonempty then t * h S + binaryEntropy t else 0) := by
  classical
  obtain ⟨k, P, hP⟩ := hh
  let e := Fintype.equivFin (Fin k ⊕ Unit)
  let f (a : (Fin n → Fin k) ⊕ Unit) (i : Fin n) :=
    e (a.elim (fun b => Sum.inl (b i)) Sum.inr)
  convert entropic_of_rows (flagged P ht ht') f using 1
  ext S
  by_cases hs : S.Nonempty
  · rw [ite_eq_left hs, hP]
    obtain ⟨j, hj⟩ := hs
    let r (a : Fin n → Fin k) (i : S) := a i.1
    have he := MapEntropy.entropy_map_eq_of_ker (flagged P ht ht')
      (f := Sum.map r (id : Unit → Unit)) (g := fun a (i : S) => f a i.1)
    rw [he, map_flagged, entropy_flagged]
    · rfl
    · rintro (a|a) (b|b)
      · simp [funext_iff, f, r]
      · constructor
        · simp
        · intro h
          have he' := congrFun h ⟨j, hj⟩
          simp [f] at he'
      · constructor
        · simp
        · intro h
          have he' := congrFun h ⟨j, hj⟩
          simp [f] at he'
      · simp [f]
  · rw [ite_eq_right hs, Finset.not_nonempty_iff_eq_empty.mp hs]
    symm
    apply MapEntropy.entropy_map_eq_zero_of_const
    intro a b
    exact Subsingleton.elim _ _

private theorem entropic_copies {n : ℕ} {h : Vector n} (hh : IsEntropicVector n h) (j : ℕ) :
    IsEntropicVector n (((j : ℝ) + 1) • h) := by
  induction j with
  | zero => simpa using hh
  | succ j ih =>
    simpa only [Nat.cast_succ, add_smul, one_smul] using entropic_add ih hh

private theorem scale_entropic_to_closure {n : ℕ} {h : Vector n} (hh : IsEntropicVector n h)
    {c : ℝ} (hc : 0 ≤ c) :
    c • h ∈ closure {g | IsEntropicVector n g} := by
  classical
  let t (j : ℕ) := c / ((j : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t, div_eq_mul_inv] using
      (tendsto_const_nhds (x := c)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have ht₀ (j) : 0 ≤ t j := by dsimp [t]; positivity
  have htag : Tendsto (fun j => binaryEntropy (t j)) atTop (𝓝 0) := by
    let b (p : ℝ) := (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2
    have hcont : Continuous b := by unfold b; fun_prop
    have hb0 : b 0 = 0 := by simp [b]
    rw [← hb0]
    apply ((hcont.tendsto 0).comp ht).congr'
    filter_upwards [ht.eventually_lt_const zero_lt_one] with j hj
    simp [b, binaryEntropy, negPLogP_eq_negMulLog (ht₀ j),
      negPLogP_eq_negMulLog (sub_nonneg.mpr hj.le), add_div]
  let f (j : ℕ) (S : Finset (Fin n)) := if S.Nonempty then c * h S + binaryEntropy (t j) else 0
  have hlim : Tendsto f atTop (𝓝 (c • h)) := by
    apply tendsto_pi_nhds.mpr
    intro S
    by_cases hS : S.Nonempty
    · simpa [f, hS] using (tendsto_const_nhds (x := c * h S)).add htag
    · have hs : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have h0 := (entropic_isPolymatroid hh).1
      simp [f, hS, hs, h0]
  apply mem_closure_of_tendsto hlim
  filter_upwards [ht.eventually_lt_const zero_lt_one] with j hj
  have hdiv : t j * ((j : ℝ) + 1) = c := div_mul_cancel₀ _ (by positivity)
  simpa only [f, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hdiv] using
    entropic_flagged (entropic_copies hh j) (ht₀ j) hj.le

theorem almostEntropic_smul {n : ℕ} {h : Vector n} (hh : InAlmostEntropicCone n h)
    {a : ℝ} (ha : 0 ≤ a) : InAlmostEntropicCone n (a • h) := by
  rw [almostEntropic_iff_mem_closure] at hh ⊢
  have hc : IsClosed {g : Vector n | a • g ∈ closure {g | IsEntropicVector n g}} :=
    isClosed_closure.preimage (continuous_const_smul a)
  exact closure_minimal (show {g | IsEntropicVector n g} ⊆
    {g : Vector n | a • g ∈ closure {g | IsEntropicVector n g}} from
      fun _ hg => scale_entropic_to_closure hg ha) hc hh

theorem polymatroid_zero_of_top_zero {n : ℕ} {h : Vector n}
    (hh : IsPolymatroid n h) (htop : h Finset.univ = 0) : h = 0 := by
  ext S
  exact le_antisymm ((hh.2.1 S _ (Finset.subset_univ S)).trans_eq htop)
    (polymatroid_nonneg hh S)

theorem polymatroid_union_le {n : ℕ} {h : Vector n} (hh : IsPolymatroid n h)
    (S T : Finset (Fin n)) : h (S ∪ T) ≤ h S + h T :=
  (le_add_of_nonneg_right (polymatroid_nonneg hh _)).trans (hh.2.2 S T)

theorem polymatroid_le_sum_singletons {n : ℕ} {h : Vector n} (hh : IsPolymatroid n h)
    (S : Finset (Fin n)) : h S ≤ ∑ i ∈ S, h {i} := by
  induction S using Finset.induction_on with
  | empty => simp [hh.1]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, ← Finset.singleton_union]
    exact (polymatroid_union_le hh _ _).trans (add_le_add_right ih _)

/-- The entropy slice with total entropy equal to one. -/
def slice (n : ℕ) : Set (Vector n) :=
  {h | InAlmostEntropicCone n h ∧ h Finset.univ = 1}

theorem isClosed_slice (n : ℕ) : IsClosed (slice n) := by
  have he : slice n = closure {g | IsEntropicVector n g} ∩ {h | h Finset.univ = 1} := by
    ext h
    exact and_congr_left fun _ => almostEntropic_iff_mem_closure
  rw [he]
  exact isClosed_closure.inter (isClosed_eq (continuous_apply _) continuous_const)

theorem convex_slice (n : ℕ) : Convex ℝ (slice n) := by
  intro h hh g hg a b ha hb hab
  exact ⟨almostEntropic_add (almostEntropic_smul hh.1 ha) (almostEntropic_smul hg.1 hb), by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh.2, hg.2, mul_one] using hab⟩

theorem slice_coord_bounds {n : ℕ} {h : Vector n} (hh : h ∈ slice n) (S : Finset (Fin n)) :
    0 ≤ h S ∧ h S ≤ 1 := by
  have hp := almostEntropic_isPolymatroid hh.1
  exact ⟨polymatroid_nonneg hp S, (hp.2.1 S _ (Finset.subset_univ _)).trans_eq hh.2⟩

theorem isCompact_slice (n : ℕ) : IsCompact (slice n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_slice n)
    (show slice n ⊆ Set.Icc 0 1 from fun _ hh =>
      ⟨fun S => (slice_coord_bounds hh S).1, fun S => (slice_coord_bounds hh S).2⟩)

theorem slice_nonempty {n : ℕ} (hn : 0 < n) : (slice n).Nonempty := by
  let P : ProbDist (Fin 2) := ProbDist.uniform
  let f : Fin 2 → Fin n → Fin 2 := fun a _ => a
  refine ⟨_, entropic_almostEntropic (entropic_of_rows P f), ?_⟩
  change shannonEntropy (P.map (fun a (_ : (Finset.univ : Finset (Fin n))) => a)) = 1
  rw [InfoTheory.Bridge.shannonEntropy_map_injective]
  · simp [P, shannonEntropy_uniform, log2]
    norm_num
  · intro a b hab
    exact congrFun hab ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem almostEntropic_zero (n : ℕ) : InAlmostEntropicCone n (0 : Vector n) := by
  apply entropic_almostEntropic
  convert entropic_of_rows (ProbDist.uniform : ProbDist (Fin 1))
    (fun _ _ => (0 : Fin 1)) using 1
  ext S
  symm
  apply MapEntropy.entropy_map_eq_zero_of_const
  intro a b
  rfl

/-- Pairing of coefficients with a subset-entropy vector. The empty coordinate contributes zero
on all polymatroids, so it can also be retained to match the frozen bit-mask indexing. -/
noncomputable def pairing {n : ℕ} (c h : Vector n) : ℝ := ∑ S, c S * h S

@[simp] theorem pairing_add_left {n : ℕ} (c d h : Vector n) :
    pairing (c + d) h = pairing c h + pairing d h := by
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp] theorem pairing_sub_left {n : ℕ} (c d h : Vector n) :
    pairing (c - d) h = pairing c h - pairing d h := by
  simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem pairing_sub_right {n : ℕ} (c h g : Vector n) :
    pairing c (h - g) = pairing c h - pairing c g := by
  simp only [pairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem pairing_smul_left {n : ℕ} (a : ℝ) (c h : Vector n) :
    pairing (a • c) h = a * pairing c h := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

@[simp] theorem pairing_smul_right {n : ℕ} (a : ℝ) (c h : Vector n) :
    pairing c (a • h) = a * pairing c h := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

@[simp] theorem pairing_zero_right {n : ℕ} (c : Vector n) : pairing c 0 = 0 := by
  simp [pairing]

theorem continuous_pairing_left {n : ℕ} (h : Vector n) : Continuous (fun c => pairing c h) := by
  unfold pairing
  fun_prop

theorem continuous_pairing_right {n : ℕ} (c : Vector n) : Continuous (pairing c) := by
  unfold pairing
  fun_prop

/-- The coefficient vector of the total entropy. -/
def topCoord (n : ℕ) : Vector n := fun S => if S = Finset.univ then 1 else 0

@[simp] theorem pairing_topCoord {n : ℕ} (h : Vector n) :
    pairing (topCoord n) h = h Finset.univ := by
  simp [pairing, topCoord]

/-- The minimum of the pairing on the normalized slice. -/
noncomputable def support {n : ℕ} (c : Vector n) : ℝ := sInf (pairing c '' slice n)

theorem exists_support_eq {n : ℕ} (hn : 0 < n) (c : Vector n) :
    ∃ h ∈ slice n, support c = pairing c h ∧ ∀ g ∈ slice n, pairing c h ≤ pairing c g := by
  obtain ⟨h, hh, hmin⟩ := (isCompact_slice n).exists_isMinOn
    (slice_nonempty hn) (continuous_pairing_right c).continuousOn
  refine ⟨h, hh, ?_, fun g hg => hmin hg⟩
  have hk : IsLeast (pairing c '' slice n) (pairing c h) := by
    refine ⟨Set.mem_image_of_mem _ hh, ?_⟩
    intro x hx
    obtain ⟨g, hg, he⟩ := hx
    rw [← he]
    exact hmin hg
  exact hk.csInf_eq

theorem le_support_iff {n : ℕ} (hn : 0 < n) {a : ℝ} {c : Vector n} :
    a ≤ support c ↔ ∀ h ∈ slice n, a ≤ pairing c h := by
  obtain ⟨h, hh, he, hm⟩ := exists_support_eq hn c
  rw [he]
  exact ⟨fun ha g hg => ha.trans (hm g hg), fun ha => ha h hh⟩

theorem support_le {n : ℕ} (hn : 0 < n) {c h : Vector n} (hh : h ∈ slice n) :
    support c ≤ pairing c h :=
  (le_support_iff hn).mp le_rfl h hh

/-- The dual of the almost-entropic cone. -/
def dual (n : ℕ) : Set (Vector n) :=
  {c | ∀ h, InAlmostEntropicCone n h → 0 ≤ pairing c h}

/-- The dual of the Shannon polymatroid cone. -/
def shannonDual (n : ℕ) : Set (Vector n) :=
  {c | ∀ h, IsPolymatroid n h → 0 ≤ pairing c h}

theorem shannonDual_subset_dual (n : ℕ) : shannonDual n ⊆ dual n :=
  fun _ hc h hh => hc h (almostEntropic_isPolymatroid hh)

theorem mem_dual_iff_slice {n : ℕ} {c : Vector n} :
    c ∈ dual n ↔ ∀ h ∈ slice n, 0 ≤ pairing c h := by
  refine ⟨fun hc h hh => hc h hh.1, fun hc h hh => ?_⟩
  have hp := almostEntropic_isPolymatroid hh
  rcases (polymatroid_nonneg hp Finset.univ).eq_or_lt with ht | ht
  · simp [polymatroid_zero_of_top_zero hp ht.symm]
  · let a := h Finset.univ
    have hs : a⁻¹ • h ∈ slice n :=
      ⟨almostEntropic_smul hh (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne'⟩
    have hj := hc _ hs
    rw [pairing_smul_right] at hj
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr ht)).mp hj

theorem mem_dual_iff_support_nonneg {n : ℕ} (hn : 0 < n) {c : Vector n} :
    c ∈ dual n ↔ 0 ≤ support c :=
  mem_dual_iff_slice.trans (le_support_iff hn).symm

theorem isClosed_dual (n : ℕ) : IsClosed (dual n) := by
  have he : dual n = ⋂ h : {h : Vector n // InAlmostEntropicCone n h},
      {c | 0 ≤ pairing c h.1} := by
    ext c
    simp only [dual, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [he]
  exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_pairing_left h.1)

noncomputable def coeffL1 {n : ℕ} (c : Vector n) : ℝ := ∑ S, |c S|

theorem abs_pairing_le {n : ℕ} (c h : Vector n) :
    |pairing c h| ≤ coeffL1 c * ‖h‖ := by
  rw [coeffL1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h S)
    (abs_nonneg _)

theorem support_pos_iff_penalty {n : ℕ} (hn : 0 < n) {c : Vector n} :
    0 < support c ↔ ∃ k : ℕ, (k : ℝ) • c - topCoord n ∈ dual n := by
  constructor
  · intro hc
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / support c)
    refine ⟨k, mem_dual_iff_slice.mpr fun h hh => ?_⟩
    have hm := (div_lt_iff₀ hc).mp hk
    simp only [pairing_sub_left, pairing_smul_left, pairing_topCoord, hh.2]
    linarith [mul_le_mul_of_nonneg_left (support_le hn hh (c := c))
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rintro ⟨k, hk⟩
    obtain ⟨h, hh, he, _⟩ := exists_support_eq hn c
    have hv := mem_dual_iff_slice.mp hk h hh
    simp only [pairing_sub_left, pairing_smul_left, pairing_topCoord, hh.2, ← he] at hv
    exact pos_of_mul_pos_right (show 0 < (k : ℝ) * support c by linarith) (by positivity)

theorem interior_iff_support_pos {n : ℕ} (hn : 0 < n) {c : Vector n} :
    c ∈ interior (dual n) ↔ 0 < support c := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    let δ := ε / (2 * (‖topCoord n‖ + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hnorm := norm_nonneg (topCoord n)
    have hdist : dist (c - δ • topCoord n) c < ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ]
      change (ε / (2 * (‖topCoord n‖ + 1))) * ‖topCoord n‖ < ε
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hb := mem_dual_iff_slice.mp (hball hdist)
    have hlow : δ ≤ support c := (le_support_iff hn).mpr fun h hh => by
      have hu := hb h hh
      simp only [pairing_sub_left, pairing_smul_left, pairing_topCoord, hh.2, mul_one] at hu
      linarith
    exact hδ.trans_le hlow
  · intro hc
    let d : ℝ := Fintype.card (Finset (Fin n))
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hd : 0 < d + 1 := by linarith
    refine ⟨support c / (d + 1), div_pos hc hd, fun g hg => mem_dual_iff_slice.mpr fun h hh => ?_⟩
    have hg' : ‖g - c‖ < support c / (d + 1) := by
      change dist g c < support c / (d + 1) at hg
      rwa [dist_eq_norm] at hg
    have hhNorm : ‖h‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun S => by
      rw [Real.norm_eq_abs, abs_of_nonneg (slice_coord_bounds hh S).1]
      exact (slice_coord_bounds hh S).2
    have hL1 : coeffL1 (g - c) ≤ d * ‖g - c‖ := by
      unfold coeffL1
      calc
        (∑ S, |(g - c) S|) ≤ ∑ _ : Finset (Fin n), ‖g - c‖ :=
          Finset.sum_le_sum fun S _ => norm_le_pi_norm (g - c) S
        _ = d * ‖g - c‖ := by simp [d, nsmul_eq_mul]
    have hprod : coeffL1 (g - c) * ‖h‖ ≤ coeffL1 (g - c) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hhNorm
        (show 0 ≤ coeffL1 (g - c) from Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hdiff : |pairing (g - c) h| ≤ d * ‖g - c‖ :=
      (abs_pairing_le _ _).trans (hprod.trans hL1)
    have hstrict : d * ‖g - c‖ < support c := by
      have haux := (lt_div_iff₀ hd).mp hg'
      nlinarith [norm_nonneg (g - c)]
    have hval := support_le hn hh (c := c)
    have hneg := neg_abs_le (pairing (g - c) h)
    rw [pairing_sub_left] at hneg hdiff
    linarith

theorem frontier_iff_support_zero {n : ℕ} (hn : 0 < n) {c : Vector n} :
    c ∈ frontier (dual n) ↔ support c = 0 := by
  rw [frontier, (isClosed_dual n).closure_eq, Set.mem_sdiff,
    mem_dual_iff_support_nonneg hn, interior_iff_support_pos hn]
  exact ⟨fun h => le_antisymm (not_lt.mp h.2) h.1, fun h => by simp [h]⟩

theorem not_mem_dual_iff_support_neg {n : ℕ} (hn : 0 < n) {c : Vector n} :
    c ∉ dual n ↔ support c < 0 := by
  rw [mem_dual_iff_support_nonneg hn, not_le]

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.isCompact_slice,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.slice_nonempty,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.almostEntropic_add,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.interior_iff_support_pos,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.support_pos_iff_penalty,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.frontier_iff_support_zero,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.not_mem_dual_iff_support_neg] do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on nonstandard axiom {dep}"
