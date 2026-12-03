import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Incidence factorizations and fitting matrices for modular-intersection side
information. This file proves matrix certificates from the network-coding
attempt. The index-to-network reduction and asymptotic estimates are separate.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection

/-- The vertices of the modular-intersection graph. -/
abbrev Vertex (m k : ℕ) := {S : Finset (Fin m) // S.card = k}

/-- A row or column of the incidence factor is indexed by a small subset. -/
abbrev Feature (m d : ℕ) :=
  Σ j : Fin (d + 1), {U // U ∈ (univ : Finset (Fin m)).powersetCard j.val}

/-- The dimension of the incidence factorization. -/
theorem card_feature (m d : ℕ) :
    Fintype.card (Feature m d) = ∑ j ∈ range (d + 1), m.choose j := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (m.choose ·) (d + 1)

theorem card_vertex (m k : ℕ) : Fintype.card (Vertex m k) = m.choose k := by
  simp [Vertex, Fintype.card_finset_len]

theorem card_feature_le {m d : ℕ} (hm : 0 < m) :
    Fintype.card (Feature m d) ≤ (d + 1) * m ^ d := by
  rw [card_feature]
  calc
    _ ≤ ∑ _j ∈ range (d + 1), m ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_right hm (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by simp

def intersectionSize {m k : ℕ} (S T : Vertex m k) : ℕ := (S.val ∩ T.val).card

def Adj {m k : ℕ} (P : ℕ) (S T : Vertex m k) : Prop :=
  S ≠ T ∧ Nat.ModEq P (intersectionSize S T) k

theorem intersectionSize_self {m k : ℕ} (S : Vertex m k) :
    intersectionSize S S = k := by simp [intersectionSize, S.property]

theorem intersectionSize_lt {m k : ℕ} {S T : Vertex m k} (hne : S ≠ T) :
    intersectionSize S T < k := by
  unfold intersectionSize
  have hS : S.val.card = k := S.property
  have hT : T.val.card = k := T.property
  have hleS : S.val ∩ T.val ⊆ S.val := inter_subset_left
  have hleT : S.val ∩ T.val ⊆ T.val := inter_subset_right
  have hcard := card_le_card hleS
  by_contra h
  push Not at h
  have heq : (S.val ∩ T.val).card = k := by omega
  apply hne
  exact Subtype.ext ((eq_of_subset_of_card_le hleS (by omega)).symm.trans
    (eq_of_subset_of_card_le hleT (by omega)))

variable {F : Type*} [Field F]

/-- The weighted containment kernel on two sets of a common cardinality. -/
def binomialKernel {m k d : ℕ} (a : Fin (d + 1) → F) : Matrix (Vertex m k) (Vertex m k) F :=
  fun S T => ∑ j, a j * (Nat.choose (intersectionSize S T) j.val : F)

/-- The left factor is ordinary containment. -/
def incidence {m k d : ℕ} : Matrix (Vertex m k) (Feature m d) F :=
  fun S v => if v.2.val ⊆ S.val then 1 else 0

/-- The right factor is the transpose of containment with weights on the features. -/
def weightedIncidence {m k d : ℕ} (a : Fin (d + 1) → F) :
    Matrix (Feature m d) (Vertex m k) F :=
  fun v T => if v.2.val ⊆ T.val then a v.1 else 0

theorem binomialKernel_factor {m k d : ℕ} (a : Fin (d + 1) → F) :
    (binomialKernel a : Matrix (Vertex m k) (Vertex m k) F) =
      incidence * weightedIncidence a := by
  classical
  ext S T
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  unfold binomialKernel
  apply Finset.sum_congr rfl
  intro j _
  trans ∑ U ∈ (univ : Finset (Fin m)).powersetCard j.val,
    if U ⊆ S.val ∩ T.val then a j else 0
  · have hfilter :
        ((univ : Finset (Fin m)).powersetCard j.val).filter
          (fun U => U ⊆ S.val ∩ T.val) =
          (S.val ∩ T.val).powersetCard j.val := by
      ext U
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, card_powersetCard, nsmul_eq_mul]
    exact mul_comm _ _
  · rw [Finset.sum_subtype _ (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro U _
    dsimp [incidence, weightedIncidence]
    by_cases hS : U.val ⊆ S.val <;> by_cases hT : U.val ⊆ T.val <;>
      simp [hS, hT, subset_inter_iff]

theorem binomialKernel_rank {m k d : ℕ} (a : Fin (d + 1) → F) :
    (binomialKernel a : Matrix (Vertex m k) (Vertex m k) F).rank ≤
      ∑ j ∈ range (d + 1), m.choose j := by
  rw [binomialKernel_factor, ← card_feature]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem choose_periodic {p a n j : ℕ} [Fact p.Prime] (hj : j < p ^ a) :
    n.choose j ≡ (n % p ^ a).choose j [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpow : 0 < p ^ a := pow_pos hp _
  have h₁ := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := n) (k := j) a
  have h₂ := Choose.choose_modEq_choose_mul_prod_range_choose
    (p := p) (n := n % p ^ a) (k := j) a
  rw [← Int.natCast_modEq_iff]
  apply h₁.trans
  apply Int.ModEq.trans _ h₂.symm
  simp only [Nat.div_eq_of_lt hj, Nat.choose_zero_right, Int.natCast_one, one_mul]
  have heq :
      (∏ i ∈ range a, (n / p ^ i % p).choose (j / p ^ i % p)) =
      ∏ i ∈ range a, (n % p ^ a / p ^ i % p).choose (j / p ^ i % p) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hid : i + 1 ≤ a := mem_range.mp hi
    have hd : p ^ i * p ∣ p ^ a := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow p hid
    rw [← Nat.mod_mul_right_div_self n (p ^ i) p,
      ← Nat.mod_mul_right_div_self (n % p ^ a) (p ^ i) p, Nat.mod_mod_of_dvd n hd]
  rw [heq]

theorem choose_periodic_cast {p a n j : ℕ} [Fact p.Prime] [CharP F p] (hj : j < p ^ a) :
    (n.choose j : F) = ((n % p ^ a).choose j : F) := by
  have h : (n.choose j : ZMod p) = ((n % p ^ a).choose j : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (choose_periodic (p := p) (a := a) hj)
  simpa only [map_natCast] using congrArg (ZMod.castHom (dvd_refl p) F) h

theorem choose_shift_indicator {p a x k : ℕ} [Fact p.Prime] [CharP F p] :
    let P := p ^ a
    let d := P - 1
    let c := d - k % P
    ((x + c).choose d : F) = if Nat.ModEq P x k then 1 else 0 := by
  dsimp
  have hP : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos _
  let P := p ^ a
  let d := P - 1
  let c := d - k % P
  change ((x + c).choose d : F) = if Nat.ModEq P x k then 1 else 0
  have hd : d < P := by dsimp [d, P]; omega
  have hshift : (k + c) % P = d := by
    rw [Nat.add_mod]
    have hc : c < P := lt_of_le_of_lt (Nat.sub_le ..) hd
    rw [Nat.mod_eq_of_lt hc]
    have heq : k % P + c = d := by
      have hk := Nat.mod_lt k hP
      dsimp [c, d, P] at *
      omega
    rw [heq, Nat.mod_eq_of_lt hd]
  have hmod : (x + c) % P = d ↔ Nat.ModEq P x k := by
    rw [← hshift]
    change Nat.ModEq P (x + c) (k + c) ↔ Nat.ModEq P x k
    exact ⟨Nat.ModEq.add_right_cancel' c, Nat.ModEq.add_right c⟩
  rw [choose_periodic_cast (p := p) (a := a) (F := F) (n := x + c) hd]
  split_ifs with h
  · rw [hmod.mpr h, Nat.choose_self, Nat.cast_one]
  · have hx : (x + c) % P < d := by
      have := Nat.mod_lt (x + c) hP
      have := mt hmod.mp h
      dsimp [d, P] at *
      omega
    rw [Nat.choose_eq_zero_of_lt hx, Nat.cast_zero]

open Polynomial in
/-- The composition of a shifted binomial coefficient with an integer affine map
    still has a degree-d incidence factorization in every characteristic. -/
theorem choose_affine_expansion (b u d : ℕ) :
    ∃ a : Fin (d + 1) → F, ∀ x : ℕ,
      ((b + u * x).choose d : F) = ∑ j, a j * (x.choose j.val : F) := by
  let B : F[X] := X + 1
  let Y : F[X] := B ^ u - 1
  let c : ℕ → F := fun j => (B ^ b * Y ^ j).coeff d
  refine ⟨fun j => c j.val, fun x => ?_⟩
  have hY : X ∣ Y := by
    rw [X_dvd_iff]
    simp [Y, B, coeff_X_add_one_pow]
  have hc (j : ℕ) (hj : d < j) : c j = 0 := by
    have hdvd : X ^ j ∣ B ^ b * Y ^ j := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hY _) _
    exact X_pow_dvd_iff.mp hdvd d hj
  have hexpand : B ^ (b + u * x) = ∑ j ∈ range (x + 1),
      (B ^ b * Y ^ j) * (x.choose j : F[X]) := by
    have h : B ^ u = Y + 1 := by simp [Y]
    have hx : (Y + 1) ^ x = ∑ j ∈ range (x + 1), Y ^ j * (x.choose j : F[X]) := by
      simpa only [one_pow, mul_one] using add_pow Y 1 x
    simp_rw [mul_assoc]
    rw [pow_add, pow_mul, h, hx, mul_sum]
  have he : ((b + u * x).choose d : F) =
      ∑ j ∈ range (x + 1), c j * (x.choose j : F) := by
    simpa only [Finset.sum_apply, finsetSum_coeff, c, coeff_mul_natCast, B,
      coeff_X_add_one_pow] using congrArg (fun q : F[X] => q.coeff d) hexpand
  rw [he, Fin.sum_univ_eq_sum_range (fun j => c j * (x.choose j : F)) (d + 1)]
  let f : ℕ → F := fun j => c j * (x.choose j : F)
  change (∑ j ∈ range (x + 1), f j) = ∑ j ∈ range (d + 1), f j
  rcases le_total x d with hxd | hdx
  · apply Finset.sum_subset (range_mono (Nat.succ_le_succ hxd))
    intro j _ hj
    have hj' : x < j := by simp only [mem_range, not_lt] at hj; omega
    simp [f, Nat.choose_eq_zero_of_lt hj']
  · symm
    apply Finset.sum_subset (range_mono (Nat.succ_le_succ hdx))
    intro j _ hj
    have hj' : d < j := by simp only [mem_range, not_lt] at hj; omega
    simp [f, hc _ hj']

/-- The selected characteristic supplies a diagonal-one fitting matrix. -/
theorem selected_weights {m k p a : ℕ} [Fact p.Prime] [CharP F p] :
    ∃ w : Fin (p ^ a - 1 + 1) → F,
      (∀ S : Vertex m k, binomialKernel w S S = 1) ∧
      (∀ S T : Vertex m k, S ≠ T → ¬ Adj (p ^ a) S T → binomialKernel w S T = 0) := by
  let P := p ^ a
  let d := P - 1
  let c := d - k % P
  obtain ⟨w, hw⟩ := choose_affine_expansion (F := F) c 1 d
  refine ⟨w, ?_, ?_⟩
  · intro S
    rw [binomialKernel, ← hw, intersectionSize_self, one_mul, add_comm c,
      choose_shift_indicator (p := p) (a := a) (k := k) (F := F)]
    rw [ite_eq_left (Nat.ModEq.refl _)]
  · intro S T hne hna
    rw [binomialKernel, ← hw, one_mul, add_comm c,
      choose_shift_indicator (p := p) (a := a) (k := k) (F := F)]
    exact ite_eq_right (fun h => hna ⟨hne, h⟩)

/-- For a modulus coprime to the field characteristic, a degree k/P kernel fits
    the complement. No inverse of the degree factorial is required. -/
theorem complement_weights {m k P q : ℕ} [Fact q.Prime] [CharP F q]
    (hP : 0 < P) (hcop : P.Coprime q) :
    ∃ w : Fin (k / P + 1) → F,
      (∀ S : Vertex m k, binomialKernel w S S = 1) ∧
      (∀ S T : Vertex m k, Adj P S T → binomialKernel w S T = 0) := by
  let d := k / P
  let Q := q ^ d
  have hdQ : d < Q := d.lt_pow_self (Fact.out : q.Prime).one_lt
  have : NeZero Q := ⟨ne_of_gt ((Nat.zero_le d).trans_lt hdQ)⟩
  let u : ℕ := ((P : ZMod Q)⁻¹).val
  have hu : (u : ZMod Q) * (P : ZMod Q) = 1 := ZMod.val_inv_mul (hcop.pow_right d)
  let b : ℕ := ((d : ZMod Q) - (u : ZMod Q) * (k : ZMod Q)).val
  have hb : (b : ZMod Q) = (d : ZMod Q) - (u : ZMod Q) * (k : ZMod Q) :=
    ZMod.natCast_zmod_val _
  have hres (x j : ℕ) (hj : j ≤ d) (hx : x + P * j = k) : (b + u * x) % Q = d - j := by
    have hk : (k : ZMod Q) = (x : ZMod Q) + (P : ZMod Q) * (j : ZMod Q) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, hx]
    have hz : ((b + u * x : ℕ) : ZMod Q) = ((d - j : ℕ) : ZMod Q) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj, hb, hk]
      calc
        _ = (d : ZMod Q) - ((u : ZMod Q) * (P : ZMod Q)) * (j : ZMod Q) := by ring
        _ = _ := by rw [hu, one_mul]
    have hm := (ZMod.natCast_eq_natCast_iff _ _ Q).1 hz
    change (b + u * x) % Q = (d - j) % Q at hm
    rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) hdQ)] at hm
  have hfit (x j : ℕ) (hj : j ≤ d) (hx : x + P * j = k) :
      ((b + u * x).choose d : F) = ((d - j).choose d : F) := by
    rw [choose_periodic_cast (p := q) (a := d) (F := F) (n := b + u * x) hdQ, hres x j hj hx]
  obtain ⟨w, hw⟩ := choose_affine_expansion (F := F) b u d
  refine ⟨w, ?_, ?_⟩
  · intro S
    rw [binomialKernel, ← hw, intersectionSize_self, hfit k 0 (Nat.zero_le _) (by simp),
      Nat.sub_zero, Nat.choose_self, Nat.cast_one]
  · intro S T hAdj
    let x := intersectionSize S T
    have hlt : x < k := intersectionSize_lt hAdj.1
    obtain ⟨j, hj⟩ := hAdj.2.dvd'
    have hsum : x + P * j = k := by omega
    have hjpos : 0 < j := by
      by_contra h
      have : j = 0 := by omega
      simp_all
    have hjd : j ≤ d := by
      apply (Nat.le_div_iff_mul_le hP).2
      rw [Nat.mul_comm j P]
      omega
    have hzero : (d - j).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [binomialKernel, ← hw, hfit x j hjd hsum, hzero, Nat.cast_zero]

/-- Assign zero to the extra feature levels to compare factorizations of
    different degrees using the same intermediate space. -/
def padWeights {d D : ℕ} (w : Fin (d + 1) → F) : Fin (D + 1) → F :=
  fun j => if hj : j.val < d + 1 then w ⟨j.val, hj⟩ else 0

theorem binomialKernel_pad {m k d D : ℕ} (hd : d ≤ D) (w : Fin (d + 1) → F) :
    (binomialKernel (padWeights (D := D) w) : Matrix (Vertex m k) (Vertex m k) F) =
      binomialKernel w := by
  ext S T
  let f : ℕ → F := fun j =>
    if hj : j < d + 1 then w ⟨j, hj⟩ * ((intersectionSize S T).choose j : F) else 0
  have hsmall : (∑ j : Fin (d + 1), f j.val) = binomialKernel w S T := by
    unfold binomialKernel
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [dite_eq_left j.isLt]
  have hlarge : (∑ j : Fin (D + 1), f j.val) = binomialKernel (padWeights (D := D) w) S T := by
    unfold binomialKernel
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < d + 1
    · simp only [f, padWeights, dite_eq_left hj]
    · simp only [f, padWeights, dite_eq_right hj, zero_mul]
  rw [← hlarge, ← hsmall, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (range_mono (Nat.succ_le_succ hd))
  intro j _ hj
  simp only [mem_range] at hj
  exact dite_eq_right hj

/-- The selected and complementary degrees can both be bounded by 3a
    for a square subset size and either selected prime 2 or 3. -/
theorem degree_bounds {p a : ℕ} [Fact p.Prime] (hp : p ≤ 3) (ha : 0 < a) :
    ∃ e : ℕ, p ^ e ≤ a ∧ a < p ^ (e + 1) ∧
      p ^ e - 1 ≤ 3 * a ∧ a ^ 2 / p ^ e ≤ 3 * a := by
  let e := Nat.log p a
  have hlo : p ^ e ≤ a := Nat.pow_log_le_self p ha.ne'
  have hhi : a < p ^ (e + 1) := Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt a
  refine ⟨e, hlo, hhi, by omega, ?_⟩
  have hP : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hP).2
  have hnext : a < p ^ e * p := by simpa only [pow_succ] using hhi
  calc
    a ^ 2 = a * a := pow_two a
    _ < a * (p ^ e * p) := Nat.mul_lt_mul_of_pos_left hnext ha
    _ = (p * a) * p ^ e := by ring
    _ ≤ (3 * a + 1) * p ^ e := by
      apply Nat.mul_le_mul_right
      have := Nat.mul_le_mul_right a hp
      omega

/-- Use the same feature space for the selected construction and for every
    complementary certificate over another prime characteristic. -/
theorem square_weights {m a p : ℕ} [Fact p.Prime] (hp : p ≤ 3) (ha : 0 < a) :
    ∃ P : ℕ,
      (∃ w : Fin (3 * a + 1) → ZMod p,
        (∀ S : Vertex m (a ^ 2), binomialKernel w S S = 1) ∧
        (∀ S T : Vertex m (a ^ 2), S ≠ T → ¬ Adj P S T → binomialKernel w S T = 0)) ∧
      (∀ (K : Type*) [Field K] (q : ℕ) [Fact q.Prime] [CharP K q], p ≠ q →
        ∃ w : Fin (3 * a + 1) → K,
          (∀ S : Vertex m (a ^ 2), binomialKernel w S S = 1) ∧
          (∀ S T : Vertex m (a ^ 2), Adj P S T → binomialKernel w S T = 0)) := by
  obtain ⟨e, -, -, hleft, hright⟩ := degree_bounds hp ha
  refine ⟨p ^ e, ?_, ?_⟩
  · obtain ⟨w, hdiag, hoff⟩ :=
      selected_weights (F := ZMod p) (m := m) (k := a ^ 2) (a := e)
    refine ⟨padWeights (D := 3 * a) w, ?_, ?_⟩ <;> rw [binomialKernel_pad hleft] <;> assumption
  · intro K _ q _ _ hpq
    have hP : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
    have hcop : (p ^ e).Coprime q := by
      simpa only [pow_one] using Nat.coprime_pow_primes e 1
        (Fact.out : p.Prime) (Fact.out : q.Prime) hpq
    obtain ⟨w, hdiag, hoff⟩ :=
      complement_weights (F := K) (m := m) (k := a ^ 2) hP hcop
    refine ⟨padWeights (D := 3 * a) w, ?_, ?_⟩ <;> rw [binomialKernel_pad hright] <;> assumption

/-- Index the common set of vertices by a consecutive range. -/
noncomputable def vertexEquiv (m k : ℕ) : Vertex m k ≃ Fin (m.choose k) :=
  (Fintype.equivFin (Vertex m k)).trans (finCongr (card_vertex m k))

/-- A Fin-indexed version of the containment factorization for use by encoders. -/
theorem fin_factor {m k d : ℕ} (w : Fin (d + 1) → F) :
    let n := m.choose k
    let r := Fintype.card (Feature m d)
    ∃ (U : Fin n → Fin r → F) (V : Fin r → Fin n → F), ∀ i j,
      binomialKernel w ((vertexEquiv m k).symm i) ((vertexEquiv m k).symm j) =
        ∑ l, U i l * V l j := by
  let e := Fintype.equivFin (Feature m d)
  refine ⟨fun i l => incidence ((vertexEquiv m k).symm i) (e.symm l),
    fun l j => weightedIncidence w (e.symm l) ((vertexEquiv m k).symm j), ?_⟩
  intro i j
  rw [binomialKernel_factor, Matrix.mul_apply]
  exact Fintype.sum_equiv e _ _ (fun s => by simp)

end InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection

run_cmd do
  for result in [
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.card_vertex,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.card_feature_le,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.binomialKernel_factor,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.binomialKernel_rank,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.selected_weights,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.complement_weights,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.square_weights,
      ``InfoTheory.Solutions.LinearNetworkCodingGapSupport.ModularIntersection.fin_factor] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
