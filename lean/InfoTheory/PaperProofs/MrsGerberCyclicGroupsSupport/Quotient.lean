import InfoTheory.PaperProofs.MrsGerberCyclicGroupsSupport.EqualityCase

/-!
# Quotient chain-rule bounds (proof of Theorem 2, eqs. (cond-gap), (quot-lb), mass loss)

For a subgroup `K ≤ G`, write `A = π(X)` for the image in `G ⧸ K`, `w(P) = P(K)` (`inMass`), and
`p = P(· | X ∈ K)` as a law on `K` (`restrictK`). We prove
* `cond_gap`: `H(X) ≤ H(A) + w H(p) + (1 - w) log₂ |K|`;
* `quot_lb`: `H(X + Y) ≥ max (H A) (H B) + w(P) w(Q) H(p * q)`;
* `binaryEntropy_le_quot`: `h₂(1 - w(P)) ≤ H(A)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.MrsGerberCyclicGroups

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### Generic helpers -/

section Generic

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

/-- Conditional law of the first coordinate given the second (uniform if the condition is null). -/
def condLaw [Nonempty α] (M : ProbDist (α × ι)) (i : ι) : ProbDist α :=
  if h : M.snd.pmf i = 0 then ProbDist.uniform
  else
    { pmf := fun a => M.pmf (a, i) / M.snd.pmf i
      nonneg := fun a => div_nonneg (M.nonneg (a, i)) (M.snd.nonneg i)
      sum_one := by rw [← Finset.sum_div]; exact div_self h }

lemma condLaw_mul [Nonempty α] (M : ProbDist (α × ι)) (i : ι) (a : α) :
    M.pmf (a, i) = M.snd.pmf i * (condLaw M i).pmf a := by
  unfold condLaw
  split_ifs with h
  · have hle : M.pmf (a, i) ≤ M.snd.pmf i := by
      simp only [ProbDist.snd]
      exact Finset.single_le_sum (f := fun a => M.pmf (a, i)) (fun a _ => M.nonneg _)
        (Finset.mem_univ a)
    rw [h] at hle ⊢
    simp only [zero_mul]
    exact le_antisymm hle (M.nonneg _)
  · simp only; field_simp

lemma condLaw_pmf [Nonempty α] (M : ProbDist (α × ι)) (i : ι) (h : M.snd.pmf i ≠ 0) (a : α) :
    (condLaw M i).pmf a = M.pmf (a, i) / M.snd.pmf i := by
  unfold condLaw; rw [dif_neg h]

lemma condEntropy_eq_sum [Nonempty α] (M : ProbDist (α × ι)) :
    condEntropy M = ∑ i, M.snd.pmf i * shannonEntropy (condLaw M i) :=
  InfoTheory.Solutions.MrsGerberGeneral.condEntropy_eq_sum_cond M (condLaw M)
    (fun i a => condLaw_mul M i a)

lemma prod_map_map (P : ProbDist α) (Q : ProbDist β) (f : α → γ) (g : β → ι) :
    (P.map f).prod (Q.map g) = (P.prod Q).map (Prod.map f g) := by
  apply pd_ext; rintro ⟨c, i⟩
  simp only [ProbDist.prod]
  rw [pmf_map, pmf_map, pmf_map, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- A law supported in a set `{p}` has entropy at most `log₂ #{p}`. -/
lemma entropy_le_of_supported {G : Type*} [AddCommGroup G] [Fintype G] (K : AddSubgroup G)
    (R : ProbDist G) (hR : ∀ x, x ∉ K → R.pmf x = 0) :
    shannonEntropy R ≤ log2 (Nat.card K) := by
  let RK : ProbDist K :=
    { pmf := fun k => R.pmf k
      nonneg := fun k => R.nonneg k
      sum_one := by
        rw [← R.sum_one]
        rw [show ∑ k : K, R.pmf k = ∑ x ∈ Finset.univ.filter (· ∈ K), R.pmf x from
          (Finset.sum_subtype _ (fun x => by simp) _).symm]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rfl
        · rw [hR x hx] }
  have hH : shannonEntropy R = shannonEntropy RK := by
    unfold shannonEntropy
    rw [show ∑ k : K, negPLogP (RK.pmf k) = ∑ x ∈ Finset.univ.filter (· ∈ K), negPLogP (R.pmf x) from
      (Finset.sum_subtype _ (fun x => by simp) (fun x => negPLogP (R.pmf x))).symm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [hR x hx, negPLogP_zero]
  rw [hH, Nat.card_eq_fintype_card]
  have : Nonempty K := ⟨0⟩
  exact shannonEntropy_le_log2_card RK

end Generic

/-! ### Shifts -/

section Shift

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The law of `X - g` for `X ~ P`: `(shiftDist P g)(w) = P(w + g)`. -/
def shiftDist (P : ProbDist G) (g : G) : ProbDist G where
  pmf w := P.pmf (w + g)
  nonneg w := P.nonneg _
  sum_one := by
    rw [← P.sum_one]
    exact Fintype.sum_equiv (Equiv.addRight g) _ _ (fun w => rfl)

lemma shannonEntropy_shiftDist (P : ProbDist G) (g : G) :
    shannonEntropy (shiftDist P g) = shannonEntropy P := by
  unfold shannonEntropy
  exact Fintype.sum_equiv (Equiv.addRight g) _ _ (fun w => rfl)

lemma sumDist_shiftDist (P Q : ProbDist G) (a b : G) :
    sumDist (shiftDist P a) (shiftDist Q b) = shiftDist (sumDist P Q) (a + b) := by
  apply pd_ext; intro z
  simp only [shiftDist]
  rw [sumDist_pmf, sumDist_pmf]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => by
    simp only [Equiv.coe_addRight]; congr 2; abel)

end Shift

/-! ### Quotient by a subgroup -/

variable {G : Type*} [AddCommGroup G] [Fintype G] (K : AddSubgroup G)

/-- `w(P) = P(K)`. -/
def inMass (P : ProbDist G) : ℝ := ∑ x, if x ∈ K then P.pmf x else 0

lemma sum_subgroup (f : G → ℝ) : ∑ k : K, f k = ∑ x, if x ∈ K then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) f).symm

lemma inMass_nonneg (P : ProbDist G) : 0 ≤ inMass K P :=
  Finset.sum_nonneg fun x _ => by split_ifs; exact P.nonneg x; exact le_rfl

lemma inMass_le_one (P : ProbDist G) : inMass K P ≤ 1 := by
  rw [← P.sum_one]
  exact Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact P.nonneg x

/-- The conditional law `P(· | X ∈ K)` as a law on `K`. -/
def restrictK (P : ProbDist G) (h : inMass K P ≠ 0) : ProbDist K where
  pmf k := P.pmf k / inMass K P
  nonneg k := div_nonneg (P.nonneg k) (inMass_nonneg K P)
  sum_one := by
    rw [← Finset.sum_div, sum_subgroup K (fun x => P.pmf x)]
    exact div_self h

lemma map_mk_zero (P : ProbDist G) :
    (P.map (QuotientAddGroup.mk : G → G ⧸ K)).pmf 0 = inMass K P := by
  rw [pmf_map]; unfold inMass
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [QuotientAddGroup.eq_zero_iff]

/-- `(P * Q)` pushed to `G ⧸ K` is the sum of the pushed laws. -/
lemma map_mk_sumDist (P Q : ProbDist G) :
    (sumDist P Q).map (QuotientAddGroup.mk : G → G ⧸ K) =
      sumDist (P.map (QuotientAddGroup.mk : G → G ⧸ K)) (Q.map (QuotientAddGroup.mk : G → G ⧸ K)) := by
  unfold sumDist
  rw [map_comp_eq, prod_map_map, map_comp_eq]
  congr 1

lemma map_val_pmf (R : ProbDist K) (x : G) :
    (R.map (Subtype.val : K → G)).pmf x = if h : x ∈ K then R.pmf ⟨x, h⟩ else 0 := by
  rw [pmf_map]
  split_ifs with hx
  · rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro k _ hk; rw [if_neg]; intro h'; apply hk; ext; exact h'
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro h'; apply hx; rw [← h']; exact k.2

lemma restrictK_map_val (P : ProbDist G) (h : inMass K P ≠ 0) (x : G) :
    ((restrictK K P h).map (Subtype.val : K → G)).pmf x =
      if x ∈ K then P.pmf x / inMass K P else 0 := by
  rw [pmf_map]
  split_ifs with hx
  · rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp [restrictK]
    · intro k _ hk; rw [if_neg]; intro h'; apply hk; ext; exact h'
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro h'; apply hx; rw [← h']; exact k.2

lemma fiber_supported (R : ProbDist G) (a : G)
    (hR : ∀ x : G, (QuotientAddGroup.mk x : G ⧸ K) ≠ QuotientAddGroup.mk a → R.pmf x = 0) :
    shannonEntropy R ≤ log2 (Nat.card K) := by
  have h := entropy_le_of_supported K (shiftDist R a) (fun w hw => by
    show R.pmf (w + a) = 0
    apply hR
    intro he
    rw [QuotientAddGroup.eq] at he
    have : -(w + a) + a = -w := by abel
    rw [this] at he
    exact hw (by simpa using K.neg_mem he))
  rwa [shannonEntropy_shiftDist] at h

/-- **(cond-gap)**: `H(X) ≤ H(A) + w H(p) + (1 - w) log₂ |K|`. -/
lemma cond_gap (P : ProbDist G) (h : inMass K P ≠ 0) :
    shannonEntropy P ≤ shannonEntropy (P.map (QuotientAddGroup.mk : G → G ⧸ K)) +
      inMass K P * shannonEntropy (restrictK K P h) + (1 - inMass K P) * log2 (Nat.card K) := by
  have : Nonempty G := ⟨0⟩
  set π : G → G ⧸ K := QuotientAddGroup.mk
  set LX := P.map (fun x => (x, π x))
  have hinj : Function.Injective (fun x : G => (x, π x)) := fun x y h => (Prod.mk.inj h).1
  have hH : shannonEntropy LX = shannonEntropy P := shannonEntropy_map_injective P hinj
  have hsnd : LX.snd = P.map π := by rw [snd_eq_map_snd', map_comp_eq]; rfl
  have hchain := shannonEntropy_chain_rule LX
  rw [condEntropy_eq_sum, hsnd, hH] at hchain
  rw [hchain]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun a => (P.map π).pmf a * shannonEntropy (condLaw LX a)) (Finset.mem_univ 0)
  rw [← hsplit, map_mk_zero]
  -- the `a = 0` term
  have h0 : shannonEntropy (condLaw LX 0) = shannonEntropy (restrictK K P h) := by
    have heq : condLaw LX 0 = (restrictK K P h).map Subtype.val := by
      apply pd_ext; intro x
      have hs : LX.snd.pmf 0 ≠ 0 := by rw [hsnd, map_mk_zero]; exact h
      rw [condLaw_pmf LX 0 hs, restrictK_map_val, hsnd, map_mk_zero]
      simp only [LX]
      rw [pmf_map]
      split_ifs with hx
      · rw [Finset.sum_eq_single x]
        · simp [π, (QuotientAddGroup.eq_zero_iff x).mpr hx]
        · intro y _ hy; rw [if_neg]; intro h'; exact hy (Prod.mk.inj h').1
        · simp
      · rw [Finset.sum_eq_zero, zero_div]
        intro y _
        rw [if_neg]
        intro h'
        obtain ⟨rfl, h2⟩ := Prod.mk.inj h'
        exact hx ((QuotientAddGroup.eq_zero_iff y).mp h2)
    rw [heq]; exact shannonEntropy_map_injective _ Subtype.val_injective
  rw [h0]
  -- the remaining terms
  have hrest : ∑ a ∈ Finset.univ.erase (0 : G ⧸ K), (P.map π).pmf a * shannonEntropy (condLaw LX a) ≤
      ∑ a ∈ Finset.univ.erase (0 : G ⧸ K), (P.map π).pmf a * log2 (Nat.card K) := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : (P.map π).pmf a = 0
    · rw [ha]; simp
    · refine mul_le_mul_of_nonneg_left ?_ ((P.map π).nonneg a)
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective a
      apply fiber_supported K _ x₀
      intro x hx
      have hs : LX.snd.pmf (π x₀) ≠ 0 := by rw [hsnd]; exact ha
      rw [condLaw_pmf LX _ hs]
      simp only [LX]
      rw [pmf_map, Finset.sum_eq_zero, zero_div]
      intro y _
      rw [if_neg]
      intro h'
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h'
      exact hx h2
  have hsum1 : ∑ a ∈ Finset.univ.erase (0 : G ⧸ K), (P.map π).pmf a = 1 - inMass K P := by
    have := Finset.add_sum_erase Finset.univ (fun a => (P.map π).pmf a) (Finset.mem_univ 0)
    rw [(P.map π).sum_one, map_mk_zero] at this
    linarith
  rw [← Finset.sum_mul, hsum1] at hrest
  linarith

/-- `h₂(1 - w(P)) ≤ H(A)` (data processing for `1{A ≠ 0}`). -/
lemma binaryEntropy_le_quot (P : ProbDist G) :
    binaryEntropy (1 - inMass K P) ≤ shannonEntropy (P.map (QuotientAddGroup.mk : G → G ⧸ K)) := by
  set π : G → G ⧸ K := QuotientAddGroup.mk
  have hle := shannonEntropy_map_le (fun a : G ⧸ K => decide (a = 0)) (P.map π)
  have hval : shannonEntropy ((P.map π).map (fun a : G ⧸ K => decide (a = 0))) =
      binaryEntropy (1 - inMass K P) := by
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_bool]
    have ht : ((P.map π).map (fun a : G ⧸ K => decide (a = 0))).pmf true = inMass K P := by
      rw [pmf_map, Finset.sum_eq_single 0]
      · simp only [decide_true, if_true]; exact map_mk_zero K P
      · intro a _ ha; simp [ha]
      · simp
    have hf : ((P.map π).map (fun a : G ⧸ K => decide (a = 0))).pmf false = 1 - inMass K P := by
      have hs := ((P.map π).map (fun a : G ⧸ K => decide (a = 0))).sum_one
      rw [Fintype.sum_bool, ht] at hs
      linarith
    rw [ht, hf, sub_sub_cancel]; ring
  linarith

/-- **(quot-lb)**: `H(X + Y) ≥ max (H A) (H B) + w(P) w(Q) H(p * q)`. -/
lemma quot_lb (P Q : ProbDist G) (hP : inMass K P ≠ 0) (hQ : inMass K Q ≠ 0) :
    max (shannonEntropy (P.map (QuotientAddGroup.mk : G → G ⧸ K)))
        (shannonEntropy (Q.map (QuotientAddGroup.mk : G → G ⧸ K))) +
      inMass K P * inMass K Q * shannonEntropy (sumDist (restrictK K P hP) (restrictK K Q hQ)) ≤
    shannonEntropy (sumDist P Q) := by
  have : Nonempty G := ⟨0⟩
  set π : G → G ⧸ K := QuotientAddGroup.mk
  set J := (P.prod Q).map (fun z : G × G => (z.1 + z.2, (π z.1, π z.2)))
  set LZ := (sumDist P Q).map (fun z => (z, π z))
  have hinj : Function.Injective (fun z : G => (z, π z)) := fun x y h => (Prod.mk.inj h).1
  have hH : shannonEntropy LZ = shannonEntropy (sumDist P Q) :=
    shannonEntropy_map_injective _ hinj
  have hLZ : LZ = J.map (Prod.map id (fun w : (G ⧸ K) × (G ⧸ K) => w.1 + w.2)) := by
    simp only [LZ, J, sumDist]
    rw [map_comp_eq, map_comp_eq]
    congr 1
  have hLZsnd : LZ.snd = sumDist (P.map π) (Q.map π) := by
    rw [snd_eq_map_snd', map_comp_eq]
    rw [← map_mk_sumDist]; rfl
  have hJsnd : J.snd = (P.map π).prod (Q.map π) := by
    rw [snd_eq_map_snd', map_comp_eq, prod_map_map]; rfl
  have hchain := shannonEntropy_chain_rule LZ
  rw [hH, hLZsnd] at hchain
  have hmax : max (shannonEntropy (P.map π)) (shannonEntropy (Q.map π)) ≤
      shannonEntropy (sumDist (P.map π) (Q.map π)) :=
    max_le (entropy_le_sumDist_left _ _) (entropy_le_sumDist_right _ _)
  have hcond : condEntropy J ≤ condEntropy LZ := by
    rw [hLZ]; exact condEntropy_le_map_right J _
  -- lower bound for `condEntropy J` by the `(0, 0)` term
  have hJ0 : J.snd.pmf (0, 0) = inMass K P * inMass K Q := by
    rw [hJsnd]; simp only [ProbDist.prod]; rw [map_mk_zero, map_mk_zero]
  have hcond0 : J.snd.pmf (0, 0) * shannonEntropy (condLaw J (0, 0)) ≤ condEntropy J := by
    rw [condEntropy_eq_sum]
    exact Finset.single_le_sum (f := fun w => J.snd.pmf w * shannonEntropy (condLaw J w))
      (fun w _ => mul_nonneg (J.snd.nonneg w) (shannonEntropy_nonneg _)) (Finset.mem_univ _)
  have hne : J.snd.pmf (0, 0) ≠ 0 := by rw [hJ0]; exact mul_ne_zero hP hQ
  have hJpmf : ∀ z, J.pmf (z, (0, 0)) =
      ∑ x, if x ∈ K ∧ z - x ∈ K then P.pmf x * Q.pmf (z - x) else 0 := by
    intro z
    simp only [J]
    rw [pmf_map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (z - x)]
    · simp only [ProbDist.prod, Prod.mk.injEq, add_sub_cancel, true_and, π,
        QuotientAddGroup.eq_zero_iff]
    · intro y _ hy
      rw [if_neg]; intro h'; apply hy
      have := (Prod.mk.inj h').1; rw [← this]; abel
    · simp
  have hlaw : condLaw J (0, 0) =
      (sumDist (restrictK K P hP) (restrictK K Q hQ)).map Subtype.val := by
    apply pd_ext; intro z
    rw [condLaw_pmf J _ hne, hJ0, hJpmf, map_val_pmf]
    by_cases hz : z ∈ K
    · rw [dif_pos hz, sumDist_pmf]
      simp only [restrictK, AddSubgroup.coe_sub]
      rw [sum_subgroup K (fun x => P.pmf x / inMass K P * (Q.pmf (z - x) / inMass K Q)),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ K
      · have hzx : z - x ∈ K := K.sub_mem hz hx
        simp only [hx, hzx, and_self, if_true]
        field_simp
      · simp [hx]
    · rw [dif_neg hz, Finset.sum_eq_zero (fun x _ => if_neg (fun hx => hz (by
          have := K.add_mem hx.2 hx.1; simpa using this))), zero_div]
  rw [hlaw, shannonEntropy_map_injective _ Subtype.val_injective] at hcond0
  rw [hJ0] at hcond0
  linarith

end

end InfoTheory.PaperProofs.MrsGerberCyclicGroups
