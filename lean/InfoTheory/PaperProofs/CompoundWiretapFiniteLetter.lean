import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof
import InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproofSupport.SelectorConverse

/-!
# No finite-letter compound wiretap expression reaches the selector capacity

For the two-bit selector channel (Bob sees a fresh fair tag `J` and the input bit `x_J`;
Eve sees the bit `x_s` for her fixed state `s`) we prove, for every block length `n`,

  `A_n := compoundWiretapRateN selectorChannel n ≤ ∑_j 2^{-n} min(#{i | j i ≠ 0}, #{i | j i ≠ 1})`,

i.e. `A_n ≤ E min(B, n - B)` with `B ~ Bin(n, 1/2)`.  The right side is strictly below `n/2`
for `n ≥ 1`, so `A_n / n` is strictly below the regularized secrecy capacity `1/2` at every
finite block length.

Proof idea.  Bob's information is the average over the tag word `j` of the information
carried by the transversal word `x_{i, j i}` (the tags are independent of everything and
revealed).  For a fixed tag word, that transversal differs from Eve's state-`s` word only in
the positions with `j i ≠ s`, hence `I(V; x_j) ≤ I(V; Z_s) + #{i | j i ≠ s}` for both `s`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.ProbDist InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

namespace InfoTheory.PaperProofs.CompoundWiretapFiniteLetter

open InfoTheory.Problems.WiretapChannelCompoundSecrecy
open InfoTheory.Solutions.WiretapChannelCompoundSecrecy (selectorChannel pairCode coord bob)
open InfoTheory.PaperProofs.CompoundWiretapSingleLetterDisproof
  (selectorTrial selectorTrial_pmf selector_dist_ext selector_prod_map selector_map_id
    selector_uniform_word selector_capacity_exact)
open InfoTheory.Known.Certificates.GrayWynerLossy (mutualInfo_add_condMutualInfo)
open InfoTheory.Solutions.BroadcastChannelThreeReceiversSupport
  (condDist condDist_pmf_of_ne_zero condMutualInfo_eq_sum_condDist)

section General

variable {A B T V : Type*} [Fintype A] [Fintype B] [Fintype T] [Fintype V]

theorem prod_snd_eq (P : ProbDist A) (U : ProbDist T) : (P.prod U).snd = U := by
  apply selector_dist_ext
  intro t
  change (∑ a, P.pmf a * U.pmf t) = _
  rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem prod_fst_eq (P : ProbDist A) (U : ProbDist T) : (P.prod U).fst = P := by
  apply selector_dist_ext
  intro a
  change (∑ t, P.pmf a * U.pmf t) = _
  rw [← Finset.mul_sum, U.sum_one, mul_one]

/-- Conditioning an independently tagged output on its tag recovers the branch law. -/
theorem condDist_indep_tag (P : ProbDist A) (U : ProbDist T) (f : T → A → B) {t : T}
    (ht : U.pmf t ≠ 0) :
    condDist ((P.prod U).map (fun x => (f x.2 x.1, x.2))) t = P.map (f t) := by
  classical
  set R := (P.prod U).map (fun x => (f x.2 x.1, x.2)) with hRdef
  have hpt (b : B) : R.pmf (b, t) = U.pmf t * (P.map (f t)).pmf b := by
    rw [hRdef]
    simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single t]
    · by_cases h : f t a = b <;> simp [h, mul_comm]
    · intro t' _ ht'
      simp [ht']
    · simp
  have hsnd : R.snd.pmf t = U.pmf t := by
    change ∑ b, R.pmf (b, t) = _
    simp_rw [hpt, ← Finset.mul_sum, (P.map (f t)).sum_one, mul_one]
  have hR : R.snd.pmf t ≠ 0 := by rw [hsnd]; exact ht
  apply selector_dist_ext
  intro b
  rw [condDist_pmf_of_ne_zero R hR, hpt, hsnd]
  field_simp

/-- A revealed tag independent of `(V, X)` turns information into the tag-average of the
branch informations. -/
theorem mutualInfo_indep_tag (P : ProbDist (V × A)) (U : ProbDist T) (f : T → A → B)
    (hU : ∀ t, U.pmf t ≠ 0) :
    mutualInfo ((P.prod U).map (fun x => (x.1.1, (f x.2 x.1.2, x.2)))) =
      ∑ t, U.pmf t * mutualInfo (P.map (fun p => (p.1, f t p.2))) := by
  let Q := P.prod U
  have hchain := mutualInfo_add_condMutualInfo Q (fun x => x.1.1) (fun x => x.2)
    (fun x => f x.2 x.1.2)
  have hVJ : Q.map (fun x => (x.1.1, x.2)) = (P.map Prod.fst).prod (U.map id) :=
    selector_prod_map P U Prod.fst id
  rw [hVJ, mutualInfo_prod, zero_add] at hchain
  rw [← hchain, condMutualInfo_eq_sum_condDist]
  have hT : (Q.map (fun x => (x.1.1, f x.2 x.1.2, x.2))).map (fun t => t.2.2) = U := by
    rw [map_comp_eq]
    change Q.map Prod.snd = U
    rw [map_snd_eq_snd, prod_snd_eq]
  have hC : (Q.map (fun x => (x.1.1, f x.2 x.1.2, x.2))).map
      (fun t => ((t.1, t.2.1), t.2.2)) =
      (P.prod U).map (fun x => ((fun t p => (p.1, f t p.2)) x.2 x.1, x.2)) := by
    rw [map_comp_eq]
    rfl
  rw [hT, hC]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [condDist_indep_tag P U (fun t p => (p.1, f t p.2)) (hU t)]

/-- `I(V;F|G) ≤ H(F|G)` for functions of a common law. -/
theorem condMutualInfo_le_condEntropy' {D F G : Type*} [Fintype D] [Fintype F] [Fintype G]
    (P : ProbDist D) (a : D → V) (b : D → F) (c : D → G) :
    condMutualInfo (P.map (fun t => (a t, b t, c t))) ≤
      condEntropy (P.map (fun t => (b t, c t))) := by
  let R := P.map (fun t => (b t, a t, c t))
  have hn : 0 ≤ condEntropy R := condEntropy_nonneg R
  have hEq : shannonEntropy R = shannonEntropy (P.map (fun t => (a t, b t, c t))) := by
    let e : (V × F × G) ≃ (F × V × G) :=
      (Equiv.prodAssoc V F G).symm.trans (((Equiv.prodComm V F).prodCongr
        (Equiv.refl G)).trans (Equiv.prodAssoc F V G))
    rw [← shannonEntropy_map_equiv e (P.map (fun t => (a t, b t, c t))), map_comp_eq]
    rfl
  unfold condEntropy at hn ⊢
  rw [hEq, ← map_snd_eq_snd, map_comp_eq] at hn
  change 0 ≤ shannonEntropy (P.map (fun t => (a t, b t, c t))) -
    shannonEntropy (P.map (fun t => (a t, c t))) at hn
  unfold condMutualInfo
  simp only [← map_snd_eq_snd, map_comp_eq]
  change shannonEntropy (P.map (fun t => (a t, c t))) +
      shannonEntropy (P.map (fun t => (b t, c t))) -
      shannonEntropy (P.map (fun t => (a t, b t, c t))) -
      shannonEntropy (P.map c) ≤
    shannonEntropy (P.map (fun t => (b t, c t))) - shannonEntropy (P.map c)
  linarith only [hn]

/-- `I(V;F) ≤ I(V;G) + H(F|G)`. -/
theorem mutualInfo_le_add_condEntropy {D F G : Type*} [Fintype D] [Fintype F] [Fintype G]
    (R : ProbDist D) (v : D → V) (f : D → F) (g : D → G) :
    mutualInfo (R.map (fun d => (v d, f d))) ≤
      mutualInfo (R.map (fun d => (v d, g d))) + condEntropy (R.map (fun d => (f d, g d))) := by
  have hdp := mutualInfo_map_right_le (R.map (fun d => (v d, (f d, g d)))) Prod.fst
  rw [map_comp_eq] at hdp
  change mutualInfo (R.map (fun d => (v d, f d))) ≤ _ at hdp
  have hchain := mutualInfo_add_condMutualInfo R v g f
  have hcmi := condMutualInfo_le_condEntropy' R v f g
  linarith

/-- A variable has no conditional entropy given itself. -/
theorem condEntropy_diag_le {D G : Type*} [Fintype D] [Fintype G] (R : ProbDist D)
    (g : D → G) : condEntropy (R.map (fun d => (g d, g d))) ≤ 0 := by
  have h1 : R.map (fun d => (g d, g d)) = (R.map g).map (fun c => (c, c)) := by
    rw [map_comp_eq]; rfl
  have h2 : (R.map (fun d => (g d, g d))).snd = R.map g := by
    rw [← map_snd_eq_snd, map_comp_eq]; rfl
  unfold condEntropy
  rw [h2, h1]
  linarith [shannonEntropy_map_le (fun c : G => (c, c)) (R.map g)]

end General

section Selector

/-- Number of positions in which a tag word differs from a fixed state. -/
noncomputable def mismatch {n : ℕ} (j : Fin n → Fin 2) (s : Fin 2) : ℝ :=
  ((Finset.univ.filter fun i => j i ≠ s).card : ℝ)

/-- `E min(B, n-B)` for `B ~ Bin(n,1/2)`, written as an average over tag words. -/
noncomputable def selectorMinBound (n : ℕ) : ℝ :=
  ∑ j : Fin n → Fin 2, ((1:ℝ)/2)^n * min (mismatch j 0) (mismatch j 1)

/-- The payload word Bob reads under the tag word `j`. -/
def payload {n : ℕ} (j : Fin n → Fin 2) (x : Fin n → Fin 4) : Fin n → Fin 2 :=
  fun i => coord (x i) (j i)

/-- Eve's word in state `s`. -/
def eveWord {n : ℕ} (s : Fin 2) (x : Fin n → Fin 4) : Fin n → Fin 2 :=
  fun i => coord (x i) s

theorem mismatch_nonneg {n : ℕ} (j : Fin n → Fin 2) (s : Fin 2) : 0 ≤ mismatch j s := by
  unfold mismatch; positivity

theorem mismatch_add {n : ℕ} (j : Fin n → Fin 2) : mismatch j 0 + mismatch j 1 = n := by
  classical
  unfold mismatch
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => j i ≠ 0)
  have h2 : (Finset.univ.filter fun i => ¬ (j i ≠ 0)) = Finset.univ.filter fun i => j i ≠ 1 := by
    apply Finset.filter_congr
    intro i _
    generalize j i = x
    fin_cases x <;> decide
  rw [h2, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem selectorMinBound_nonneg (n : ℕ) : 0 ≤ selectorMinBound n := by
  unfold selectorMinBound
  refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) ?_
  exact le_min (mismatch_nonneg j 0) (mismatch_nonneg j 1)

/-- `E min(B, n-B) < n/2` at every positive block length. -/
theorem selectorMinBound_lt {n : ℕ} (hn : 0 < n) : selectorMinBound n < (n:ℝ)/2 := by
  classical
  have hconst : (∑ _j : Fin n → Fin 2, ((1:ℝ)/2)^n * ((n:ℝ)/2)) = (n:ℝ)/2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [← mul_pow]
    norm_num
  rw [← hconst]
  unfold selectorMinBound
  apply Finset.sum_lt_sum
  · intro j _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := mismatch_add j
    have := min_le_left (mismatch j 0) (mismatch j 1)
    have := min_le_right (mismatch j 0) (mismatch j 1)
    linarith
  · refine ⟨fun _ => 0, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have h0 : mismatch (fun _ : Fin n => (0 : Fin 2)) 0 = 0 := by simp [mismatch]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have := min_le_left (mismatch (fun _ : Fin n => (0 : Fin 2)) 0)
      (mismatch (fun _ : Fin n => (0 : Fin 2)) 1)
    linarith

/-- For a fixed tag word, Bob's transversal word carries at most
`I(V; Z_s) + #{i | j i ≠ s}` bits about any prefix. -/
theorem payload_info_le {n : ℕ} {V : Type*} [Fintype V] (P : ProbDist (V × (Fin n → Fin 4)))
    (j : Fin n → Fin 2) (s : Fin 2) :
    mutualInfo (P.map (fun p => (p.1, payload j p.2))) ≤
      mutualInfo (P.map (fun p => (p.1, eveWord s p.2))) + mismatch j s := by
  classical
  refine (mutualInfo_le_add_condEntropy P Prod.fst (fun p => payload j p.2)
    (fun p => eveWord s p.2)).trans (add_le_add le_rfl ?_)
  refine (condEntropy_pi_le_sum n _).trans ?_
  have hi (i : Fin n) : condEntropy ((P.map (fun p => (payload j p.2, eveWord s p.2))).map
      (fun xy => (xy.1 i, xy.2))) ≤ if j i ≠ s then 1 else 0 := by
    rw [map_comp_eq]
    have hlep := condEntropy_le_map_right
      (P.map (fun p => (payload j p.2 i, eveWord s p.2))) (fun z => z i)
    rw [map_comp_eq] at hlep
    change condEntropy (P.map (fun p => (payload j p.2 i, eveWord s p.2))) ≤
      condEntropy (P.map (fun p => (coord (p.2 i) (j i), coord (p.2 i) s))) at hlep
    change condEntropy (P.map (fun p => (payload j p.2 i, eveWord s p.2))) ≤ _
    refine hlep.trans ?_
    by_cases h : j i = s
    · rw [ite_eq_right (not_not.mpr h), h]
      exact condEntropy_diag_le P (fun p => coord (p.2 i) s)
    · rw [ite_eq_left h]
      have hc := condEntropy_le_log2_card
        (P.map (fun p => (coord (p.2 i) (j i), coord (p.2 i) s)))
      simpa [log2, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using hc
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  rw [Finset.sum_boole]
  rfl

/-- Bob's block information is at most the worst Eve information plus `E min(B, n-B)`. -/
theorem selector_bob_le {n : ℕ} {V : Type*} [Fintype V] (P : ProbDist (V × (Fin n → Fin 4)))
    (M : ℝ) (hM : ∀ s : Fin 2, mutualInfo (P.map (fun p => (p.1, eveWord s p.2))) ≤ M) :
    mutualInfo ((selectorTrial P 0).map (fun t => (t.1, fun i => (t.2.2 i).1))) ≤
      M + selectorMinBound n := by
  classical
  let U : ProbDist (Fin n → Fin 2) := ProbDist.uniform
  let Q := P.prod U
  let π : (Fin n → Fin 2) × (Fin n → Fin 2) → (Fin n → Fin 4) :=
    fun q i => pairCode (q.2 i, q.1 i)
  have hObs : (selectorTrial P 0).map (fun t => (t.1, fun i => (t.2.2 i).1)) =
      (Q.map (fun x => (x.1.1, (payload x.2 x.1.2, x.2)))).map (Prod.map id π) := by
    dsimp only [selectorTrial]
    rw [map_comp_eq, map_comp_eq]
    rfl
  rw [hObs]
  refine (mutualInfo_map_right_le _ _).trans ?_
  have hU (j : Fin n → Fin 2) : U.pmf j = ((1:ℝ)/2)^n := selector_uniform_word n j
  rw [mutualInfo_indep_tag P U payload (fun j => by rw [hU j]; positivity)]
  have hsumU : (∑ j : Fin n → Fin 2, U.pmf j) = 1 := U.sum_one
  have hterm (j : Fin n → Fin 2) :
      U.pmf j * mutualInfo (P.map (fun p => (p.1, payload j p.2))) ≤
        U.pmf j * M + ((1:ℝ)/2)^n * min (mismatch j 0) (mismatch j 1) := by
    rw [← hU j, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (U.nonneg j)
    have h0 := (payload_info_le P j 0).trans (add_le_add (hM 0) le_rfl)
    have h1 := (payload_info_le P j 1).trans (add_le_add (hM 1) le_rfl)
    rcases min_choice (mismatch j 0) (mismatch j 1) with h | h <;> rw [h] <;> assumption
  refine (Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumU, one_mul]
  rfl

theorem selector_eve_eq {n : ℕ} {V : Type*} [Fintype V] (P : ProbDist (V × (Fin n → Fin 4)))
    (s : Fin 2) :
    (selectorTrial P s).map (fun t => (t.1, fun i => (t.2.2 i).2)) =
      P.map (fun p => (p.1, eveWord s p.2)) := by
  dsimp only [selectorTrial]
  rw [map_comp_eq]
  change (P.prod ProbDist.uniform).map (fun t => (t.1.1, eveWord s t.1.2)) = _
  rw [show (P.prod (ProbDist.uniform : ProbDist (Fin n → Fin 2))).map
      (fun t => (t.1.1, eveWord s t.1.2)) =
      ((P.prod (ProbDist.uniform : ProbDist (Fin n → Fin 2))).map Prod.fst).map
        (fun p => (p.1, eveWord s p.2)) by rw [map_comp_eq]; rfl,
    map_fst_eq_fst, prod_fst_eq]

/-- **Finite-letter converse.** The `n`-letter compound secrecy expression of the selector
channel is at most `E min(B, n-B)`, `B ~ Bin(n, 1/2)`. -/
theorem selector_rateN_le (n : ℕ) :
    compoundWiretapRateN selectorChannel n ≤ selectorMinBound n := by
  unfold compoundWiretapRateN
  refine Real.sSup_le (fun a ha => ?_) (selectorMinBound_nonneg n)
  obtain ⟨kV, P, J, hJ, rfl⟩ := ha
  have hJT (s : Fin 2) : J s = selectorTrial P s := by
    exact selector_dist_ext fun t => (hJ s t).trans (selectorTrial_pmf P s t).symm
  simp only [hJT]
  let a (s : Fin 2) :=
    mutualInfo ((selectorTrial P s).map (fun t => (t.1, fun i => (t.2.2 i).1)))
  let b (s : Fin 2) :=
    mutualInfo ((selectorTrial P s).map (fun t => (t.1, fun i => (t.2.2 i).2)))
  have hlo : sInf {x | ∃ s : Fin 2, x = a s} ≤ a 0 :=
    csInf_le ⟨0, fun x ⟨s, hx⟩ => hx ▸ mutualInfo_nonneg _⟩ ⟨0, rfl⟩
  have hbdd : BddAbove {x | ∃ s : Fin 2, x = b s} :=
    ⟨log2 (Fintype.card (Fin n → Fin 2)), fun x ⟨s, hx⟩ => hx ▸
      (mutualInfo_le_entropy_snd _).trans (shannonEntropy_le_log2_card _)⟩
  have hhi (s : Fin 2) : b s ≤ sSup {x | ∃ s : Fin 2, x = b s} := le_csSup hbdd ⟨s, rfl⟩
  have hM (s : Fin 2) : mutualInfo (P.map (fun p => (p.1, eveWord s p.2))) ≤
      sSup {x | ∃ s : Fin 2, x = b s} := by
    have e : b s = mutualInfo (P.map (fun p => (p.1, eveWord s p.2))) :=
      congrArg mutualInfo (selector_eve_eq P s)
    rw [← e]
    exact hhi s
  have h := selector_bob_le P _ hM
  change sInf {x | ∃ s : Fin 2, x = a s} - sSup {x | ∃ s : Fin 2, x = b s} ≤ _
  change a 0 ≤ _ at h
  linarith

/-- **Strict finite-letter gap.** At every positive block length the normalized `n`-letter
expression is strictly below the regularized secrecy capacity `1/2`. -/
theorem selector_finite_letter_strict {n : ℕ} (hn : 0 < n) :
    compoundWiretapRateN selectorChannel n / n < compoundSecrecyCapacity selectorChannel := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [selector_capacity_exact, div_lt_iff₀ hn']
  have h1 := selector_rateN_le n
  have h2 := selectorMinBound_lt hn
  linarith

/-- In particular no finite block length attains the capacity in the regularized formula. -/
theorem selector_capacity_not_attained :
    ∀ n : ℕ, 0 < n → compoundWiretapRateN selectorChannel n / n ≠
      compoundSecrecyCapacity selectorChannel :=
  fun _ hn => (selector_finite_letter_strict hn).ne

end Selector

run_cmd do
  for result in #[``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.condDist_indep_tag,
      ``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.mutualInfo_indep_tag,
      ``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.mutualInfo_le_add_condEntropy,
      ``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.payload_info_le,
      ``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.selector_bob_le,
      ``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.selectorMinBound_lt,
      ``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.selector_rateN_le,
      ``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.selector_finite_letter_strict,
      ``InfoTheory.PaperProofs.CompoundWiretapFiniteLetter.selector_capacity_not_attained] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CompoundWiretapFiniteLetter
