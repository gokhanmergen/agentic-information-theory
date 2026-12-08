import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.ZhangYeung
import InfoTheory.Known.EntropyRegion
import InfoTheory.Problems.LinearInformationInequalityDecidability

/-! The exact Vamós certificate, including its 207 elemental Shannon multipliers. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open InfoTheory.Problems.LinearInformationInequalityDecidability
open InfoTheory.Known

set_option maxRecDepth 10000

private theorem mask_union (a b : ℕ) :
    maskSubset 8 (a ||| b) = maskSubset 8 a ∪ maskSubset 8 b := by
  ext i
  simp [maskSubset, Nat.testBit_or]

private theorem mask_inter (a b : ℕ) :
    maskSubset 8 (a &&& b) = maskSubset 8 a ∩ maskSubset 8 b := by
  ext i
  simp [maskSubset, Nat.testBit_and]

@[simp] private theorem mask_empty : maskSubset 8 0 = ∅ := by decide

@[simp] private theorem mask_full : maskSubset 8 255 = Finset.univ := by decide

/-- A sparse integer functional, with entropy coordinates indexed by binary masks. -/
abbrev MaskTerms := List (ℕ × ℤ)

private def evaluate {R : Type*} [Ring R] (h : ℕ → R)
    (terms : MaskTerms) : R :=
  (terms.map fun (s, z) => (z : R) * h s).sum

private def scaleTerms (z : ℤ) (terms : MaskTerms) : MaskTerms :=
  terms.map fun (s, b) => (s, z * b)

private theorem eval_append {R : Type*} [Ring R] (h : ℕ → R) (a b : MaskTerms) :
    evaluate h (a ++ b) = evaluate h a + evaluate h b := by
  simp [evaluate]

private theorem eval_single {R : Type*} [Ring R] (h : ℕ → R) (s : ℕ) (z : ℤ) :
    evaluate h [(s, z)] = (z : R) * h s := by
  simp [evaluate]

private theorem eval_scaled {R : Type*} [Ring R] (h : ℕ → R) (z : ℤ) (a : MaskTerms) :
    evaluate h (scaleTerms z a) = (z : R) * evaluate h a := by
  induction a with
  | nil => simp [evaluate, scaleTerms]
  | cons t ts ih =>
    rcases t with ⟨s, b⟩
    simp only [scaleTerms, List.map_cons, evaluate, List.sum_cons, Int.cast_mul] at *
    rw [ih, mul_add, mul_assoc]

/-- Insert a coefficient in mask order, adding it to an existing entry if present. -/
private def addCoefficient (t : ℕ × ℤ) : MaskTerms → MaskTerms
  | [] => [t]
  | u :: us =>
    if t.1 < u.1 then t :: u :: us
    else if t.1 = u.1 then (u.1, t.2 + u.2) :: us
    else u :: addCoefficient t us

private theorem eval_collect {R : Type*} [Ring R] (h : ℕ → R) (t : ℕ × ℤ)
    (ts : MaskTerms) :
    evaluate h (addCoefficient t ts) = (t.2 : R) * h t.1 + evaluate h ts := by
  induction ts with
  | nil => simp [addCoefficient, evaluate]
  | cons u us ih =>
    rcases t with ⟨s, z⟩
    rcases u with ⟨r, w⟩
    by_cases hlt : s < r
    · simp [addCoefficient, hlt, evaluate]
    by_cases hsr : s = r
    · subst s
      simp [addCoefficient, evaluate, Int.cast_add, add_mul, add_assoc]
    · simp [addCoefficient, hlt, hsr, evaluate] at *
      rw [ih]
      ac_rfl

private theorem eval_fold_collect {R : Type*} [Ring R] (h : ℕ → R) (ts : MaskTerms) :
    evaluate h (ts.foldr addCoefficient []) = evaluate h ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldr_cons, eval_collect, ih]
    rfl

private def normalize (ts : MaskTerms) : MaskTerms :=
  (ts.foldr addCoefficient []).filter fun t => t.1 != 0 && t.2 != 0

private theorem eval_filter {R : Type*} [Ring R] (h : ℕ → R) (h0 : h 0 = 0)
    (ts : MaskTerms) :
    evaluate h (ts.filter fun t => t.1 != 0 && t.2 != 0) = evaluate h ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨s, z⟩
    by_cases hs : s = 0
    · subst s
      simpa [evaluate, h0] using ih
    by_cases hz : z = 0
    · subst z
      simpa [evaluate] using ih
    simp [evaluate, hs, hz] at *
    rw [ih]

private theorem eval_normalize {R : Type*} [Ring R] (h : ℕ → R) (h0 : h 0 = 0)
    (ts : MaskTerms) :
    evaluate h (normalize ts) = evaluate h ts := by
  rw [normalize, eval_filter h h0, eval_fold_collect]

/-- Shannon monotonicity and submodularity expressed by masks. -/
inductive ShannonRow where
  | monotone (s : ℕ)
  | submodular (a b : ℕ)
deriving Repr

private def ShannonRow.terms : ShannonRow → MaskTerms
  | .monotone s => [(255, 1), (s, -1)]
  | .submodular a b => [(a, 1), (b, 1), (a ||| b, -1), (a &&& b, -1)]

/-- The five four-element circuit-hyperplanes of the Vamós matroid. -/
def vamosCircuits : List ℕ := [15, 51, 60, 195, 204]

/-- The rank of a subset of the eight elements. -/
def vamosRankNat (S : Finset (Fin 8)) : ℕ :=
  if S ∈ vamosCircuits.map (maskSubset 8) then 3 else min 4 S.card

/-- The rank vector in the ambient entropy space. -/
noncomputable def vamosRank (S : Finset (Fin 8)) : ℝ := vamosRankNat S

private def singletonTerms (s : ℕ) : MaskTerms :=
  (List.range 8).filterMap fun i => if s.testBit i then some (2 ^ i, 1) else none

/-- The sixty-five four-element bases and the five dependent proper flats contribute
exactly the terms prescribed in the matroid-face functional. -/
def vamosPenaltyTerms : MaskTerms :=
  ((List.range 256).filter fun s =>
      (maskSubset 8 s).card == 4 && !vamosCircuits.contains s).flatMap
    (fun s => (255, 1) :: (s, -2) :: singletonTerms s) ++
  [(15, 1), (7, -1), (51, 1), (19, -1), (60, 1), (28, -1),
   (195, 1), (67, -1), (204, 1), (76, -1)]

private def mutualTerms (a b : ℕ) : MaskTerms := [(a, 1), (b, 1), (a ||| b, -1)]

private def conditionalTerms (a b s : ℕ) : MaskTerms :=
  [(a ||| s, 1), (b ||| s, 1), (a ||| b ||| s, -1), (s, -1)]

private def zhangYeungTerms : MaskTerms :=
  mutualTerms 48 192 ++ mutualTerms 48 (3 ||| 12) ++
  scaleTerms 3 (conditionalTerms 3 12 48) ++ conditionalTerms 3 12 192 ++
  scaleTerms (-2) (mutualTerms 3 12)

/-- Exact certificate weights in the ordering returned by the reproducibility script.
Each row is stored as a pair of masks for its submodular term, or a single mask for
its top-coordinate monotonicity term. -/
def vamosCertificate : List (ℕ × ShannonRow) := [
  (395, .monotone 254),
  (395, .monotone 253),
  (395, .monotone 251),
  (407, .monotone 247),
  (383, .monotone 239),
  (407, .monotone 223),
  (383, .monotone 191),
  (407, .monotone 127),
  (135, .submodular 1 2),
  (19, .submodular 9 10),
  (3, .submodular 125 126),
  (24, .submodular 133 134),
  (10, .submodular 157 158),
  (48, .submodular 189 190),
  (16, .submodular 221 222),
  (24, .submodular 229 230),
  (20, .submodular 245 246),
  (112, .submodular 1 4),
  (12, .submodular 3 6),
  (24, .submodular 33 36),
  (24, .submodular 155 158),
  (167, .submodular 251 254),
  (69, .submodular 1 8),
  (52, .submodular 33 40),
  (20, .submodular 49 56),
  (24, .submodular 115 122),
  (24, .submodular 131 138),
  (24, .submodular 181 188),
  (24, .submodular 213 220),
  (24, .submodular 227 234),
  (78, .submodular 247 254),
  (44, .submodular 1 16),
  (31, .submodular 3 18),
  (40, .submodular 5 20),
  (24, .submodular 73 88),
  (72, .submodular 111 126),
  (24, .submodular 143 158),
  (72, .submodular 207 222),
  (24, .submodular 231 246),
  (163, .submodular 1 32),
  (82, .submodular 159 190),
  (34, .submodular 215 246),
  (64, .submodular 223 254),
  (23, .submodular 1 64),
  (26, .submodular 9 72),
  (16, .submodular 21 84),
  (24, .submodular 35 98),
  (24, .submodular 41 104),
  (24, .submodular 59 122),
  (24, .submodular 63 126),
  (24, .submodular 133 196),
  (20, .submodular 145 208),
  (24, .submodular 187 250),
  (106, .submodular 191 254),
  (92, .submodular 1 128),
  (48, .submodular 3 130),
  (24, .submodular 13 140),
  (24, .submodular 31 158),
  (24, .submodular 41 168),
  (2, .submodular 73 200),
  (10, .submodular 87 214),
  (75, .submodular 123 250),
  (48, .submodular 127 254),
  (98, .submodular 2 4),
  (48, .submodular 34 36),
  (24, .submodular 35 37),
  (3, .submodular 122 124),
  (24, .submodular 179 181),
  (24, .submodular 186 188),
  (22, .submodular 203 205),
  (4, .submodular 219 221),
  (20, .submodular 250 252),
  (72, .submodular 251 253),
  (91, .submodular 2 8),
  (248, .submodular 247 253),
  (127, .submodular 2 16),
  (14, .submodular 70 84),
  (24, .submodular 74 88),
  (24, .submodular 111 125),
  (24, .submodular 167 181),
  (24, .submodular 175 189),
  (22, .submodular 207 221),
  (72, .submodular 231 245),
  (72, .submodular 2 32),
  (91, .submodular 3 33),
  (24, .submodular 31 61),
  (24, .submodular 134 164),
  (24, .submodular 138 168),
  (24, .submodular 155 185),
  (84, .submodular 223 253),
  (62, .submodular 2 64),
  (23, .submodular 3 65),
  (24, .submodular 10 72),
  (24, .submodular 146 208),
  (24, .submodular 187 249),
  (178, .submodular 191 253),
  (72, .submodular 2 128),
  (72, .submodular 6 132),
  (48, .submodular 10 136),
  (24, .submodular 47 173),
  (48, .submodular 63 189),
  (24, .submodular 79 205),
  (8, .submodular 87 213),
  (24, .submodular 115 241),
  (27, .submodular 127 253),
  (18, .submodular 4 8),
  (24, .submodular 5 9),
  (48, .submodular 36 40),
  (36, .submodular 68 72),
  (5, .submodular 87 91),
  (48, .submodular 119 123),
  (24, .submodular 151 155),
  (24, .submodular 183 187),
  (20, .submodular 244 248),
  (52, .submodular 245 249),
  (26, .submodular 12 24),
  (24, .submodular 36 48),
  (24, .submodular 38 50),
  (54, .submodular 68 80),
  (32, .submodular 76 88),
  (24, .submodular 110 122),
  (37, .submodular 111 123),
  (24, .submodular 134 146),
  (24, .submodular 229 241),
  (48, .submodular 238 250),
  (14, .submodular 239 251),
  (168, .submodular 4 32),
  (37, .submodular 95 123),
  (24, .submodular 206 234),
  (114, .submodular 223 251),
  (100, .submodular 4 64),
  (38, .submodular 6 66),
  (24, .submodular 44 104),
  (173, .submodular 191 251),
  (48, .submodular 4 128),
  (72, .submodular 5 129),
  (38, .submodular 12 136),
  (24, .submodular 31 155),
  (24, .submodular 44 168),
  (29, .submodular 63 187),
  (112, .submodular 127 251),
  (46, .submodular 8 16),
  (4, .submodular 41 49),
  (125, .submodular 72 80),
  (24, .submodular 206 214),
  (24, .submodular 235 243),
  (120, .submodular 239 247),
  (189, .submodular 8 32),
  (19, .submodular 11 35),
  (24, .submodular 159 183),
  (4, .submodular 217 241),
  (32, .submodular 221 245),
  (87, .submodular 223 247),
  (203, .submodular 8 64),
  (24, .submodular 63 119),
  (24, .submodular 175 231),
  (96, .submodular 189 245),
  (184, .submodular 8 128),
  (24, .submodular 61 181),
  (8, .submodular 75 195),
  (71, .submodular 95 215),
  (24, .submodular 109 229),
  (48, .submodular 127 247),
  (24, .submodular 17 33),
  (48, .submodular 18 34),
  (20, .submodular 24 40),
  (24, .submodular 87 103),
  (21, .submodular 88 104),
  (32, .submodular 91 107),
  (14, .submodular 219 235),
  (24, .submodular 221 237),
  (92, .submodular 223 239),
  (223, .submodular 16 64),
  (19, .submodular 19 67),
  (5, .submodular 59 107),
  (24, .submodular 62 110),
  (24, .submodular 63 111),
  (24, .submodular 159 207),
  (24, .submodular 191 239),
  (20, .submodular 17 129),
  (72, .submodular 18 130),
  (24, .submodular 21 133),
  (14, .submodular 28 140),
  (24, .submodular 88 200),
  (8, .submodular 92 204),
  (24, .submodular 95 207),
  (24, .submodular 119 231),
  (157, .submodular 127 239),
  (24, .submodular 34 66),
  (24, .submodular 38 70),
  (93, .submodular 40 72),
  (24, .submodular 52 84),
  (24, .submodular 55 87),
  (72, .submodular 63 95),
  (96, .submodular 187 219),
  (10, .submodular 189 221),
  (24, .submodular 35 131),
  (24, .submodular 36 132),
  (96, .submodular 40 136),
  (24, .submodular 50 146),
  (24, .submodular 110 206),
  (199, .submodular 127 223),
  (24, .submodular 68 132),
  (26, .submodular 72 136),
  (44, .submodular 80 144),
  (24, .submodular 104 168),
  (181, .submodular 127 191)
]

/-- The exact number and total weight of the elemental Shannon rows. -/
theorem vamosCertificate_size_and_weight :
    vamosCertificate.length = 207 ∧
    (vamosCertificate.map Prod.fst).sum = 12664 := by decide +kernel

private def certificateTerms : MaskTerms :=
  vamosCertificate.flatMap fun (w, row) => scaleTerms (w : ℤ) row.terms

private def vamosTarget : MaskTerms :=
  scaleTerms 12 vamosPenaltyTerms ++ [(255, -1)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem vamosIntegerIdentity :
    normalize vamosTarget = normalize (scaleTerms 4 zhangYeungTerms ++ certificateTerms) := by
  decide +kernel

/-- Evaluate the corresponding elemental Shannon inequality. -/
noncomputable def ShannonRow.value (row : ShannonRow) (h : Finset (Fin 8) → ℝ) : ℝ :=
  evaluate (h ∘ maskSubset 8) row.terms

/-- Evaluation of the Vamós face functional. -/
noncomputable def vamosPenalty (h : Finset (Fin 8) → ℝ) : ℝ :=
  evaluate (h ∘ maskSubset 8) vamosPenaltyTerms

/-- The two sides have identical integer coefficients at all nonempty coordinates. -/
private theorem vamos_sparse_identity (h : Finset (Fin 8) → ℝ) (h0 : h ∅ = 0) :
    12 * vamosPenalty h - h Finset.univ =
      4 * evaluate (h ∘ maskSubset 8) zhangYeungTerms +
        evaluate (h ∘ maskSubset 8) certificateTerms := by
  have hh0 : (h ∘ maskSubset 8) 0 = 0 := by simp [h0]
  have he := congrArg (evaluate (h ∘ maskSubset 8)) vamosIntegerIdentity
  rw [eval_normalize _ hh0, eval_normalize _ hh0] at he
  simpa only [vamosTarget, eval_append, eval_scaled, eval_single, vamosPenalty,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.reduceNeg, neg_mul, one_mul,
    Function.comp_apply, mask_full, sub_eq_add_neg] using he


private theorem vamosCircuit_card {S : Finset (Fin 8)}
    (hS : S ∈ vamosCircuits.map (maskSubset 8)) : S.card = 4 := by
  rw [List.mem_map] at hS
  obtain ⟨m, hm, rfl⟩ := hS
  have aux : ∀ m ∈ vamosCircuits, (maskSubset 8 m).card = 4 := by decide
  exact aux m hm

private theorem vamosCircuits_inter {S T : Finset (Fin 8)}
    (hS : S ∈ vamosCircuits.map (maskSubset 8))
    (hT : T ∈ vamosCircuits.map (maskSubset 8)) (hne : S ≠ T) :
    (S ∩ T).card ≤ 2 := by
  rw [List.mem_map] at hS hT
  obtain ⟨s, hs, rfl⟩ := hS
  obtain ⟨t, ht, rfl⟩ := hT
  have aux : ∀ s ∈ vamosCircuits, ∀ t ∈ vamosCircuits,
      maskSubset 8 s ≠ maskSubset 8 t → (maskSubset 8 s ∩ maskSubset 8 t).card ≤ 2 := by
    decide
  exact aux s hs t ht hne

private theorem vamosRankNat_le_card (S : Finset (Fin 8)) :
    vamosRankNat S ≤ S.card := by
  unfold vamosRankNat
  split
  · rename_i hS
    rw [vamosCircuit_card hS]
    decide
  · exact min_le_right _ _

private theorem vamosRankNat_le_four (S : Finset (Fin 8)) :
    vamosRankNat S ≤ 4 := by
  unfold vamosRankNat
  split
  · decide
  · exact min_le_left _ _

/-- The Vamós rank vector satisfies the frozen Shannon polymatroid axioms. -/
theorem vamosRank_isPolymatroid : IsPolymatroid 8 vamosRank := by
  refine ⟨by change ((vamosRankNat ∅ : ℕ) : ℝ) = 0; norm_cast, ?_, ?_⟩
  · intro S T hST
    unfold vamosRank
    norm_cast
    rcases hST.eq_or_ssubset with rfl | hST
    · exact le_rfl
    have hc := Finset.card_lt_card hST
    unfold vamosRankNat
    split_ifs with hS hT hT
    · omega
    · have := vamosCircuit_card hS
      omega
    · have := vamosCircuit_card hT
      omega
    · omega
  · intro S T
    unfold vamosRank
    norm_cast
    by_cases hST : S ⊆ T
    · rw [Finset.union_eq_right.mpr hST, Finset.inter_eq_left.mpr hST, add_comm]
    by_cases hTS : T ⊆ S
    · rw [Finset.union_eq_left.mpr hTS, Finset.inter_eq_right.mpr hTS]
    have hs : (S ∩ T).card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun he => hST (he ▸ Finset.inter_subset_right)⟩)
    have ht : (S ∩ T).card < T.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_right, fun he => hTS (he ▸ Finset.inter_subset_left)⟩)
    have hsum := Finset.card_union_add_card_inter S T
    have hu₄ := vamosRankNat_le_four (S ∪ T)
    have hu := vamosRankNat_le_card (S ∪ T)
    have hi₄ := vamosRankNat_le_four (S ∩ T)
    have hi := vamosRankNat_le_card (S ∩ T)
    by_cases hS : S ∈ vamosCircuits.map (maskSubset 8)
    · rw [show vamosRankNat S = 3 by simp [vamosRankNat, hS]]
      have hs' := vamosCircuit_card hS
      by_cases hT : T ∈ vamosCircuits.map (maskSubset 8)
      · rw [show vamosRankNat T = 3 by simp [vamosRankNat, hT]]
        have hst := vamosCircuits_inter hS hT (fun he => hST he.le)
        omega
      · rw [show vamosRankNat T = min 4 T.card by simp [vamosRankNat, hT]]
        omega
    · rw [show vamosRankNat S = min 4 S.card by simp [vamosRankNat, hS]]
      by_cases hT : T ∈ vamosCircuits.map (maskSubset 8)
      · rw [show vamosRankNat T = 3 by simp [vamosRankNat, hT]]
        have ht' := vamosCircuit_card hT
        omega
      · rw [show vamosRankNat T = min 4 T.card by simp [vamosRankNat, hT]]
        omega

private theorem shannonRow_nonneg {h : Finset (Fin 8) → ℝ} (hh : IsPolymatroid 8 h)
    (row : ShannonRow) : 0 ≤ evaluate (h ∘ maskSubset 8) row.terms := by
  cases row with
  | monotone s =>
    have hs := hh.2.1 (maskSubset 8 s) Finset.univ (Finset.subset_univ _)
    simpa [ShannonRow.terms, evaluate, sub_eq_add_neg] using sub_nonneg.mpr hs
  | submodular a b =>
    have hs := hh.2.2 (maskSubset 8 a) (maskSubset 8 b)
    simp [ShannonRow.terms, evaluate, mask_union, mask_inter]
    linarith only [hs]

private theorem eval_shannon_nonneg {h : Finset (Fin 8) → ℝ} (hh : IsPolymatroid 8 h)
    (rows : List (ℕ × ShannonRow)) :
    0 ≤ evaluate (h ∘ maskSubset 8) (rows.flatMap fun (w, row) =>
        scaleTerms (w : ℤ) row.terms) := by
  induction rows with
  | nil => simp [evaluate]
  | cons row rows ih =>
    rcases row with ⟨w, s⟩
    simp only [List.flatMap_cons, eval_append, eval_scaled, Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (shannonRow_nonneg hh s)) ih

private theorem eval_zhangYeung (h : Finset (Fin 8) → ℝ) :
    evaluate (h ∘ maskSubset 8) zhangYeungTerms =
      zhangYeung h (maskSubset 8 48) (maskSubset 8 192) (maskSubset 8 3) (maskSubset 8 12) := by
  simp only [zhangYeungTerms, eval_append, eval_scaled]
  simp only [mutualTerms, conditionalTerms, evaluate, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    one_mul, neg_mul, Function.comp_apply, mask_union]
  simp only [zhangYeung, Finset.union_assoc, Finset.union_comm]
  ring

private theorem eval_certificate_terms (h : Finset (Fin 8) → ℝ)
    (rows : List (ℕ × ShannonRow)) :
    evaluate (h ∘ maskSubset 8) (rows.flatMap
      fun (w, row) => scaleTerms (w : ℤ) row.terms) =
      (rows.map fun (w, row) => (w : ℝ) * row.value h).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨w, row⟩
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, eval_append, eval_scaled,
      Int.cast_natCast, ShannonRow.value, ih]

/-- The 207-multiplier identity, valid for every normalized-empty entropy vector. -/
theorem vamos_certificate_identity (h : Finset (Fin 8) → ℝ) (h0 : h ∅ = 0) :
    12 * vamosPenalty h - h Finset.univ =
      4 * zhangYeung h (maskSubset 8 48) (maskSubset 8 192) (maskSubset 8 3) (maskSubset 8 12) +
      (vamosCertificate.map fun (w, row) => (w : ℝ) * row.value h).sum := by
  rw [vamos_sparse_identity h h0, eval_zhangYeung, certificateTerms, eval_certificate_terms]

/-- The explicit integer inequality is valid on the frozen almost-entropic cone. -/
theorem vamos_inequality {h : Finset (Fin 8) → ℝ} (hh : InAlmostEntropicCone 8 h) :
    0 ≤ 12 * vamosPenalty h - h Finset.univ := by
  let blocks : Fin 4 → Finset (Fin 8) := ![maskSubset 8 48, maskSubset 8 192,
    maskSubset 8 3, maskSubset 8 12]
  have hz := zhangYeung_almostEntropic_blocks hh blocks
  have hp := almostEntropic_isPolymatroid hh
  rw [vamos_sparse_identity h hp.1, eval_zhangYeung]
  exact add_nonneg (mul_nonneg (by norm_num) hz) (eval_shannon_nonneg hp vamosCertificate)

private theorem eval_rank_cast (ts : MaskTerms) :
    evaluate (vamosRank ∘ maskSubset 8) ts =
      ((evaluate (fun m => (vamosRankNat (maskSubset 8 m) : ℤ)) ts : ℤ) : ℝ) := by
  induction ts with
  | nil => simp [evaluate]
  | cons t ts ih =>
    rcases t with ⟨s, z⟩
    simp only [evaluate, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Function.comp_apply] at *
    rw [← ih]
    rfl

/-- The integer inequality fails on the Vamós polymatroid. -/
theorem vamos_inequality_rank : 12 * vamosPenalty vamosRank - vamosRank Finset.univ = -4 := by
  have hcast := eval_rank_cast vamosTarget
  have hz : evaluate (fun m => (vamosRankNat (maskSubset 8 m) : ℤ)) vamosTarget = -4 := by
    decide +kernel
  rw [hz] at hcast
  simpa only [vamosTarget, eval_append, eval_scaled, eval_single, vamosPenalty,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.reduceNeg, neg_mul, one_mul,
    Function.comp_apply, mask_full, sub_eq_add_neg] using hcast


/-- Integer coefficients for the explicit Vamós face functional. -/
def vamosCoefficientsInt (S : Finset (Fin 8)) : ℤ :=
  (vamosPenaltyTerms.map fun (m, z) => if maskSubset 8 m = S then z else 0).sum

private theorem sum_eval_eq (h : Finset (Fin 8) → ℝ) (ts : MaskTerms) :
    (∑ S : Finset (Fin 8), ((ts.map fun (m, z) => if maskSubset 8 m = S then z else 0).sum : ℤ)
      * h S) = evaluate (h ∘ maskSubset 8) ts := by
  classical
  induction ts with
  | nil => simp [evaluate]
  | cons t ts ih =>
    rcases t with ⟨s, z⟩
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul,
      Finset.sum_add_distrib, ih, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
    simp [evaluate]

/-- The evaluation formula agrees with the frozen subset indexing. -/
theorem vamos_coefficients_eval (h : Finset (Fin 8) → ℝ) :
    (∑ S : Finset (Fin 8), (vamosCoefficientsInt S : ℝ) * h S) = vamosPenalty h :=
  sum_eval_eq h vamosPenaltyTerms

private theorem eval_le_norm (h : Finset (Fin 8) → ℝ) (ts : MaskTerms) :
    |evaluate (h ∘ maskSubset 8) ts| ≤
      (((ts.map fun t => t.2.natAbs).sum : ℕ) : ℝ) * ‖h‖ := by
  induction ts with
  | nil => simp [evaluate]
  | cons head ts ih =>
    rcases head with ⟨s, z⟩
    change |(z : ℝ) * h (maskSubset 8 s) + evaluate (h ∘ maskSubset 8) ts| ≤
      ((z.natAbs + (ts.map fun t => t.2.natAbs).sum : ℕ) : ℝ) * ‖h‖
    rw [Nat.cast_add, add_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ih
    rw [abs_mul, Nat.cast_natAbs]
    simpa only [Real.norm_eq_abs, Int.cast_abs] using
      mul_le_mul_of_nonneg_left (norm_le_pi_norm h (maskSubset 8 s)) (abs_nonneg (z : ℝ))

/-- A bound by the total absolute coefficient mass, sufficient for the distance certificate. -/
theorem vamos_penalty_norm_le (h : Finset (Fin 8) → ℝ) :
    |vamosPenalty h| ≤ 465 * ‖h‖ := by
  have hm : (vamosPenaltyTerms.map fun t => t.2.natAbs).sum = 465 := by decide +kernel
  simpa only [vamosPenalty, hm, Nat.cast_ofNat] using eval_le_norm h vamosPenaltyTerms

/-- The top coordinate of the Vamós rank vector is four. -/
theorem vamos_rank_univ : vamosRank Finset.univ = 4 := by
  have h : vamosRankNat Finset.univ = 4 := by decide
  simp [vamosRank, h]

/-- The Vamós rank vector lies on the zero face of its explicit Shannon penalty. -/
theorem vamos_penalty_rank : vamosPenalty vamosRank = 0 := by
  linarith only [vamos_inequality_rank, vamos_rank_univ]

/-- The regrouped Zhang–Yeung form takes value minus one on the Vamós rank vector. -/
theorem vamos_zhangYeung_rank :
    zhangYeung vamosRank (maskSubset 8 48) (maskSubset 8 192) (maskSubset 8 3)
      (maskSubset 8 12) = -1 := by
  rw [← eval_zhangYeung]
  have h :
      evaluate (fun m => (vamosRankNat (maskSubset 8 m) : ℤ)) zhangYeungTerms = -1 := by
    decide
  rw [eval_rank_cast, h]
  norm_num

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_certificate_identity,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamosCertificate_size_and_weight,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamosRank_isPolymatroid,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_inequality,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_inequality_rank,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_coefficients_eval,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_penalty_norm_le,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_penalty_rank,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.vamos_zhangYeung_rank] do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on nonstandard axiom {dependency}"
