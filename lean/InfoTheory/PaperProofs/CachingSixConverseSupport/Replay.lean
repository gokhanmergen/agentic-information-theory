import InfoTheory.PaperProofs.CodedCachingAnalyticT1Support.Symmetry

/-! Kernel-checked replay of the Shannon certificates for six-user caching. -/

open Finset
open InfoTheory.PaperProofs.CodedCachingAnalyticT1
open InfoTheory.PaperProofs.RegeneratingCodesMbrFacet (Rank)

namespace InfoTheory.PaperProofs.CachingSixConverse

variable {N : ℕ}

/-- The broadcasts included in the finite certificate. -/
structure Demands (N : ℕ) where
  values : List (Demand N 6)

/-- File bits come first, followed by six cache bits and the selected broadcast bits. -/
def label (D : Demands N) (i : Fin (N + 6 + D.values.length)) : Label N 6 :=
  if hi : i.val < N then file ⟨i.val, hi⟩
  else if hj : i.val < N + 6 then cache ⟨i.val - N, by omega⟩
  else broadcast (D.values.get ⟨i.val - (N + 6), by omega⟩)

def maskList (D : Demands N) (mask : ℕ) : List (Label N 6) :=
  ((List.finRange (N + 6 + D.values.length)).filter fun i => mask.testBit i.val).map (label D)

def decodeSet (D : Demands N) (mask : ℕ) : Finset (Label N 6) :=
  (maskList D mask).toFinset

def allFiles (N : ℕ) : Finset (Label N 6) := (univ : Finset (Fin N)).image file

def fullMask (N : ℕ) : ℕ := 2 ^ N - 1

private def labelsEqual : Label N 6 → Label N 6 → Bool
  | .inl i, .inl j => i.val == j.val
  | .inr (.inl i), .inr (.inl j) => i.val == j.val
  | .inr (.inr d), .inr (.inr e) => (List.finRange 6).all fun i => (d i).val == (e i).val
  | _, _ => false

private theorem labelsEqual_iff (x y : Label N 6) : labelsEqual x y = true ↔ x = y := by
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [labelsEqual, Fin.ext_iff, List.all_eq_true, funext_iff]

private def hasLabel (S : List (Label N 6)) (x : Label N 6) : Bool :=
  S.any (labelsEqual x)

@[simp] private theorem hasLabel_iff (S : List (Label N 6)) (x : Label N 6) :
    hasLabel S x = true ↔ x ∈ S := by
  simp [hasLabel, List.any_eq_true, labelsEqual_iff]

private def decoded (S : List (Label N 6)) (d : Demand N 6) : List (Label N 6) :=
  ((List.finRange 6).filter fun i => hasLabel S (cache i) && hasLabel S (broadcast d)).map
    (file ∘ d)

private def close (D : Demands N) (S : List (Label N 6)) : List (Label N 6) :=
  D.values.flatMap (decoded S) ++ S

variable {M R : ℝ}

private theorem decoded_determined (H : CachingRank N 6 M R)
    (S : List (Label N 6)) (d : Demand N 6) :
    H.rank.Determines S.toFinset (decoded S d).toFinset := by
  apply Rank.determines_of_singletons
  intro x hx
  simp only [decoded, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, Bool.and_eq_true, hasLabel_iff] at hx
  obtain ⟨i, ⟨hc, hd⟩, rfl⟩ := hx
  apply (H.decode d i).mono_left
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · simpa using hc
  · simpa using hd

private theorem rank_close (H : CachingRank N 6 M R) (D : Demands N)
    (S : List (Label N 6)) : H.rank (close D S).toFinset = H.rank S.toFinset := by
  have h : ∀ ds : List (Demand N 6), H.rank.Determines S.toFinset (ds.flatMap (decoded S)).toFinset := by
    intro ds
    induction ds with
    | nil => exact H.rank.determines_of_subset (by simp)
    | cons d ds ih =>
      rw [List.flatMap_cons, List.toFinset_append]
      exact (decoded_determined H S d).union_right ih
  simpa only [close, List.toFinset_append] using sub_eq_zero.mp (h D.values)

private theorem rank_eq_full (H : CachingRank N 6 M R) {S : Finset (Label N 6)}
    (hS : allFiles N ⊆ S) : H.rank S = N := by
  refine le_antisymm (H.upper S) ?_
  have h := H.rank.mono hS
  unfold allFiles at h
  rw [H.files] at h
  simpa using h

/-- The swaps in this list are applied in order. -/
def perm {n : ℕ} : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => .refl _
  | (i, j) :: tail => (Equiv.swap i j).trans (perm tail)

structure Normal (N : ℕ) where
  mask : ℕ
  files : List (Fin N × Fin N)
  users : List (Fin 6 × Fin 6)

private def isFull (S : List (Label N 6)) : Bool :=
  (List.finRange N).all fun i => hasLabel S (file i)

private theorem allFiles_subset {S : List (Label N 6)} (h : isFull S = true) :
    allFiles N ⊆ S.toFinset := by
  simp only [isFull, List.all_eq_true, List.mem_finRange, hasLabel_iff, true_implies] at h
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  simpa using h i

private def sameSet (A B : List (Label N 6)) : Bool :=
  A.all (hasLabel B) && B.all (hasLabel A)

private theorem sameSet_sound {A B : List (Label N 6)} (h : sameSet A B = true) :
    A.toFinset = B.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, hasLabel_iff] at h
  apply le_antisymm
  · intro x hx
    simpa using h.1 x (List.mem_toFinset.mp hx)
  · intro x hx
    simpa using h.2 x (List.mem_toFinset.mp hx)

private theorem toFinset_relabel (A : List (Label N 6)) (p : Relabel N 6) :
    (A.map (relabel p)).toFinset = A.toFinset.image (relabel p) := by
  ext x
  simp

/-- A normalization witness either recovers the whole library, or relabels the
decoding closure by explicit file and user permutations. -/
def Normal.check (D : Demands N) (S : List (Label N 6)) (n : Normal N) : Bool :=
  if n.mask = fullMask N then isFull (close D S) && isFull (maskList D n.mask)
  else sameSet ((close D S).map (relabel (perm n.files, perm n.users))) (maskList D n.mask)

theorem Normal.sound (H : CachingRank N 6 M R) (hH : H.Symmetric) (D : Demands N)
    (S : List (Label N 6)) (n : Normal N) (hn : n.check D S = true) :
    H.rank (decodeSet D n.mask) = H.rank S.toFinset := by
  unfold Normal.check at hn
  split at hn
  · simp only [Bool.and_eq_true] at hn
    rw [decodeSet, rank_eq_full H (allFiles_subset hn.2), ← rank_close H D S,
      rank_eq_full H (allFiles_subset hn.1)]
  · have he := sameSet_sound hn
    rw [decodeSet, ← he, toFinset_relabel, hH, rank_close H]

/-- A nonnegative integer multiple of one submodularity inequality, with four
normalization witnesses in the order left set, right set, union, intersection. -/
structure Row (N : ℕ) where
  weight : ℕ
  left : ℕ
  right : ℕ
  leftNormal : Normal N
  rightNormal : Normal N
  unionNormal : Normal N
  interNormal : Normal N

def Row.check (D : Demands N) (row : Row N) : Bool :=
  let A := maskList D row.left
  let B := maskList D row.right
  row.leftNormal.check D A && row.rightNormal.check D B &&
    row.unionNormal.check D (A ++ B) && row.interNormal.check D (A.filter (hasLabel B))

abbrev Term := ℕ × ℤ

def Row.terms (row : Row N) : List Term :=
  [(row.leftNormal.mask, row.weight), (row.rightNormal.mask, row.weight),
   (row.unionNormal.mask, -(row.weight : ℤ)), (row.interNormal.mask, -(row.weight : ℤ))]

def eval (value : ℕ → ℝ) (terms : List Term) : ℝ :=
  (terms.map fun (mask, coefficient) => (coefficient : ℝ) * value mask).sum

@[simp] theorem eval_nil (value : ℕ → ℝ) : eval value [] = 0 := rfl

@[simp] theorem eval_cons (value : ℕ → ℝ) (term : Term) (terms : List Term) :
    eval value (term :: terms) = (term.2 : ℝ) * value term.1 + eval value terms := rfl

@[simp] theorem eval_append (value : ℕ → ℝ) (left right : List Term) :
    eval value (left ++ right) = eval value left + eval value right := by
  simp [eval]

theorem Row.sound (H : CachingRank N 6 M R) (hH : H.Symmetric) (D : Demands N) (row : Row N)
    (hr : row.check D = true) : 0 ≤ eval (H.rank ∘ decodeSet D) row.terms := by
  simp only [Row.check, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hA, hB⟩, hU⟩, hI⟩ := hr
  simp only [Row.terms, eval_cons, eval_nil, Function.comp_apply, Int.cast_natCast,
    Int.cast_neg, row.leftNormal.sound H hH D _ hA, row.rightNormal.sound H hH D _ hB,
    row.unionNormal.sound H hH D _ hU, row.interNormal.sound H hH D _ hI]
  have hs := H.rank.submod (maskList D row.left).toFinset (maskList D row.right).toFinset
  have hinter (A B : List (Label N 6)) : (A.filter (hasLabel B)).toFinset =
      A.toFinset ∩ B.toFinset := by
    ext x
    simp
  simp only [List.toFinset_append, hinter]
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg row.weight : 0 ≤ (row.weight : ℝ))
  linarith only [hm]

theorem rows_sound (H : CachingRank N 6 M R) (hH : H.Symmetric) (D : Demands N)
    (rows : List (Row N)) (hr : rows.all (Row.check D) = true) :
    0 ≤ eval (H.rank ∘ decodeSet D) (rows.flatMap Row.terms) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hr
    simpa only [List.flatMap_cons, eval_append] using add_nonneg (row.sound H hH D hr.1) (ih hr.2)

/-- Insert one term into the sorted list and add coefficients at equal keys. -/
def addTerm (t : Term) : List Term → List Term
  | [] => [t]
  | u :: us =>
    if t.1 = u.1 then (t.1, t.2 + u.2) :: us
    else if t.1 < u.1 then t :: u :: us
    else u :: addTerm t us

def normalize (terms : List Term) : List Term :=
  (terms.foldr addTerm []).filter (fun t => t.2 != 0)

private theorem eval_addTerm (value : ℕ → ℝ) (t : Term) (terms : List Term) :
    eval value (addTerm t terms) = eval value (t :: terms) := by
  induction terms with
  | nil => rfl
  | cons u us ih =>
    simp only [addTerm]
    split
    · rename_i h
      simp [h, add_mul, add_assoc]
    · split
      · rfl
      · simp [ih, add_left_comm]

private theorem eval_foldr (value : ℕ → ℝ) (terms : List Term) :
    eval value (terms.foldr addTerm []) = eval value terms := by
  induction terms with
  | nil => rfl
  | cons t ts ih => simp [List.foldr_cons, eval_addTerm, ih]

private theorem eval_filter (value : ℕ → ℝ) (terms : List Term) :
    eval value (terms.filter (fun t => t.2 != 0)) = eval value terms := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.2 = 0 <;> simp [h, ih]

theorem eval_normalize (value : ℕ → ℝ) (terms : List Term) :
    eval value (normalize terms) = eval value terms := by
  rw [normalize, eval_filter, eval_foldr]

run_cmd do
  for result in #[``Normal.sound, ``Row.sound, ``rows_sound, ``eval_normalize] do
    let extra := (← Lean.collectAxioms result).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CachingSixConverse
