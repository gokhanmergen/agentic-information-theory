import InfoTheory.Problems.ZeroErrorMacAdder
import InfoTheory.Known.ZeroError

namespace BinaryAdderCertificates

open InfoTheory InfoTheory.Known

/-- A word is written as an integer, with coordinate zero the least significant bit. -/
private def bits (a : ℕ) (i : Fin 6) : Fin 2 :=
  Fin.ofNat 2 (a / 2 ^ i.val)

private def A : Finset (Fin 6 → Fin 2) :=
  ({0, 3, 5, 10, 20, 24, 39, 43, 53, 58, 60, 63} : Finset ℕ).image bits

private def B : Finset (Fin 6 → Fin 2) :=
  ({0, 13, 14, 19, 22, 25, 29, 30, 31, 32, 38, 41, 44, 45, 46, 49, 50, 51, 54, 57} : Finset ℕ).image bits

private theorem cardA : A.card = 12 := by decide +kernel
private theorem cardB : B.card = 20 := by decide +kernel

/-- A base-three integer represents the six coordinate sums. -/
private def signature (a b : Fin 6 → Fin 2) : ℕ :=
  ∑ i : Fin 6, ((a i).val + (b i).val) * 3 ^ i.val

private def pairs : Finset ((Fin 6 → Fin 2) × (Fin 6 → Fin 2)) := A ×ˢ B

private def output (p : (Fin 6 → Fin 2) × (Fin 6 → Fin 2)) : ℕ :=
  signature p.1 p.2

set_option maxRecDepth 10000 in
theorem card_outputs : (pairs.image output).card = 240 := by
  decide +kernel

private theorem code_of_output_card_eq (C D : Finset (Fin 6 → Fin 2))
    (hEqual : ((C ×ˢ D).image output).card = (C ×ˢ D).card) : IsAdderMACCode 6 C D := by
  intro a aMem a' a'Mem b bMem b' b'Mem he
  have hInjective := Finset.injOn_of_card_image_eq hEqual
  have hOutput : output (a,b) = output (a',b') := by
    unfold output signature
    exact Finset.sum_congr rfl fun i _ => by rw [he i]
  have hPair := hInjective (Finset.mem_product.2 ⟨aMem,bMem⟩)
    (Finset.mem_product.2 ⟨a'Mem,b'Mem⟩) hOutput
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

/-- All 240 pairs of six-bit inputs have distinct coordinate sums. -/
theorem uniquely_decodable : IsAdderMACCode 6 A B := by
  refine code_of_output_card_eq A B ?_
  change (pairs.image output).card = pairs.card
  rw [card_outputs, pairs, Finset.card_product, cardA, cardB]

/-- The six-bit construction gives the catalog's advertised lower bound. -/
theorem lower_bound : log2 240 / 6 ≤ zeroErrorAdderMACSumCapacity := by
  have hA : A.Nonempty := Finset.card_pos.mp (by rw [cardA]; decide)
  have hB : B.Nonempty := Finset.card_pos.mp (by rw [cardB]; decide)
  have hRate : (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (6 : ℝ) ≤
      zeroErrorAdderMACSumCapacity :=
    le_csSup zeroErrorAdderMAC_set_bddAbove ⟨6, A, B, by decide, hA, hB, uniquely_decodable, rfl⟩
  have hLog : log2 (12 : ℝ) + log2 20 = log2 240 := by
    unfold log2
    rw [← add_div, ← Real.log_mul (by norm_num : (12 : ℝ) ≠ 0)
      (by norm_num : (20 : ℝ) ≠ 0)]
    norm_num
  simpa only [cardA, cardB, Nat.cast_ofNat, hLog] using hRate


private def seedA : Finset (Fin 6 → Fin 2) :=
  ({3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60} : Finset ℕ).image bits

private def seedB : Finset (Fin 6 → Fin 2) :=
  ({8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55} : Finset ℕ).image bits

set_option maxRecDepth 10000 in
private theorem seed_output_card_eq : ((seedA ×ˢ seedB).image output).card = (seedA ×ˢ seedB).card := by
  decide +kernel

/-- The seed used in Yu's length-672 construction is uniquely decodable. -/
theorem weighted_seed_uniquely_decodable : IsAdderMACCode 6 seedA seedB :=
  code_of_output_card_eq seedA seedB seed_output_card_eq

abbrev Word (n : ℕ) := Fin n → Fin 2

def weightedScore {n : ℕ} (w : Fin n → ℕ) (x : Word n) : ℕ :=
  ∑ i, w i * (x i).val

def scoreLimit {n : ℕ} (w : Fin n → ℕ) : ℕ :=
  ∑ i, w i

private def flipWord {n : ℕ} (x : Word n) : Word n :=
  fun i => ⟨1 - (x i).val, by omega⟩

private theorem flip_score {n : ℕ} (w : Fin n → ℕ) (x : Word n) :
    weightedScore w (flipWord x) + weightedScore w x = scoreLimit w := by
  unfold weightedScore scoreLimit
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  have hBit : (flipWord x i).val + (x i).val = 1 := by
    change 1 - (x i).val + (x i).val = 1
    have := (x i).isLt
    omega
  rw [hBit, Nat.mul_one]

private theorem scores_match {n : ℕ} (w : Fin n → ℕ) {a b a' b' : Word n}
    (h : ∀ i, (a i).val + (b i).val = (a' i).val + (b' i).val) :
    weightedScore w a + weightedScore w b = weightedScore w a' + weightedScore w b' := by
  unfold weightedScore
  simp only [← Finset.sum_add_distrib, ← Nat.mul_add, h]

def lowPart {n : ℕ} (w : Fin n → ℕ) (cut : ℕ) (A : Finset (Word n)) : Finset (Word n) :=
  A.filter (fun x => weightedScore w x < cut)

noncomputable def highPart {n : ℕ} (w : Fin n → ℕ) (cut : ℕ) (A : Finset (Word n)) :
    Finset (Word n) := by
  classical
  exact (A.filter (fun x => weightedScore w x ≤ cut)).image flipWord

def middlePart {n : ℕ} (w : Fin n → ℕ) (cut : ℕ) (B : Finset (Word n)) : Finset (Word n) :=
  B.filter (fun x => cut ≤ weightedScore w x ∧ weightedScore w x + cut ≤ scoreLimit w)

theorem low_high_disjoint {n : ℕ} (w : Fin n → ℕ) (cut : ℕ) (A : Finset (Word n))
    (hCut : 2 * cut ≤ scoreLimit w) :
    Disjoint (lowPart w cut A) (highPart w cut A) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_, hLow⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨_, hHigh⟩ := Finset.mem_filter.mp ha
  have hFlip := flip_score w a
  omega

/-- Yu's weighted complement gluing, applied to any already uniquely decodable pair. -/
theorem weighted_gluing {n : ℕ} (w : Fin n → ℕ) (cut : ℕ) (A B : Finset (Word n))
    (hCode : IsAdderMACCode n A B) :
    IsAdderMACCode n (lowPart w cut A ∪ highPart w cut A) (middlePart w cut B) := by
  classical
  intro a ha a' ha' b hb b' hb' hOut
  obtain ⟨hbB, hbCut⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb'B, hb'Cut⟩ := Finset.mem_filter.mp hb'
  have hScores := scores_match w hOut
  have hLess {x y : Word n} (hx : x ∈ lowPart w cut A) (hy : y ∈ middlePart w cut B) :
      weightedScore w x + weightedScore w y < scoreLimit w := by
    have hl := (Finset.mem_filter.mp hx).2
    have hm := (Finset.mem_filter.mp hy).2.2
    omega
  have hMore {x y : Word n} (hx : x ∈ highPart w cut A) (hy : y ∈ middlePart w cut B) :
      scoreLimit w ≤ weightedScore w x + weightedScore w y := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hh := (Finset.mem_filter.mp ha).2
    have hm := (Finset.mem_filter.mp hy).2.1
    have hf := flip_score w a
    omega
  rcases Finset.mem_union.mp ha with haL | haH <;>
    rcases Finset.mem_union.mp ha' with ha'L | ha'H
  · exact hCode a (Finset.mem_filter.mp haL).1 a' (Finset.mem_filter.mp ha'L).1
      b hbB b' hb'B hOut
  · exact (not_lt_of_ge (hMore ha'H hb')) (hScores ▸ hLess haL hb) |>.elim
  · exact (not_lt_of_ge (hMore haH hb)) (hScores.symm ▸ hLess ha'L hb') |>.elim
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp haH
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha'H
    have hReverse (i : Fin n) : (x i).val + (b' i).val = (y i).val + (b i).val := by
      have h := hOut i
      change 1 - (x i).val + (b i).val = 1 - (y i).val + (b' i).val at h
      have := (x i).isLt
      have := (y i).isLt
      omega
    obtain ⟨hxy, hbb'⟩ := hCode x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      b' hb'B b hbB hReverse
    exact ⟨congrArg flipWord hxy, hbb'.symm⟩

private def packBlocks {d : ℕ} (m : ℕ) (word : Fin m → Word d) : Word (m * d) :=
  fun i => word (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private def tensorCode {d : ℕ} (m : ℕ) (A : Finset (Word d)) : Finset (Word (m * d)) :=
  (Fintype.piFinset (fun _ : Fin m => A)).image (packBlocks m)

private theorem pack_mem_tensor {d m : ℕ} {A : Finset (Word d)} (x : Fin m → Word d)
    (h : ∀ i, x i ∈ A) : packBlocks m x ∈ tensorCode m A :=
  Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr h)

theorem tensor_uniquely_decodable {d : ℕ} (m : ℕ) (A B : Finset (Word d))
    (hCode : IsAdderMACCode d A B) : IsAdderMACCode (m * d) (tensorCode m A) (tensorCode m B) := by
  intro a ha a' ha' b hb b' hb' he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hb'
  have hBlock (i : Fin m) : x i = x' i ∧ y i = y' i := by
    refine hCode (x i) (Fintype.mem_piFinset.mp hx i) (x' i) (Fintype.mem_piFinset.mp hx' i)
      (y i) (Fintype.mem_piFinset.mp hy i) (y' i) (Fintype.mem_piFinset.mp hy' i) ?_
    intro j
    simpa only [packBlocks, Equiv.symm_apply_apply] using he (finProdFinEquiv (i, j))
  exact ⟨congrArg (packBlocks m) (funext fun i => (hBlock i).1),
    congrArg (packBlocks m) (funext fun i => (hBlock i).2)⟩

private def seedWeights : Fin 6 → ℕ := ![2, 2, 9, 3, 3, 4]

private def repeatedWeights : Fin (112 * 6) → ℕ :=
  fun i => seedWeights (finProdFinEquiv.symm i : Fin 112 × Fin 6).2

noncomputable def weightedA : Finset (Word (112 * 6)) :=
  lowPart repeatedWeights 1188 (tensorCode 112 seedA) ∪
    highPart repeatedWeights 1188 (tensorCode 112 seedA)

def weightedB : Finset (Word (112 * 6)) :=
  middlePart repeatedWeights 1188 (tensorCode 112 seedB)

/-- The actual length-672 code, defined symbolically over the tensor codebooks, is uniquely
decodable. Its numerical rate is computed separately by weighted coefficient counting. -/
theorem length672_uniquely_decodable : IsAdderMACCode 672 weightedA weightedB :=
  weighted_gluing repeatedWeights 1188 _ _
    (tensor_uniquely_decodable 112 seedA seedB weighted_seed_uniquely_decodable)

private def leftWitness (_ : Fin 112) : Word 6 := bits 3
private def rightWitness (i : Fin 112) : Word 6 := if i.val < 56 then bits 8 else bits 55

set_option maxRecDepth 10000 in
theorem length672_first_nonempty : weightedA.Nonempty := by
  refine ⟨packBlocks 112 leftWitness, Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨?_, ?_⟩))⟩
  · apply pack_mem_tensor
    intro i
    change bits 3 ∈ seedA
    decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
theorem length672_second_nonempty : weightedB.Nonempty := by
  refine ⟨packBlocks 112 rightWitness, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · apply pack_mem_tensor
    intro i
    unfold rightWitness
    split_ifs <;> decide +kernel
  · decide +kernel

theorem length672_rate_le_capacity :
    (log2 (weightedA.card : ℝ) + log2 (weightedB.card : ℝ)) / 672 ≤ zeroErrorAdderMACSumCapacity :=
  le_csSup zeroErrorAdderMAC_set_bddAbove
    ⟨672, weightedA, weightedB, by decide, length672_first_nonempty, length672_second_nonempty,
      length672_uniquely_decodable, rfl⟩

end BinaryAdderCertificates

#print axioms BinaryAdderCertificates.card_outputs
#print axioms BinaryAdderCertificates.uniquely_decodable
#print axioms BinaryAdderCertificates.lower_bound
#print axioms BinaryAdderCertificates.weighted_seed_uniquely_decodable
#print axioms BinaryAdderCertificates.low_high_disjoint
#print axioms BinaryAdderCertificates.weighted_gluing
#print axioms BinaryAdderCertificates.length672_uniquely_decodable
#print axioms BinaryAdderCertificates.length672_rate_le_capacity
