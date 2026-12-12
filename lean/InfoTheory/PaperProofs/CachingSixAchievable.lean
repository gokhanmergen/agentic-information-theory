import InfoTheory.Known.Certificates.CodedCachingExactTradeoff
import Mathlib.Data.Fintype.Powerset

/-! # Achievability at the six-user Maddah-Ali–Niesen corner

At `t = 2`, each file has one bit per user pair, each cache holds the bits indexed by
its five incident pairs for every file, and the broadcast carries one XOR per user triple.
The XORs are computed as sums in `ZMod 2`. The argument applies to every demand vector.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CachingSixAchievable

open InfoTheory.Known.Certificates.CodedCachingExactTradeoff
open InfoTheory.Problems.CodedCachingExactTradeoff

private abbrev User := Fin 6

private abbrev UserSet (t : ℕ) :=
  ↥((Finset.univ : Finset User).powersetCard t)

-- Index an incident pair by its singleton of users other than `k`.
private abbrev CacheIndex (k : User) :=
  ↥(((Finset.univ : Finset User).erase k).powersetCard 1)

private abbrev Library (N : ℕ) := Fin N → Fin 15 → Bool
private abbrev Demand (N : ℕ) := User → Fin N
private abbrev Cache (N : ℕ) := Fin N → Fin 5 → ZMod 2
private abbrev Broadcast := UserSet 3 → ZMod 2

private theorem userSet_card (t : ℕ) : Fintype.card (UserSet t) = (6 : ℕ).choose t := by
  simp [UserSet]

private noncomputable def pairIndex : UserSet 2 ≃ Fin 15 :=
  Fintype.equivFinOfCardEq (by rw [userSet_card]; decide)

private noncomputable def cacheIndex (k : User) : CacheIndex k ≃ Fin 5 :=
  Finset.equivFinOfCardEq (by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp)

private def cachePair {k : User} (T : CacheIndex k) : UserSet 2 :=
  ⟨insert k T.val, Finset.mem_powersetCard_univ.mpr (by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp T.property
    have hk : k ∉ T.val := fun h => Finset.notMem_erase k _ (hsub h)
    rw [Finset.card_insert_of_notMem hk, hcard])⟩

private def cacheOther {k : User} (P : UserSet 2) (hk : k ∈ P.val) : CacheIndex k :=
  ⟨P.val.erase k, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
    by rw [Finset.card_erase_of_mem hk, Finset.mem_powersetCard_univ.mp P.property]⟩⟩

private theorem cachePair_other {k : User} (P : UserSet 2) (hk : k ∈ P.val) :
    cachePair (cacheOther P hk) = P := by
  apply Subtype.ext
  exact Finset.insert_erase hk

private def triple (k : User) (P : UserSet 2) (hk : k ∉ P.val) : UserSet 3 :=
  ⟨insert k P.val, Finset.mem_powersetCard_univ.mpr (by
    rw [Finset.card_insert_of_notMem hk, Finset.mem_powersetCard_univ.mp P.property])⟩

private def opposite (S : UserSet 3) (u : User) (hu : u ∈ S.val) : UserSet 2 :=
  ⟨S.val.erase u, Finset.mem_powersetCard_univ.mpr (by
    rw [Finset.card_erase_of_mem hu, Finset.mem_powersetCard_univ.mp S.property])⟩

variable {N : ℕ}

private noncomputable def fileBit (W : Library N) (n : Fin N) (P : UserSet 2) : ZMod 2 :=
  if W n (pairIndex P) then 1 else 0

private noncomputable def place (k : User) (W : Library N) : Cache N :=
  fun n i => fileBit W n (cachePair ((cacheIndex k).symm i))

private noncomputable def cacheBit {k : User} (c : Cache N) (n : Fin N)
    (P : UserSet 2) (hk : k ∈ P.val) : ZMod 2 :=
  c n (cacheIndex k (cacheOther P hk))

private theorem cacheBit_place (k : User) (W : Library N) (n : Fin N)
    (P : UserSet 2) (hk : k ∈ P.val) :
    cacheBit (place k W) n P hk = fileBit W n P := by
  simp [cacheBit, place, cachePair_other]

private noncomputable def summand (d : Demand N) (W : Library N) (S : UserSet 3)
    (u : User) : ZMod 2 :=
  if hu : u ∈ S.val then fileBit W (d u) (opposite S u hu) else 0

private noncomputable def deliver (d : Demand N) (W : Library N) : Broadcast :=
  fun S => ∑ u ∈ S.val, summand d W S u

private theorem mem_opposite {k u : User} {P : UserSet 2} (hk : k ∉ P.val)
    (hu : u ∈ P.val) :
    k ∈ (opposite (triple k P hk) u (Finset.mem_insert_of_mem hu)).val :=
  Finset.mem_erase.mpr ⟨fun h => hk (h ▸ hu), Finset.mem_insert_self _ _⟩

private noncomputable def knownSum (k : User) (d : Demand N) (c : Cache N) (P : UserSet 2)
    (hk : k ∉ P.val) : ZMod 2 :=
  ∑ u ∈ P.val, if hu : u ∈ P.val then
    cacheBit c (d u) (opposite (triple k P hk) u (Finset.mem_insert_of_mem hu))
      (mem_opposite hk hu)
  else 0

private noncomputable def recover (k : User) (d : Demand N) (c : Cache N) (b : Broadcast)
    (P : UserSet 2) : ZMod 2 :=
  if hk : k ∈ P.val then cacheBit c (d k) P hk
  else b (triple k P hk) - knownSum k d c P hk

private theorem recover_eq (k : User) (d : Demand N) (W : Library N) (P : UserSet 2) :
    recover k d (place k W) (deliver d W) P = fileBit W (d k) P := by
  unfold recover
  split
  · exact cacheBit_place k W (d k) P ‹k ∈ P.val›
  · rename_i hk
    let S := triple k P hk
    have hknown : knownSum k d (place k W) P hk = ∑ u ∈ P.val, summand d W S u := by
      unfold knownSum
      apply Finset.sum_congr rfl
      intro u hu
      simp [hu, summand, S, dite_eq_left (show u ∈ S.val from Finset.mem_insert_of_mem hu),
        cacheBit_place]
    have hself : summand d W S k = fileBit W (d k) P := by
      have hmem : k ∈ S.val := Finset.mem_insert_self _ _
      have hop : opposite S k hmem = P := by
        apply Subtype.ext
        exact Finset.erase_insert hk
      simp [summand, hmem, hop]
    rw [hknown]
    change (∑ u ∈ insert k P.val, summand d W S u) - _ = _
    rw [Finset.sum_insert hk, hself, add_sub_cancel_right]

private noncomputable def decode (k : User) (d : Demand N) (c : Cache N) (b : Broadcast)
    (i : Fin 15) : Bool :=
  decide (recover k d c b (pairIndex.symm i) = 1)

private theorem decode_eq (d : Demand N) (W : Library N) (k : User) :
    decode k d (place k W) (deliver d W) = W (d k) := by
  funext i
  simp only [decode, recover_eq, fileBit, Equiv.apply_symm_apply]
  cases W (d k) i <;> decide

/-- The Maddah-Ali–Niesen scheme achieves rate `4/3` with memory `N/3` for six users. -/
theorem man_achievable (N : ℕ) : IsCodedCachingAchievable N 6 ((N : ℝ) / 3) (4 / 3) := by
  refine achievable_of_scheme (by positivity) (by norm_num) 15 (by decide) (Cache N) Broadcast
    ?_ ?_ place deliver decode decode_eq
  · simp only [Cache, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul,
      Nat.cast_pow, Nat.cast_ofNat, log2_two_pow, Nat.cast_mul]
    linarith
  · simp only [Broadcast, Fintype.card_fun, ZMod.card, userSet_card]
    rw [show (6 : ℕ).choose 3 = 20 by decide, Nat.cast_pow, Nat.cast_ofNat, log2_two_pow]
    norm_num

/-- The optimal rate under arbitrary coded placement is at most `4/3` at this corner. -/
theorem optimalRate_le (N : ℕ) : codedCachingOptimalRate N 6 ((N : ℝ) / 3) ≤ 4 / 3 :=
  csInf_le (rateSet_bddBelow N 6 _) (man_achievable N)

run_cmd do
  for result in #[``man_achievable, ``optimalRate_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CachingSixAchievable
