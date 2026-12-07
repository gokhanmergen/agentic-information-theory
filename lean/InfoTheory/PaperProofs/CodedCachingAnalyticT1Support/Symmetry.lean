import InfoTheory.PaperProofs.RegeneratingCodesMbrFacetSupport.Symmetry

/-! Average a caching polymatroid over joint file and user relabelings. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.CodedCachingAnalyticT1

open InfoTheory.PaperProofs.RegeneratingCodesMbrFacet

abbrev Demand (N K : ℕ) := Fin K → Fin N
abbrev Label (N K : ℕ) := Fin N ⊕ (Fin K ⊕ Demand N K)
abbrev Relabel (N K : ℕ) := Equiv.Perm (Fin N) × Equiv.Perm (Fin K)

def file {N K : ℕ} (i : Fin N) : Label N K := .inl i
def cache {N K : ℕ} (i : Fin K) : Label N K := .inr (.inl i)
def broadcast {N K : ℕ} (d : Demand N K) : Label N K := .inr (.inr d)

def relabelDemand {N K : ℕ} (p : Relabel N K) (d : Demand N K) : Demand N K :=
  fun i => p.1 (d (p.2.symm i))

def relabel {N K : ℕ} (p : Relabel N K) : Label N K → Label N K :=
  Sum.map p.1 (Sum.map p.2 (relabelDemand p))

def thenRelabel {N K : ℕ} (p q : Relabel N K) : Relabel N K :=
  (p.1.trans q.1, p.2.trans q.2)

@[simp] theorem relabel_file {N K : ℕ} (p : Relabel N K) (i : Fin N) :
    relabel p (file (K := K) i) = file (p.1 i) := rfl

@[simp] theorem relabel_cache {N K : ℕ} (p : Relabel N K) (i : Fin K) :
    relabel p (cache (N := N) i) = cache (p.2 i) := rfl

@[simp] theorem relabel_broadcast {N K : ℕ} (p : Relabel N K) (d : Demand N K) :
    relabel p (broadcast d) = broadcast (relabelDemand p d) := rfl

private theorem relabel_comp {N K : ℕ} (p q : Relabel N K) :
    relabel q ∘ relabel p = relabel (thenRelabel p q) := by
  funext l
  rcases l with i | i | d <;> rfl

structure CachingRank (N K : ℕ) (M R : ℝ) where
  rank : Rank (Label N K)
  files : ∀ A : Finset (Fin N), rank (A.image file) = A.card
  cache_le : ∀ i, rank {cache i} ≤ M
  broadcast_le : ∀ d, rank {broadcast d} ≤ R
  decode : ∀ d i, rank.Determines {cache i, broadcast d} {file (d i)}
  upper : ∀ A, rank A ≤ N

variable {N K : ℕ} {M R : ℝ}

def CachingRank.Symmetric (H : CachingRank N K M R) : Prop :=
  ∀ p A, H.rank (A.image (relabel p)) = H.rank A

noncomputable def averageRank (h : Rank (Label N K)) : Rank (Label N K) where
  value A := (∑ p : Relabel N K, h (A.image (relabel p))) / Fintype.card (Relabel N K)
  empty := by simp [h.empty]
  mono _ _ hs := div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    h.mono (image_subset_image hs)) (by positivity)
  submod A B := by
    rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun p _ =>
      (h.pull (relabel p)).submod A B) (by positivity)

private theorem averageRank_invariant (h : Rank (Label N K))
    (p : Relabel N K) (A : Finset (Label N K)) :
    averageRank h (A.image (relabel p)) = averageRank h A := by
  classical
  change (∑ q : Relabel N K, h ((A.image (relabel p)).image (relabel q))) /
    _ = (∑ q : Relabel N K, h (A.image (relabel q))) / _
  congr 1
  let inv : Relabel N K := (p.1.symm, p.2.symm)
  have left (q : Relabel N K) : thenRelabel inv (thenRelabel p q) = q := by
    apply Prod.ext <;> apply Equiv.ext <;> intro i <;> simp [inv, thenRelabel]
  have right (q : Relabel N K) : thenRelabel p (thenRelabel inv q) = q := by
    apply Prod.ext <;> apply Equiv.ext <;> intro i <;> simp [inv, thenRelabel]
  refine Fintype.sum_bijective (thenRelabel p) (Function.bijective_iff_has_inverse.mpr
    ⟨thenRelabel inv, left, right⟩) _ _ ?_
  intro q
  rw [image_image]
  exact congrArg (fun f : Label N K → Label N K => h (A.image f)) (relabel_comp p q)

private theorem average_le (h : Rank (Label N K))
    {A : Finset (Label N K)} {b : ℝ}
    (hb : ∀ p : Relabel N K, h (A.image (relabel p)) ≤ b) : averageRank h A ≤ b := by
  have hc : 0 < (Fintype.card (Relabel N K) : ℝ) := by positivity
  apply (div_le_iff₀ hc).2
  simpa [mul_comm] using sum_le_sum (s := univ) (fun p _ => hb p)

noncomputable def CachingRank.average (H : CachingRank N K M R) : CachingRank N K M R where
  rank := averageRank H.rank
  files A := by
    change (∑ p : Relabel N K, H.rank ((A.image file).image (relabel p))) / _ = _
    rw [sum_congr rfl (g := fun _ => (A.card : ℝ)) (fun p _ => by
      have he : relabel p ∘ (file (K := K)) = file ∘ p.1 := rfl
      rw [image_image, he, ← image_image, H.files, card_image_of_injective _ p.1.injective])]
    have h : (Fintype.card (Relabel N K) : ℝ) ≠ 0 := by positivity
    simp [h]
  cache_le i := average_le _ (fun p => by simpa using H.cache_le (p.2 i))
  broadcast_le d := average_le _ (fun p => by simpa using H.broadcast_le (relabelDemand p d))
  decode d i := by
    apply sub_eq_zero.mpr
    change (∑ p : Relabel N K, H.rank (({file (d i)} ∪ {cache i, broadcast d} : Finset (Label N K)).image (relabel p))) /
      _ = (∑ p : Relabel N K, H.rank (({cache i, broadcast d} : Finset _).image (relabel p))) / _
    congr 1
    apply sum_congr rfl
    intro p _
    have hd := sub_eq_zero.mp (H.decode (relabelDemand p d) (p.2 i))
    simpa [image_union, relabelDemand] using hd
  upper A := average_le _ (fun _ => H.upper _)

theorem CachingRank.average_symmetric (H : CachingRank N K M R) : H.average.Symmetric :=
  averageRank_invariant H.rank

end InfoTheory.PaperProofs.CodedCachingAnalyticT1
