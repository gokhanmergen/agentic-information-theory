import InfoTheory.PaperProofs.CubicFeiSharpSupport.Entropy

open InfoTheory
open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Walsh inversion with the normalization used in the frozen problem. -/
lemma realWalsh_inversion (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ t, realWalsh f t * sign (dot t x)) = f x := by
  classical
  have h (t : Cube ι) : realWalsh f t * sign (dot t x) =
      avg (fun y => f y * sign (dot t (x+y))) := by
    unfold realWalsh
    rw [mul_comm,← avg_const_mul]
    congr 1
    funext y
    rw [dot_add_right,sign_add]
    ring
  have hChar (y : Cube ι) :
      (∑ t, sign (dot t (x+y))) = if x=y then (Fintype.card (Cube ι) : ℝ) else 0 := by
    simp_rw [dot_comm _ (x+y)]
    have h := avg_character (x+y)
    simp only [avg,cube_add_eq_zero] at h
    have hN : (Fintype.card (Cube ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply (div_eq_iff hN).mp at h
    simpa only [ite_mul,one_mul,zero_mul] using h
  simp_rw [h,← avg_sum,← Finset.mul_sum,hChar]
  unfold avg
  rw [Finset.sum_eq_single x]
  · simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  · intro y _ hy
    simp [hy.symm]
  · simp

def affinePull (a : κ → Cube ι) (b : Cube κ) (x : Cube ι) : Cube κ :=
  fun i => b i + dot (a i) x

def dual (a : κ → Cube ι) (s : Cube κ) : Cube ι :=
  fun j => ∑ i, s i * a i j

lemma dot_affinePull (a : κ → Cube ι) (b s : Cube κ) (x : Cube ι) :
    dot s (affinePull a b x) = dot s b + dot (dual a s) x := by
  unfold dot affinePull dual
  simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [dot,Finset.mul_sum,mul_assoc]

theorem walsh_affinePull (F : Cube κ → Bit) (a : κ → Cube ι) (b : Cube κ) (t : Cube ι) :
    walsh (F ∘ affinePull a b) t =
      ∑ s, if dual a s = t then walsh F s * sign (dot s b) else 0 := by
  classical
  have hInv (x : Cube ι) : sign (F (affinePull a b x)) =
      ∑ s, walsh F s * sign (dot s (affinePull a b x)) := by
    simpa only [walsh_eq_realWalsh,Function.comp_apply] using
      (realWalsh_inversion (sign ∘ F) (affinePull a b x)).symm
  unfold walsh at ⊢
  change avg (fun x => sign (F (affinePull a b x) + dot t x)) = _
  simp_rw [sign_add (a := F _),hInv, Finset.sum_mul,avg_sum,dot_affinePull,sign_add,
    ← mul_assoc]
  apply Finset.sum_congr rfl
  intro s _
  have he (x : Cube ι) : walsh F s * sign (dot s b) * sign (dot (dual a s) x) * sign (dot t x) =
      (walsh F s * sign (dot s b)) * sign (dot (dual a s+t) x) := by
    rw [dot_add_left,sign_add]
    ring
  simp_rw [he,avg_const_mul,avg_character,cube_add_eq_zero]
  split_ifs <;> simp [walsh,sign_add]

theorem weight_affinePull_of_injective (F : Cube κ → Bit) {a : κ → Cube ι}
    (ha : Function.Injective (dual a)) (b : Cube κ) :
    spectrum (F ∘ affinePull a b) = (spectrum F).map (dual a) := by
  classical
  apply probDist_eq_of_pmf
  intro t
  simp only [ProbDist.map, spectrum, Finset.sum_filter]
  rw [weight,walsh_affinePull]
  by_cases ht : ∃ s, dual a s = t
  · obtain ⟨s,rfl⟩ := ht
    simp only [ha.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_pow,sign_sq,mul_one,weight]
  · push Not at ht
    simp [ht]

lemma entropy_map_injective (F : Cube κ → Bit) {g : Cube κ → Cube ι} (hg : Function.Injective g) :
    shannonEntropy ((spectrum F).map g) = spectralEntropy F := by
  classical
  have hMem (x : Cube ι) : x ∈ Finset.univ.image g ↔ x ∈ Set.range g := by simp
  unfold shannonEntropy spectralEntropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hg h)]
    apply Finset.sum_congr rfl
    intro s _
    simp [ProbDist.map,hg.eq_iff]
  · intro x _ hx
    have hn (s : Cube κ) : g s ≠ x := fun he => hx (hMem x |>.mpr ⟨s,he⟩)
    simp [ProbDist.map,hn,negPLogP_zero]

lemma dual_injective_of_pivots {a : κ → Cube ι} (p : κ → ι)
    (hp : ∀ i j, a i (p j) = if i=j then 1 else 0) : Function.Injective (dual a) := by
  intro s t h
  funext j
  have he (u : Cube κ) : dual a u (p j) = u j := by
    unfold dual
    simp [hp,mul_ite]
  have hh := congrFun h (p j)
  simpa only [he] using hh

end InfoTheory.PaperProofs.CubicFeiSharp
