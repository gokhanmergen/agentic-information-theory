import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.ReversibleExpansion
import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.Quartic

open InfoTheory Asymptotics Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- The secondary orthonormal eigenbasis in the theorem. The last field states
the spanning property on the centered subspace by writing a vector as its
two maximal eigen-components and a finite linear combination of the basis. -/
structure SecondaryEigenbasis (Q : ProbDist I) (W : DMC I I) (ρ : ℝ)
    (e : J → I → ℝ) (lam : J → ℝ) : Prop where
  eigen : ∀ j, channelOperator W (e j) = fun i => lam j*e j i
  secondary : ∀ j, |lam j| < ρ
  orthonormal : ∀ j k, innerQ Q (e j) (e k) = if j = k then 1 else 0
  spans : ∀ w : I → ℝ, mean Q w = 0 →
    ∃ vp vm : I → ℝ, ∃ x : J → ℝ,
      channelOperator W vp = (fun i => ρ*vp i) ∧
      channelOperator W vm = (fun i => -ρ*vm i) ∧
      w = fun i => vp i + vm i + ∑ j, x j*e j i

def expandEigenvectors (e : J → I → ℝ) (x : J → ℝ) (i : I) : ℝ := ∑ j, x j*e j i

def projectEigenvectors (Q : ProbDist I) (e : J → I → ℝ) (w : I → ℝ) (j : J) : ℝ :=
  innerQ Q w (e j)

theorem innerQ_symm (Q : ProbDist I) (f g : I → ℝ) : innerQ Q f g = innerQ Q g f := by
  simp only [innerQ, mul_comm]

theorem innerQ_add_left (Q : ProbDist I) (f g h : I → ℝ) :
    innerQ Q (fun i => f i+g i) h = innerQ Q f h + innerQ Q g h := by
  simp only [innerQ, add_mul, mean_add]

theorem innerQ_sub_right (Q : ProbDist I) (f g h : I → ℝ) :
    innerQ Q f (fun i => g i-h i) = innerQ Q f g - innerQ Q f h := by
  simp only [innerQ, mul_sub, mean_sub]

theorem innerQ_expand_right (Q : ProbDist I) (e : J → I → ℝ) (x : J → ℝ) (w : I → ℝ) :
    innerQ Q w (expandEigenvectors e x) = ∑ j, x j * projectEigenvectors Q e w j := by
  unfold expandEigenvectors projectEigenvectors
  simp only [innerQ, Finset.mul_sum, mean_sum, mul_left_comm, mean_const_mul]

theorem SecondaryEigenbasis.project_expand {Q : ProbDist I} {W : DMC I I} {ρ : ℝ}
    {e : J → I → ℝ} {lam : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam) (x : J → ℝ) :
    projectEigenvectors Q e (expandEigenvectors e x) = x := by
  funext j
  unfold projectEigenvectors
  rw [innerQ_symm, innerQ_expand_right]
  simp [projectEigenvectors, E.orthonormal]

theorem eigen_centered (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    {a : ℝ} (ha : a ≠ 1) {f : I → ℝ} (hf : channelOperator W f = fun i => a*f i) :
    mean Q f = 0 := by
  have h := mean_channel Q W hrev f
  rw [hf, mean_const_mul] at h
  exact (mul_eq_zero.mp (show (a-1)*mean Q f = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr ha)

theorem SecondaryEigenbasis.expand_centered {Q : ProbDist I} {W : DMC I I} {ρ : ℝ}
    {e : J → I → ℝ} {lam : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hrev : DetailedBalance Q W) (hρ : ρ < 1) (x : J → ℝ) :
    mean Q (expandEigenvectors e x) = 0 := by
  unfold expandEigenvectors
  simp only [mean_sum, mean_const_mul]
  apply Finset.sum_eq_zero
  intro j _
  have h := eigen_centered Q W hrev (by linarith [(abs_lt.mp (E.secondary j)).2]) (E.eigen j)
  rw [h, mul_zero]

theorem SecondaryEigenbasis.channel_expand {Q : ProbDist I} {W : DMC I I} {ρ : ℝ}
    {e : J → I → ℝ} {lam : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam) (x : J → ℝ) :
    channelOperator W (expandEigenvectors e x) =
      expandEigenvectors e (fun j => lam j*x j) := by
  funext i
  change channelOperator W (fun k => ∑ j, x j*e j k) i = ∑ j, lam j*x j*e j i
  rw [channelOperator_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [channelOperator_smul, E.eigen]
  dsimp only
  ring

/-- Distinct real eigenvalues of the reversible operator are orthogonal. -/
theorem eigen_orthogonal (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    {a b : ℝ} (hne : a ≠ b) {f g : I → ℝ}
    (hf : channelOperator W f = fun i => a*f i)
    (hg : channelOperator W g = fun i => b*g i) : innerQ Q f g = 0 := by
  have h := innerQ_channel Q W hrev f g
  rw [hf, hg, innerQ_const_mul_left, innerQ_const_mul_right] at h
  exact (mul_eq_zero.mp (show (a-b)*innerQ Q f g = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

private theorem SecondaryEigenbasis.project_spanning_components
    {Q : ProbDist I} {W : DMC I I} {ρ : ℝ} {e : J → I → ℝ} {lam : J → ℝ}
    (E : SecondaryEigenbasis Q W ρ e lam) (hrev : DetailedBalance Q W)
    (vp vm : I → ℝ) (x : J → ℝ)
    (hp : channelOperator W vp = fun i => ρ*vp i)
    (hm : channelOperator W vm = fun i => -ρ*vm i) :
    projectEigenvectors Q e (fun i => vp i + vm i + expandEigenvectors e x i) = x := by
  funext j
  have hP := eigen_orthogonal Q W hrev (by linarith [(abs_lt.mp (E.secondary j)).2]) hp (E.eigen j)
  have hM := eigen_orthogonal Q W hrev (by linarith [(abs_lt.mp (E.secondary j)).1]) hm (E.eigen j)
  simp only [projectEigenvectors, innerQ_add_left, hP, hM, zero_add]
  exact congrFun (E.project_expand x) j

/-- The unit-variance square orthogonal to the two maximal eigenspaces has
exactly the secondary expansion, with coefficients given by orthogonal projection. -/
theorem SecondaryEigenbasis.expand_centered_square
    {Q : ProbDist I} {W : DMC I I} {ρ : ℝ} {e : J → I → ℝ} {lam : J → ℝ}
    (E : SecondaryEigenbasis Q W ρ e lam) (hpos : ∀ i, 0 < Q.pmf i)
    (hrev : DetailedBalance Q W) (hρ : 0 < ρ ∧ ρ < 1) (u : I → ℝ)
    (hu : moment Q u 2 = 1)
    (horth : ∀ (a : ℝ) (v : I → ℝ), (a = ρ ∨ a = -ρ) →
      channelOperator W v = (fun i => a*v i) → innerQ Q (fun i => u i^2) v = 0) :
    (fun i => u i^2-1) =
      expandEigenvectors e (projectEigenvectors Q e (fun i => u i^2-1)) := by
  let z : I → ℝ := fun i => u i^2-1
  change z = expandEigenvectors e (projectEigenvectors Q e z)
  have hz : mean Q z = 0 := by
    rw [show z = (fun i => u i^2-1) from rfl, mean_sub, mean_const]
    change moment Q u 2 - 1 = 0
    rw [hu, sub_self]
  obtain ⟨vp, vm, x, hp, hm, hsplit⟩ := E.spans z hz
  have hproj : projectEigenvectors Q e z = x := by
    rw [hsplit]
    exact E.project_spanning_components hrev vp vm x hp hm
  have hzero (v : I → ℝ) (a : ℝ) (ha : a = ρ ∨ a = -ρ)
      (hv : channelOperator W v = fun i => a*v i) : innerQ Q v z = 0 := by
    have ha₁ : a ≠ 1 := by rcases ha with rfl | rfl <;> linarith [hρ.1, hρ.2]
    rw [innerQ_symm]
    simp only [z, innerQ, sub_mul, one_mul, mean_sub, eigen_centered Q W hrev ha₁ hv, sub_zero]
    exact horth a v ha hv
  have he : innerQ Q vp vm = 0 :=
    eigen_orthogonal Q W hrev (by linarith [hρ.1]) hp hm
  have hes (a : ℝ) (v : I → ℝ) (ha : a = ρ ∨ a = -ρ)
      (hv : channelOperator W v = fun i => a*v i) : innerQ Q v (expandEigenvectors e x) = 0 := by
    rw [innerQ_expand_right]
    apply Finset.sum_eq_zero
    intro j _
    have hne : a ≠ lam j := by
      rcases ha with rfl | rfl <;> have hj := abs_lt.mp (E.secondary j) <;> linarith
    rw [projectEigenvectors, eigen_orthogonal Q W hrev hne hv (E.eigen j), mul_zero]
  have hadd (v l r : I → ℝ) :
      innerQ Q v (fun i => l i+r i) = innerQ Q v l + innerQ Q v r := by
    rw [innerQ_symm Q v, innerQ_add_left, innerQ_symm Q l v, innerQ_symm Q r v]
  have hpp := hzero vp ρ (Or.inl rfl) hp
  have hmm := hzero vm (-ρ) (Or.inr rfl) hm
  have hsplit' : z = (fun i => vp i + vm i + expandEigenvectors e x i) := hsplit
  rw [hsplit', hadd, hadd, he, hes _ _ (Or.inl rfl) hp, add_zero, add_zero] at hpp
  have he' : innerQ Q vm vp = 0 := (innerQ_symm Q vm vp).trans he
  rw [hsplit', hadd, hadd, he', hes _ _ (Or.inr rfl) hm, zero_add, add_zero] at hmm
  have hzero_of_norm (v : I → ℝ) (hv : innerQ Q v v = 0) (i : I) : v i = 0 := by
    by_contra! hv₀
    have hlt : 0 < innerQ Q v v := by
      unfold innerQ mean
      exact Finset.sum_pos' (fun j _ => mul_nonneg (Q.nonneg j) (mul_self_nonneg _))
        ⟨i, Finset.mem_univ i, mul_pos (hpos i) (mul_self_pos.mpr hv₀)⟩
    linarith
  rw [hproj, hsplit]
  funext i
  rw [hzero_of_norm vp hpp, hzero_of_norm vm hmm, zero_add, zero_add]
  rfl

/-- Drop the two maximal eigenspaces from the quadratic loss, for every
centered second-order direction. -/
theorem SecondaryEigenbasis.variance_gap {Q : ProbDist I} {W : DMC I I} {ρ : ℝ}
    {e : J → I → ℝ} {lam : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hrev : DetailedBalance Q W) (w : I → ℝ) (hw : mean Q w = 0) :
    varianceGap Q W ρ w =
      ∑ j, (lam j^2-ρ^2)*(projectEigenvectors Q e w j)^2 := by
  obtain ⟨vp, vm, x, hp, hm, hsplit⟩ := E.spans w hw
  have hproj : projectEigenvectors Q e w = x := by
    rw [hsplit]
    exact E.project_spanning_components hrev vp vm x hp hm
  have hact :
      (fun i => channelOperator W (channelOperator W w) i - ρ^2*w i) =
        expandEigenvectors e (fun j => (lam j^2-ρ^2)*x j) := by
    have hs' : w = (fun i => vp i + vm i + expandEigenvectors e x i) := hsplit
    rw [hs']
    simp only [channelOperator_add, channelOperator_smul, hp, hm, E.channel_expand]
    funext i
    simp only [expandEigenvectors, sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ j, ρ^2*x j*e j i) = ρ^2 * ∑ j, x j*e j i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    rw [show (∑ j, lam j^2*x j*e j i) = ∑ j, lam j*(lam j*x j)*e j i by
      exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
  calc
    varianceGap Q W ρ w =
        innerQ Q (channelOperator W w) (channelOperator W w) - ρ^2 * innerQ Q w w := by
      simp only [varianceGap, moment, innerQ, pow_two]
    _ = innerQ Q w (fun i => channelOperator W (channelOperator W w) i - ρ^2*w i) := by
      rw [innerQ_sub_right, innerQ_const_mul_right]
      rw [innerQ_channel Q W hrev w (channelOperator W w)]
    _ = _ := by
      rw [hact, innerQ_expand_right, hproj]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Express the cubic moments involving the quadratic direction in the same
coordinates. The square expansion is the one stipulated in the paper. -/
theorem SecondaryEigenbasis.mixed_moments {Q : ProbDist I} {W : DMC I I} {ρ : ℝ}
    {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (hrev : DetailedBalance Q W) (u w : I → ℝ) (hw : mean Q w = 0)
    (hc : (fun i => u i^2-1) = expandEigenvectors e c) :
    mixedMoment Q u w = ∑ j, c j*projectEigenvectors Q e w j ∧
    mixedMoment Q u (channelOperator W w) =
      ∑ j, lam j*c j*projectEigenvectors Q e w j := by
  have h₁ : ∀ f, mean Q f = 0 →
      mixedMoment Q u f = innerQ Q (expandEigenvectors e c) f := by
    intro f hf
    rw [← hc]
    simp only [innerQ, mixedMoment, sub_mul, mean_sub, one_mul, hf, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [h₁ w hw, innerQ_symm, innerQ_expand_right]
  · rw [h₁ _ (by rwa [mean_channel Q W hrev]), innerQ_channel Q W hrev, E.channel_expand,
      innerQ_symm, innerQ_expand_right]

/-- Parseval for the specified expansion of the centered square. -/
theorem SecondaryEigenbasis.square_parseval {Q : ProbDist I} {W : DMC I I} {ρ : ℝ}
    {e : J → I → ℝ} {lam c : J → ℝ} (E : SecondaryEigenbasis Q W ρ e lam)
    (u : I → ℝ) (hu : moment Q u 2 = 1)
    (hc : (fun i => u i^2-1) = expandEigenvectors e c) :
    ∑ j, (c j)^2 = moment Q u 4-1 := by
  have h := innerQ_expand_right Q e c (expandEigenvectors e c)
  rw [E.project_expand] at h
  simp only [← pow_two] at h
  rw [← hc] at h
  have hf : (fun i => (u i^2-1)*(u i^2-1)) = (fun i => u i^4-2*u i^2+1) := by
    funext i
    ring
  rw [innerQ, hf, mean_add, mean_sub, mean_const_mul, mean_const, ← moment, ← moment, hu] at h
  linarith

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
