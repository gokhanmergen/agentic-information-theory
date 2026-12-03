import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.WeightedExpansion

open InfoTheory Asymptotics Filter Set
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation

open InfoTheory.Problems.SdpiKlVsChisqEquality

noncomputable section

variable {I : Type*} [Fintype I]

/-- Detailed balance for the row convention used in the manuscript. -/
def DetailedBalance (Q : ProbDist I) (W : DMC I I) : Prop :=
  ∀ i j, Q.pmf i * W.trans i j = Q.pmf j * W.trans j i

theorem mean_channel (Q : ProbDist I) (W : DMC I I) (h : DetailedBalance Q W) (f : I → ℝ) :
    mean Q (channelOperator W f) = mean Q f := expectation_channel Q W h f

theorem innerQ_channel (Q : ProbDist I) (W : DMC I I) (h : DetailedBalance Q W)
    (f g : I → ℝ) :
    innerQ Q f (channelOperator W g) = innerQ Q (channelOperator W f) g :=
  channel_self_adj Q W h f g

theorem channelOperator_add (W : DMC I I) (f g : I → ℝ) :
    channelOperator W (fun i => f i + g i) = fun i => channelOperator W f i + channelOperator W g i := by
  funext i
  simp [channelOperator, mul_add, Finset.sum_add_distrib]

theorem channelOperator_smul (W : DMC I I) (a : ℝ) (f : I → ℝ) :
    channelOperator W (fun i => a*f i) = fun i => a*channelOperator W f i := by
  funext i
  unfold channelOperator
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem channelOperator_sum {J : Type*} [Fintype J] (W : DMC I I) (f : J → I → ℝ) :
    channelOperator W (fun i => ∑ j, f j i) = fun i => ∑ j, channelOperator W (f j) i := by
  funext i
  simp only [channelOperator, Finset.mul_sum]
  exact Finset.sum_comm

theorem channelOperator_one (W : DMC I I) :
    channelOperator W (fun _ => 1) = fun _ => 1 := by
  funext i
  simp [channelOperator, W.sum_one]

theorem channelOperator_tilt (W : DMC I I) (u w : I → ℝ) (t : ℝ) :
    channelOperator W (likelihoodTilt u w t) =
      likelihoodTilt (channelOperator W u) (channelOperator W w) t := by
  change channelOperator W (fun i => 1+(t*u i+t^2*w i)) =
    fun i => 1+(t*channelOperator W u i+t^2*channelOperator W w i)
  rw [channelOperator_add, channelOperator_one, channelOperator_add, channelOperator_smul,
    channelOperator_smul]

theorem innerQ_const_mul_left (Q : ProbDist I) (a : ℝ) (f g : I → ℝ) :
    innerQ Q (fun i => a*f i) g = a*innerQ Q f g := by
  unfold innerQ
  simp only [mul_assoc, mean_const_mul]

theorem innerQ_const_mul_right (Q : ProbDist I) (a : ℝ) (f g : I → ℝ) :
    innerQ Q f (fun i => a*g i) = a*innerQ Q f g := by
  unfold innerQ
  simp only [mul_left_comm, mean_const_mul]

theorem moment_const_mul (Q : ProbDist I) (a : ℝ) (f : I → ℝ) (n : ℕ) :
    moment Q (fun i => a*f i) n = a^n * moment Q f n := by
  simp only [moment, mul_pow, mean_const_mul]

theorem mixedMoment_const_mul_left (Q : ProbDist I) (a : ℝ) (f g : I → ℝ) :
    mixedMoment Q (fun i => a*f i) g = a^2*mixedMoment Q f g := by
  simp only [mixedMoment, mul_pow, mul_assoc, mean_const_mul]

theorem innerQ_channel_eigen (Q : ProbDist I) (W : DMC I I) (h : DetailedBalance Q W)
    (u w : I → ℝ) (a : ℝ) (hu : channelOperator W u = fun i => a*u i) :
    innerQ Q (channelOperator W u) (channelOperator W w) = a^2 * innerQ Q u w := by
  rw [innerQ_channel Q W h]
  have h₂ : channelOperator W (channelOperator W u) = fun i => a*(a*u i) := by
    conv_lhs => rw [hu, channelOperator_smul, hu]
  rw [h₂, show (fun i => a*(a*u i)) = (fun i => a^2*u i) from by funext i; ring,
    innerQ_const_mul_left]

/-- The actual KL difference in nats for positive normalized tilts near zero. -/
def reversibleKLGap (Q : ProbDist I) (W : DMC I I) (ρ : ℝ) (u w : I → ℝ) (t : ℝ) : ℝ :=
  centeredKL Q (channelOperator W u) (channelOperator W w) t - ρ^2*centeredKL Q u w t

/-- The normalized hypercontractive log-norm gap at (q=1+s). -/
def reversibleHCGap (Q : ProbDist I) (W : DMC I I) (ρ s : ℝ) (u w : I → ℝ) (t : ℝ) : ℝ :=
  (weightedLogNorm Q (1+s) (channelOperator W (likelihoodTilt u w t)) -
    weightedLogNorm Q (1+ρ^2*s) (likelihoodTilt u w t))/s

def varianceGap (Q : ProbDist I) (W : DMC I I) (ρ : ℝ) (w : I → ℝ) : ℝ :=
  moment Q (channelOperator W w) 2 - ρ^2 * moment Q w 2

def klFourthLocal (Q : ProbDist I) (W : DMC I I) (ρ : ℝ) (u w : I → ℝ) : ℝ :=
  varianceGap Q W ρ w/2 +
    ρ^2/2*(mixedMoment Q u w-mixedMoment Q u (channelOperator W w)) -
    ρ^2*(1-ρ^2)/12*moment Q u 4

def hcFourthLocal (Q : ProbDist I) (W : DMC I I) (ρ s : ℝ) (u w : I → ℝ) : ℝ :=
  varianceGap Q W ρ w/2 +
    ρ^2/2*((s-1)*mixedMoment Q u (channelOperator W w)-(ρ^2*s-1)*mixedMoment Q u w) +
    ρ^2*(1-ρ^2)/24*(ρ^2*s^2*(moment Q u 4-3)-2*moment Q u 4)

/-- Exact fourth-order KL difference along an eigenvector and an arbitrary second
direction. It permits components of that direction inside the maximal eigenspaces. -/
theorem reversibleKLGap_fourth (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    (ρ a : ℝ) (ha : a^2 = ρ^2) (u w : I → ℝ)
    (hu : channelOperator W u = fun i => a*u i) (hu₃ : moment Q u 3 = 0) :
    (fun t => reversibleKLGap Q W ρ u w t - klFourthLocal Q W ρ u w*t^4)
      =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
  have h := (centeredKL_fourth_expansion Q (channelOperator W u) (channelOperator W w)).sub
    ((centeredKL_fourth_expansion Q u w).const_mul_left (ρ^2))
  convert h using 1
  funext t
  have hcross := innerQ_channel_eigen Q W hrev u w a hu
  simp only [Pi.sub_apply, reversibleKLGap, klFourthLocal, varianceGap, quarticPolynomial, hcross]
  have hm₂ : moment Q (channelOperator W u) 2 = a^2*moment Q u 2 := by rw [hu, moment_const_mul]
  have hm₃ : moment Q (channelOperator W u) 3 = 0 := by rw [hu, moment_const_mul, hu₃, mul_zero]
  have hm₄ : moment Q (channelOperator W u) 4 = ρ^4*moment Q u 4 := by
    rw [hu, moment_const_mul, show a^4 = ρ^4 by nlinarith only [congrArg (fun x : ℝ => x^2) ha]]
  have hmix := mixedMoment_const_mul_left Q a u (channelOperator W w)
  rw [← hu] at hmix
  rw [hm₂, hm₃, hm₄, hmix, hu₃, ha]
  ring

/-- Exact fourth-order hypercontractive difference along the same curve. -/
theorem reversibleHCGap_fourth (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    (ρ a s : ℝ) (ha : a^2 = ρ^2) (hs : 0 < s) (u w : I → ℝ)
    (hu : channelOperator W u = fun i => a*u i) (hu₀ : mean Q u = 0) (hw₀ : mean Q w = 0)
    (hu₂ : moment Q u 2 = 1) (hu₃ : moment Q u 3 = 0) :
    (fun t => reversibleHCGap Q W ρ s u w t - hcFourthLocal Q W ρ s u w*t^4)
      =O[𝓝 (0 : ℝ)] (fun t => t^5) := by
  have hp : 0 < 1+ρ^2*s := by positivity
  have hq : 0 < 1+s := by positivity
  have hu' : mean Q (channelOperator W u) = 0 := by rw [mean_channel Q W hrev, hu₀]
  have hw' : mean Q (channelOperator W w) = 0 := by rw [mean_channel Q W hrev, hw₀]
  have h := ((weightedLogNorm_fourth_expansion Q (1+s) hq
    (channelOperator W u) (channelOperator W w) hu' hw').sub
    (weightedLogNorm_fourth_expansion Q (1+ρ^2*s) hp u w hu₀ hw₀)).const_mul_left s⁻¹
  convert h using 1
  funext t
  have hcross := innerQ_channel_eigen Q W hrev u w a hu
  have hm₂ : moment Q (channelOperator W u) 2 = a^2 := by rw [hu, moment_const_mul, hu₂, mul_one]
  have hm₃ : moment Q (channelOperator W u) 3 = 0 := by rw [hu, moment_const_mul, hu₃, mul_zero]
  have hm₄ : moment Q (channelOperator W u) 4 = ρ^4*moment Q u 4 := by
    rw [hu, moment_const_mul, show a^4 = ρ^4 by nlinarith only [congrArg (fun x : ℝ => x^2) ha]]
  have hmix := mixedMoment_const_mul_left Q a u (channelOperator W w)
  rw [← hu] at hmix
  simp only [Pi.sub_apply, reversibleHCGap, channelOperator_tilt, hcFourthLocal, varianceGap,
    quarticPolynomial, lpSecond, lpThird, lpFourth, hcross, hm₂, hm₃, hm₄, hmix, hu₂, hu₃, ha]
  field_simp [hs.ne']
  <;> ring

/-- The two-term tilt defines a probability distribution whenever its
coordinates are nonnegative and its directions have mean zero. -/
def tiltedDistribution (Q : ProbDist I) (u w : I → ℝ) (t : ℝ)
    (hu : mean Q u = 0) (hw : mean Q w = 0)
    (hp : ∀ i, 0 ≤ likelihoodTilt u w t i) : ProbDist I where
  pmf i := Q.pmf i * likelihoodTilt u w t i
  nonneg i := mul_nonneg (Q.nonneg i) (hp i)
  sum_one := by
    change mean Q (fun i => 1+(t*u i+t^2*w i)) = 1
    rw [mean_add, mean_const, mean_add, mean_const_mul, mean_const_mul, hu, hw]
    ring

private theorem tiltedDistribution_output (Q : ProbDist I) (W : DMC I I) (hrev : DetailedBalance Q W)
    (u w : I → ℝ) (t : ℝ) (hu : mean Q u = 0) (hw : mean Q w = 0)
    (hp : ∀ i, 0 ≤ likelihoodTilt u w t i) (j : I) :
    (W.joint (tiltedDistribution Q u w t hu hw hp)).snd.pmf j =
      Q.pmf j * likelihoodTilt (channelOperator W u) (channelOperator W w) t j := by
  change (∑ i, (Q.pmf i * likelihoodTilt u w t i)*W.trans i j) = _
  rw [← channelOperator_tilt, channelOperator, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    calc (Q.pmf i * likelihoodTilt u w t i)*W.trans i j =
        (Q.pmf i * W.trans i j)*likelihoodTilt u w t i := by ring
      _ = Q.pmf j * (W.trans j i * likelihoodTilt u w t i) := by rw [hrev i j]; ring

/-- The analytic gap equals the KL excess in nats for the actual tilted
law and its output at every positive tilt. -/
theorem reversibleKLGap_eq_divergence (Q : ProbDist I) (W : DMC I I)
    (hpos : ∀ i, 0 < Q.pmf i) (hrev : DetailedBalance Q W) (ρ : ℝ)
    (u w : I → ℝ) (t : ℝ) (hu : mean Q u = 0) (hw : mean Q w = 0)
    (ht : ∀ i, 0 < likelihoodTilt u w t i)
    (hs : ∀ i, 0 < likelihoodTilt (channelOperator W u) (channelOperator W w) t i) :
    let P := tiltedDistribution Q u w t hu hw (fun i => (ht i).le)
    reversibleKLGap Q W ρ u w t =
      Real.log 2 * klDivergence (W.joint P).snd Q - ρ^2 * (Real.log 2 * klDivergence P Q) := by
  let P := tiltedDistribution Q u w t hu hw (fun i => (ht i).le)
  change reversibleKLGap Q W ρ u w t =
    Real.log 2 * klDivergence (W.joint P).snd Q - ρ^2 * (Real.log 2 * klDivergence P Q)
  have he (f g : I → ℝ) (hf : mean Q f = 0) (hg : mean Q g = 0)
      (R : ProbDist I) (hR : ∀ i, R.pmf i = Q.pmf i * likelihoodTilt f g t i)
      (hposR : ∀ i, 0 < likelihoodTilt f g t i) :
      centeredKL Q f g t = Real.log 2 * klDivergence R Q := by
    let z : I → ℝ := fun i => quadraticTilt (f i) (g i) t
    have hz : ∑ i, Q.pmf i * z i = 0 := by
      change mean Q z = 0
      simp only [z, quadraticTilt, mean_add, mean_const_mul, hf, hg, mul_zero, add_zero]
    simpa only [klCurve, centeredKL, z, mean, one_mul] using
      klCurve_eq_klDivergence hpos (u := z) (t := 1)
        (by simpa only [one_mul, z, likelihoodTilt] using hposR)
        (by simpa only [one_mul, z, likelihoodTilt] using hR) hz
  rw [reversibleKLGap, he _ _ hu hw P (fun _ => rfl) ht,
    he _ _ (by rwa [mean_channel Q W hrev]) (by rwa [mean_channel Q W hrev])
      (W.joint P).snd (tiltedDistribution_output Q W hrev u w t hu hw _) hs]
/-- The KL gap is eventually nonpositive under the stated KL contraction
constant, using the actual probability laws of the tilt and its output. -/
theorem reversibleKLGap_eventually_nonpos (Q : ProbDist I) (W : DMC I I)
    (hpos : ∀ i, 0 < Q.pmf i) (hrev : DetailedBalance Q W) {ρ : ℝ}
    (hkl : sdpiKLAt Q W = ρ^2) (u w : I → ℝ) (hu : mean Q u = 0) (hw : mean Q w = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, reversibleKLGap Q W ρ u w t ≤ 0 := by
  filter_upwards [likelihoodTilt_eventually_pos u w,
    likelihoodTilt_eventually_pos (channelOperator W u) (channelOperator W w)] with t ht hs
  let P := tiltedDistribution Q u w t hu hw (fun i => (ht i).le)
  have hsQ (i : I) : (W.joint Q).snd.pmf i = Q.pmf i := by
    change (∑ j, Q.pmf j * W.trans j i) = Q.pmf i
    calc (∑ j, Q.pmf j * W.trans j i) = ∑ j, Q.pmf i * W.trans i j :=
      Finset.sum_congr rfl (fun j _ => hrev j i)
    _ = _ := by rw [← Finset.mul_sum, W.sum_one, mul_one]
  have hQE : (W.joint Q).snd = Q := by
    generalize (W.joint Q).snd = A at hsQ ⊢
    have he : A.pmf = Q.pmf := funext hsQ
    cases A
    cases Q
    cases he
    rfl
  have hh := kl_contraction_of_sdpi_eq hkl hpos P
  rw [hQE] at hh
  rw [reversibleKLGap_eq_divergence Q W hpos hrev ρ u w t hu hw ht hs]
  have h := mul_le_mul_of_nonneg_left hh (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith only [h, show Real.log 2 * (ρ^2 * klDivergence P Q) =
    ρ^2 * (Real.log 2 * klDivergence P Q) by ring]

end

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation
