import InfoTheory.PaperProofs.CubicFeiSharpSupport.CubicFaces
import InfoTheory.PaperProofs.CubicFeiSharpSupport.SwitchEntropy

open InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.CubicFeiSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A component contributes no stability penalty exactly when it is an
internal cubic on three low-influence coordinates. -/
def GoodComponent (F : Cube ι → Bit) (C : Component F) : Prop :=
  Fintype.card (Members F C) = 3 ∧ ¬NoInternalCubic F C

noncomputable def badCount (F : Cube ι → Bit) : ℕ := by
  classical
  exact ∑ C : Component F, if GoodComponent F C then 0 else Fintype.card (Members F C)

private lemma entropy_map_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist X) (e : X ≃ Y) : shannonEntropy (P.map e) = shannonEntropy P := by
  have h : P.map e = reindex e P := by
    classical
    apply probDist_eq_of_pmf
    intro y
    change (∑ x, if e x = y then P.pmf x else 0) = P.pmf (e.symm y)
    rw [← e.symm.sum_comp]
    simp
  rw [h,entropy_reindex]

private lemma singleton_component_charge {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    {C : Component F} (hCard : Fintype.card (Members F C) = 1) :
    (1-blend)*shannonEntropy (faceMixture F C) +
        blend*avg (fun y => spectralEntropy (facePhase F C y)) ≤ quarterCost-1/200 := by
  classical
  have hPos := nonempty_members F C
  let v : Members F C := Classical.choice hPos
  have hSub : Subsingleton (Members F C) :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let e : Cube (Members F C) ≃ Bit := {
    toFun := fun x => x v
    invFun := fun b _ => b
    left_inv := fun x => funext fun j => congrArg x (Subsingleton.elim v j)
    right_inv := fun _ => rfl }
  have hp : ((faceMixture F C).map e).pmf 1 = 1/4 := by
    rw [← low_marginal_component hF C, map_comp, ← map_fst, map_comp, map_reindex]
    exact (spectrum_coordinate_mass F v.val.val).trans v.val.property
  have he : shannonEntropy (faceMixture F C) = binaryEntropy (1/4) := by
    rw [← entropy_map_equiv (faceMixture F C) e,binaryEntropy_bit_dist,hp]
  rw [he]
  have h (y : Cube (HighOutsideLow F)) : spectralEntropy (facePhase F C y) = 0 :=
    one_bit_entropy (facePhase F C y) hCard
  simp_rw [h,avg_const,mul_zero,add_zero]
  exact singleton_slack

open scoped Classical in
private lemma component_charge {F : Cube ι → Bit} (hF : DegreeLE 3 F)
    (C : Component F) :
    (1-blend)*shannonEntropy (faceMixture F C) +
        blend*avg (fun y => spectralEntropy (facePhase F C y)) ≤
      quarterCost*Fintype.card (Members F C) -
        ((if GoodComponent F C then 0 else Fintype.card (Members F C) : ℕ) : ℝ)/200 := by
  classical
  let s := Fintype.card (Members F C)
  change _ ≤ quarterCost*s - ((if GoodComponent F C then 0 else s : ℕ) : ℝ)/200
  by_cases hc : NoInternalCubic F C
  · rw [if_neg (fun h => h.2 hc)]
    have hs : 0 < s := @Fintype.card_pos _ _ (nonempty_members F C)
    by_cases h1 : s=1
    · simpa [h1] using singleton_component_charge hF h1
    · exact (switched_component_charge hF hc (by omega : 2 ≤ s)).trans_eq (by ring)
  obtain ⟨hs,hEnt,hMarg,_⟩ := cubic_component_spectrum hF hc
  change 3 ≤ s at hs
  simp_rw [hEnt,hMarg,avg_const]
  have he : (1-blend)*(3*quarterCost) + blend*(3*quarterCost) = 3*quarterCost := by ring
  rw [he]
  by_cases h3 : s=3
  · rw [if_pos ⟨h3,hc⟩,h3]
    push_cast
    ring_nf
    exact le_rfl
  · rw [if_neg (fun h => h3 h.1)]
    exact (large_cubic_slack (by omega : 4 ≤ s)).trans_eq (by ring)

open scoped Classical in
lemma component_card_sum (F : Cube ι → Bit) :
    (∑ C : Component F, Fintype.card (Members F C)) = Fintype.card (Low F) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (label F))

lemma influence_total_split {F : Cube ι → Bit} (hF : DegreeLE 3 F) :
    (∑ i, influence F i) = (Fintype.card (Low F) : ℝ)/4 +
      ∑ i : HighOutsideLow F, influence F i.val.val := by
  let p : ι → Prop := fun i => influence F i = 1/4
  rw [← (Equiv.sumCompl p).sum_comp (influence F),Fintype.sum_sum_type]
  change ((∑ i : Low F, influence F i.val) + ∑ i : OutsideLow F, influence F i.val) = _
  have hLow (i : Low F) : influence F i.val = 1/4 := i.property
  simp only [hLow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div]
  congr 1
  rw [← Finset.sum_subtype (F := (inferInstance : Fintype (HighOutsideLow F)))
    (Finset.univ.filter (fun i : OutsideLow F => 3/8 ≤ influence F i.val))
    (by simp) (fun i : OutsideLow F => influence F i.val)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have hh : ¬3/8 ≤ influence F i.val := by simpa using hi
  exact (influence_gap hF i.val).resolve_right (fun h => h.elim i.property hh)

/-- The quantitative deficit on Walsh phases, including unused coordinates
and the constant phases in dimension zero. -/
theorem spectral_deficit {F : Cube ι → Bit} (hF : DegreeLE 3 F) :
    (badCount F : ℝ)/200 + (1/100) * (∑ i : HighOutsideLow F, influence F i.val.val) ≤
      sharpConstant*(∑ i, influence F i) - spectralEntropy F := by
  classical
  have hComponents := Finset.sum_le_sum (s := (Finset.univ : Finset (Component F)))
    (fun C _ => component_charge hF C)
  have hHigh := Finset.sum_le_sum (s := (Finset.univ : Finset (HighOutsideLow F)))
    (fun i _ => high_entropy_charge i.property (by rw [influence_eq_density]; apply density_le_one))
  have hCount : (∑ C : Component F, (Fintype.card (Members F C) : ℝ)) = Fintype.card (Low F) := by
    rw [← Nat.cast_sum]
    apply congrArg (fun n : ℕ => (n:ℝ))
    exact component_card_sum F
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,hCount] at hComponents
  have hBad : (∑ C : Component F,
      ((if GoodComponent F C then 0 else Fintype.card (Members F C) : ℕ) : ℝ)) = badCount F := by
    unfold badCount
    push_cast
    rfl
  rw [hBad] at hComponents
  rw [← Finset.mul_sum] at hHigh
  have hEntropy := entropy_component_charge hF
  rw [influence_total_split hF]
  unfold quarterCost at hComponents
  have hUniv : @Finset.univ (Component F) (lowGraph F).instFintypeConnectedComponent =
      @Finset.univ (Component F) SetLike.instFintype := by ext C; simp
  rw [hUniv] at hComponents
  have hBound := hEntropy.trans (add_le_add hComponents hHigh)
  apply sub_nonneg.mp
  convert sub_nonneg.mpr hBound using 1 <;> ring

end InfoTheory.PaperProofs.CubicFeiSharp
