import InfoTheory.PaperProofs.GaussianMacFeedbackCornerSupport.CornerAlgebra

/-! Continuity of the effective-power parametrization, including zero base power
for the first sender. -/

open Set Topology

namespace InfoTheory.PaperProofs.GaussianMacFeedbackCorner

noncomputable section

private def powerMap (bg : ℝ × ℝ) : ℝ × ℝ :=
  (power₁ bg.1 bg.2, power₂ bg.1 bg.2)

private def quadrant : Set (ℝ × ℝ) := Ici 1 ×ˢ Ici 1

private theorem powerMap_continuousOn : ContinuousOn powerMap quadrant := by
  have h₁ (x : ℝ × ℝ) (hx : x ∈ quadrant) : x.1+x.2 ≠ 0 := by
    obtain ⟨hB,hG⟩ := hx
    change 1 ≤ x.1 at hB
    change 1 ≤ x.2 at hG
    linarith
  have h₂ (x : ℝ × ℝ) (hx : x ∈ quadrant) : 4*x.2 ≠ 0 := by
    have hG : 1 ≤ x.2 := hx.2
    linarith
  unfold powerMap power₁ power₂ scale secondFactor
  fun_prop (disch := first | apply h₁ <;> assumption | apply h₂ <;> assumption)

private theorem power₁_one (G : ℝ) : power₁ 1 G = 0 := by simp [power₁]

private theorem power₂_one (B : ℝ) : power₂ B 1 = 0 := by simp [power₂, secondFactor]

private theorem powerMap_injOn : InjOn powerMap quadrant := by
  rintro ⟨B,G⟩ ⟨hB,hG⟩ ⟨b,g⟩ ⟨hb,hg⟩ he
  change 1 ≤ B at hB
  change 1 ≤ G at hG
  change 1 ≤ b at hb
  change 1 ≤ g at hg
  have e₁ : power₁ B G = power₁ b g := congrArg Prod.fst he
  have e₂ : power₂ B G = power₂ b g := congrArg Prod.snd he
  rcases hB.eq_or_lt with rfl | hB
  · have eb : b = 1 := by
      by_contra h
      have hp := power₁_pos (lt_of_le_of_ne hb (Ne.symm h)) hg
      rw [← e₁, power₁_one] at hp
      exact (lt_irrefl _ hp)
    subst b
    have hs : StrictMonoOn (fun x => power₂ 1 x) (Ici 1) :=
      fun _ hx _ _ h => power₂_lt_right le_rfl hx h
    exact Prod.ext rfl (hs.injOn hG hg e₂)
  · rcases hG.eq_or_lt with rfl | hG
    · have eg : g = 1 := by
        by_contra h
        have hp := power₂_pos hb (lt_of_le_of_ne hg (Ne.symm h))
        rw [← e₂, power₂_one] at hp
        exact (lt_irrefl _ hp)
      subst g
      have hs : StrictMonoOn (fun x => power₁ x 1) (Ici 1) :=
        fun _ hx _ _ h => power₁_lt_left hx le_rfl h
      exact Prod.ext (hs.injOn hB.le hb e₁) rfl
    · have hb' : 1 < b := hb.lt_of_ne (by
        intro h
        rw [← h, power₁_one] at e₁
        exact (power₁_pos hB hG.le).ne' e₁)
      have hg' : 1 < g := hg.lt_of_ne (by
        intro h
        rw [← h, power₂_one] at e₂
        exact (power₂_pos hB.le hG).ne' e₂)
      exact power_map_bijective.injOn ⟨hB,hG⟩ ⟨hb',hg'⟩ he

private theorem powerMap_bounds {x : ℝ × ℝ} (hx : x ∈ quadrant) :
    x.1-1 ≤ power₁ x.1 x.2 ∧ x.2-1 ≤ power₂ x.1 x.2 := by
  have hB : 1 ≤ x.1 := hx.1
  have hG : 1 ≤ x.2 := hx.2
  have hs := scale_ge_one hB hG
  have hs' : 1 ≤ scale x.1 x.2 ^ 2 := one_le_pow₀ hs
  have hB' : x.1-1 ≤ x.1^2-1 := by nlinarith [sq_nonneg (x.1-1)]
  have hG' := secondFactor_ge_sub hG
  exact ⟨hB'.trans (le_mul_of_one_le_right (by linarith) hs'),
    hG'.trans (le_mul_of_one_le_right (by linarith) hs')⟩

private theorem continuousOn_lambdaL : ContinuousOn (fun x : ℝ × ℝ => lambdaL x.1 x.2) quadrant := by
  let f (x : ℝ × ℝ) := (x.1^2-1)*(x.2+1)*(1+x.1*x.2)
  let g (x : ℝ × ℝ) := 2*x.2*(x.1^2-1)*F₁ x.1 x.2
  let d (x : ℝ × ℝ) := 2*(1+x.1*x.2)^2+f x+f x+g x
  have hn (x : ℝ × ℝ) : weight (rayL x.1 x.2) 1 = f x + g x := by
    rw [weight_second]
    change f x + 0 + g x = _
    ring
  have hd (x : ℝ × ℝ) : weight (rayL x.1 x.2) 0 = d x := by
    rw [weight_first]
    rfl
  have hpos (x : ℝ × ℝ) (hx : x ∈ quadrant) : d x ≠ 0 := by
    have hB : 1 ≤ x.1 := hx.1
    have hG : 1 ≤ x.2 := hx.2
    rcases hB.eq_or_lt with hB | hB
    · simp [d, f, g, ← hB]
      positivity
    rcases hG.eq_or_lt with hG | hG
    · have hf : 0 ≤ x.1^2-1 := by nlinarith
      have hF : F₁ x.1 1 = x.1^2-1 := by unfold F₁; ring
      simp only [d, f, g, ← hG, mul_one, hF]
      positivity
    rw [← hd]
    exact (weight_first_L_pos hB hG).ne'
  have hfc : Continuous f := by unfold f; fun_prop
  have hgc : Continuous g := by unfold g F₁; fun_prop
  have hdc : Continuous d := by unfold d; fun_prop
  have he : (fun x : ℝ × ℝ => lambdaL x.1 x.2) = fun x => (f x+g x)/d x := by
    funext x
    simp only [lambdaL, direction, hn, hd]
  rw [he]
  exact (hfc.add hgc).continuousOn.div hdc.continuousOn hpos

private theorem powerMap_split_endpoint {p : ℝ} (hp : 0 < p) :
    ∃ x ∈ quadrant, powerMap x = (0,p) := by
  let f := secondFactor
  have hf : ContinuousOn f (Icc 1 (1+p)) := by
    unfold f secondFactor
    fun_prop (disch := exact fun y hy => (show 4*y ≠ 0 by linarith [hy.1]))
  have h : p ∈ Icc (f 1) (f (1+p)) := by
    constructor
    · simpa [f, secondFactor] using hp.le
    · have hh := secondFactor_ge_sub (show 1 ≤ 1+p by linarith)
      dsimp [f]
      linarith
  obtain ⟨G,hG,hpG⟩ := intermediate_value_Icc (show 1 ≤ 1+p by linarith) hf h
  have hs : scale 1 G = 1 := by
    unfold scale
    rw [one_mul, div_self (by linarith [hG.1] : 1+G ≠ 0)]
  refine ⟨(1,G), ⟨(show (1 : ℝ) ≤ 1 from le_rfl),hG.1⟩, ?_⟩
  exact Prod.ext (power₁_one G) (by simpa [powerMap, power₂, hs, f] using hpG)

/-- The split-power equations have a continuous solution on the closed split interval. -/
theorem continuous_split_parameters {P N : ℝ} (hP : 0 < P) (hN : 0 < N) :
    ∃ bg : ℝ → ℝ × ℝ, ContinuousOn bg (Icc 0 P) ∧
      ContinuousOn (fun q => lambdaL (bg q).1 (bg q).2) (Icc 0 P) ∧
      (∀ q ∈ Icc 0 P, 1 ≤ (bg q).1 ∧ 1 ≤ (bg q).2 ∧
        power₁ (bg q).1 (bg q).2 = (P-q)/(N+q) ∧ power₂ (bg q).1 (bg q).2 = P/(N+q)) ∧
      (∀ q ∈ Ico 0 P, 1 < (bg q).1 ∧ 1 < (bg q).2) ∧
      lambdaL (bg P).1 (bg P).2 = 0 := by
  let p (q : ℝ) := ((P-q)/(N+q), P/(N+q))
  let S := Icc (1 : ℝ) (1+P/N) ×ˢ Icc (1 : ℝ) (1+P/N)
  have hS : S ⊆ quadrant := fun _ hx => ⟨hx.1.1,hx.2.1⟩
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hc
  have hex (q : ℝ) (hq : q ∈ Icc 0 P) : ∃ x : S, powerMap x = p q := by
    have hNq : 0 < N+q := add_pos_of_pos_of_nonneg hN hq.1
    have hex' : ∃ x ∈ quadrant, powerMap x = p q := by
      rcases hq.2.eq_or_lt with rfl | hq'
      · simpa [p] using powerMap_split_endpoint (div_pos hP hNq)
      · obtain ⟨x,⟨h₁,h₂,h₃,h₄⟩,_⟩ :=
          existsUnique_powers (div_pos (sub_pos.mpr hq') hNq) (div_pos hP hNq)
        exact ⟨x,⟨h₁.le,h₂.le⟩,Prod.ext h₃ h₄⟩
    obtain ⟨x,hx,he⟩ := hex'
    have hb := powerMap_bounds hx
    have h₂ : P/(N+q) ≤ P/N :=
      div_le_div_of_nonneg_left hP.le hN (le_add_of_nonneg_right hq.1)
    have h₁ : (P-q)/(N+q) ≤ P/(N+q) :=
      div_le_div_of_nonneg_right (sub_le_self _ hq.1) hNq.le
    have ex₁ := congrArg Prod.fst he
    have ex₂ := congrArg Prod.snd he
    change power₁ x.1 x.2 = (P-q)/(N+q) at ex₁
    change power₂ x.1 x.2 = P/(N+q) at ex₂
    exact ⟨⟨x,⟨⟨hx.1, by linarith [hb.1]⟩,⟨hx.2, by linarith [hb.2]⟩⟩⟩,he⟩
  let F (x : S) := powerMap x
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp (powerMap_continuousOn.mono hS)
  have hinj : Function.Injective F := fun x y h => Subtype.ext (powerMap_injOn (hS x.2) (hS y.2) h)
  let b (q : Icc 0 P) : S := (hex q q.2).choose
  have hb (q : Icc 0 P) : F (b q) = p q := (hex q q.2).choose_spec
  have hp : ContinuousOn p (Icc 0 P) := by
    have h (q : ℝ) (hq : q ∈ Icc 0 P) : N+q ≠ 0 :=
      (add_pos_of_pos_of_nonneg hN hq.1).ne'
    unfold p
    fun_prop (disch := exact h _ ‹_›)
  have hcb : Continuous b := (hF.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr (by
    have hp' : Continuous (fun q : Icc 0 P => p q) :=
      continuousOn_iff_continuous_domRestrict.mp hp
    simpa only [Function.comp_def, hb] using hp')
  let bg (q : ℝ) : ℝ × ℝ := if h : q ∈ Icc 0 P then (b ⟨q,h⟩ : ℝ × ℝ) else (1,1)
  have eb (q : ℝ) (hq : q ∈ Icc 0 P) : bg q = (b ⟨q,hq⟩ : ℝ × ℝ) := dite_eq_left hq
  have hbg : ContinuousOn bg (Icc 0 P) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun q : Icc 0 P => bg q)
    simp_rw [eb _ (Subtype.property _)]
    exact continuous_subtype_val.comp hcb
  have hmap (q : ℝ) (hq : q ∈ Icc 0 P) : bg q ∈ quadrant := by
    rw [eb q hq]
    exact hS (b ⟨q,hq⟩).2
  have he (q : ℝ) (hq : q ∈ Icc 0 P) : powerMap (bg q) = p q := by
    rw [eb q hq]
    exact hb ⟨q,hq⟩
  refine ⟨bg,hbg,continuousOn_lambdaL.comp hbg hmap,?_,?_,?_⟩
  · intro q hq
    exact ⟨(hmap q hq).1,(hmap q hq).2,congrArg Prod.fst (he q hq),congrArg Prod.snd (he q hq)⟩
  · intro q hq
    have hq' : q ∈ Icc 0 P := ⟨hq.1,hq.2.le⟩
    have e₁ : power₁ (bg q).1 (bg q).2 = (P-q)/(N+q) := congrArg Prod.fst (he q hq')
    have e₂ : power₂ (bg q).1 (bg q).2 = P/(N+q) := congrArg Prod.snd (he q hq')
    have hqN : 0 < N+q := add_pos_of_pos_of_nonneg hN hq.1
    refine ⟨(hmap q hq').1.lt_of_ne ?_,(hmap q hq').2.lt_of_ne ?_⟩
    · intro h
      rw [← h,power₁_one] at e₁
      exact (div_pos (sub_pos.mpr hq.2) hqN).ne' e₁.symm
    · intro h
      rw [← h,power₂_one] at e₂
      exact (div_pos hP hqN).ne' e₂.symm
  · have hq : P ∈ Icc 0 P := ⟨hP.le,le_rfl⟩
    have e₁ : power₁ (bg P).1 (bg P).2 = 0 := by
      simpa [p, powerMap] using congrArg Prod.fst (he P hq)
    have hB : (bg P).1 = 1 := by
      by_contra h
      exact (power₁_pos ((hmap P hq).1.lt_of_ne (Ne.symm h)) (hmap P hq).2).ne' e₁
    rw [hB]
    unfold lambdaL direction
    rw [weight_second]
    simp [rayL]

end

end InfoTheory.PaperProofs.GaussianMacFeedbackCorner
