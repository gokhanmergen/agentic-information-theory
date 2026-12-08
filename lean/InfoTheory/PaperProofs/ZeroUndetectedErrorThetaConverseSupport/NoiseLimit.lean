import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.GraphNoise
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ActiveRows

/-! The one-sided noise-free limit for positive-degree regular graphs. -/

open scoped BigOperators Classical Topology
open Filter Set

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {V : Type*} [Fintype V] [Nonempty V]

private theorem inputUniform_thetaBody (W : DMC V V) :
    InThetaBody (compatGraph W) (fun _ => (Fintype.card V : ℝ)⁻¹) := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let u (x : V) (p : Supp W) : ℝ := if p.val.1 = x then 1 else 0
  have hu (x : V) : InThetaBody (compatGraph W) (u x) := by
    apply thetaBody_indicator
    intro p q h hp hq
    exact h.1 (hp.trans hq.symm)
  have hh := (thetaBody_convex (compatGraph W)).sum_mem (t := Finset.univ)
    (w := fun _ : V => (Fintype.card V : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr hN.le) (by simp [nsmul_eq_mul, hN.ne']) (fun x _ => hu x)
  have he : (∑ x, (Fintype.card V : ℝ)⁻¹ • u x) =
      (fun _ : Supp W => (Fintype.card V : ℝ)⁻¹) := by
    funext p
    simp [u, Finset.sum_apply, mul_ite]
  rwa [he] at hh

theorem graphTheta_lt_card (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d) :
    lovaszTheta G < Fintype.card V := by
  classical
  obtain ⟨u, hu, he, _⟩ := lovaszTheta_attained G
  let x := Classical.arbitrary V
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (hreg x ▸ hd : 0 < (Finset.univ.filter (G.Adj x)).card)
  have hxy := (Finset.mem_filter.mp hy).2
  have hne := G.ne_of_adj hxy
  let s : Finset V := {x, y}
  have hs : InThetaBody Gᶜ (fun i => if i ∈ s then 1 else 0) := by
    apply thetaBody_indicator
    intro p q h hp hq
    simp [s] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact h.1 rfl
    · exact h.2 hxy
    · exact h.2 (G.adj_symm hxy)
    · exact h.1 rfl
  have hup := thetaBody_dot_le_one hu hs
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hup
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_pair hne] at hup
  have hu' : (∑ v, u v) ≤ (∑ v, if v = y then 1 - u x else 1) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases h : v = y
    · subst v; simpa using (show u y ≤ 1 - u x by linarith)
    · simpa [h] using thetaBody_le_one hu v
  have hl : (∑ v, u v) < Fintype.card V := by
    have hxle := thetaBody_le_one hu x
    by_cases hx : 0 < u x
    · have hez (v : V) : (if v = y then 1 - u x else 1) = 1 - if v = y then u x else 0 := by
        by_cases h : v = y <;> simp [h]
      simp_rw [hez, Finset.sum_sub_distrib] at hu'
      have hh : (∑ v, u v) ≤ (Fintype.card V : ℝ) - u x := by simpa using hu'
      linarith
    · have hh : (∑ v, u v) ≤ ∑ v, if v = x then 0 else 1 := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases h : v = x
        · simpa [h] using le_of_not_gt hx
        · simpa [h] using thetaBody_le_one hu v
      have hez (v : V) : (if v = x then (0 : ℝ) else 1) = 1 - if v = x then 1 else 0 := by
        by_cases h : v = x <;> simp [h]
      simp_rw [hez, Finset.sum_sub_distrib] at hh
      have hh' : (∑ v, u v) ≤ (Fintype.card V : ℝ) - 1 := by simpa using hh
      linarith
  exact he ▸ hl

private theorem graphNoise_dual_lower_of_rows (G : SimpleGraph V) (W : DMC V V)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hd : ∀ x, 0 < (Finset.univ.filter (G.Adj x)).card)
    (hW : ∀ x y, W.trans x y =
      if x=y then 1-ε else if G.Adj x y then ε / ((Finset.univ.filter (G.Adj x)).card : ℝ) else 0)
    {u : V → ℝ} (hu : InThetaBody G u)
    (hu₀ : 0 < ∑ x, u x) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    log2 (∑ x, ((1-a) * u x)^(1-ε) * (a / Fintype.card V)^ε) ≤
      thetaCirc W := by
  classical
  let N : ℝ := Fintype.card V
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let d (x : V) : ℕ := (Finset.univ.filter (G.Adj x)).card
  have hd' (x : V) : (0 : ℝ) < d x := Nat.cast_pos.mpr (hd x)
  have hpW (x y : V) : 0 < W.trans x y ↔ x=y ∨ G.Adj x y := by
    rw [hW]
    change 0 < (if x=y then 1-ε else if G.Adj x y then ε / (d x : ℝ) else 0) ↔ _
    by_cases h : x=y <;> by_cases h' : G.Adj x y <;>
      simp [h,h',sub_pos.mpr hε₁,div_pos hε (hd' x)]
  let r (p : Supp W) := if p.val.1 = p.val.2 then u p.val.1 else 0
  have hr : InThetaBody (compatGraph W) r := by
    refine thetaBody_extend (G := G) (H := compatGraph W)
      (fun p : Supp W => p.val.1 = p.val.2) (fun p => p.val.1) ?_ hu
    intro p q h hp hq
    have hpq := (hpW _ _).mp h.2.1
    exact (hpq.resolve_left (fun h' => h.1 (h'.trans hq.symm))) |> fun he => hq.symm ▸ he
  let v : Supp W → ℝ := (1-a) • r + a • (fun _ => N⁻¹)
  have hv : InThetaBody (compatGraph W) v :=
    (thetaBody_convex _) hr (inputUniform_thetaBody W) (sub_nonneg.mpr ha₁.le) ha.le (by ring)
  have hrow (x : V) : ((1-a) * u x)^(1-ε) * (a/N)^ε ≤ rowGeom W v x := by
    let f (y : V) := if x = y then ((1-a) * u x)^(1-ε) else 1
    let g (y : V) := if G.Adj x y then (a/N)^(ε/d x) else 1
    have hf : (∏ y, f y) = ((1-a) * u x)^(1-ε) := by simp [f]
    have hg : (∏ y, g y) = (a/N)^ε := by
      unfold g
      rw [← Finset.prod_filter, Finset.prod_const, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : 0 ≤ a/N), div_mul_cancel₀ _ (hd' x).ne']
    rw [← hf, ← hg, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro y _
      refine mul_nonneg ?_ ?_
      · dsimp [f]
        split_ifs
        · exact Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr ha₁.le) (thetaBody_nonneg hu x)) _
        · exact zero_le_one
      · dsimp [g]
        split_ifs
        · exact Real.rpow_nonneg (div_pos ha hN).le _
        · exact zero_le_one
    · intro y _
      by_cases hy : x = y
      · subst y
        have hp : 0 < W.trans x x := (hpW _ _).mpr (Or.inl rfl)
        rw [supportWeight_of_pos _ hp]
        simp only [f, g, if_pos rfl, G.loopless.irrefl, if_false, mul_one]
        rw [show W.trans x x = 1 - ε by simp [hW]]
        apply Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr ha₁.le) (thetaBody_nonneg hu x)) _ (sub_nonneg.mpr hε₁.le)
        change _ ≤ (1-a) * r ⟨(x,x), hp⟩ + a * N⁻¹
        simp only [r, if_pos rfl]
        exact le_add_of_nonneg_right (by positivity)
      · by_cases hAdj : G.Adj x y
        · have hp : 0 < W.trans x y := (hpW _ _).mpr (Or.inr hAdj)
          rw [supportWeight_of_pos _ hp]
          have hval : v ⟨(x, y), hp⟩ = a / N := by
            change (1-a) * r ⟨(x, y), hp⟩ + a * N⁻¹ = _
            simp [r, hy, div_eq_mul_inv]
          rw [hval]
          simp [f, g, hW, hy, hAdj, d]
        · have hp : W.trans x y = 0 := by simp [hW, hy, hAdj]
          simp [f, g, hy, hAdj, hp]
  have hlow := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hrow x)
  obtain ⟨x, hx⟩ : ∃ x, 0 < u x := by
    by_contra! hn
    exact hu₀.not_ge (Finset.sum_nonpos fun x _ => hn x)
  have hpos : 0 < ∑ x, ((1-a) * u x)^(1-ε) * (a/N)^ε :=
    (mul_pos (Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha₁) hx) _)
      (Real.rpow_pos_of_pos (div_pos ha hN) _)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg
        (Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr ha₁.le) (thetaBody_nonneg hu i)) _)
        (Real.rpow_nonneg (div_pos ha hN).le _)) (Finset.mem_univ x))
  obtain ⟨z, hz, hm, he⟩ := thetaCircDual_attained W
  rw [thetaCirc_eq_thetaCircDual W, he]
  exact div_le_div_of_nonneg_right (Real.log_le_log hpos (hlow.trans (hm v hv)))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

theorem graphNoise_dual_lower (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) {u : V → ℝ} (hu : InThetaBody G u)
    (hu₀ : 0 < ∑ x, u x) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    log2 (∑ x, ((1-a) * u x)^(1-ε) * (a / Fintype.card V)^ε) ≤
      thetaCirc (graphNoise G d hreg hd ε hε hε₁) := by
  exact graphNoise_dual_lower_of_rows G _ hε hε₁ (fun x => by rw [hreg]; exact hd)
    (fun x y => by simp [graphNoise,hreg]) hu hu₀ ha ha₁

/-- The theta value on the open noise interval, extended by the claimed limiting
value off the interval for a total real-valued function. -/
noncomputable def graphNoiseTheta (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d) (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 then thetaCirc (graphNoise G d hreg hd ε h.1 h.2)
  else log2 (lovaszTheta G)

/-- On a positive-degree regular graph the noise-free limit is the logarithm
of the frozen Lovász theta number. -/
theorem graphNoiseTheta_tendsto_right (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d) :
    Tendsto (graphNoiseTheta G d hreg hd) (𝓝[>] 0) (𝓝 (log2 (lovaszTheta G))) := by
  let T := lovaszTheta G
  let N : ℝ := Fintype.card V
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hTN : T < N := graphTheta_lt_card G d hreg hd
  obtain ⟨s, hs, _, ht, _⟩ := lovaszTheta_constant G
  have hT : 0 < T := by
    change 0 < lovaszTheta G
    rw [ht]
    exact inv_pos.mpr hs
  have hsmall : 0 < 1 - T/N := sub_pos.mpr ((div_lt_one hN).mpr hTN)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨u, hu, huT, _⟩ := lovaszTheta_attained G
    have hc : ContinuousAt (fun a : ℝ => log2 ((1-a)*T)) 0 := by
      unfold log2
      refine (ContinuousAt.log (by fun_prop) ?_).div_const _
      simpa using hT.ne'
    have hchoose : ∀ᶠ a : ℝ in 𝓝[>] 0, b < log2 ((1-a)*T) :=
      nhdsWithin_le_nhds (hc.eventually (Ioi_mem_nhds (by simpa using hb)))
    obtain ⟨a, ha, ha₁, hba⟩ := (hpos.and (hlt1.and hchoose)).exists
    let S (ε : ℝ) := ∑ x, ((1-a)*u x)^(1-ε) * (a/N)^ε
    have h0 : S 0 = (1-a)*T := by simp [S, ← Finset.mul_sum, huT, T]
    have hS : ContinuousAt S 0 := by
      unfold S
      apply tendsto_finsetSum
      intro x _
      have hdg : ContinuousAt (fun ε : ℝ => ((1-a)*u x)^(1-ε)) 0 :=
        continuous_const.continuousAt.rpow (by fun_prop) (Or.inr (by norm_num))
      have hof : ContinuousAt (fun ε : ℝ => (a/N)^ε) 0 :=
        continuous_const.continuousAt.rpow continuous_id.continuousAt
          (Or.inl (div_pos ha hN).ne')
      exact (hdg.mul hof).tendsto
    have hlog : ContinuousAt (fun ε => log2 (S ε)) 0 :=
      (hS.log (by rw [h0]; exact (mul_pos (sub_pos.mpr ha₁) hT).ne')).div_const _
    have hbε : ∀ᶠ ε in 𝓝[>] 0, b < log2 (S ε) :=
      nhdsWithin_le_nhds (hlog.eventually (Ioi_mem_nhds (show b < log2 (S 0) by rw [h0]; exact hba)))
    have hupos : 0 < ∑ x, u x := by rw [huT]; exact hT
    filter_upwards [hpos, hlt1, hbε] with ε hε hε₁ hb'
    rw [graphNoiseTheta, dif_pos ⟨hε, hε₁⟩]
    exact hb'.trans_le (graphNoise_dual_lower G d hreg hd hε hε₁ hu hupos ha ha₁)
  · intro b hb
    have hsmall' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 - T/N :=
      nhdsWithin_le_nhds (Iio_mem_nhds hsmall)
    have hcont : ContinuousAt (fun ε : ℝ => (1-ε)*log2 T + ε*log2 ((N-T)/d)) 0 := by fun_prop
    have hb' : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (1-ε)*log2 T + ε*log2 ((N-T)/d) < b :=
      nhdsWithin_le_nhds (hcont.eventually (Iio_mem_nhds (by simpa using hb)))
    filter_upwards [hpos, hlt1, hsmall', hb'] with ε hε hε₁ he hlt
    rw [graphNoiseTheta, dif_pos ⟨hε,hε₁⟩]
    exact (graphNoise_thetaCirc_le_linear G d hreg hd ε hε hε₁ he.le).trans_lt hlt

/-- The symmetric graph-noise channel with vertex-dependent degree and no
isolated vertices. -/
noncomputable def canonicalGraphNoise (G : SimpleGraph V)
    (hd : ∀ x, 0 < (Finset.univ.filter (G.Adj x)).card)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) : DMC V V := by
  classical
  let d (x : V) := (Finset.univ.filter (G.Adj x)).card
  refine ⟨fun x y => if x=y then 1-ε else if G.Adj x y then ε / (d x : ℝ) else 0, ?_, ?_⟩
  · intro x y
    split_ifs <;> first | exact sub_nonneg.mpr hε₁.le |
      exact div_nonneg hε.le (Nat.cast_nonneg _) | rfl
  · intro x
    have he (y : V) :
        (if x=y then 1-ε else if G.Adj x y then ε / (d x : ℝ) else 0) =
        (if x=y then 1-ε else 0) + (if G.Adj x y then ε / (d x : ℝ) else 0) := by
      by_cases h : x=y
      · subst y; simp
      · simp [h]
    have hpos : (d x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hd x)).ne'
    simp_rw [he,Finset.sum_add_distrib]
    rw [show (∑ y : V, if x=y then 1-ε else 0) = 1-ε by simp]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hpos]
    ring

private theorem canonicalGraphNoise_upper (G : SimpleGraph V)
    (hd : ∀ x, 0 < (Finset.univ.filter (G.Adj x)).card)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    thetaCirc (canonicalGraphNoise G hd ε hε hε₁) ≤
      (1-ε)*log2 (lovaszTheta G) + ε*log2 (Fintype.card V : ℝ) := by
  classical
  let W := canonicalGraphNoise G hd ε hε hε₁
  let d (x : V) := (Finset.univ.filter (G.Adj x)).card
  let N : ℝ := Fintype.card V
  let T := lovaszTheta G
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd' (x : V) : (0 : ℝ) < d x := Nat.cast_pos.mpr (hd x)
  have hε' := sub_pos.mpr hε₁
  have hpW (x y : V) : 0 < W.trans x y ↔ x=y ∨ G.Adj x y := by
    change 0 < (if x=y then 1-ε else if G.Adj x y then ε / (d x : ℝ) else 0) ↔ _
    by_cases h : x=y <;> by_cases h' : G.Adj x y <;>
      simp [h,h',hε',div_pos hε (hd' x)]
  obtain ⟨t,ht,htG,hT, _⟩ := lovaszTheta_constant G
  have hTi : T⁻¹ = t := by change (lovaszTheta G)⁻¹ = t; rw [hT,inv_inv]
  have hTpos : 0 < T := by change 0 < lovaszTheta G; rw [hT]; exact inv_pos.mpr ht
  let w0 (p : Supp W) : ℝ := if p.val.1=p.val.2 then T⁻¹ else 0
  have hw0 : InThetaBody (compatGraph W)ᶜ w0 := by
    refine thetaBody_extend (G := Gᶜ) (H := (compatGraph W)ᶜ)
      (fun p : Supp W => p.val.1=p.val.2) (fun p => p.val.1) ?_
      (u := fun _ => T⁻¹) ?_
    · intro p q h hp hq
      have hpq : p.val.1 ≠ q.val.1 := by
        intro he
        exact h.1 (Subtype.ext (Prod.ext he (hp.symm.trans (he.trans hq))))
      refine ⟨hpq,fun had => h.2 ⟨hpq,?_,?_⟩⟩
      · exact (hpW _ _).mpr (Or.inr (hq ▸ had))
      · exact (hpW _ _).mpr (Or.inr (hp ▸ had.symm))
    · simpa [hTi] using htG
  let Q : ProbDist V := ⟨fun _ => N⁻¹,fun _ => inv_nonneg.mpr hN.le,
    by simp [nsmul_eq_mul, N,hN.ne']⟩
  have hu : InThetaBody (compatGraph W)ᶜ (fun _ => N⁻¹) := outputLaw_thetaBody W Q
  have hc := (thetaBody_convex _) hw0 hu hε'.le hε.le (by ring)
  let w (p : Supp W) := if p.val.1=p.val.2 then (1-ε)/T else ε/N
  have hwpos (p : Supp W) : 0 < w p := by unfold w; split_ifs; exact div_pos hε' hTpos; exact div_pos hε hN
  have hw : InThetaBody (compatGraph W)ᶜ w := by
    apply thetaBody_downward hc (fun p => (hwpos p).le)
    intro p
    change w p ≤ (1-ε)*w0 p + ε*N⁻¹
    by_cases h : p.val.1=p.val.2
    · simp only [w,w0,h,ite_true,div_eq_mul_inv]
      exact le_add_of_nonneg_right (mul_nonneg hε.le (inv_nonneg.mpr hN.le))
    · simp [w,w0,h,div_eq_mul_inv]
  refine (thetaCirc_le_witnessCost W hw hwpos).trans ?_
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have he (y : V) : W.trans x y * logLikelihood W w x y =
      (if x=y then (1-ε)*log2 T else 0) +
      (if G.Adj x y then (ε/d x)*log2 (N/d x) else 0) := by
    by_cases h : x=y
    · subst y
      have hp := (hpW x x).mpr (Or.inl rfl)
      unfold logLikelihood
      rw [supportWeight_of_pos w hp]
      have ht' : (1-ε)/((1-ε)/T) = T := by field_simp [hε'.ne']
      simp [W,canonicalGraphNoise,w,ht']
    · by_cases ha : G.Adj x y
      · have hp := (hpW x y).mpr (Or.inr ha)
        unfold logLikelihood
        rw [supportWeight_of_pos w hp]
        have ht' : (ε/(d x : ℝ))/(ε/N) = N/d x := by field_simp
        simp [W,canonicalGraphNoise,w,h,ha,d,ht']
      · simp [W,canonicalGraphNoise,logLikelihood,h,ha]
  change (∑ y, W.trans x y * logLikelihood W w x y) ≤ _
  simp_rw [he,Finset.sum_add_distrib]
  rw [show (∑ y : V, if x=y then (1-ε)*log2 T else 0) = (1-ε)*log2 T by simp]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  change (1-ε)*log2 T + (d x : ℝ)*(ε/d x)*log2 (N/d x) ≤ _
  rw [mul_div_cancel₀ _ (hd' x).ne']
  gcongr
  unfold log2
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hN (hd' x)) (div_le_self hN.le (by exact_mod_cast hd x)))
    (Real.log_nonneg (by norm_num))

/-- The canonical graph-noise value on the open noise interval. -/
noncomputable def canonicalGraphNoiseTheta (G : SimpleGraph V)
    (hd : ∀ x, 0 < (Finset.univ.filter (G.Adj x)).card) (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 then thetaCirc (canonicalGraphNoise G hd ε h.1 h.2) else log2 (lovaszTheta G)

/-- The right noise-free limit holds for the canonical degree-normalized
noise model on every nonempty graph with no isolated vertices. -/
theorem canonicalGraphNoiseTheta_tendsto_right (G : SimpleGraph V)
    (hd : ∀ x, 0 < (Finset.univ.filter (G.Adj x)).card) :
    Tendsto (canonicalGraphNoiseTheta G hd) (𝓝[>] 0) (𝓝 (log2 (lovaszTheta G))) := by
  let T := lovaszTheta G
  let N : ℝ := Fintype.card V
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨s, hs, _, ht, _⟩ := lovaszTheta_constant G
  have hT : 0 < T := by change 0 < lovaszTheta G; rw [ht]; exact inv_pos.mpr hs
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨u, hu, huT, _⟩ := lovaszTheta_attained G
    have hc : ContinuousAt (fun a : ℝ => log2 ((1-a)*T)) 0 := by
      unfold log2
      refine (ContinuousAt.log (by fun_prop) ?_).div_const _
      simpa using hT.ne'
    have hchoose : ∀ᶠ a : ℝ in 𝓝[>] 0, b < log2 ((1-a)*T) :=
      nhdsWithin_le_nhds (hc.eventually (Ioi_mem_nhds (by simpa using hb)))
    obtain ⟨a, ha, ha₁, hba⟩ := (hpos.and (hlt1.and hchoose)).exists
    let S (ε : ℝ) := ∑ x, ((1-a)*u x)^(1-ε) * (a/N)^ε
    have h0 : S 0 = (1-a)*T := by simp [S, ← Finset.mul_sum, huT, T]
    have hS : ContinuousAt S 0 := by
      unfold S
      apply tendsto_finsetSum
      intro x _
      have hdg : ContinuousAt (fun ε : ℝ => ((1-a)*u x)^(1-ε)) 0 :=
        continuous_const.continuousAt.rpow (by fun_prop) (Or.inr (by norm_num))
      have hof : ContinuousAt (fun ε : ℝ => (a/N)^ε) 0 :=
        continuous_const.continuousAt.rpow continuous_id.continuousAt (Or.inl (div_pos ha hN).ne')
      exact (hdg.mul hof).tendsto
    have hlog : ContinuousAt (fun ε => log2 (S ε)) 0 :=
      (hS.log (by rw [h0]; exact (mul_pos (sub_pos.mpr ha₁) hT).ne')).div_const _
    have hbε : ∀ᶠ ε : ℝ in 𝓝[>] 0, b < log2 (S ε) :=
      nhdsWithin_le_nhds (hlog.eventually (Ioi_mem_nhds (show b < log2 (S 0) by rw [h0]; exact hba)))
    have hupos : 0 < ∑ x, u x := by rw [huT]; exact hT
    filter_upwards [hpos,hlt1,hbε] with ε hε hε₁ hb'
    rw [canonicalGraphNoiseTheta, dif_pos ⟨hε,hε₁⟩]
    exact hb'.trans_le (graphNoise_dual_lower_of_rows G _ hε hε₁ hd (fun _ _ => rfl) hu hupos ha ha₁)
  · intro b hb
    have hcont : ContinuousAt (fun ε : ℝ => (1-ε)*log2 T + ε*log2 N) 0 := by fun_prop
    have hb' : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1-ε)*log2 T + ε*log2 N < b :=
      nhdsWithin_le_nhds (hcont.eventually (Iio_mem_nhds (by simpa using hb)))
    filter_upwards [hpos,hlt1,hb'] with ε hε hε₁ hlt
    rw [canonicalGraphNoiseTheta, dif_pos ⟨hε,hε₁⟩]
    exact (canonicalGraphNoise_upper G hd hε hε₁).trans_lt hlt

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
