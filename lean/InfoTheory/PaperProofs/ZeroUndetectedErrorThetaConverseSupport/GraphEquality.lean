import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.NoiseLimit
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! Matching dual witnesses for graph-noise channels. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

private theorem thetaBody_reflected {V U : Type*} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph U}
    (mode : U → Option (Bool × V))
    (hmode : ∀ a z, H.Adj a z →
      match mode a, mode z with
      | some (false, x), some (false, y) => G.Adj x y
      | some (false, x), some (true, y) => x = y
      | some (true, x), some (false, y) => x = y
      | some (true, _), some (true, _) => False
      | _, _ => True)
    {u : V → ℝ} (hu : InThetaBody G u) :
    InThetaBody H (fun a => match mode a with
      | none => 0
      | some (false,x) => u x
      | some (true,x) => 1-u x) := by
  rcases hu with ⟨A, ⟨hp, h00, h0, he⟩, hd⟩
  obtain ⟨b, hb⟩ := exists_gram hp
  let c : Option U → Option V → ℝ := fun i k => match i with
    | none => b none k
    | some a => match mode a with
      | none => 0
      | some (false,x) => b (some x) k
      | some (true,x) => b none k - b (some x) k
  let B : Matrix (Option U) (Option U) ℝ := Matrix.of fun i j => ∑ k, c i k * c j k
  have hleft (x : V) : A (some x) none = u x := (psd_comm hp _ _).trans ((h0 x).trans (hd x))
  have hborder (x : V) : A none (some x) = u x := (h0 x).trans (hd x)
  have hweight (a : U) : B (some a) (some a) = match mode a with
      | none => 0
      | some (false,x) => u x
      | some (true,x) => 1-u x := by
    cases hm : mode a with
    | none => simp [B,c,hm]
    | some m =>
      rcases m with ⟨f,x⟩
      cases f
      · simpa only [B, Matrix.of_apply, c, hm, ← hb] using hd x
      · simp only [B, Matrix.of_apply, c, hm, mul_sub, sub_mul, Finset.sum_sub_distrib,
          ← hb, h00, hborder, hleft, hd]
        ring
  refine ⟨B, ⟨posSemidef_gram c, ?_, ?_, ?_⟩, hweight⟩
  · simpa only [B, Matrix.of_apply, c, ← hb] using h00
  · intro a
    rw [hweight]
    cases hm : mode a with
    | none => simp [B,c,hm]
    | some m =>
      rcases m with ⟨f,x⟩
      cases f
      · simpa only [B, Matrix.of_apply, c, hm, ← hb] using hborder x
      · simp only [B, Matrix.of_apply, c, hm, mul_sub, Finset.sum_sub_distrib, ← hb, h00, hborder]
  · intro a z haz
    have h := hmode a z haz
    cases ha : mode a with
    | none => simp [B,c,ha]
    | some ma =>
      cases hz : mode z with
      | none => simp [B,c,hz]
      | some mz =>
        rcases ma with ⟨fa,x⟩
        rcases mz with ⟨fz,y⟩
        cases fa <;> cases fz
        · simpa only [B, Matrix.of_apply, c, ha, hz, ← hb] using he x y (by simpa [ha,hz] using h)
        · have heq : x = y := by simpa [ha,hz] using h
          subst y
          simp only [B, Matrix.of_apply, c, ha, hz, mul_sub, Finset.sum_sub_distrib, ← hb, hleft, hd, sub_self]
        · have heq : x = y := by simpa [ha,hz] using h
          subst y
          simp only [B, Matrix.of_apply, c, ha, hz, sub_mul, Finset.sum_sub_distrib, ← hb, hborder, hd, sub_self]
        · simp [ha,hz] at h

private theorem thetaBody_uniform_group {Γ : Type*} [Group Γ] [Fintype Γ] (G : SimpleGraph Γ)
    (ha : ∀ a x y, G.Adj x y → G.Adj (a*x) (a*y)) :
    InThetaBody G (fun _ => lovaszTheta G / Fintype.card Γ) := by
  obtain ⟨u, hu, hsum, _⟩ := lovaszTheta_attained G
  let N : ℝ := Fintype.card Γ
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let f (a : Γ) (x : Γ) := u (a*x)
  have hf (a) : InThetaBody G (f a) := thetaBody_pullback (fun x => a*x) (ha a) hu
  have hc := (thetaBody_convex G).sum_mem (t := Finset.univ)
    (w := fun _ : Γ => N⁻¹) (fun _ _ => (inv_pos.mpr hN).le)
    (by simp [nsmul_eq_mul,N,hN.ne']) (fun a _ => hf a)
  have hval (x : Γ) : (∑ a, f a x) = lovaszTheta G := by
    rw [← hsum]
    exact Equiv.sum_comp (Equiv.mulRight x) u
  have hh : (∑ a : Γ, N⁻¹ • f a) = fun _ => lovaszTheta G / Fintype.card Γ := by
    funext x
    rw [Finset.sum_apply]
    change (∑ a, N⁻¹ * f a x) = _
    rw [← Finset.mul_sum, hval]
    simp [N,div_eq_mul_inv,mul_comm]
  rwa [hh] at hc

variable {V : Type*} [Fintype V] [Nonempty V]

private noncomputable def graphWeights (W : DMC V V) (a b : ℝ) (p : Supp W) : ℝ :=
  if p.val.1 = p.val.2 then a else b

private theorem graphNoise_dual_of_weights (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : InThetaBody (compatGraph (graphNoise G d hreg hd ε hε hε₁))
      (graphWeights (graphNoise G d hreg hd ε hε hε₁) a b)) :
    log2 ((Fintype.card V : ℝ) * a^(1-ε) * b^ε) ≤ thetaCirc (graphNoise G d hreg hd ε hε hε₁) := by
  classical
  let W := graphNoise G d hreg hd ε hε hε₁
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hrow (x : V) : rowGeom W (graphWeights W a b) x = a^(1-ε) * b^ε := by
    let f (y : V) := if x = y then a^(1-ε) else 1
    let g (y : V) := if G.Adj x y then b^(ε/d) else 1
    have hf : (∏ y, f y) = a^(1-ε) := by simp [f]
    have hg : (∏ y, g y) = b^ε := by
      unfold g
      rw [← Finset.prod_filter, Finset.prod_const, hreg, ← Real.rpow_natCast,
        ← Real.rpow_mul hb.le, div_mul_cancel₀ _ hd'.ne']
    rw [← hf, ← hg, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro y _
    by_cases hy : x = y
    · subst y
      have hp : 0 < W.trans x x := (positive_graphNoise_iff G d hreg hd ε hε hε₁ x x).mpr (Or.inl rfl)
      rw [supportWeight_of_pos _ hp]
      simp [f, g, graphWeights, W, graphNoise]
    · by_cases hAdj : G.Adj x y
      · have hp : 0 < W.trans x y := (positive_graphNoise_iff G d hreg hd ε hε hε₁ x y).mpr (Or.inr hAdj)
        rw [supportWeight_of_pos _ hp]
        simp [f, g, graphWeights, hy, hAdj, W, graphNoise]
      · have hp : W.trans x y = 0 := by simp [W, graphNoise, hy, hAdj]
        simp [f, g, hy, hAdj, hp]
  have hf : (∑ x, rowGeom W (graphWeights W a b) x) =
      (Fintype.card V : ℝ) * a^(1-ε) * b^ε := by simp [hrow,nsmul_eq_mul,mul_assoc]
  obtain ⟨z, _, hm, he⟩ := thetaCircDual_attained W
  have hh := hm (graphWeights W a b) hw
  rw [hf] at hh
  rw [thetaCirc_eq_thetaCircDual W, he]
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (mul_pos (mul_pos hcard (Real.rpow_pos_of_pos ha _)) (Real.rpow_pos_of_pos hb _)) hh)
    (Real.log_nonneg (by norm_num))

private theorem graphNoise_two_witnesses (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    {J : Type*} [Fintype J] (hJ : Fintype.card J = d)
    (label : Supp (graphNoise G d hreg hd ε hε hε₁) → Option J)
    (hlabel : ∀ p, label p = none ↔ p.val.1 = p.val.2)
    (hsame : ∀ p q j, label p = some j → label q = some j → ¬ (compatGraph _).Adj p q)
    (hcross : ∀ p q j, label p = none → label q = some j → (compatGraph _).Adj p q → p.val.1 = q.val.2)
    (hθ : InThetaBody G (fun _ => lovaszTheta G / Fintype.card V)) :
    let W := graphNoise G d hreg hd ε hε hε₁
    let t := lovaszTheta G / Fintype.card V
    InThetaBody (compatGraph W) (graphWeights W t ((1-t)/d)) ∧
      InThetaBody (compatGraph W) (graphWeights W 0 (1/d)) := by
  classical
  let W := graphNoise G d hreg hd ε hε hε₁
  let t : ℝ := lovaszTheta G / Fintype.card V
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let mode (j : J) (p : Supp W) : Option (Bool × V) :=
    match label p with
    | none => some (false,p.val.1)
    | some i => if i = j then some (true,p.val.2) else none
  have hmode (j : J) (p q : Supp W) (he : (compatGraph W).Adj p q) :
      match mode j p, mode j q with
      | some (false, x), some (false, y) => G.Adj x y
      | some (false, x), some (true, y) => x = y
      | some (true, x), some (false, y) => x = y
      | some (true, _), some (true, _) => False
      | _, _ => True := by
    cases hp : label p with
    | none =>
      cases hq : label q with
      | none =>
        have ha := (positive_graphNoise_iff G d hreg hd ε hε hε₁ _ _).mp he.2.1
        have hb : q.val.1 = q.val.2 := (hlabel q).mp hq
        rw [← hb] at ha
        simpa [mode,hp,hq] using ha.resolve_left he.1
      | some k =>
        by_cases hk : k = j
        · simpa [mode,hp,hq,hk] using hcross p q k hp hq he
        · simp [mode,hp,hq,hk]
    | some i =>
      cases hq : label q with
      | none =>
        by_cases hi : i = j
        · simpa [mode,hp,hq,hi] using (hcross q p i hq hp he.symm).symm
        · simp [mode,hp,hq,hi]
      | some k =>
        by_cases hi : i = j <;> by_cases hk : k = j
        · subst i k
          exact (hsame p q j hp hq he).elim
        · simp [mode,hp,hq,hi,hk]
        · simp [mode,hp,hq,hi,hk]
        · simp [mode,hp,hq,hi,hk]
  let u (j : J) (p : Supp W) : ℝ :=
    if label p = none then t else if label p = some j then 1-t else 0
  let v (j : J) (p : Supp W) : ℝ := if label p = some j then 1 else 0
  have hu (j : J) : InThetaBody (compatGraph W) (u j) := by
    have h := thetaBody_reflected (mode j) (hmode j) hθ
    convert h using 1
    funext p
    cases hp : label p with
    | none => simp [u, mode, hp,t]
    | some i => by_cases hi : i = j <;> simp [u, mode, hp,hi,t]
  have hv (j : J) : InThetaBody (compatGraph W) (v j) :=
    thetaBody_indicator _ fun p q h hp hq => hsame p q j hp hq h
  have havg (f : J → Supp W → ℝ) (hf : ∀ j, InThetaBody (compatGraph W) (f j)) :
      InThetaBody (compatGraph W) (∑ j : J, (d : ℝ)⁻¹ • f j) :=
    (thetaBody_convex _).sum_mem (t := Finset.univ) (fun _ _ => (inv_pos.mpr hd').le)
      (by simp [nsmul_eq_mul,hJ,hd'.ne']) (fun j _ => hf j)
  constructor
  · convert havg u hu using 1
    funext p
    rw [Finset.sum_apply]
    change (if p.val.1 = p.val.2 then t else (1-t)/(d : ℝ)) = ∑ j, (d : ℝ)⁻¹ * u j p
    rw [← Finset.mul_sum]
    cases hp : label p with
    | none =>
      rw [if_pos ((hlabel p).mp hp)]
      simp [u, hp, nsmul_eq_mul,hJ,← mul_assoc,hd'.ne']
    | some i =>
      have hn : p.val.1 ≠ p.val.2 := by intro he; simpa [hp] using (hlabel p).mpr he
      simp [u,hp,hn,div_eq_mul_inv,mul_comm]
  · convert havg v hv using 1
    funext p
    rw [Finset.sum_apply]
    change (if p.val.1 = p.val.2 then 0 else 1/(d : ℝ)) = ∑ j, (d : ℝ)⁻¹ * v j p
    rw [← Finset.mul_sum]
    cases hp : label p with
    | none => simp [v, hp, (hlabel p).mp hp]
    | some i =>
      have hn : p.val.1 ≠ p.val.2 := by intro he; simpa [hp] using (hlabel p).mpr he
      simp [v,hp,hn]

private theorem graphNoise_eq_of_witnesses (G : SimpleGraph V) (d : ℕ)
    (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hW : let W := graphNoise G d hreg hd ε hε hε₁
      let t := lovaszTheta G / (Fintype.card V : ℝ)
      InThetaBody (compatGraph W) (graphWeights W t ((1-t)/d)) ∧
        InThetaBody (compatGraph W) (graphWeights W 0 (1/d))) :
    thetaCirc (graphNoise G d hreg hd ε hε hε₁) =
      if ε ≤ 1 - lovaszTheta G / (Fintype.card V : ℝ) then
        (1-ε)*log2 (lovaszTheta G) + ε*log2 (((Fintype.card V : ℝ) - lovaszTheta G) / d)
      else log2 (Fintype.card V) - binaryEntropy ε - ε*log2 (d : ℝ) := by
  classical
  let W := graphNoise G d hreg hd ε hε hε₁
  let N : ℝ := Fintype.card V
  let T := lovaszTheta G
  let t := T/N
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hT : 0 < T := by
    obtain ⟨s, hs, _, he, _⟩ := lovaszTheta_constant G
    change 0 < lovaszTheta G
    rw [he]
    exact inv_pos.mpr hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : 0 < t := div_pos hT hN
  have hTN : T < N := graphTheta_lt_card G d hreg hd
  have ht₁ : t < 1 := (div_lt_one hN).mpr hTN
  have hε' : 0 < 1 - ε := sub_pos.mpr hε₁
  change thetaCirc W = if ε ≤ 1-t then _ else _
  by_cases h : ε ≤ 1-t
  · rw [if_pos h]
    apply le_antisymm (graphNoise_thetaCirc_le_linear G d hreg hd ε hε hε₁ h)
    have hh := graphNoise_dual_of_weights G d hreg hd hε hε₁ ht
      (div_pos (sub_pos.mpr ht₁) hd') hW.1
    have he : log2 (N * t^(1-ε) * ((1-t)/d)^ε) =
        (1-ε)*log2 T + ε*log2 ((N-T)/d) := by
      have hb : (1-t)/d = ((N-T)/d)/N := by unfold t; field_simp [hN.ne', hd'.ne'] <;> ring
      unfold log2
      rw [Real.log_mul (mul_pos hN (Real.rpow_pos_of_pos ht _)).ne'
          (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr ht₁) hd') _).ne',
        Real.log_mul hN.ne' (Real.rpow_pos_of_pos ht _).ne',
        Real.log_rpow ht, Real.log_rpow (div_pos (sub_pos.mpr ht₁) hd'),
        hb, Real.log_div (div_pos (sub_pos.mpr hTN) hd').ne' hN.ne']
      unfold t
      rw [Real.log_div hT.ne' hN.ne']
      ring
    exact he ▸ hh
  · rw [if_neg h]
    apply le_antisymm (graphNoise_thetaCirc_le_uniform G d hreg hd ε hε hε₁)
    let mix := (1-ε)/t
    have hmix : 0 ≤ mix := (div_pos hε' ht).le
    have hmix₁ : mix ≤ 1 := (div_le_one ht).mpr (by linarith [lt_of_not_ge h])
    have hw := (thetaBody_convex (compatGraph W)) hW.1 hW.2 hmix (sub_nonneg.mpr hmix₁) (by ring)
    have he : (mix • graphWeights W t ((1-t)/d)) + (1-mix) • graphWeights W 0 (1/d) =
        graphWeights W (1-ε) (ε/d) := by
      funext p
      change mix * graphWeights W t ((1-t)/d) p + (1-mix) * graphWeights W 0 (1/d) p = _
      by_cases hp : p.val.1 = p.val.2
      · simp [graphWeights,hp,mix,div_mul_cancel₀ _ ht.ne']
      · simp only [graphWeights,hp,ite_false]
        unfold mix
        field_simp [ht.ne',hd'.ne']
        ring
    rw [he] at hw
    have hh := graphNoise_dual_of_weights G d hreg hd hε hε₁ hε' (div_pos hε hd') hw
    have hi : log2 (N * (1-ε)^(1-ε) * (ε/d)^ε) =
        log2 N - binaryEntropy ε - ε * log2 (d : ℝ) := by
      simp only [binaryEntropy, negPLogP, if_neg hε.not_ge, if_neg hε'.not_ge, log2]
      rw [Real.log_mul (mul_pos hN (Real.rpow_pos_of_pos hε' _)).ne'
          (Real.rpow_pos_of_pos (div_pos hε hd') _).ne',
        Real.log_mul hN.ne' (Real.rpow_pos_of_pos hε' _).ne', Real.log_rpow hε',
        Real.log_rpow (div_pos hε hd'), Real.log_div hε.ne' hd'.ne']
      ring
    exact hi ▸ hh

private theorem no_triangle_of_egirth {G : SimpleGraph V} (h : 5 ≤ G.egirth)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let w : G.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by
      simp [w, SimpleGraph.Walk.isPath_def, hxy.ne, hyz.ne, hzx.ne,
        hxy.ne.symm, hyz.ne.symm, hzx.ne.symm], by simp [w]⟩
  have hh := h.trans hw.egirth_le_length
  norm_num [w] at hh

private theorem no_square_of_egirth {G : SimpleGraph V} (h : 5 ≤ G.egirth)
    {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w) (hwx : G.Adj w x)
    (hxz : x ≠ z) (hyw : y ≠ w) : False := by
  let p : G.Walk x x := .cons hxy (.cons hyz (.cons hzw (.cons hwx .nil)))
  have hp : p.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by
      simp [p, SimpleGraph.Walk.isPath_def, hxy.ne, hyz.ne, hzw.ne, hwx.ne, hxz, hyw,
        hxy.ne.symm, hyz.ne.symm, hzw.ne.symm, hwx.ne.symm,hxz.symm,hyw.symm], by simp [p]⟩
  have hh := h.trans hp.egirth_le_length
  norm_num [p] at hh

/-- Undirected right Cayley graph for a symmetric set of nonidentity generators. -/
def cayleyGraph {Γ : Type*} [Group Γ] (S : Finset Γ) (h₁ : 1 ∉ S)
    (hs : ∀ s, s ∈ S → s⁻¹ ∈ S) : SimpleGraph Γ where
  Adj x y := x⁻¹*y ∈ S
  symm := ⟨fun {x y} h => by simpa using hs (x⁻¹*y) h⟩
  loopless := ⟨fun x h => h₁ (by simpa using h)⟩

private theorem cayley_regular {Γ : Type*} [Group Γ] [Fintype Γ] (S : Finset Γ)
    (h₁ : 1 ∉ S) (hs : ∀ s, s ∈ S → s⁻¹ ∈ S) :
    ∀ x, (Finset.univ.filter ((cayleyGraph S h₁ hs).Adj x)).card = S.card := by
  classical
  intro x
  have he : Finset.univ.filter ((cayleyGraph S h₁ hs).Adj x) = S.map (Equiv.mulLeft x).toEmbedding := by
    ext y
    rw [Finset.mem_filter, Finset.mem_map]
    change (y ∈ Finset.univ ∧ x⁻¹*y ∈ S) ↔ ∃ a ∈ S, x*a = y
    simp only [Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨x⁻¹*y, h, by simp⟩, ?_⟩
    rintro ⟨a, ha, rfl⟩
    simpa using ha
  rw [he, Finset.card_map]

private theorem cayleyGraphNoise_of_no_short_cycles {Γ : Type*} [Group Γ] [Fintype Γ] (S : Finset Γ)
    (h₁ : 1 ∉ S) (hs : ∀ s, s ∈ S → s⁻¹ ∈ S) (hS : 0 < S.card)
    (hInv : ∀ s, s ∈ S → s*s ≠ 1)
    (hT : let G := cayleyGraph S h₁ hs
      ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False)
    (hQ : let G := cayleyGraph S h₁ hs
      ∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x → x ≠ z → y ≠ w → False)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    let G := cayleyGraph S h₁ hs
    let N : ℝ := Fintype.card Γ
    thetaCirc (graphNoise G S.card (cayley_regular S h₁ hs) hS ε hε hε₁) =
      if ε ≤ 1 - lovaszTheta G / N then
        (1-ε)*log2 (lovaszTheta G) + ε*log2 ((N - lovaszTheta G) / S.card)
      else log2 N - binaryEntropy ε - ε*log2 (S.card : ℝ) := by
  classical
  let G := cayleyGraph S h₁ hs
  let d := S.card
  let W := graphNoise G d (cayley_regular S h₁ hs) hS ε hε hε₁
  have hsupport (x y : Γ) : 0 < W.trans x y ↔ x = y ∨ G.Adj x y :=
    positive_graphNoise_iff G d (cayley_regular S h₁ hs) hS ε hε hε₁ x y
  let J := {s : Γ // s ∈ S}
  let label (p : Supp W) : Option J :=
    if h : p.val.1 = p.val.2 then none else
      some ⟨p.val.1⁻¹*p.val.2, (hsupport _ _).mp p.property |>.resolve_left h⟩
  have hl (p : Supp W) : label p = none ↔ p.val.1 = p.val.2 := by
    unfold label
    split_ifs with h <;> simp [h]
  have hright (p : Supp W) (j : J) (hp : label p = some j) : p.val.2 = p.val.1 * j.val := by
    unfold label at hp
    split_ifs at hp with h
    have he := congrArg Subtype.val (Option.some.inj hp)
    change p.val.1⁻¹*p.val.2 = j.val at he
    rw [← he]
    simp
  have hcross (p q : Supp W) (j : J) (hp : label p = none) (hq : label q = some j)
      (he : (compatGraph W).Adj p q) : p.val.1 = q.val.2 := by
    have hpp := (hl p).mp hp
    have hqq : q.val.1 ≠ q.val.2 := by
      intro h
      have hh : (none : Option J) = some j := ((hl q).mpr h).symm.trans hq
      cases hh
    have hpq := ((hsupport _ _).mp he.2.2)
    rw [← hpp] at hpq
    have hqp := hpq.resolve_left (Ne.symm he.1)
    have hqq' := ((hsupport _ _).mp q.property).resolve_left hqq
    exact ((hsupport _ _).mp he.2.1).resolve_right
      (fun h => hT _ _ _ h hqq'.symm hqp)
  have hsame (p q : Supp W) (j : J) (hp : label p = some j) (hq : label q = some j)
      (he : (compatGraph W).Adj p q) : False := by
    have hp' := hright p j hp
    have hq' := hright q j hq
    have hne (a : Supp W) (ha : label a = some j) : a.val.1 ≠ a.val.2 := by
      intro h
      have hh : (none : Option J) = some j := ((hl a).mpr h).symm.trans ha
      cases hh
    have hpp := ((hsupport _ _).mp p.property).resolve_left (hne p hp)
    have hqq := ((hsupport _ _).mp q.property).resolve_left (hne q hq)
    have hcols : p.val.2 ≠ q.val.2 := by
      intro H
      exact he.1 (mul_right_cancel (hp'.symm.trans (H.trans hq')))
    have hnInv {a b : Supp W} (ha : a.val.2 = a.val.1*j.val) (hb : b.val.2 = b.val.1*j.val)
        (h : a.val.1 = b.val.2) : b.val.1 ≠ a.val.2 := by
      intro hn
      apply hInv j.val j.property
      have hu : b.val.1 = b.val.1 * (j.val*j.val) := by
        calc
          _ = a.val.2 := hn
          _ = a.val.1 * j.val := ha
          _ = (b.val.1 * j.val) * j.val := by rw [h,hb]
          _ = _ := by rw [mul_assoc]
      exact mul_left_cancel (show b.val.1*(j.val*j.val) = b.val.1*1 by simpa using hu.symm)
    rcases (hsupport _ _).mp he.2.1 with hpq | hpq
    · have hqp := ((hsupport _ _).mp he.2.2).resolve_left (hnInv hp' hq' hpq)
      exact hT _ _ _ (hpq ▸ hpp) hqp.symm hqq
    · rcases (hsupport _ _).mp he.2.2 with hqp | hqp
      · exact hT _ _ _ (hqp ▸ hqq) hpq.symm hpp
      · exact hQ _ _ _ _ hpp hqp.symm hqq hpq.symm he.1 hcols
  have hθ : InThetaBody G (fun _ => lovaszTheta G / Fintype.card Γ) :=
    thetaBody_uniform_group G (fun a x y h => by
      change (a*x)⁻¹*(a*y) ∈ S
      change x⁻¹*y ∈ S at h
      simpa [mul_assoc] using h)
  exact graphNoise_eq_of_witnesses G d (cayley_regular S h₁ hs) hS hε hε₁
    (graphNoise_two_witnesses G d (cayley_regular S h₁ hs) hS hε hε₁
      (by simp [J,d]) label hl hsame hcross hθ)

/-- The regular graph-noise bound is exact throughout the open noise interval
for a Cayley graph of girth at least five with no involutory generators. -/
theorem cayleyGraphNoise_thetaCirc {Γ : Type*} [Group Γ] [Fintype Γ] (S : Finset Γ)
    (h₁ : 1 ∉ S) (hs : ∀ s, s ∈ S → s⁻¹ ∈ S) (hS : 0 < S.card)
    (hInv : ∀ s, s ∈ S → s*s ≠ 1) (hG : 5 ≤ (cayleyGraph S h₁ hs).egirth)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    let G := cayleyGraph S h₁ hs
    let N : ℝ := Fintype.card Γ
    thetaCirc (graphNoise G S.card (cayley_regular S h₁ hs) hS ε hε hε₁) =
      if ε ≤ 1 - lovaszTheta G / N then
        (1-ε)*log2 (lovaszTheta G) + ε*log2 ((N - lovaszTheta G) / S.card)
      else log2 N - binaryEntropy ε - ε*log2 (S.card : ℝ) :=
  cayleyGraphNoise_of_no_short_cycles S h₁ hs hS hInv
    (fun _ _ _ => no_triangle_of_egirth hG)
    (fun _ _ _ _ => no_square_of_egirth hG) hε hε₁

private theorem small_int_cast_eq_zero {q : ℕ} {i : ℤ} (hi : i.natAbs < q)
    (h : (i : ZMod q) = 0) : i = 0 := by
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd i q).mp h) (by simpa using hi)

private theorem cycle_signed_step {q : ℕ} {x y : ZMod q} (h : (cycleGraph q).Adj x y) :
    ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ y - x = (i : ZMod q) := by
  rcases h.2 with h | h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    push_cast
    linear_combination -h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩

theorem cycle_no_triangle {q : ℕ} (hq : 5 ≤ q) (x y z : ZMod q)
    (hxy : (cycleGraph q).Adj x y) (hyz : (cycleGraph q).Adj y z)
    (hzx : (cycleGraph q).Adj z x) : False := by
  obtain ⟨i,hi,he⟩ := cycle_signed_step hxy
  obtain ⟨j,hj,hf⟩ := cycle_signed_step hyz
  obtain ⟨k,hk,hg⟩ := cycle_signed_step hzx
  have h : (((i+j+k : ℤ) : ZMod q)) = 0 := by push_cast; linear_combination -he-hf-hg
  have e := small_int_cast_eq_zero (by omega : (i+j+k).natAbs < q) h
  omega

private theorem cycle_no_square {q : ℕ} (hq : 5 ≤ q) (x y z w : ZMod q)
    (hxy : (cycleGraph q).Adj x y) (hyz : (cycleGraph q).Adj y z)
    (hzw : (cycleGraph q).Adj z w) (hwx : (cycleGraph q).Adj w x)
    (hxz : x ≠ z) (hyw : y ≠ w) : False := by
  obtain ⟨i,hi,he⟩ := cycle_signed_step hxy
  obtain ⟨j,hj,hf⟩ := cycle_signed_step hyz
  obtain ⟨k,hk,hg⟩ := cycle_signed_step hzw
  obtain ⟨l,hl,hh⟩ := cycle_signed_step hwx
  have h : (((i+j+k+l : ℤ) : ZMod q)) = 0 := by push_cast; linear_combination -he-hf-hg-hh
  have e := small_int_cast_eq_zero (by omega : (i+j+k+l).natAbs < q) h
  have e' : i+j = 0 ∨ j+k = 0 := by omega
  rcases e' with e' | e'
  · have hh : z-x = ((i+j : ℤ) : ZMod q) := by push_cast; linear_combination he+hf
    rw [e', Int.cast_zero] at hh
    exact hxz (sub_eq_zero.mp hh).symm
  · have hh : w-y = ((j+k : ℤ) : ZMod q) := by push_cast; linear_combination hf+hg
    rw [e', Int.cast_zero] at hh
    exact hyw (sub_eq_zero.mp hh).symm

private def cycleGenerators (q : ℕ) : Finset (Multiplicative (ZMod q)) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}

theorem zmod_one_ne_zero {q : ℕ} (hq : 5 ≤ q) : (1 : ZMod q) ≠ 0 := by
  intro h
  have hh : ((1 : ℤ) : ZMod q) = 0 := by simpa using h
  have he := small_int_cast_eq_zero (by omega : (1 : ℤ).natAbs < q) hh
  omega

private theorem zmod_one_ne_neg {q : ℕ} (hq : 5 ≤ q) : (1 : ZMod q) ≠ -1 := by
  intro h
  have hh : ((2 : ℤ) : ZMod q) = 0 := by push_cast; linear_combination h
  have he := small_int_cast_eq_zero (by omega : (2 : ℤ).natAbs < q) hh
  omega

private theorem cycleGenerators_one {q : ℕ} (hq : 5 ≤ q) : 1 ∉ cycleGenerators q := by
  unfold cycleGenerators
  simp only [Finset.mem_insert, Finset.mem_singleton]
  change ¬ ((0 : ZMod q) = 1 ∨ (0 : ZMod q) = -1)
  intro h
  rcases h with h | h
  · exact zmod_one_ne_zero hq h.symm
  · exact zmod_one_ne_zero hq (by linear_combination h)

private theorem cycleGenerators_symm (q : ℕ) :
    ∀ s ∈ cycleGenerators q, s⁻¹ ∈ cycleGenerators q := by
  intro s h
  unfold cycleGenerators at h ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by change -(-(1 : ZMod q)) = 1; simp)

private theorem cycleGenerators_card {q : ℕ} (hq : 5 ≤ q) : (cycleGenerators q).card = 2 := by
  have he : (Multiplicative.ofAdd (1 : ZMod q)) ≠ Multiplicative.ofAdd (-1) := zmod_one_ne_neg hq
  unfold cycleGenerators
  rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using he), Finset.card_singleton]

private theorem cycleGenerators_noninvolutive {q : ℕ} (hq : 5 ≤ q) :
    ∀ s ∈ cycleGenerators q, s*s ≠ 1 := by
  intro s h
  unfold cycleGenerators at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · intro he
    change (1 : ZMod q)+1 = 0 at he
    have h2 : ((2 : ℤ) : ZMod q) = 0 := by push_cast; linear_combination he
    have hh := small_int_cast_eq_zero (by omega : (2 : ℤ).natAbs < q) h2
    omega
  · intro he
    change -(1 : ZMod q) + -1 = 0 at he
    have h2 : ((-2 : ℤ) : ZMod q) = 0 := by push_cast; linear_combination he
    have hh := small_int_cast_eq_zero (by omega : (-2 : ℤ).natAbs < q) h2
    omega

private theorem cayley_eq_cycle {q : ℕ} (hq : 5 ≤ q) :
    cayleyGraph (cycleGenerators q) (cycleGenerators_one hq) (cycleGenerators_symm q) =
      (cycleGraph q : SimpleGraph (Multiplicative (ZMod q))) := by
  ext x y
  unfold cayleyGraph cycleGenerators
  simp only [Finset.mem_insert, Finset.mem_singleton]
  let a : ZMod q := Multiplicative.toAdd x
  let b : ZMod q := Multiplicative.toAdd y
  change (-a+b = (1 : ZMod q) ∨ -a+b = -1) ↔
    a ≠ b ∧ (a-b = 1 ∨ b-a = 1)
  constructor
  · intro h
    refine ⟨fun he => ?_, ?_⟩
    · have hh : -a+b = 0 := by rw [he, neg_add_cancel]
      rcases h with h | h
      · exact zmod_one_ne_zero hq (h.symm.trans hh)
      · exact zmod_one_ne_zero hq (by linear_combination h-hh)
    · rcases h with h | h
      · right; linear_combination h
      · left; linear_combination -h
  · rintro ⟨_, h | h⟩
    · right; linear_combination -h
    · left; linear_combination h

/-- The frozen cycle graph has the two nearest neighbors for every size
at least five. -/
theorem cycleGraph_regular {q : ℕ} [NeZero q] (hq : 5 ≤ q) :
    ∀ x, (Finset.univ.filter ((cycleGraph q).Adj x)).card = 2 := by
  intro x
  have he : x+1 ≠ x-1 := by
    intro h
    exact zmod_one_ne_neg hq (by linear_combination h)
  have hset : Finset.univ.filter ((cycleGraph q).Adj x) = {x+1, x-1} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ,true_and]
    change (x ≠ y ∧ (x-y = 1 ∨ y-x = 1)) ↔ (y = x+1 ∨ y = x-1)
    constructor
    · rintro ⟨_, h | h⟩
      · right; linear_combination -h
      · left; linear_combination h
    · rintro (h | h)
      · refine ⟨fun heq => zmod_one_ne_zero hq (by linear_combination -heq-h), Or.inr ?_⟩
        linear_combination h
      · refine ⟨fun heq => zmod_one_ne_zero hq (by linear_combination heq+h), Or.inl ?_⟩
        linear_combination -h
  rw [hset, Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using he), Finset.card_singleton]

/-- The exact two-branch graph-noise formula for every cycle of length at
least five. In particular this applies to all the odd cycles in the bound. -/
theorem cycleGraphNoise_thetaCirc {q : ℕ} [NeZero q] (hq : 5 ≤ q)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    thetaCirc (graphNoise (cycleGraph q) 2 (cycleGraph_regular hq) (by decide) ε hε hε₁) =
      if ε ≤ 1 - lovaszTheta (cycleGraph q) / (q : ℝ) then
        (1-ε)*log2 (lovaszTheta (cycleGraph q)) + ε*log2 (((q : ℝ) - lovaszTheta (cycleGraph q)) / 2)
      else log2 (q : ℝ) - binaryEntropy ε - ε*log2 2 := by
  letI : Fintype (Multiplicative (ZMod q)) := ZMod.fintype q
  have hC := cayley_eq_cycle hq
  have hT : ∀ (x y z : Multiplicative (ZMod q)),
      (cayleyGraph (cycleGenerators q) (cycleGenerators_one hq) (cycleGenerators_symm q)).Adj x y →
      (cayleyGraph (cycleGenerators q) (cycleGenerators_one hq) (cycleGenerators_symm q)).Adj y z →
      (cayleyGraph (cycleGenerators q) (cycleGenerators_one hq) (cycleGenerators_symm q)).Adj z x → False := by
    rw [hC]
    exact cycle_no_triangle hq
  have hQ : let G := cayleyGraph (cycleGenerators q) (cycleGenerators_one hq) (cycleGenerators_symm q)
      ∀ x y z w, G.Adj x y → G.Adj y z → G.Adj z w → G.Adj w x → x ≠ z → y ≠ w → False := by
    dsimp only
    rw [hC]
    exact cycle_no_square hq
  have h := cayleyGraphNoise_of_no_short_cycles (cycleGenerators q) (cycleGenerators_one hq)
    (cycleGenerators_symm q) (by rw [cycleGenerators_card hq]; decide)
    (cycleGenerators_noninvolutive hq) hT hQ hε hε₁
  let Goal (G : SimpleGraph (ZMod q)) (d : ℕ)
      (hreg : ∀ x, (Finset.univ.filter (G.Adj x)).card = d) (hd : 0 < d) : Prop :=
    thetaCirc (graphNoise G d hreg hd ε hε hε₁) =
      if ε ≤ 1 - lovaszTheta G / (Fintype.card (ZMod q) : ℝ) then
        (1-ε)*log2 (lovaszTheta G) + ε*log2 (((Fintype.card (ZMod q) : ℝ) - lovaszTheta G) / d)
      else log2 (Fintype.card (ZMod q) : ℝ) - binaryEntropy ε - ε*log2 (d : ℝ)
  have h' (G : SimpleGraph (ZMod q)) (d : ℕ) (hreg) (hd)
      (hG : cayleyGraph (cycleGenerators q) (cycleGenerators_one hq) (cycleGenerators_symm q) = G)
      (hD : (cycleGenerators q).card = d) : Goal G d hreg hd := by
    subst G d
    exact h
  simpa only [Goal, ZMod.card, Nat.cast_ofNat] using
    h' (cycleGraph q) 2 (cycleGraph_regular hq) (by decide) hC (cycleGenerators_card hq)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
