import InfoTheory.PaperProofs.MutualInformationSharpContinuitySupport.Phi

/-!
# Sharp classical conditional-entropy continuity (Alhejji–Smith)

`|H(X|Y)_P - H(X|Y)_Q| ≤ φ_{|X|}(TV(P, Q))` for all finite `X` with `|X| ≥ 2` and any finite `Y`.

This is the external theorem [AS20] that the paper invokes (Theorem 1, Case 1; the triangle
bound `2φ_d` of Theorem 2). We give a self-contained proof:

* write `H(X|Y) = ∑_y G(P(·, y))` with the unnormalized conditional entropy
  `G(v) = ∑ₓ n(vₓ) - n(∑ v)` (`n = negPLogP`), which is coordinatewise nondecreasing;
* split `P = M + A`, `Q = M + B` (`M = min(P, Q)`), so `G(Q_y) - G(P_y) ≤ G(M_y + B_y) - G(M_y)`;
* the separable convexity of `m ↦ n(m + β) - n(m)` bounds `G(M + B) - G(M)` by an average of
  the "vertex" values `G(B + T eₓ)` (`T = ∑ M`), each of which is at most `w φ_d(b/w)` by Fano;
* Jensen's inequality for the concave `φ_d` sums the fibres up to `φ_d(∑ B) = φ_d(TV)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

section Gu

variable {α : Type*} [Fintype α]

/-- Unnormalized conditional entropy of a fibre. -/
noncomputable def Gu (v : α → ℝ) : ℝ := ∑ x, negPLogP (v x) - negPLogP (∑ x, v x)

omit [Fintype α] in
lemma Gu_mono_aux (v a : α → ℝ) (hv : ∀ x, 0 ≤ v x) (ha : ∀ x, 0 ≤ a x) (K : ℝ)
    (hK : ∀ x, v x ≤ K) (s : Finset α) :
    negPLogP (K + ∑ x ∈ s, a x) - negPLogP K ≤
      ∑ x ∈ s, (negPLogP (v x + a x) - negPLogP (v x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy]
    have hs : 0 ≤ ∑ x ∈ s, a x := Finset.sum_nonneg fun x _ => ha x
    have hinc := nplp_incr (hv y) (le_trans (hK y) (le_add_of_nonneg_right hs)) (ha y)
    have e : K + (a y + ∑ x ∈ s, a x) = (K + ∑ x ∈ s, a x) + a y := by ring
    rw [e]
    linarith

/-- `G` is nondecreasing: `G(v) ≤ G(v + a)` for `v, a ≥ 0`. -/
lemma Gu_mono (v a : α → ℝ) (hv : ∀ x, 0 ≤ v x) (ha : ∀ x, 0 ≤ a x) :
    Gu v ≤ Gu (fun x => v x + a x) := by
  have h := Gu_mono_aux v a hv ha (∑ x, v x)
    (fun x => Finset.single_le_sum (fun x _ => hv x) (Finset.mem_univ x)) Finset.univ
  unfold Gu
  have e1 : ∑ x, (v x + a x) = ∑ x, v x + ∑ x, a x := Finset.sum_add_distrib
  have e2 : ∑ x, negPLogP (v x + a x) =
      ∑ x, negPLogP (v x) + ∑ x, (negPLogP (v x + a x) - negPLogP (v x)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2]
  linarith

lemma Gu_zero : Gu (fun _ : α => (0 : ℝ)) = 0 := by
  simp [Gu, nplp_zero]

/-- Two-point unnormalized entropy `G₂(u, v) = n(u) + n(v) - n(u + v)`. -/
noncomputable def G2 (u v : ℝ) : ℝ := negPLogP u + negPLogP v - negPLogP (u + v)

lemma G2_smul {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    G2 (c * u) (c * v) = c * G2 u v := by
  unfold G2
  rw [← mul_add, nplp_mul hc hu, nplp_mul hc hv, nplp_mul hc (add_nonneg hu hv)]
  ring

lemma G2_mono_right {u v v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvv : v ≤ v') :
    G2 u v ≤ G2 u v' := by
  have h := nplp_incr hv (show v ≤ u + v by linarith) (show 0 ≤ v' - v by linarith)
  unfold G2
  have e1 : u + v + (v' - v) = u + v' := by ring
  have e2 : v + (v' - v) = v' := by ring
  rw [e1, e2] at h
  linarith

lemma G2_zero_left (v : ℝ) : G2 0 v = 0 := by simp [G2, nplp_zero]

/-- Chord inequality: `m G₂(T, β) ≤ T G₂(m, β)` for `0 ≤ m ≤ T`, `β ≥ 0`. -/
lemma G2_chord {m T β : ℝ} (hm : 0 ≤ m) (hmT : m ≤ T) (hβ : 0 ≤ β) :
    m * G2 T β ≤ T * G2 m β := by
  rcases eq_or_lt_of_le hm with h0 | hmpos
  · subst h0; rw [G2_zero_left]; simp
  · have hTpos : 0 < T := lt_of_lt_of_le hmpos hmT
    have eT : G2 T β = T * G2 1 (β / T) := by
      rw [← G2_smul hTpos.le zero_le_one (div_nonneg hβ hTpos.le), mul_one,
        mul_div_cancel₀ _ hTpos.ne']
    have em : G2 m β = m * G2 1 (β / m) := by
      rw [← G2_smul hmpos.le zero_le_one (div_nonneg hβ hmpos.le), mul_one,
        mul_div_cancel₀ _ hmpos.ne']
    have hle : G2 1 (β / T) ≤ G2 1 (β / m) :=
      G2_mono_right zero_le_one (div_nonneg hβ hTpos.le)
        (div_le_div_of_nonneg_left hβ hmpos hmT)
    rw [eT, em]
    have := mul_le_mul_of_nonneg_left hle (mul_nonneg hm hTpos.le)
    nlinarith

lemma sum_single_add (B : α → ℝ) (x : α) (T : ℝ) (f : ℝ → ℝ) [DecidableEq α] :
    ∑ x', f (B x' + if x' = x then T else 0) =
      ∑ x', f (B x') + (f (B x + T) - f (B x)) := by
  have : ∀ x', f (B x' + if x' = x then T else 0) =
      f (B x') + (if x' = x then f (B x + T) - f (B x) else 0) := by
    intro x'; split_ifs with h
    · subst h; ring
    · simp
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- Vertex bound: `G(M + B) - G(M) ≤ ∑ₓ (Mₓ/T) G(B + T eₓ)`, `T = ∑ M > 0`. -/
lemma vertex_bound [DecidableEq α] (M B : α → ℝ) (hM : ∀ x, 0 ≤ M x) (hB : ∀ x, 0 ≤ B x)
    (hT : 0 < ∑ x, M x) :
    Gu (fun x => M x + B x) - Gu M ≤
      ∑ x, (M x / ∑ x', M x') * Gu (fun x' => B x' + if x' = x then ∑ x'', M x'' else 0) := by
  set T := ∑ x, M x with hTdef
  set w := T + ∑ x, B x with hw
  set nb := ∑ x, negPLogP (B x) with hnb
  -- vertex values
  have hvert : ∀ x, Gu (fun x' => B x' + if x' = x then T else 0) =
      nb + negPLogP T - G2 T (B x) - negPLogP w := by
    intro x
    unfold Gu
    rw [sum_single_add B x T negPLogP]
    have hs : ∑ x', (B x' + if x' = x then T else 0) = w := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hw]; ring
    rw [hs]
    unfold G2
    rw [add_comm T (B x)]
    ring
  simp_rw [hvert]
  have hwts : ∑ x, M x / T = 1 := by rw [← Finset.sum_div, div_self hT.ne']
  have hrhs : ∑ x, M x / T * (nb + negPLogP T - G2 T (B x) - negPLogP w) =
      (nb + negPLogP T - negPLogP w) - ∑ x, M x / T * G2 T (B x) := by
    have : ∀ x, M x / T * (nb + negPLogP T - G2 T (B x) - negPLogP w) =
        M x / T * (nb + negPLogP T - negPLogP w) - M x / T * G2 T (B x) := fun x => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hwts, one_mul]
  rw [hrhs]
  -- left side
  have hlhs : Gu (fun x => M x + B x) - Gu M =
      nb - ∑ x, G2 (M x) (B x) - negPLogP w + negPLogP T := by
    unfold Gu G2
    have hs : ∑ x, (M x + B x) = w := by rw [Finset.sum_add_distrib]
    rw [hs, ← hTdef]
    have : ∀ x, negPLogP (M x + B x) =
        negPLogP (B x) + negPLogP (M x) - (negPLogP (M x) + negPLogP (B x) - negPLogP (M x + B x)) :=
      fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hlhs]
  -- chord inequality termwise
  have hchord : ∀ x, M x / T * G2 T (B x) ≤ G2 (M x) (B x) := by
    intro x
    have hle : M x ≤ T := Finset.single_le_sum (fun x _ => hM x) (Finset.mem_univ x)
    have := G2_chord (hM x) hle (hB x)
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    linarith
  have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hchord x
  linarith

end Gu

section Fano

variable {α : Type*} [Fintype α]

/-- Fano for a single distribution: `H(p) ≤ h(1 - p(x₀)) + (1 - p(x₀)) log₂(|α| - 1)`. -/
lemma shannonEntropy_le_fanoFn (hd : 2 ≤ Fintype.card α) (p : ProbDist α) (x0 : α) :
    shannonEntropy p ≤ fanoFn (Fintype.card α) (1 - p.pmf x0) := by
  classical
  set Pp : ProbDist (α × Unit) := p.map (fun a => (a, ()))
  have hfano := fano_inequality Pp (fun _ => x0) hd
  have hH : shannonEntropy Pp = shannonEntropy p :=
    shannonEntropy_map_injective p (fun a b h => by simpa using h)
  have hsnd : shannonEntropy Pp.snd = 0 := by
    rw [snd_eq_map_snd, map_comp_eq]; exact shannonEntropy_const p
  have hpe : estErrorProb Pp (fun _ => x0) = 1 - p.pmf x0 := by
    have h1 := one_sub_estErrorProb Pp (fun _ => x0)
    have : ∑ b : Unit, Pp.pmf (x0, b) = p.pmf x0 := by
      simp only [Fintype.univ_punit, Finset.sum_singleton]
      rw [map_pmf_eq_push]
      unfold push
      rw [Finset.sum_eq_single x0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  unfold condEntropy at hfano
  rw [hH, hsnd, hpe] at hfano
  unfold fanoFn
  linarith

/-- Homogeneous Fano bound: if `∑ v = w`, `v(x₀) ≥ w - b` and `0 ≤ b ≤ w`, then
`G(v) ≤ w φ_d(b / w)`. -/
lemma Gu_le_phi (hd : 2 ≤ Fintype.card α) (v : α → ℝ) (hv : ∀ x, 0 ≤ v x) (x0 : α) {b : ℝ}
    (hb0 : 0 ≤ b) (hbw : b ≤ ∑ x, v x) (hx0 : ∑ x, v x - b ≤ v x0) :
    Gu v ≤ (∑ x, v x) * phi (Fintype.card α) (b / ∑ x, v x) := by
  set w := ∑ x, v x with hw
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun x _ => hv x : 0 ≤ w) with h0 | hwpos
  · have hv0 : ∀ x, v x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hv x)).mp h0.symm x (Finset.mem_univ x)
    have : v = fun _ => 0 := funext hv0
    have hw0 : w = 0 := h0.symm
    rw [hw0, this, Gu_zero]; simp
  · let p : ProbDist α :=
      { pmf := fun x => v x / w
        nonneg := fun x => div_nonneg (hv x) hwpos.le
        sum_one := by rw [← Finset.sum_div, ← hw, div_self hwpos.ne'] }
    have hGu : Gu v = w * shannonEntropy p := by
      unfold Gu shannonEntropy
      have : ∀ x, negPLogP (v x) = w * negPLogP (v x / w) + v x / w * negPLogP w := by
        intro x
        rw [← nplp_mul hwpos.le (div_nonneg (hv x) hwpos.le)]
        congr 1; field_simp
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← hw,
        div_self hwpos.ne', one_mul]
      ring
    have hF := shannonEntropy_le_fanoFn hd p x0
    have hpx : p.pmf x0 = v x0 / w := rfl
    have he0 : 0 ≤ 1 - p.pmf x0 := by
      rw [hpx, sub_nonneg, div_le_one hwpos]
      exact Finset.single_le_sum (fun x _ => hv x) (Finset.mem_univ x0)
    have he1 : 1 - p.pmf x0 ≤ b / w := by
      rw [hpx, one_sub_div hwpos.ne', div_le_div_iff_of_pos_right hwpos]; linarith
    have hbw1 : b / w ≤ 1 := by rw [div_le_one hwpos]; exact hbw
    have h1 := fanoFn_le_phi hd he0 (he1.trans hbw1)
    have h2 := phi_mono hd he0 he1
    rw [hGu]
    exact mul_le_mul_of_nonneg_left (hF.trans (h1.trans h2)) hwpos.le

end Fano

section Main

variable {α β : Type*} [Fintype α] [Fintype β]

lemma condEntropy_eq_sum_Gu (P : ProbDist (α × β)) :
    condEntropy P = ∑ y, Gu (fun x => P.pmf (x, y)) := by
  unfold condEntropy shannonEntropy Gu
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  rfl

/-- Fibre bound: `G(Q_y) - G(P_y) ≤ w_y φ_d(b_y / w_y)`. -/
lemma fibre_bound (hd : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β)) (y : β) :
    Gu (fun x => Q.pmf (x, y)) - Gu (fun x => P.pmf (x, y)) ≤
      (∑ x, Q.pmf (x, y)) * phi (Fintype.card α)
        ((∑ x, max (Q.pmf (x, y) - P.pmf (x, y)) 0) / ∑ x, Q.pmf (x, y)) := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set M : α → ℝ := fun x => min (P.pmf (x, y)) (Q.pmf (x, y))
  set A : α → ℝ := fun x => max (P.pmf (x, y) - Q.pmf (x, y)) 0
  set B : α → ℝ := fun x => max (Q.pmf (x, y) - P.pmf (x, y)) 0
  have hM : ∀ x, 0 ≤ M x := fun x => le_min (P.nonneg _) (Q.nonneg _)
  have hA : ∀ x, 0 ≤ A x := fun x => le_max_right _ _
  have hB : ∀ x, 0 ≤ B x := fun x => le_max_right _ _
  have hQ : (fun x => Q.pmf (x, y)) = fun x => M x + B x := by
    funext x
    rcases le_total (P.pmf (x, y)) (Q.pmf (x, y)) with h | h
    · simp only [M, B, min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · simp only [M, B, min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring
  have hP : (fun x => P.pmf (x, y)) = fun x => M x + A x := by
    funext x
    rcases le_total (P.pmf (x, y)) (Q.pmf (x, y)) with h | h
    · simp only [M, A, min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
    · simp only [M, A, min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  have hmono := Gu_mono M A hM hA
  rw [← hP] at hmono
  rw [hQ]
  have hw : ∑ x, (M x + B x) = ∑ x, M x + ∑ x, B x := Finset.sum_add_distrib
  have key : Gu (fun x => M x + B x) - Gu M ≤
      (∑ x, (M x + B x)) * phi (Fintype.card α) ((∑ x, B x) / ∑ x, (M x + B x)) := by
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun x _ => hM x : 0 ≤ ∑ x, M x) with h0 | hTpos
    · have hM0 : M = fun _ => 0 := funext fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hM x)).mp h0.symm x (Finset.mem_univ x)
      have hG := Gu_le_phi hd (fun x => M x + B x) (fun x => add_nonneg (hM x) (hB x))
        hne.some (b := ∑ x, B x) (Finset.sum_nonneg fun x _ => hB x)
        (by rw [hw]; linarith) (by rw [hw]; linarith [hM hne.some, hB hne.some])
      rw [hM0, Gu_zero]
      rw [hM0] at hG
      simpa using hG
    · have hv := vertex_bound M B hM hB hTpos
      set T := ∑ x, M x
      have hvert : ∀ x, Gu (fun x' => B x' + if x' = x then T else 0) ≤
          (∑ x, (M x + B x)) * phi (Fintype.card α) ((∑ x, B x) / ∑ x, (M x + B x)) := by
        intro x
        have hsum : ∑ x', (B x' + if x' = x then T else 0) = ∑ x, (M x + B x) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), hw]; ring
        have h := Gu_le_phi hd (fun x' => B x' + if x' = x then T else 0)
          (fun x' => add_nonneg (hB x') (by split_ifs; exact hTpos.le; exact le_rfl)) x
          (b := ∑ x, B x) (Finset.sum_nonneg fun x _ => hB x)
          (by rw [hsum, hw]; linarith)
          (by rw [hsum, hw]; simp only [if_true]; linarith [hB x])
        rwa [hsum] at h
      calc Gu (fun x => M x + B x) - Gu M
          ≤ ∑ x, (M x / T) * Gu (fun x' => B x' + if x' = x then T else 0) := hv
        _ ≤ ∑ x, (M x / T) * ((∑ x, (M x + B x)) *
              phi (Fintype.card α) ((∑ x, B x) / ∑ x, (M x + B x))) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hvert x) (div_nonneg (hM x) hTpos.le)
        _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hTpos.ne', one_mul]
  linarith

/-- **Alhejji–Smith (sharp classical conditional-entropy continuity), one-sided form.** -/
theorem condEntropy_sub_le_phi (hd : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β)) :
    condEntropy Q - condEntropy P ≤ phi (Fintype.card α) (tvDistance P Q) := by
  rw [condEntropy_eq_sum_Gu, condEntropy_eq_sum_Gu, ← Finset.sum_sub_distrib]
  set w : β → ℝ := fun y => ∑ x, Q.pmf (x, y)
  set b : β → ℝ := fun y => ∑ x, max (Q.pmf (x, y) - P.pmf (x, y)) 0
  have hb0 : ∀ y, 0 ≤ b y := fun y => Finset.sum_nonneg fun x _ => le_max_right _ _
  have hbw : ∀ y, b y ≤ w y := fun y => Finset.sum_le_sum fun x _ =>
    max_le (by linarith [P.nonneg (x, y)]) (Q.nonneg _)
  have hw0 : ∀ y, 0 ≤ w y := fun y => Finset.sum_nonneg fun x _ => Q.nonneg _
  have hwsum : ∑ y, w y = 1 := by
    rw [← Q.sum_one, Fintype.sum_prod_type_right]
  have step1 : ∑ y, (Gu (fun x => Q.pmf (x, y)) - Gu (fun x => P.pmf (x, y))) ≤
      ∑ y, w y • phi (Fintype.card α) (b y / w y) :=
    Finset.sum_le_sum fun y _ => fibre_bound hd P Q y
  have hmem : ∀ y ∈ Finset.univ, b y / w y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y _
    rcases eq_or_lt_of_le (hw0 y) with h | h
    · rw [← h, div_zero]; exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (hb0 y) h.le, (div_le_one h).mpr (hbw y)⟩
  have step2 := (phi_concaveOn hd).le_map_sum (t := Finset.univ) (w := w) (p := fun y => b y / w y)
    (fun y _ => hw0 y) hwsum hmem
  have hcancel : ∑ y, w y • (b y / w y) = ∑ y, b y := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases eq_or_lt_of_le (hw0 y) with h | h
    · have : b y = 0 := le_antisymm (h ▸ hbw y) (hb0 y)
      rw [this, ← h]; simp
    · rw [smul_eq_mul, mul_div_cancel₀ _ h.ne']
  have htv : ∑ y, b y = tvDistance P Q := by
    rw [tvDistance_eq_sum_neg, Fintype.sum_prod_type_right]
  rw [hcancel, htv] at step2
  exact step1.trans step2

/-- **Alhejji–Smith**: `|H(X|Y)_P - H(X|Y)_Q| ≤ φ_{|X|}(TV(P, Q))`. -/
theorem condEntropy_abs_sub_le_phi (hd : 2 ≤ Fintype.card α) (P Q : ProbDist (α × β)) :
    |condEntropy P - condEntropy Q| ≤ phi (Fintype.card α) (tvDistance P Q) := by
  rw [abs_le]
  constructor
  · have := condEntropy_sub_le_phi hd P Q; linarith
  · have := condEntropy_sub_le_phi hd Q P
    rw [tvDistance_comm] at this; linarith

end Main

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
