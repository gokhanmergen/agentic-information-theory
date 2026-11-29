import HLL.MartonGlue

/-!
# Entropy tools for the HLL lifting lower bound

Generic facts about the Core information measures, used by `HLL/Lifting.lean`:

* `lf_entropy_selector` — **revealed selector.** If `s ~ π` is independent of `a ~ Ω` and can be
  read off the observation `F a s`, then `H(F(a, s)) = H(π) + ∑ₛ π(s) H(F(a, s) | s fixed)`.
* `lf_mi_selector`, `lf_cmi_selector` — the induced splitting of (conditional) mutual
  information: an observation that reveals an independent selector has (conditional) mutual
  information equal to the `π`-average of the per-selector values.
* `lf_mi_indep`, `lf_cmi_indep` — appending an independent variable to the conditioning side
  (or to the first argument together with a conditioning-free second argument) changes nothing.
* `lf_mi_map_le` — data processing on both arguments.
* `lf_entropy_ge_of_pmf_le` — `H(P) ≥ -log₂ c` when every atom has mass at most `c`.
-/

open scoped BigOperators

namespace InfoTheory.HLL

open InfoTheory InfoTheory.Bridge

section Tools

variable {α β γ δ σ κ α' β' : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [Fintype σ] [Fintype κ] [Fintype α'] [Fintype β']

theorem lf_map_pmf [DecidableEq β] (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl

/-- Expectations transport along `map`. -/
theorem lf_sum_map_mul (P : ProbDist α) (f : α → β) (φ : β → ℝ) :
    ∑ b, (P.map f).pmf b * φ b = ∑ a, P.pmf a * φ (f a) := by
  classical
  simp only [lf_map_pmf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lf_prod_map_fst (Ω : ProbDist α) (π : ProbDist σ) (G : α → β) :
    (Ω.prod π).map (fun p => G p.1) = Ω.map G := by
  classical
  refine pd_ext fun b => ?_
  simp only [lf_map_pmf, ProbDist.prod]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G a = b
  · simp_rw [ite_eq_left h]
    rw [← Finset.mul_sum, π.sum_one, mul_one]
  · simp_rw [ite_eq_right h]
    exact Finset.sum_const_zero

theorem lf_prod_map_snd (Ω : ProbDist α) (π : ProbDist σ) (G : σ → β) :
    (Ω.prod π).map (fun p => G p.2) = π.map G := by
  classical
  refine pd_ext fun b => ?_
  simp only [lf_map_pmf, ProbDist.prod]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : G s = b
  · simp_rw [ite_eq_left h]
    rw [← Finset.sum_mul, Ω.sum_one, one_mul]
  · simp_rw [ite_eq_right h]
    exact Finset.sum_const_zero

theorem lf_prod_map_pmf [DecidableEq γ] (Q : ProbDist β) (R : ProbDist κ) (Ψ : β → κ → γ)
    (c : γ) :
    ((Q.prod R).map (fun q => Ψ q.1 q.2)).pmf c =
      ∑ b, Q.pmf b * ∑ k, (if Ψ b k = c then R.pmf k else 0) := by
  rw [lf_map_pmf, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ProbDist.prod]
  split_ifs <;> simp

/-- A pushforward along `p ↦ Ψ (E p.1) p.2` only sees the law of `E`. -/
theorem lf_prod_map_left (Ω : ProbDist α) (R : ProbDist κ) (E : α → β) (Ψ : β → κ → γ) :
    (Ω.prod R).map (fun p => Ψ (E p.1) p.2) = ((Ω.map E).prod R).map (fun q => Ψ q.1 q.2) := by
  classical
  refine pd_ext fun c => ?_
  have h1 := lf_prod_map_pmf Ω R (fun a k => Ψ (E a) k) c
  have h2 := lf_prod_map_pmf (Ω.map E) R Ψ c
  beta_reduce at h1
  rw [h1, h2, lf_sum_map_mul Ω E (fun b => ∑ k, if Ψ b k = c then R.pmf k else 0)]

/-- `(X ↦ f X) ⊗ R` is a pushforward of `Ω ⊗ R`. -/
theorem lf_map_prod (Ω : ProbDist α) (R : ProbDist κ) (f : α → β) :
    (Ω.map f).prod R = (Ω.prod R).map (Prod.map f id) := by
  classical
  refine pd_ext fun ⟨b, k⟩ => ?_
  have h := lf_prod_map_left Ω R f (fun b k => (b, k))
  beta_reduce at h
  have h' : (Ω.prod R).map (Prod.map f id) = ((Ω.map f).prod R).map (fun q => (q.1, q.2)) := h
  rw [h', show (fun q : β × κ => (q.1, q.2)) = id from rfl, map_id_eq']

theorem lf_mi_eq (X : ProbDist γ) (a : γ → α) (b : γ → β) :
    mutualInfo (X.map (fun t => (a t, b t))) = shannonEntropy (X.map a) +
      shannonEntropy (X.map b) - shannonEntropy (X.map (fun t => (a t, b t))) := by
  unfold mutualInfo
  rw [← map_fst_eq, ← map_snd_eq, map_comp_eq, map_comp_eq]
  rfl

theorem lf_cmi_eq (X : ProbDist γ) (a : γ → α) (b : γ → β) (c : γ → δ) :
    condMutualInfo (X.map (fun t => (a t, b t, c t))) =
      shannonEntropy (X.map (fun t => (a t, c t))) + shannonEntropy (X.map (fun t => (b t, c t))) -
      shannonEntropy (X.map (fun t => (a t, b t, c t))) - shannonEntropy (X.map c) := by
  unfold condMutualInfo
  simp only [map_comp_eq]
  rfl

/-! #### Revealed selectors -/

/-- **Revealed selector.** If the observation `F a s` reveals `s` (`r (F a s) = s`), and
    `s ~ π` is independent of `a ~ Ω`, then `H(F) = H(π) + ∑ₛ π(s) · H(F(·, s))`. -/
theorem lf_entropy_selector (Ω : ProbDist α) (π : ProbDist σ) (F : α → σ → β) (r : β → σ)
    (hr : ∀ a s, r (F a s) = s) :
    shannonEntropy ((Ω.prod π).map (fun p => F p.1 p.2)) =
      shannonEntropy π + ∑ s, π.pmf s * shannonEntropy (Ω.map (fun a => F a s)) := by
  classical
  have hQ0 : ∀ s b, r b ≠ s → (Ω.map (fun a => F a s)).pmf b = 0 := by
    intro s b hb
    rw [lf_map_pmf]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right]
    rintro rfl
    exact hb (hr a s)
  have hpmf : ∀ b, ((Ω.prod π).map (fun p => F p.1 p.2)).pmf b =
      ∑ s, π.pmf s * (Ω.map (fun a => F a s)).pmf b := by
    intro b
    rw [lf_map_pmf, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [lf_map_pmf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ProbDist.prod]
    split_ifs <;> ring
  have hsingle : ∀ b, negPLogP (∑ s, π.pmf s * (Ω.map (fun a => F a s)).pmf b) =
      ∑ s, negPLogP (π.pmf s * (Ω.map (fun a => F a s)).pmf b) := by
    intro b
    rw [Finset.sum_eq_single (r b), Finset.sum_eq_single (r b)]
    · intro s _ hs
      rw [hQ0 s b (Ne.symm hs), mul_zero, negPLogP_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs
      rw [hQ0 s b (Ne.symm hs), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm : ∀ s, ∑ b, negPLogP (π.pmf s * (Ω.map (fun a => F a s)).pmf b) =
      π.pmf s * shannonEntropy (Ω.map (fun a => F a s)) + negPLogP (π.pmf s) := by
    intro s
    simp_rw [negPLogP_mul (π.nonneg s) ((Ω.map (fun a => F a s)).nonneg _)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ProbDist.sum_one, one_mul]
    rfl
  rw [show shannonEntropy ((Ω.prod π).map (fun p => F p.1 p.2)) =
      ∑ b, negPLogP (((Ω.prod π).map (fun p => F p.1 p.2)).pmf b) from rfl]
  simp_rw [hpmf, hsingle]
  rw [Finset.sum_comm]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, add_comm]
  rfl

theorem lf_mi_selector (Ω : ProbDist α) (π : ProbDist σ) (f : α → γ) (F : α → σ → β)
    (r : β → σ) (hr : ∀ a s, r (F a s) = s) :
    mutualInfo ((Ω.prod π).map (fun p => (f p.1, F p.1 p.2))) =
      ∑ s, π.pmf s * mutualInfo (Ω.map (fun a => (f a, F a s))) := by
  have e1 : shannonEntropy ((Ω.prod π).map (fun p => f p.1)) = shannonEntropy (Ω.map f) := by
    rw [lf_prod_map_fst]
  have e2 : shannonEntropy ((Ω.prod π).map (fun p => F p.1 p.2)) =
      shannonEntropy π + ∑ s, π.pmf s * shannonEntropy (Ω.map (fun a => F a s)) :=
    lf_entropy_selector Ω π F r hr
  have e3 : shannonEntropy ((Ω.prod π).map (fun p => (f p.1, F p.1 p.2))) =
      shannonEntropy π + ∑ s, π.pmf s * shannonEntropy (Ω.map (fun a => (f a, F a s))) :=
    lf_entropy_selector Ω π (fun a s => (f a, F a s)) (fun c => r c.2) (fun a s => hr a s)
  have e4 : ∀ s, mutualInfo (Ω.map (fun a => (f a, F a s))) = shannonEntropy (Ω.map f) +
      shannonEntropy (Ω.map (fun a => F a s)) -
        shannonEntropy (Ω.map (fun a => (f a, F a s))) :=
    fun s => lf_mi_eq Ω f (fun a => F a s)
  rw [lf_mi_eq (Ω.prod π) (fun p => f p.1) (fun p => F p.1 p.2), e1, e2, e3]
  simp_rw [e4]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    π.sum_one, one_mul]
  ring

theorem lf_cmi_selector (Ω : ProbDist α) (π : ProbDist σ) (f : α → γ) (F : α → σ → β)
    (g : α → δ) (r : β → σ) (hr : ∀ a s, r (F a s) = s) :
    condMutualInfo ((Ω.prod π).map (fun p => (f p.1, F p.1 p.2, g p.1))) =
      ∑ s, π.pmf s * condMutualInfo (Ω.map (fun a => (f a, F a s, g a))) := by
  have e1 : shannonEntropy ((Ω.prod π).map (fun p => (f p.1, g p.1))) =
      shannonEntropy (Ω.map (fun a => (f a, g a))) := by
    rw [lf_prod_map_fst Ω π (fun a => (f a, g a))]
  have e2 : shannonEntropy ((Ω.prod π).map (fun p => (F p.1 p.2, g p.1))) =
      shannonEntropy π + ∑ s, π.pmf s * shannonEntropy (Ω.map (fun a => (F a s, g a))) :=
    lf_entropy_selector Ω π (fun a s => (F a s, g a)) (fun c => r c.1) (fun a s => hr a s)
  have e3 : shannonEntropy ((Ω.prod π).map (fun p => (f p.1, F p.1 p.2, g p.1))) =
      shannonEntropy π + ∑ s, π.pmf s * shannonEntropy (Ω.map (fun a => (f a, F a s, g a))) :=
    lf_entropy_selector Ω π (fun a s => (f a, F a s, g a)) (fun c => r c.2.1)
      (fun a s => hr a s)
  have e5 : shannonEntropy ((Ω.prod π).map (fun p => g p.1)) = shannonEntropy (Ω.map g) := by
    rw [lf_prod_map_fst]
  have e4 : ∀ s, condMutualInfo (Ω.map (fun a => (f a, F a s, g a))) =
      shannonEntropy (Ω.map (fun a => (f a, g a))) +
        shannonEntropy (Ω.map (fun a => (F a s, g a))) -
        shannonEntropy (Ω.map (fun a => (f a, F a s, g a))) - shannonEntropy (Ω.map g) :=
    fun s => lf_cmi_eq Ω f (fun a => F a s) g
  rw [lf_cmi_eq (Ω.prod π) (fun p => f p.1) (fun p => F p.1 p.2) (fun p => g p.1), e1, e2, e3,
    e5]
  simp_rw [e4]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    π.sum_one, one_mul]
  ring

/-! #### Independent extra variables -/

theorem lf_entropy_prod_right (Ω : ProbDist α) (R : ProbDist κ) (φ : α → β) :
    shannonEntropy ((Ω.prod R).map (fun p => (φ p.1, p.2))) =
      shannonEntropy (Ω.map φ) + shannonEntropy R := by
  have h := lf_map_prod Ω R φ
  have h' : (Ω.prod R).map (fun p => (φ p.1, p.2)) = (Ω.map φ).prod R := h.symm
  rw [h', shannonEntropy_prod]

/-- Entropy is invariant under an equivalence applied after a map. -/
theorem lf_entropy_map_equiv (X : ProbDist γ) (φ : γ → β) (e : β ≃ α) :
    shannonEntropy (X.map (fun t => e (φ t))) = shannonEntropy (X.map φ) := by
  have : X.map (fun t => e (φ t)) = (X.map φ).map e := by rw [map_comp_eq]; rfl
  rw [this, shannonEntropy_map_equiv]

/-- `((a, b), c) ↦ ((a, c), b)`. -/
def lfSwapEquiv (α β γ : Type*) : ((α × β) × γ) ≃ ((α × γ) × β) where
  toFun t := ((t.1.1, t.2), t.1.2)
  invFun t := ((t.1.1, t.2), t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(a, (b, c)) ↦ ((a, b), c)`. -/
def lfAssocEquiv (α β γ : Type*) : ((α × β) × γ) ≃ (α × (β × γ)) where
  toFun t := (t.1.1, (t.1.2, t.2))
  invFun t := ((t.1, t.2.1), t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(a, b, (c, d)) ↦ ((a, b, c), d)`. -/
def lfAssoc3Equiv (α β γ δ : Type*) : ((α × β × γ) × δ) ≃ (α × β × (γ × δ)) where
  toFun t := (t.1.1, t.1.2.1, (t.1.2.2, t.2))
  invFun t := ((t.1, t.2.1, t.2.2.1), t.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Adding an independent `K` to the first argument of a mutual information changes nothing. -/
theorem lf_mi_indep (Ω : ProbDist α) (R : ProbDist κ) (f : α → β) (h : α → γ) :
    mutualInfo ((Ω.prod R).map (fun p => ((f p.1, p.2), h p.1))) =
      mutualInfo (Ω.map (fun a => (f a, h a))) := by
  rw [lf_mi_eq (Ω.prod R) (fun p => (f p.1, p.2)) (fun p => h p.1), lf_mi_eq Ω f h]
  have e1 : shannonEntropy ((Ω.prod R).map (fun p => (f p.1, p.2))) =
      shannonEntropy (Ω.map f) + shannonEntropy R := lf_entropy_prod_right Ω R f
  have e2 : shannonEntropy ((Ω.prod R).map (fun p => h p.1)) = shannonEntropy (Ω.map h) := by
    rw [lf_prod_map_fst]
  have e3 : shannonEntropy ((Ω.prod R).map (fun p => ((f p.1, p.2), h p.1))) =
      shannonEntropy (Ω.map (fun a => (f a, h a))) + shannonEntropy R := by
    rw [← lf_entropy_prod_right Ω R (fun a => (f a, h a))]
    exact lf_entropy_map_equiv (Ω.prod R) (fun p => ((f p.1, h p.1), p.2)) (lfSwapEquiv β γ κ)
  rw [e1, e2, e3]
  ring

/-- Adding an independent `K` to the conditioning variable changes nothing. -/
theorem lf_cmi_indep (Ω : ProbDist α) (R : ProbDist κ) (f : α → β) (h : α → γ) (g : α → δ) :
    condMutualInfo ((Ω.prod R).map (fun p => (f p.1, h p.1, (g p.1, p.2)))) =
      condMutualInfo (Ω.map (fun a => (f a, h a, g a))) := by
  rw [lf_cmi_eq (Ω.prod R) (fun p => f p.1) (fun p => h p.1) (fun p => (g p.1, p.2)),
    lf_cmi_eq Ω f h g]
  have e1 : shannonEntropy ((Ω.prod R).map (fun p => (f p.1, (g p.1, p.2)))) =
      shannonEntropy (Ω.map (fun a => (f a, g a))) + shannonEntropy R := by
    rw [← lf_entropy_prod_right Ω R (fun a => (f a, g a))]
    exact lf_entropy_map_equiv (Ω.prod R) (fun p => ((f p.1, g p.1), p.2)) (lfAssocEquiv β δ κ)
  have e2 : shannonEntropy ((Ω.prod R).map (fun p => (h p.1, (g p.1, p.2)))) =
      shannonEntropy (Ω.map (fun a => (h a, g a))) + shannonEntropy R := by
    rw [← lf_entropy_prod_right Ω R (fun a => (h a, g a))]
    exact lf_entropy_map_equiv (Ω.prod R) (fun p => ((h p.1, g p.1), p.2)) (lfAssocEquiv γ δ κ)
  have e3 : shannonEntropy ((Ω.prod R).map (fun p => (f p.1, h p.1, (g p.1, p.2)))) =
      shannonEntropy (Ω.map (fun a => (f a, h a, g a))) + shannonEntropy R := by
    rw [← lf_entropy_prod_right Ω R (fun a => (f a, h a, g a))]
    exact lf_entropy_map_equiv (Ω.prod R) (fun p => ((f p.1, h p.1, g p.1), p.2))
      (lfAssoc3Equiv β γ δ κ)
  have e4 : shannonEntropy ((Ω.prod R).map (fun p => (g p.1, p.2))) =
      shannonEntropy (Ω.map g) + shannonEntropy R := lf_entropy_prod_right Ω R g
  rw [e1, e2, e3, e4]
  ring

/-! #### Data processing and a pointwise entropy bound -/

/-- Data processing on both arguments of a mutual information. -/
theorem lf_mi_map_le (X : ProbDist γ) (u : γ → α) (v : γ → β) (φ : α → α') (ψ : β → β') :
    mutualInfo (X.map (fun c => (φ (u c), ψ (v c)))) ≤ mutualInfo (X.map (fun c => (u c, v c))) := by
  set J := X.map (fun c => (u c, v c))
  have hJ : X.map (fun c => (φ (u c), ψ (v c))) =
      (((J.map (Prod.map id ψ)).map Prod.swap).map (Prod.map id φ)).map Prod.swap := by
    simp only [J, map_comp_eq]; rfl
  rw [hJ, mutualInfo_swap]
  calc mutualInfo (((J.map (Prod.map id ψ)).map Prod.swap).map (Prod.map id φ))
      ≤ mutualInfo ((J.map (Prod.map id ψ)).map Prod.swap) := mutualInfo_map_right_le _ _
    _ = mutualInfo (J.map (Prod.map id ψ)) := mutualInfo_swap _
    _ ≤ mutualInfo J := mutualInfo_map_right_le _ _

/-- If every atom has mass at most `c > 0`, then `H(P) ≥ -log₂ c`. -/
theorem lf_entropy_ge_of_pmf_le (P : ProbDist α) {c : ℝ} (_hc : 0 < c) (h : ∀ a, P.pmf a ≤ c) :
    -log2 c ≤ shannonEntropy P := by
  have hterm : ∀ a, P.pmf a * (-log2 c) ≤ negPLogP (P.pmf a) := by
    intro a
    rcases (P.nonneg a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp [negPLogP]
    · have hle : log2 (P.pmf a) ≤ log2 c := by
        unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log hpos (h a))
          (Real.log_pos one_lt_two).le
      simp only [negPLogP, not_le.mpr hpos, ite_false]
      nlinarith
  calc -log2 c = ∑ a, P.pmf a * (-log2 c) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    _ ≤ ∑ a, negPLogP (P.pmf a) := Finset.sum_le_sum fun a _ => hterm a
    _ = shannonEntropy P := rfl

end Tools

end InfoTheory.HLL
