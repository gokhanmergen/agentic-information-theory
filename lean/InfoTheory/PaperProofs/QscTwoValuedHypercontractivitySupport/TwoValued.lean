import InfoTheory.PaperProofs.QscTwoValuedHypercontractivitySupport.Basic

/-!
# The two-valued reduction (eqs. (2val-reduction), (Rw) of the paper)

Every nonzero nonnegative two-valued vector is constant or a positive multiple of a vector
with `k ∈ {1, …, m - 1}` entries equal to `t ∈ [0, 1]` and `m - k` entries equal to `1`; on
such a vector `Φ = R_{k/m}(t)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.HypercontractivityRibbonDiscrete
open InfoTheory.Solutions.HypercontractivityRibbonDiscrete

namespace InfoTheory.PaperProofs.QscTwoValuedHypercontractivity

noncomputable section

/-- The vector equal to `a` on `S` and to `b` off `S`. -/
def vecOn {m : ℕ} (S : Finset (Fin m)) (a b : ℝ) : Fin m → ℝ := fun j => if j ∈ S then a else b

/-- The paper's one-variable function `R_w(t)` of eq. (Rw). -/
def Rw (lam p q w t : ℝ) : ℝ :=
  (w * (lam * t + (1 - lam) * (w * t + (1 - w))) ^ q +
      (1 - w) * (lam + (1 - lam) * (w * t + (1 - w))) ^ q) ^ (1 / q) /
    (w * t ^ p + (1 - w)) ^ (1 / p)

lemma sum_vecOn {m : ℕ} (S : Finset (Fin m)) (g : ℝ → ℝ) (a b : ℝ) :
    ∑ j : Fin m, g (vecOn S a b j) = (S.card : ℝ) * g a + ((m : ℝ) - S.card) * g b := by
  classical
  have h1 : ∑ j : Fin m, g (vecOn S a b j) = ∑ j : Fin m, (if j ∈ S then g a else g b) :=
    Finset.sum_congr rfl fun j _ => by unfold vecOn; split_ifs <;> rfl
  rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : (Finset.univ.filter (fun j => j ∈ S)).card = S.card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hc2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j => j ∈ S)
  rw [Finset.card_univ, Fintype.card_fin, hc1] at hc2
  have hc3 : ((Finset.univ.filter (fun j => j ∉ S)).card : ℝ) = (m : ℝ) - S.card := by
    have h' : ((S.card + (Finset.univ.filter (fun j => j ∉ S)).card : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast hc2
    push_cast at h'
    linarith
  rw [hc1, hc3]

lemma avg_vecOn {m : ℕ} (hm : 0 < m) (S : Finset (Fin m)) (a b : ℝ) :
    avg (vecOn S a b) = (S.card / (m : ℝ)) * a + (1 - S.card / (m : ℝ)) * b := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold avg
  have h := sum_vecOn S (fun x : ℝ => x) a b
  rw [h]
  field_simp

lemma meanPow_vecOn {m : ℕ} (hm : 0 < m) (S : Finset (Fin m)) (r a b : ℝ) :
    meanPow r (vecOn S a b) = (S.card / (m : ℝ)) * a ^ r + (1 - S.card / (m : ℝ)) * b ^ r := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold meanPow
  have h := sum_vecOn S (fun x : ℝ => x ^ r) a b
  rw [h]
  field_simp

lemma Tlam_vecOn {m : ℕ} (lam : ℝ) (S : Finset (Fin m)) (a b : ℝ) :
    Tlam lam (vecOn S a b) =
      vecOn S (lam * a + (1 - lam) * avg (vecOn S a b)) (lam * b + (1 - lam) * avg (vecOn S a b)) := by
  funext j
  unfold Tlam vecOn
  split_ifs <;> rfl

lemma vecOn_nonneg {m : ℕ} {S : Finset (Fin m)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ j, 0 ≤ vecOn S a b j := fun j => by unfold vecOn; split_ifs <;> assumption

lemma vecOn_twoValued {m : ℕ} (S : Finset (Fin m)) (a b : ℝ) : IsTwoValued (vecOn S a b) :=
  ⟨a, b, fun j => by unfold vecOn; split_ifs <;> simp⟩

/-- On the partition vector `(t on S, 1 off S)`, `Φ = R_{|S|/m}(t)`. -/
lemma Phi_vecOn {m : ℕ} (hm : 0 < m) (lam p q : ℝ) (S : Finset (Fin m)) (t : ℝ) :
    Phi lam p q (vecOn S t 1) = Rw lam p q (S.card / (m : ℝ)) t := by
  unfold Phi Rw normR
  rw [Tlam_vecOn, avg_vecOn hm, meanPow_vecOn hm, meanPow_vecOn hm]
  congr 2
  · ring_nf
  · simp

lemma single_eq_vecOn {m : ℕ} (i : Fin m) (a c : ℝ) : single i a c = vecOn {i} a c := by
  funext j
  simp [single, vecOn]

lemma vecOn_compl {m : ℕ} (S : Finset (Fin m)) (a b : ℝ) : vecOn S a b = vecOn Sᶜ b a := by
  funext j
  by_cases h : j ∈ S <;> simp [vecOn, h]

/-- `Φ` of the paper's `k = m - 1` vector `(t, …, t, 1)` is `R_{(m-1)/m}(t)`. -/
lemma Phi_topOne {m : ℕ} (hm : 1 ≤ m) (lam p q : ℝ) (i : Fin m) (t : ℝ) :
    Phi lam p q (topOne i t) = Rw lam p q (((m : ℝ) - 1) / (m : ℝ)) t := by
  unfold topOne
  rw [single_eq_vecOn, vecOn_compl, Phi_vecOn (by omega)]
  congr 2
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]

/-- `Φ` of the paper's `k = 1` vector `(t, 1, …, 1)` is `R_{1/m}(t)`. -/
lemma Phi_botOne {m : ℕ} (hm : 1 ≤ m) (lam p q : ℝ) (i : Fin m) (t : ℝ) :
    Phi lam p q (botOne i t) = Rw lam p q (1 / (m : ℝ)) t := by
  unfold botOne
  rw [single_eq_vecOn, Phi_vecOn (by omega), Finset.card_singleton, Nat.cast_one]

/-- For a vector with a positive mean, `‖T_λ f‖_q ≤ ‖f‖_p ↔ Φ(f) ≤ 1`. -/
lemma bound_iff_Phi_le_one {m : ℕ} (hm : 0 < m) {lam p q : ℝ} (hp : 1 ≤ p) {f : Fin m → ℝ}
    (hf : ∀ i, 0 ≤ f i) (havg : 0 < avg f) :
    normR q (Tlam lam f) ≤ normR p f ↔ Phi lam p q f ≤ 1 := by
  have hden : 0 < normR p f := lt_of_lt_of_le havg (avg_le_normR hm hp hf)
  unfold Phi
  rw [div_le_one hden]

lemma avg_pos_of_ne_zero {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) (hne : f ≠ 0) :
    0 < avg f := by
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hm : 0 < m := Fin.pos i
  have hsum : 0 < ∑ j : Fin m, f j :=
    lt_of_lt_of_le (lt_of_le_of_ne (hf i) (Ne.symm hi))
      (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))
  unfold avg
  exact mul_pos (by positivity) hsum

lemma Phi_const {m : ℕ} (hm : 0 < m) (lam : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {c : ℝ}
    (hc : 0 < c) : Phi lam p q (fun _ : Fin m => c) = 1 := by
  have hT : Tlam lam (fun _ : Fin m => c) = fun _ => c := by
    funext y; unfold Tlam; rw [avg_const hm]; ring
  unfold Phi
  rw [hT, normR_const hm hq hc.le, normR_const hm hp hc.le, div_self hc.ne']

/-- **Two-valued reduction (eq. (2val-reduction)).** Every nonzero nonnegative two-valued
vector has `Φ = 1` (constant) or `Φ = R_{k/m}(t)` for some `k ∈ {1, …, m - 1}` and
`t ∈ [0, 1]`. -/
theorem twoValued_reduction {m : ℕ} (hm : 2 ≤ m) {lam p q : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 0 < p) (hq : 0 < q)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) (hne : f ≠ 0) (h2 : IsTwoValued f) :
    Phi lam p q f = 1 ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m - 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        Phi lam p q f = Rw lam p q ((k : ℝ) / (m : ℝ)) t := by
  classical
  have hm0 : 0 < m := by omega
  by_cases hconst : ∀ i j, f i = f j
  · left
    let i0 : Fin m := ⟨0, hm0⟩
    have hfc : f = fun _ => f i0 := funext fun j => hconst j i0
    have hpos : 0 < f i0 := by
      rcases (hf i0).eq_or_lt with h | h
      · exfalso; apply hne; rw [hfc, ← h]; rfl
      · exact h
    rw [hfc]
    exact Phi_const hm0 lam hp hq hpos
  · right
    push Not at hconst
    obtain ⟨i₀, j₀, hij₀⟩ := hconst
    obtain ⟨i, j, hlohi⟩ : ∃ i j, f i < f j := by
      rcases lt_or_gt_of_ne hij₀ with h | h
      · exact ⟨i₀, j₀, h⟩
      · exact ⟨j₀, i₀, h⟩
    have hij : f i ≠ f j := ne_of_lt hlohi
    obtain ⟨a, b, hab⟩ := h2
    have hlo0 : 0 ≤ (f i) := hf i
    have hhi0 : 0 < (f j) := lt_of_le_of_lt hlo0 hlohi
    have hvals : ∀ k, f k = (f i) ∨ f k = (f j) := by
      intro k
      rcases hab k with hk | hk <;> rcases hab i with hi' | hi' <;> rcases hab j with hj' | hj'
      all_goals first
        | exact Or.inl (hk.trans hi'.symm)
        | exact Or.inr (hk.trans hj'.symm)
        | exact absurd (hi'.trans hj'.symm) hij
    let S : Finset (Fin m) := Finset.univ.filter (fun k => f k = (f i))
    have hfS : f = fun k => (f j) * vecOn S ((f i) / (f j)) 1 k := by
      funext k
      unfold vecOn
      by_cases hk : f k = (f i)
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [if_pos hkS, hk]; field_simp
      · have hkS : k ∉ S := fun h => hk (Finset.mem_filter.mp h).2
        rw [if_neg hkS, mul_one]
        exact (hvals k).resolve_left hk
    have hS_ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hS_lt : S.card < m := by
      have hk : j ∉ S := fun h => hij ((Finset.mem_filter.mp h).2).symm
      have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun h => hk (h ▸ Finset.mem_univ j)⟩
      have := Finset.card_lt_card hss
      rwa [Finset.card_univ, Fintype.card_fin] at this
    refine ⟨S.card, Finset.card_pos.mpr hS_ne, by omega, (f i) / (f j), div_nonneg hlo0 hhi0.le,
      (div_le_one hhi0).mpr hlohi.le, ?_⟩
    conv_lhs => rw [hfS]
    rw [Phi_smul hm hlo hhi hp hq hhi0 (vecOn_nonneg (div_nonneg hlo0 hhi0.le) zero_le_one),
      Phi_vecOn hm0]

/-- Converse direction of the reduction: each `R_{k/m}(t)` is `Φ` of a nonzero nonnegative
two-valued vector. -/
theorem Rw_eq_Phi {m : ℕ} {k : ℕ} (hk : k ≤ m - 1) (hm : 1 ≤ m) (lam p q t : ℝ) (ht : 0 ≤ t) :
    ∃ f : Fin m → ℝ, (∀ i, 0 ≤ f i) ∧ f ≠ 0 ∧ IsTwoValued f ∧ 0 < avg f ∧
      Phi lam p q f = Rw lam p q ((k : ℝ) / (m : ℝ)) t := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m)))
    (n := k) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hav : 0 < avg (vecOn S t 1) := by
    rw [avg_vecOn (by omega)]
    have hmr : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hk' : (S.card : ℝ) / m < 1 := by
      rw [div_lt_one hmr, hS]; exact_mod_cast (show k < m by omega)
    have hk0 : 0 ≤ (S.card : ℝ) / m := by positivity
    nlinarith
  refine ⟨vecOn S t 1, vecOn_nonneg ht zero_le_one, ?_, vecOn_twoValued S t 1, hav, ?_⟩
  · intro h
    rw [h] at hav
    simp [avg] at hav
  · rw [Phi_vecOn (by omega), hS]

/-- A uniform bound on all `R_{k/m}` bounds `Φ` on every nonzero nonnegative two-valued
vector (the reduction used in Theorem 3(b)). -/
theorem Phi_twoValued_le_of_Rw_le {m : ℕ} (hm : 2 ≤ m) {lam p q U : ℝ}
    (hlo : -(1 / ((m : ℝ) - 1)) ≤ lam) (hhi : lam ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hU1 : 1 ≤ U)
    (hR : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Rw lam p q ((k : ℝ) / (m : ℝ)) t ≤ U)
    {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i) (hne : f ≠ 0) (h2 : IsTwoValued f) :
    Phi lam p q f ≤ U := by
  rcases twoValued_reduction hm hlo hhi hp hq hf hne h2 with h | ⟨k, hk1, hk2, t, ht0, ht1, h⟩
  · rw [h]; exact hU1
  · rw [h]; exact hR k hk1 hk2 t ht0 ht1

end

end InfoTheory.PaperProofs.QscTwoValuedHypercontractivity
