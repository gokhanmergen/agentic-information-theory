import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Bridge.RateDistortion
import InfoTheory.Bridge.FeedbackConverse
import InfoTheory.Known.Operational

open scoped BigOperators

namespace InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport

open Bridge

variable {Ω A B C D : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

@[simp] theorem map_id' (P : ProbDist A) : P.map id = P := by
  classical
  apply Known.Operational.probDist_eq_of_pmf
  intro a
  simp [ProbDist.map]

@[simp] theorem map_identity (P : ProbDist A) : P.map (fun a => a) = P := map_id' P

theorem map_prod' (P : ProbDist A) (Q : ProbDist B) (f : A → C) (g : B → D) :
    (P.prod Q).map (fun t => (f t.1, g t.2)) = (P.map f).prod (Q.map g) := by
  classical
  apply Known.Operational.probDist_eq_of_pmf
  rintro ⟨c, d⟩
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h₁ : f a = c <;> by_cases h₂ : g b = d <;> simp [h₁, h₂]

theorem sum_map (P : ProbDist A) (f : A → B) (g : B → ℝ) :
    ∑ b, (P.map f).pmf b * g b = ∑ a, P.pmf a * g (f a) :=
  (sum_pmf_mul_comp P f g).symm

noncomputable def H (P : ProbDist Ω) (f : Ω → A) : ℝ := shannonEntropy (P.map f)

noncomputable def Hc (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) : ℝ :=
  condEntropy (P.map (fun s => (f s, g s)))

noncomputable def I (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) : ℝ :=
  mutualInfo (P.map (fun s => (f s, g s)))

@[simp] theorem fst_map_pair (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) :
    (P.map (fun s => (f s, g s))).fst = P.map f := by
  rw [← Known.Operational.map_fst_eq_fst, map_comp_eq]
  rfl

@[simp] theorem snd_map_pair (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) :
    (P.map (fun s => (f s, g s))).snd = P.map g := by
  rw [← Known.Operational.map_snd_eq_snd, map_comp_eq]
  rfl

theorem Hc_eq (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) :
    Hc P f g = H P (fun s => (f s, g s)) - H P g := by
  simp [Hc, H, condEntropy]

theorem H_swap (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) :
    H P (fun s => (f s, g s)) = H P (fun s => (g s, f s)) := by
  unfold H
  rw [show (fun s => (g s, f s)) = Prod.swap ∘ (fun s => (f s, g s)) from rfl,
    ← map_comp_eq]
  exact (shannonEntropy_swap _).symm

theorem I_eq (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) :
    I P f g = H P f - Hc P f g := by
  rw [Hc_eq]
  simp [I, H, mutualInfo]
  ring

theorem I_symm (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) : I P f g = I P g f := by
  simp only [I, mutualInfo, fst_map_pair, snd_map_pair]
  change H P f + H P g - H P (fun s => (f s, g s)) = _
  rw [H_swap P f g, add_comm]
  rfl

theorem Hc_nonneg (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) : 0 ≤ Hc P f g :=
  condEntropy_nonneg _

theorem Hc_le_H (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) : Hc P f g ≤ H P f := by
  simpa [Hc, H] using condEntropy_le_shannonEntropy (P.map (fun s => (f s, g s)))

theorem Hc_card [Nonempty A] (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) :
    Hc P f g ≤ log2 (Fintype.card A) :=
  condEntropy_le_log2_card _

theorem H_le_of_fun (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) (r : B → A)
    (h : ∀ s, P.pmf s ≠ 0 → f s = r (g s)) : H P f ≤ H P g := by
  unfold H
  rw [Known.Operational.map_congr_of_support P (g := r ∘ g) h, ← map_comp_eq]
  exact shannonEntropy_map_le r _

theorem H_eq_of_fun (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) (r : B → A) (t : A → B)
    (hr : ∀ s, P.pmf s ≠ 0 → f s = r (g s))
    (ht : ∀ s, P.pmf s ≠ 0 → g s = t (f s)) : H P f = H P g :=
  le_antisymm (H_le_of_fun P f g r hr) (H_le_of_fun P g f t ht)

theorem Hc_le_of_fun (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) (c : Ω → C)
    (r : B → C → A) (h : ∀ s, P.pmf s ≠ 0 → f s = r (g s) (c s)) :
    Hc P f c ≤ Hc P g c := by
  simp only [Hc_eq]
  exact sub_le_sub_right
    (H_le_of_fun P _ _ (fun t => (r t.1 t.2, t.2)) (fun s hs => by rw [h s hs])) _

theorem Hc_chain (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) (c : Ω → C) :
    Hc P (fun s => (f s, g s)) c = Hc P f (fun s => (g s, c s)) + Hc P g c := by
  simp only [Hc_eq]
  have h := H_eq_of_fun P (fun s => ((f s, g s), c s)) (fun s => (f s, g s, c s))
    (fun t => ((t.1, t.2.1), t.2.2)) (fun t => (t.1.1, t.1.2, t.2))
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [h]
  ring

theorem Hc_drop (P : ProbDist Ω) (f : Ω → A) (g : Ω → B) (c : Ω → C)
    (r : B → C) (h : ∀ s, P.pmf s ≠ 0 → c s = r (g s)) : Hc P f g ≤ Hc P f c := by
  unfold Hc
  refine (condEntropy_le_map_right (P.map fun s => (f s, g s)) r).trans_eq ?_
  congr 1
  rw [map_comp_eq]
  exact Known.Operational.map_congr_of_support P (fun s hs => by simp [h s hs])

theorem Hc_pi_le (P : ProbDist Ω) {n : ℕ} (f : Ω → Fin n → A) (g : Ω → B) :
    Hc P f g ≤ ∑ i, Hc P (fun s => f s i) g := by
  unfold Hc
  simpa only [map_comp_eq, Function.comp_def] using
    condEntropy_pi_le_sum n (P.map (fun s => (f s, g s)))

theorem H_pi_le (P : ProbDist Ω) {n : ℕ} (f : Ω → Fin n → A) :
    H P f ≤ ∑ i, H P (fun s => f s i) := by
  unfold H
  simpa only [map_comp_eq, Function.comp_def] using shannonEntropy_pi_le_sum n (P.map f)

def history {n : ℕ} (i : Fin n) (f : Fin n → A) (j : Fin i.val) : A :=
  f ⟨j.val, j.isLt.trans i.isLt⟩

def splitLast (n : ℕ) : (Fin (n + 1) → A) ≃ (Fin n → A) × A where
  toFun f := (Fin.init f, f (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := by simp

theorem Hc_pi_chain (P : ProbDist Ω) {n : ℕ} (f : Ω → Fin n → A) (g : Ω → B) :
    Hc P f g = ∑ i : Fin n, Hc P (fun s => f s i) (fun s => (history i (f s), g s)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Hc_eq, sub_eq_zero]
    exact H_eq_of_fun P _ _ (fun b => ((fun i : Fin 0 => Fin.elim0 i), b)) Prod.snd (fun s _ => by congr 1; funext i; exact Fin.elim0 i)
      (fun _ _ => rfl)
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit : Hc P f g = Hc P (fun s => (f s (Fin.last n), Fin.init (f s))) g :=
      le_antisymm (Hc_le_of_fun P _ _ g (fun t _ => Fin.snoc t.2 t.1)
        (fun s _ => (Fin.snoc_init_self (f s)).symm))
        (Hc_le_of_fun P _ _ g (fun f _ => (f (Fin.last n), Fin.init f)) (fun _ _ => rfl))
    rw [hsplit, Hc_chain, ih (fun s => Fin.init (f s)), add_comm]
    rfl

/-- Extend a variable by drawing from a finite conditional law. -/
def extend (P : ProbDist A) (K : A → ProbDist B) : ProbDist (A × B) :=
  (⟨fun a b => (K a).pmf b, fun a => (K a).nonneg, fun a => (K a).sum_one⟩ : DMC A B).joint P

@[simp] theorem extend_pmf (P : ProbDist A) (K : A → ProbDist B) (a : A) (b : B) :
    (extend P K).pmf (a, b) = P.pmf a * (K a).pmf b := rfl

@[simp] theorem extend_fst (P : ProbDist A) (K : A → ProbDist B) : (extend P K).fst = P :=
  dmc_joint_fst _ _

theorem extend_entropy (P : ProbDist A) (K : A → ProbDist B) :
    shannonEntropy (extend P K) =
      shannonEntropy P + ∑ a, P.pmf a * shannonEntropy (K a) := by
  exact dmc_joint_shannonEntropy _ _

noncomputable def row (P : ProbDist (A × B)) [Nonempty B] (a : A) : ProbDist B :=
  if h : P.fst.pmf a = 0 then ProbDist.uniform else
    ⟨fun b => P.pmf (a, b) / P.fst.pmf a, fun b => div_nonneg (P.nonneg _) (P.fst.nonneg _),
      by rw [← Finset.sum_div]; exact div_self h⟩

theorem extend_row [Nonempty B] (P : ProbDist (A × B)) : extend P.fst (row P) = P := by
  classical
  apply Known.Operational.probDist_eq_of_pmf
  rintro ⟨a, b⟩
  rw [extend_pmf, row]
  split_ifs with h
  · have hb : P.pmf (a, b) ≤ P.fst.pmf a :=
      Finset.single_le_sum (f := fun b => P.pmf (a, b))
        (fun b _ => P.nonneg _) (Finset.mem_univ b)
    rw [h, zero_mul]
    exact (le_antisymm (hb.trans_eq h) (P.nonneg _)).symm
  · field_simp

theorem condEntropy_extend (P : ProbDist A) (K : A → ProbDist B) :
    condEntropy ((extend P K).map Prod.swap) = ∑ a, P.pmf a * shannonEntropy (K a) := by
  rw [condEntropy, snd_map_swap, extend_fst, shannonEntropy_swap, extend_entropy]
  ring

theorem map_extend (P : ProbDist A) (K : A → ProbDist B) (f : A → C) (g : A → B → D)
    (L : C → ProbDist D) (hl : ∀ a, (K a).map (g a) = L (f a)) :
    (extend P K).map (fun t => (f t.1, g t.1 t.2)) = extend (P.map f) L := by
  classical
  apply Known.Operational.probDist_eq_of_pmf
  rintro ⟨c, d⟩
  simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq, extend_pmf]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : f a = c
  · have hh := congrArg (fun p : ProbDist D => p.pmf d) (hl a)
    change (∑ b, if g a b = d then (K a).pmf b else 0) = (L (f a)).pmf d at hh
    simp only [ha, true_and, ite_true] at *
    rw [← hh, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  · simp [ha]

theorem sum_extend (P : ProbDist A) (K : A → ProbDist B) (f : A → B → ℝ) :
    ∑ t, (extend P K).pmf t * f t.1 t.2 = ∑ a, P.pmf a * ∑ b, (K a).pmf b * f a b := by
  rw [Fintype.sum_prod_type]
  simp_rw [extend_pmf, Finset.mul_sum, mul_assoc]

@[simp] theorem prod_fst' (P : ProbDist A) (Q : ProbDist B) : (P.prod Q).fst = P :=
  extend_fst P (fun _ => Q)

@[simp] theorem prod_snd' (P : ProbDist A) (Q : ProbDist B) : (P.prod Q).snd = Q := by
  apply Known.Operational.probDist_eq_of_pmf
  intro b
  change ∑ a, P.pmf a * Q.pmf b = _
  rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem map_equiv_pmf (P : ProbDist A) (e : A ≃ B) (b : B) :
    (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  change (∑ a, if e a = b then P.pmf a else 0) = _
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    exact ite_eq_right (fun h => ha (e.eq_symm_apply.mpr h))
  · simp

theorem map_uniform_equiv [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (ProbDist.uniform : ProbDist A).map e = ProbDist.uniform := by
  apply Known.Operational.probDist_eq_of_pmf
  intro b
  rw [map_equiv_pmf]
  simp [ProbDist.uniform, Fintype.card_congr e]

theorem prod_uniform [Nonempty A] [Nonempty B] :
    (ProbDist.uniform : ProbDist A).prod (ProbDist.uniform : ProbDist B) = ProbDist.uniform := by
  apply Known.Operational.probDist_eq_of_pmf
  rintro ⟨a, b⟩
  simp [ProbDist.uniform, ProbDist.prod, Fintype.card_prod, Nat.cast_mul, mul_comm]

theorem H_push (P : ProbDist Ω) (f : Ω → A) (g : A → B) :
    H (P.map f) g = H P (g ∘ f) := by simp only [H, map_comp_eq]

theorem Hc_push (P : ProbDist Ω) (f : Ω → A) (g : A → B) (h : A → C) :
    Hc (P.map f) g h = Hc P (g ∘ f) (h ∘ f) := by simp only [Hc, map_comp_eq]; rfl

@[simp] theorem H_const (P : ProbDist Ω) (a : A) : H P (fun _ => a) = 0 :=
  Known.Operational.shannonEntropy_map_const P a

theorem Hc_const_right (P : ProbDist Ω) (f : Ω → A) (b : B) :
    Hc P f (fun _ => b) = H P f := by
  rw [Hc_eq, H_const, sub_zero]
  exact H_eq_of_fun P _ _ (fun a => (a, b)) Prod.fst (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable def fair : ProbDist Bool := ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)

@[simp] theorem fair_pmf (b : Bool) : fair.pmf b = 1 / 2 := by
  cases b <;> norm_num [fair, ProbDist.bernoulli]

theorem fair_uniform : fair = ProbDist.uniform := by
  apply Known.Operational.probDist_eq_of_pmf
  intro b
  simp [ProbDist.uniform]

theorem fair_entropy : shannonEntropy fair = 1 := by
  rw [fair, Known.shannonEntropy_bernoulli, Known.binaryEntropy_half]

abbrev Mask (n : ℕ) := Fin n → Bool

noncomputable def fairMask (n : ℕ) : ProbDist (Mask n) := ProbDist.uniform

theorem fairMask_pmf (n : ℕ) (b : Mask n) : (fairMask n).pmf b = (1 / 2 : ℝ) ^ n := by
  simp [fairMask, ProbDist.uniform, Nat.cast_pow]

theorem fairMask_entropy (n : ℕ) : shannonEntropy (fairMask n) = n := by
  rw [fairMask, Known.shannonEntropy_uniform]
  simp [Nat.cast_pow, log2, Real.log_pow,
    mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]

theorem fairMask_split (n : ℕ) :
    (fairMask (n + 1)).map (splitLast n) = (fairMask n).prod fair := by
  rw [fairMask, map_uniform_equiv, fair_uniform, fairMask, prod_uniform]

theorem fairMask_coord {n : ℕ} (i : Fin n) :
    (fairMask n).map (fun b => b i) = fair := by
  classical
  let e := Equiv.piSplitAt (β := fun _ : Fin n => Bool) i
  have h : (fairMask n).map e = fair.prod (ProbDist.uniform :
      ProbDist (∀ j : {j : Fin n // j ≠ i}, Bool)) := by
    rw [fairMask, map_uniform_equiv, fair_uniform, prod_uniform]
  change (fairMask n).map (Prod.fst ∘ e) = fair
  rw [← map_comp_eq, h, Known.Operational.map_fst_eq_fst, prod_fst']

end InfoTheory.Solutions.WiretapWithFeedbackCapacitySupport
