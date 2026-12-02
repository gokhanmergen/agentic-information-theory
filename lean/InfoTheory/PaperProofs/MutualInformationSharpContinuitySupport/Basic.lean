import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Known.Entropy

/-!
# Basic toolkit for the sharp MI / CMI continuity formalization

* `Hf R f`: entropy of the random variable `f(ω)` under a joint law `R` on a finite sample
  space, with factor-monotonicity, invariance under re-encodings, subadditivity and
  submodularity (strong subadditivity).
* `push v g`, `Sent v g`: pushforward and "unnormalized entropy" of a nonnegative weight
  function `v`, with the scaling rule `Sent (c • v) g = c Sent v g + negPLogP c · ∑ v`.
* `Jcmi v`: the unnormalized conditional mutual information functional, `Jcmi P.pmf = I(X;Y|Z)_P`
  and `Jcmi (c • v) = c Jcmi v`.
* Elementary facts about `negPLogP`: scaling, concavity, decreasing increments.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MutualInformationSharpContinuity

/-! ### `negPLogP` -/

lemma nplp_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    negPLogP (p * q) = p * negPLogP q + q * negPLogP p := by
  rw [Known.negPLogP_eq_negMulLog (mul_nonneg hp hq), Known.negPLogP_eq_negMulLog hp,
    Known.negPLogP_eq_negMulLog hq, Real.negMulLog_mul]
  ring

lemma nplp_concave : ConcaveOn ℝ (Set.Ici 0) negPLogP := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hinv : (0 : ℝ) ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt hlog2)
  have hscaled : ConcaveOn ℝ (Set.Ici 0) (fun x => (Real.log 2)⁻¹ * Real.negMulLog x) :=
    Real.concaveOn_negMulLog.smul hinv
  refine hscaled.congr fun x hx => ?_
  rw [Known.negPLogP_eq_negMulLog (Set.mem_Ici.mp hx)]
  ring

lemma nplp_zero : negPLogP 0 = 0 := by simp [negPLogP]

lemma nplp_one : negPLogP 1 = 0 := by simp [negPLogP, log2]

/-- Decreasing increments of the concave function `negPLogP`:
for `0 ≤ a ≤ c` and `t ≥ 0`, `n(c + t) - n(c) ≤ n(a + t) - n(a)`. -/
lemma nplp_incr {a c t : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (ht : 0 ≤ t) :
    negPLogP (c + t) - negPLogP c ≤ negPLogP (a + t) - negPLogP a := by
  rcases eq_or_lt_of_le (add_nonneg (sub_nonneg.mpr hac) ht) with h0 | hpos
  · have hct : c - a + t = 0 := h0.symm
    have ht0 : t = 0 := by linarith [sub_nonneg.mpr hac]
    subst ht0; simp
  · set L := c - a + t with hL
    have hmem : ∀ x, 0 ≤ x → x ∈ Set.Ici (0 : ℝ) := fun x hx => hx
    -- a + t = λ a + (1-λ)(c+t),  c = (1-λ) a + λ (c+t), with λ = (c - a)/L
    have hs1 : (c - a) / L + t / L = 1 := by rw [← add_div, div_self hpos.ne']
    have hs2 : t / L + (c - a) / L = 1 := by rw [add_comm]; exact hs1
    have h1 := nplp_concave.2 (hmem a ha) (hmem (c + t) (by linarith))
      (div_nonneg (sub_nonneg.mpr hac) hpos.le) (div_nonneg ht hpos.le) hs1
    have h2 := nplp_concave.2 (hmem a ha) (hmem (c + t) (by linarith))
      (div_nonneg ht hpos.le) (div_nonneg (sub_nonneg.mpr hac) hpos.le) hs2
    have e1 : ((c - a) / L) • a + (t / L) • (c + t) = a + t := by
      simp only [smul_eq_mul]; field_simp; rw [hL]; ring
    have e2 : (t / L) • a + ((c - a) / L) • (c + t) = c := by
      simp only [smul_eq_mul]; field_simp; rw [hL]; ring
    rw [e1] at h1
    rw [e2] at h2
    simp only [smul_eq_mul] at h1 h2
    have hsum := add_le_add h1 h2
    have eq : (c - a) / L * negPLogP a + t / L * negPLogP (c + t) +
        (t / L * negPLogP a + (c - a) / L * negPLogP (c + t)) =
        ((c - a) / L + t / L) * (negPLogP a + negPLogP (c + t)) := by ring
    rw [eq, hs1, one_mul] at hsum
    linarith

/-! ### Entropy of functions of a sample space -/

section Hf

variable {Ω : Type*} [Fintype Ω]

/-- Entropy `H(f(ω))` of a random variable `f` under the joint law `R`. -/
noncomputable def Hf (R : ProbDist Ω) {T : Type*} [Fintype T] (f : Ω → T) : ℝ :=
  shannonEntropy (R.map f)

lemma Hf_le_of_factor (R : ProbDist Ω) {T U : Type*} [Fintype T] [Fintype U]
    (f : Ω → T) (g : Ω → U) (e : T → U) (h : ∀ ω, g ω = e (f ω)) : Hf R g ≤ Hf R f := by
  have hg : g = e ∘ f := funext h
  unfold Hf
  rw [hg, ← map_comp_eq]
  exact shannonEntropy_map_le e _

lemma Hf_eq_of_factor (R : ProbDist Ω) {T U : Type*} [Fintype T] [Fintype U]
    (f : Ω → T) (g : Ω → U) (e : T → U) (e' : U → T) (h1 : ∀ ω, g ω = e (f ω))
    (h2 : ∀ ω, f ω = e' (g ω)) : Hf R g = Hf R f :=
  le_antisymm (Hf_le_of_factor R f g e h1) (Hf_le_of_factor R g f e' h2)

lemma Hf_nonneg (R : ProbDist Ω) {T : Type*} [Fintype T] (f : Ω → T) : 0 ≤ Hf R f :=
  shannonEntropy_nonneg _

lemma probDist_ext {ι : Type*} [Fintype ι] {P Q : ProbDist ι}
    (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q; congr; funext x; exact h x

lemma fst_eq_map_fst {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.fst = P.map Prod.fst := by
  classical
  refine probDist_ext fun a => ?_
  simp only [ProbDist.fst, ProbDist.map]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma snd_eq_map_snd {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  classical
  refine probDist_ext fun b => ?_
  simp only [ProbDist.snd, ProbDist.map]
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Subadditivity `H(f, g) ≤ H(f) + H(g)`. -/
lemma Hf_pair_le (R : ProbDist Ω) {A B : Type*} [Fintype A] [Fintype B]
    (f : Ω → A) (g : Ω → B) : Hf R (fun ω => (f ω, g ω)) ≤ Hf R f + Hf R g := by
  have h := shannonEntropy_subadd (R.map (fun ω => (f ω, g ω)))
  rw [fst_eq_map_fst, snd_eq_map_snd, map_comp_eq, map_comp_eq] at h
  exact h

/-- Submodularity (strong subadditivity) `H(f,g,h) + H(h) ≤ H(f,h) + H(g,h)`. -/
lemma Hf_submod (R : ProbDist Ω) {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    Hf R (fun ω => (f ω, g ω, h ω)) + Hf R h ≤
      Hf R (fun ω => (f ω, h ω)) + Hf R (fun ω => (g ω, h ω)) := by
  have hc := condMutualInfo_nonneg (R.map (fun ω => (f ω, g ω, h ω)))
  unfold condMutualInfo at hc
  simp only [map_comp_eq] at hc
  unfold Hf
  have e1 : R.map ((fun t : A × B × C => (t.1, t.2.2)) ∘ fun ω => (f ω, g ω, h ω)) =
      R.map (fun ω => (f ω, h ω)) := rfl
  have e2 : R.map ((fun t : A × B × C => (t.2.1, t.2.2)) ∘ fun ω => (f ω, g ω, h ω)) =
      R.map (fun ω => (g ω, h ω)) := rfl
  have e3 : R.map ((fun t : A × B × C => t.2.2) ∘ fun ω => (f ω, g ω, h ω)) = R.map h := rfl
  rw [e1, e2, e3] at hc
  linarith

end Hf

/-! ### Pushforwards and unnormalized entropies of weight functions -/

section Push

variable {α : Type*} [Fintype α]

open Classical in
/-- Pushforward of a weight function `v` along `g`. -/
noncomputable def push (v : α → ℝ) {T : Type*} (g : α → T) (t : T) : ℝ :=
  ∑ a, if g a = t then v a else 0

/-- Unnormalized entropy `∑_t n((g_* v)(t))`. -/
noncomputable def Sent (v : α → ℝ) {T : Type*} [Fintype T] (g : α → T) : ℝ :=
  ∑ t, negPLogP (push v g t)

lemma push_nonneg {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) {T : Type*} (g : α → T) (t : T) :
    0 ≤ push v g t := by
  unfold push
  exact Finset.sum_nonneg fun a _ => by split_ifs; exact hv a; exact le_rfl

lemma sum_push (v : α → ℝ) {T : Type*} [Fintype T] (g : α → T) :
    ∑ t, push v g t = ∑ a, v a := by
  classical
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro t _ ht; simp [Ne.symm ht]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma push_smul (c : ℝ) (v : α → ℝ) {T : Type*} (g : α → T) (t : T) :
    push (fun a => c * v a) g t = c * push v g t := by
  unfold push
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

lemma push_add (v w : α → ℝ) {T : Type*} (g : α → T) (t : T) :
    push (fun a => v a + w a) g t = push v g t + push w g t := by
  unfold push
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

lemma Sent_smul {c : ℝ} (hc : 0 ≤ c) {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) {T : Type*} [Fintype T]
    (g : α → T) :
    Sent (fun a => c * v a) g = c * Sent v g + negPLogP c * ∑ a, v a := by
  unfold Sent
  simp_rw [push_smul, nplp_mul hc (push_nonneg hv g _), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_push]
  ring

lemma map_pmf_eq_push (P : ProbDist α) {T : Type*} [Fintype T] (g : α → T) (t : T) :
    (P.map g).pmf t = push P.pmf g t := by
  unfold push ProbDist.map
  rfl

lemma shannonEntropy_map_eq_Sent (P : ProbDist α) {T : Type*} [Fintype T] (g : α → T) :
    shannonEntropy (P.map g) = Sent P.pmf g := by
  unfold shannonEntropy Sent
  simp_rw [map_pmf_eq_push]

lemma push_id (v : α → ℝ) (a : α) : push v id a = v a := by
  classical
  unfold push
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Sent_id (v : α → ℝ) : Sent v (id : α → α) = ∑ a, negPLogP (v a) := by
  unfold Sent; simp_rw [push_id]

lemma Sent_nonneg {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (hv1 : ∑ a, v a ≤ 1) {T : Type*} [Fintype T]
    (g : α → T) : 0 ≤ Sent v g := by
  unfold Sent
  refine Finset.sum_nonneg fun t _ => negPLogP_nonneg ?_
  calc push v g t ≤ ∑ t', push v g t' :=
        Finset.single_le_sum (fun t' _ => push_nonneg hv g t') (Finset.mem_univ t)
    _ = ∑ a, v a := sum_push v g
    _ ≤ 1 := hv1

end Push

/-! ### The unnormalized CMI functional -/

section Jcmi

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Projections of a triple `(x, y, z)`. -/
def pXZ : α × β × γ → α × γ := fun t => (t.1, t.2.2)
def pYZ : α × β × γ → β × γ := fun t => (t.2.1, t.2.2)
def pZ : α × β × γ → γ := fun t => t.2.2

/-- Unnormalized conditional mutual information of a weight function on `α × β × γ`. -/
noncomputable def Jcmi (v : α × β × γ → ℝ) : ℝ :=
  Sent v (pXZ (β := β)) + Sent v (pYZ (α := α)) - Sent v (id : α × β × γ → α × β × γ) -
    Sent v (pZ (α := α) (β := β))

lemma condMutualInfo_eq_Jcmi (P : ProbDist (α × β × γ)) : condMutualInfo P = Jcmi P.pmf := by
  unfold condMutualInfo Jcmi
  simp only
  rw [shannonEntropy_map_eq_Sent, shannonEntropy_map_eq_Sent, shannonEntropy_map_eq_Sent,
    Sent_id]
  rfl

lemma Jcmi_smul {c : ℝ} (hc : 0 ≤ c) {v : α × β × γ → ℝ} (hv : ∀ a, 0 ≤ v a) :
    Jcmi (fun a => c * v a) = c * Jcmi v := by
  unfold Jcmi
  rw [Sent_smul hc hv, Sent_smul hc hv, Sent_smul hc hv, Sent_smul hc hv]
  ring

end Jcmi

end InfoTheory.PaperProofs.MutualInformationSharpContinuity
