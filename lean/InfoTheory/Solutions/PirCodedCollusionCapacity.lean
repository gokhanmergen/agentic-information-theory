import Mathlib.LinearAlgebra.Lagrange
import InfoTheory.Problems.PirCodedCollusionCapacity
import InfoTheory.Known.Certificates.PirCodedCollusionCapacity
import InfoTheory.Known.Entropy
import InfoTheory.Bridge.CoverThomas

/-!
# Resolution of the Asymptotic MDS-TPIR Capacity Conjecture

We prove `InfoTheory.Problems.PirCodedCollusionCapacity.Statement`: for all integers
`1 ≤ K`, `1 ≤ T` with `K + T - 1 < N`,
`C_∞(N, K, T) = 1 - (K + T - 1) / N`.

1. **General (nonlinear) finite-`M` converse** (`rate_le_asymp_plus_inv_M`):
   For every valid (possibly nonlinear, asymmetric) MDS-TPIR scheme over any finite field `F`
   with `M ≥ 1` files,
   `R ≤ 1 - (K + T - 1) / N + (K * T) / (N * M)`.
   The proof uses only elementary Shannon inequalities (conditioning reduces entropy, chain rule,
   subadditivity), answer determinism on `(K - 1)` servers, `T`-privacy on the remaining `T`
   servers of a `(K + T - 1)`-subset `E`, the MDS property on a `K`-subset `K_set ⊆ E`, and
   correctness, averaged over all `(E, K_set)`. Taking `M → ∞` yields
   `C_∞(N, K, T) ≤ 1 - (K + T - 1) / N`.

2. **Star-product achievability** (`star_product_hasRate`):
   For every `M ≥ 1`, an explicit linear star-product scheme over `ZMod p` (`p ≥ N` prime)
   with `L = N - (K + T - 1)` stripes and `K` rounds achieves rate `1 - (K + T - 1) / N`,
   yielding `1 - (K + T - 1) / N ≤ C_∞(N, K, T)`.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.PirCodedCollusionCapacity

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.PirCodedCollusionCapacity
open InfoTheory.Known.Certificates.PirCodedCollusionCapacity

/-! ### Section 1: Elementary Shannon entropy toolkit for deterministic functions on `P : ProbDist Ω` -/

section EntropyHelpers

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Shannon entropy of a random variable `f : Ω → α` under `P : ProbDist Ω`. -/
noncomputable def Hrv (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  shannonEntropy (P.map f)

/-- Conditional entropy `H(f | g) = H(f, g) - H(g)` under `P : ProbDist Ω`. -/
noncomputable def Hcond (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  Hrv P (fun ω => (f ω, g ω)) - Hrv P g

private lemma probDist_eq_of_pmf {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q
  congr 1
  exact funext h

private lemma mapPair_snd (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    (P.mapPair f g).snd = P.map g := by
  classical
  apply probDist_eq_of_pmf
  intro b
  simp only [ProbDist.snd, ProbDist.mapPair, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : g ω = b
  · rw [Finset.sum_eq_single (f ω)]
    · simp [h]
    · intro a _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro a _; simp [h]

private lemma Hcond_eq_condEntropy (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    Hcond P f g = condEntropy (P.mapPair f g) := by
  unfold Hcond Hrv condEntropy ProbDist.mapPair
  rw [show (P.map (fun ω => (f ω, g ω))).snd = P.map g from mapPair_snd P f g]

private lemma Hrv_le_of_comp (P : ProbDist Ω) (g : Ω → β) (h : β → α) :
    Hrv P (h ∘ g) ≤ Hrv P g := by
  unfold Hrv
  rw [← map_comp_eq P g h]
  exact shannonEntropy_map_le h (P.map g)

private lemma Hrv_eq_of_equiv (P : ProbDist Ω) (f : Ω → α) (e : α ≃ β) :
    Hrv P (e ∘ f) = Hrv P f := by
  unfold Hrv
  rw [← map_comp_eq P f e]
  exact shannonEntropy_map_equiv e (P.map f)

private lemma Hrv_eq_of_factors (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (h₁ : β → α) (h₂ : α → β) (hf : f = h₁ ∘ g) (hg : g = h₂ ∘ f) :
    Hrv P f = Hrv P g :=
  le_antisymm (hf ▸ Hrv_le_of_comp P g h₁) (hg ▸ Hrv_le_of_comp P f h₂)

private lemma Hrv_le_log2_card [Nonempty α] (P : ProbDist Ω) (f : Ω → α) :
    Hrv P f ≤ log2 (Fintype.card α : ℝ) :=
  shannonEntropy_le_log2_card (P.map f)

private lemma Hcond_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    0 ≤ Hcond P f g := by
  rw [Hcond_eq_condEntropy]
  exact condEntropy_nonneg _

private lemma Hcond_le_log2_card [Nonempty α] (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    Hcond P f g ≤ log2 (Fintype.card α : ℝ) := by
  rw [Hcond_eq_condEntropy]
  exact condEntropy_le_log2_card _

private lemma Hcond_cond_reduces (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (k : Ω → γ) :
    Hcond P f (fun ω => (g ω, k ω)) ≤ Hcond P f g := by
  let Q : ProbDist (α × γ × β) := P.map (fun ω => (f ω, k ω, g ω))
  have hmi : 0 ≤ condMutualInfo Q := condMutualInfo_nonneg Q
  unfold condMutualInfo at hmi
  dsimp only at hmi
  have h1 : Q.map (fun t => (t.1, t.2.2)) = P.map (fun ω => (f ω, g ω)) :=
    map_comp_eq P (fun ω => (f ω, k ω, g ω)) (fun t => (t.1, t.2.2))
  have h2 : Q.map (fun t => (t.2.1, t.2.2)) = P.map (fun ω => (k ω, g ω)) :=
    map_comp_eq P (fun ω => (f ω, k ω, g ω)) (fun t => (t.2.1, t.2.2))
  have h3 : Q.map (fun t => t.2.2) = P.map g :=
    map_comp_eq P (fun ω => (f ω, k ω, g ω)) (fun t => t.2.2)
  have hkg : shannonEntropy (P.map (fun ω => (k ω, g ω))) = Hrv P (fun ω => (g ω, k ω)) :=
    Hrv_eq_of_equiv P (fun ω => (g ω, k ω)) (Equiv.prodComm β γ)
  have hQ : shannonEntropy Q = Hrv P (fun ω => (f ω, (g ω, k ω))) :=
    Hrv_eq_of_equiv P (fun ω => (f ω, (g ω, k ω)))
      (Equiv.prodCongr (Equiv.refl α) (Equiv.prodComm β γ))
  rw [h1, h2, h3, hkg, hQ] at hmi
  unfold Hcond Hrv at *
  linarith

private lemma Hcond_cond_le_of_comp (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (k : Ω → γ)
    (h : γ → β) (hgh : g = h ∘ k) :
    Hcond P f k ≤ Hcond P f g := by
  have h1 : Hcond P f (fun ω => (g ω, k ω)) ≤ Hcond P f g := Hcond_cond_reduces P f g k
  have h2 : Hrv P (fun ω => (f ω, (g ω, k ω))) = Hrv P (fun ω => (f ω, k ω)) := by
    apply Hrv_eq_of_factors P _ _ (fun p => (p.1, (h p.2, p.2))) (fun p => (p.1, p.2.2))
    · funext ω; simp [hgh]
    · funext ω; rfl
  have h3 : Hrv P (fun ω => (g ω, k ω)) = Hrv P k := by
    apply Hrv_eq_of_factors P _ _ (fun c => (h c, c)) Prod.snd
    · funext ω; simp [hgh]
    · funext ω; rfl
  unfold Hcond at h1 ⊢
  linarith

private lemma Hcond_cond_eq_of_factors (P : ProbDist Ω) (f : Ω → α) (g₁ : Ω → β) (g₂ : Ω → γ)
    (h₁ : γ → β) (h₂ : β → γ) (hg₁ : g₁ = h₁ ∘ g₂) (hg₂ : g₂ = h₂ ∘ g₁) :
    Hcond P f g₁ = Hcond P f g₂ :=
  le_antisymm (Hcond_cond_le_of_comp P f g₂ g₁ h₂ hg₂) (Hcond_cond_le_of_comp P f g₁ g₂ h₁ hg₁)

private lemma Hcond_le_of_det (P : ProbDist Ω) (f : Ω → α) (f' : Ω → γ) (g : Ω → β)
    (dec : γ × β → α) (hdec : ∀ ω, f ω = dec (f' ω, g ω)) :
    Hcond P f g ≤ Hcond P f' g := by
  unfold Hcond
  have hle : Hrv P (fun ω => (f ω, g ω)) ≤ Hrv P (fun ω => (f' ω, g ω)) := by
    have : (fun ω => (f ω, g ω)) = (fun p : γ × β => (dec p, p.2)) ∘ (fun ω => (f' ω, g ω)) := by
      funext ω; simp [hdec ω]
    rw [this]
    exact Hrv_le_of_comp P _ _
  linarith

private lemma Hcond_eq_of_det_iff (P : ProbDist Ω) (f₁ : Ω → α) (f₂ : Ω → γ) (g : Ω → β)
    (d₁ : γ × β → α) (d₂ : α × β → γ)
    (h₁ : ∀ ω, f₁ ω = d₁ (f₂ ω, g ω)) (h₂ : ∀ ω, f₂ ω = d₂ (f₁ ω, g ω)) :
    Hcond P f₁ g = Hcond P f₂ g :=
  le_antisymm (Hcond_le_of_det P f₁ f₂ g d₁ h₁) (Hcond_le_of_det P f₂ f₁ g d₂ h₂)

private lemma Hcond_chain (P : ProbDist Ω) (f₁ : Ω → α) (f₂ : Ω → γ) (g : Ω → β) :
    Hcond P (fun ω => (f₁ ω, f₂ ω)) g =
      Hcond P f₁ g + Hcond P f₂ (fun ω => (f₁ ω, g ω)) := by
  unfold Hcond
  let e : (α × γ) × β ≃ γ × (α × β) :=
    { toFun := fun p => (p.1.2, (p.1.1, p.2))
      invFun := fun p => ((p.2.1, p.1), p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hassoc : Hrv P (fun ω => ((f₁ ω, f₂ ω), g ω)) = Hrv P (fun ω => (f₂ ω, (f₁ ω, g ω))) :=
    (Hrv_eq_of_equiv P (fun ω => ((f₁ ω, f₂ ω), g ω)) e).symm
  linarith

/-- Subadditivity of conditional entropy over a finite family indexed by a `Finset`. -/
private lemma Hcond_subadd_finset {ι : Type*} [DecidableEq ι] {τ : ι → Type*}
    [∀ i, Fintype (τ i)] (P : ProbDist Ω) (s : Finset ι) (f : ∀ i, Ω → τ i) (g : Ω → β) :
    Hcond P (fun ω (i : ↥s) => f i.1 ω) g ≤ ∑ i ∈ s, Hcond P (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Hcond P (fun ω (i : ↥(∅ : Finset ι)) => f i.1 ω) g = 0 := by
      unfold Hcond
      have heq : Hrv P (fun ω => (fun (i : ↥(∅ : Finset ι)) => f i.1 ω, g ω)) = Hrv P g := by
        apply Hrv_eq_of_factors P _ _
          (fun b => (fun (i : ↥(∅ : Finset ι)) => False.elim (Finset.notMem_empty i.1 i.2), b))
          Prod.snd
        · funext ω; apply Prod.ext
          · funext i; exact False.elim (Finset.notMem_empty i.1 i.2)
          · rfl
        · funext ω; rfl
      linarith
    simp [h0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hstep : Hcond P (fun ω (i : ↥(insert a s)) => f i.1 ω) g =
        Hcond P (fun ω => (f a ω, fun (i : ↥s) => f i.1 ω)) g := by
      apply Hcond_eq_of_det_iff P
        (fun ω (i : ↥(insert a s)) => f i.1 ω)
        (fun ω => (f a ω, fun (i : ↥s) => f i.1 ω)) g
        (fun p i =>
          if h : i.1 = a then cast (congrArg τ h.symm) p.1.1
          else p.1.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩)
        (fun p => (p.1 ⟨a, Finset.mem_insert_self a s⟩,
          fun i => p.1 ⟨i.1, Finset.mem_insert_of_mem i.2⟩))
      · intro ω; funext ⟨i, hi⟩
        by_cases h : i = a
        · subst h; simp
        · simp [h]
      · intro ω; rfl
    rw [hstep, Hcond_chain]
    have hred : Hcond P (fun ω (i : ↥s) => f i.1 ω) (fun ω => (f a ω, g ω)) ≤
        Hcond P (fun ω (i : ↥s) => f i.1 ω) g := by
      have hsw := Hcond_cond_reduces P (fun ω (i : ↥s) => f i.1 ω) g (f a)
      have hcomm : Hcond P (fun ω (i : ↥s) => f i.1 ω) (fun ω => (f a ω, g ω)) =
          Hcond P (fun ω (i : ↥s) => f i.1 ω) (fun ω => (g ω, f a ω)) :=
        Hcond_cond_eq_of_factors P _ _ _ Prod.swap Prod.swap rfl rfl
      linarith
    linarith

/-- Chain-rule bound (elementary Han inequality for codimension-1 subsets):
    `∑ i ∈ s, H(X_s | g, X_{s \ {i}}) ≤ H(X_s | g)`. -/
private lemma Hcond_sum_erase_le {ι : Type*} [DecidableEq ι] (P : ProbDist Ω)
    (s : Finset ι) (f : ι → Ω → α) (g : Ω → β) :
    ∑ i ∈ s, Hcond P (fun ω (j : ↥s) => f j.1 ω)
        (fun ω => (g ω, fun (j : ↥(s.erase i)) => f j.1 ω)) ≤
      Hcond P (fun ω (j : ↥s) => f j.1 ω) g := by
  classical
  let n := s.card
  let e : Fin n ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hsum_eq :
      ∑ i ∈ s, Hcond P (fun ω (j : ↥s) => f j.1 ω)
        (fun ω => (g ω, fun (j : ↥(s.erase i)) => f j.1 ω)) =
      ∑ r : Fin n, Hcond P (fun ω (j : ↥s) => f j.1 ω)
        (fun ω => (g ω, fun (j : ↥(s.erase (e r).1)) => f j.1 ω)) := by
    rw [← Finset.sum_attach s]
    exact (Equiv.sum_comp e (fun x : ↥s =>
      Hcond P (fun ω (j : ↥s) => f j.1 ω)
        (fun ω => (g ω, fun (j : ↥(s.erase x.1)) => f j.1 ω)))).symm
  rw [hsum_eq]
  have hterm : ∀ r : Fin n,
      Hcond P (fun ω (j : ↥s) => f j.1 ω)
        (fun ω => (g ω, fun (j : ↥(s.erase (e r).1)) => f j.1 ω)) ≤
      Hcond P (f (e r).1)
        (fun ω => (g ω, fun (t : Fin r.1) => f (e ⟨t.1, lt_trans t.2 r.2⟩).1 ω)) := by
    intro r
    have h1 :
        Hcond P (fun ω (j : ↥s) => f j.1 ω)
          (fun ω => (g ω, fun (j : ↥(s.erase (e r).1)) => f j.1 ω)) =
        Hcond P (f (e r).1)
          (fun ω => (g ω, fun (j : ↥(s.erase (e r).1)) => f j.1 ω)) := by
      apply Hcond_eq_of_det_iff P
        (fun ω (j : ↥s) => f j.1 ω)
        (f (e r).1)
        (fun ω => (g ω, fun (j : ↥(s.erase (e r).1)) => f j.1 ω))
        (fun p j =>
          if h : j.1 = (e r).1 then p.1
          else p.2.2 ⟨j.1, Finset.mem_erase.mpr ⟨h, j.2⟩⟩)
        (fun p => p.1 (e r))
      · intro ω; funext ⟨j, hj⟩
        by_cases h : j = (e r).1
        · subst h; simp
        · simp [h]
      · intro ω; rfl
    rw [h1]
    apply Hcond_cond_le_of_comp P (f (e r).1) _ _
      (fun p => (p.1, fun (t : Fin r.1) =>
        p.2 ⟨(e ⟨t.1, lt_trans t.2 r.2⟩).1, Finset.mem_erase.mpr ⟨by
          intro heq
          have hinj := e.injective (Subtype.ext heq)
          have : t.1 = r.1 := congrArg Fin.val hinj
          omega, (e ⟨t.1, lt_trans t.2 r.2⟩).2⟩⟩))
    funext ω; rfl
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  have htele : ∀ (m : ℕ) (hm : m ≤ n),
      ∑ r : Fin m, Hcond P (f (e ⟨r.1, lt_of_lt_of_le r.2 hm⟩).1)
        (fun ω => (g ω, fun (t : Fin r.1) => f (e ⟨t.1, lt_of_lt_of_le (lt_trans t.2 r.2) hm⟩).1 ω)) =
      Hcond P (fun ω (t : Fin m) => f (e ⟨t.1, lt_of_lt_of_le t.2 hm⟩).1 ω) g := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      symm
      unfold Hcond
      have heq : Hrv P (fun ω => (fun (t : Fin 0) => f (e ⟨t.1, by omega⟩).1 ω, g ω)) = Hrv P g := by
        apply Hrv_eq_of_factors P _ _ (fun b => (fun t => t.elim0, b)) Prod.snd
        · funext ω; apply Prod.ext
          · funext t; exact t.elim0
          · rfl
        · funext ω; rfl
      linarith
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (Nat.le_of_succ_le hm)
      have hsplit :
          Hcond P (fun ω (t : Fin (m + 1)) => f (e ⟨t.1, lt_of_lt_of_le t.2 hm⟩).1 ω) g =
          Hcond P (fun ω =>
            (fun (t : Fin m) => f (e ⟨t.1, lt_of_lt_of_le (Nat.lt_succ_of_lt t.2) hm⟩).1 ω,
             f (e ⟨m, hm⟩).1 ω)) g := by
        apply Hcond_eq_of_det_iff P
          (fun ω (t : Fin (m + 1)) => f (e ⟨t.1, lt_of_lt_of_le t.2 hm⟩).1 ω)
          (fun ω =>
            (fun (t : Fin m) => f (e ⟨t.1, lt_of_lt_of_le (Nat.lt_succ_of_lt t.2) hm⟩).1 ω,
             f (e ⟨m, hm⟩).1 ω)) g
          (fun p t => if h : t.1 < m then p.1.1 ⟨t.1, h⟩ else p.1.2)
          (fun p => (fun t => p.1 t.castSucc, p.1 (Fin.last m)))
        · intro ω; funext ⟨t, ht⟩
          by_cases h : t < m
          · simp [h]
          · have htm : t = m := by omega
            subst htm; simp
        · intro ω; rfl
      rw [hsplit, Hcond_chain]
      have hcomm :
          Hcond P (f (e ⟨m, hm⟩).1)
            (fun ω => (fun (t : Fin m) => f (e ⟨t.1, lt_of_lt_of_le (Nat.lt_succ_of_lt t.2) hm⟩).1 ω, g ω)) =
          Hcond P (f (e ⟨m, hm⟩).1)
            (fun ω => (g ω, fun (t : Fin m) => f (e ⟨t.1, lt_of_lt_of_le (Nat.lt_succ_of_lt t.2) hm⟩).1 ω)) :=
        Hcond_cond_eq_of_factors P _ _ _ Prod.swap Prod.swap rfl rfl
      rw [hcomm]
      have hcast :
          ∑ r : Fin m, Hcond P (f (e ⟨(r.castSucc).1, lt_of_lt_of_le (r.castSucc).2 hm⟩).1)
            (fun ω => (g ω, fun (t : Fin (r.castSucc).1) =>
              f (e ⟨t.1, lt_of_lt_of_le (lt_trans t.2 (r.castSucc).2) hm⟩).1 ω)) =
          ∑ r : Fin m, Hcond P (f (e ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_succ_le hm)⟩).1)
            (fun ω => (g ω, fun (t : Fin r.1) =>
              f (e ⟨t.1, lt_of_lt_of_le (lt_trans t.2 r.2) (Nat.le_of_succ_le hm)⟩).1 ω)) := rfl
      rw [hcast, hprev]
      rfl
  rw [htele n le_rfl]
  apply le_of_eq
  apply Hcond_eq_of_det_iff P
    (fun ω (t : Fin n) => f (e ⟨t.1, lt_of_lt_of_le t.2 le_rfl⟩).1 ω)
    (fun ω (j : ↥s) => f j.1 ω) g
    (fun p t => p.1 (e t))
    (fun p j => p.1 (e.symm j))
  · intro ω; funext t; rfl
  · intro ω; funext j; simp

end EntropyHelpers

/-! ### Section 2: General (nonlinear) finite-`M` MDS-TPIR converse -/

/-- Main finite-`M` general converse: every valid MDS-TPIR scheme (nonlinear or linear,
    asymmetric or symmetric) over any finite field `F` satisfies
    `R ≤ 1 - (K + T - 1) / N + (K * T) / (N * M)`. -/
theorem rate_le_asymp_plus_inv_M {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {N K T M : ℕ} {R : ℝ}
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hKTN : K + T - 1 < N) (hM : 1 ≤ M)
    (h : HasMDSTPIRRate F N K T M R) :
    R ≤ 1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ) + ((K * T : ℕ) : ℝ) / ((N * M : ℕ) : ℝ) := by
  classical
  obtain ⟨L, numRand, Q, D, G, query, ans, dec,
    hL, hn, hQ, hD, hG, hcorr, hpriv, hpos, hR⟩ := h
  have : Nonempty (Fin numRand) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
  have : ∀ j : Fin N, Nonempty (Fin (D j)) := fun j => ⟨⟨0, hD j⟩⟩
  let DB := Fin M → Fin L → Fin K → F
  let P : ProbDist DB := ProbDist.uniform
  let stored (W : DB) (j : Fin N) (m : Fin M) (ℓ : Fin L) : F :=
    ∑ r : Fin K, W m ℓ r * G r j
  let ansOf (q : Fin N → Fin Q) (W : DB) (j : Fin N) : Fin (D j) :=
    ans j (stored W j) (q j)
  let logq : ℝ := log2 (Fintype.card F : ℝ)
  let Ltilde : ℝ := ((L * K : ℕ) : ℝ) * logq
  let dVec (j : Fin N) : ℝ := log2 (D j : ℝ)
  have hStorageGap : ∀ (B : Finset (Fin N)), B.card = K - 1 →
      ((M * L : ℕ) : ℝ) * logq ≤
      Hcond P (fun W : DB => W) (fun W (j : ↥B) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ) := by
    intro B hB
    unfold Hcond
    have hfull : Hrv P (fun W : DB => (W, fun (j : ↥B) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) =
        Hrv P (fun W : DB => W) := by
      apply Hrv_eq_of_factors P
        (fun W : DB => (W, fun (j : ↥B) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ))
        (fun W : DB => W)
        (fun W => (W, fun (j : ↥B) m ℓ => stored W j.1 m ℓ)) Prod.fst
      · funext W; rfl
      · funext W; rfl
    rw [hfull]
    have hW_ent : Hrv P (fun W : DB => W) = ((M * L * K : ℕ) : ℝ) * logq := by
      have hmap : P.map (fun W : DB => W) = P := by
        apply probDist_eq_of_pmf
        intro W
        simp only [ProbDist.map]
        rw [Finset.sum_eq_single W]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ W) h
      unfold Hrv
      rw [hmap]
      change shannonEntropy (ProbDist.uniform : ProbDist DB) = _
      rw [shannonEntropy_uniform]
      have hcard : Fintype.card DB = (Fintype.card F) ^ (M * L * K) := by
        simp only [DB, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
        rw [← pow_mul, ← pow_mul]
        congr 1; ring
      rw [hcard, Nat.cast_pow, log2_pow']
    have hS_le : Hrv P (fun W (j : ↥B) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ) ≤
        ((M * L * (K - 1) : ℕ) : ℝ) * logq := by
      refine (Hrv_le_log2_card P _).trans (le_of_eq ?_)
      have hcard : Fintype.card (↥B → Fin M → Fin L → F) =
          (Fintype.card F) ^ (M * L * (K - 1)) := by
        simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_coe, hB,
          Finset.prod_const, Finset.card_univ]
        rw [← pow_mul, ← pow_mul]
        congr 1; ring
      rw [hcard, Nat.cast_pow, log2_pow']
    rw [hW_ent]
    have hKeq : M * L * K = M * L * (K - 1) + M * L := by
      have : K = (K - 1) + 1 := by omega
      calc M * L * K = M * L * ((K - 1) + 1) := by rw [← this]
        _ = M * L * (K - 1) + M * L := by ring
    have hcast : ((M * L * K : ℕ) : ℝ) = ((M * L * (K - 1) : ℕ) : ℝ) + ((M * L : ℕ) : ℝ) := by
      exact_mod_cast hKeq
    rw [hcast]
    linarith
  have hPairBound : ∀ (E Kset : Finset (Fin N)),
      Kset ⊆ E → Kset.card = K → E.card = K + T - 1 →
      (M : ℝ) * ∑ j ∈ Eᶜ, dVec j ≥
        (M : ℝ) * Ltilde - (∑ j ∈ Kset, dVec j + (K : ℝ) * ∑ j ∈ E \ Kset, dVec j) := by
    intro E Kset hKE hKc hEc
    have hStepK : ∀ k ∈ Kset,
        ∑ u : Fin numRand, ∑ θ : Fin M,
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥(Kset.erase k)) (ℓ : Fin L) => stored W j.1 θ ℓ)) ≥
        (numRand : ℝ) * (((M * L : ℕ) : ℝ) * logq - ∑ j ∈ E \ Kset.erase k, dVec j) := by
      intro k hk
      let Bk : Finset (Fin N) := Kset.erase k
      let Tk : Finset (Fin N) := E \ Bk
      have hBk_sub : Bk ⊆ E := (Finset.erase_subset k Kset).trans hKE
      have hBk_card : Bk.card = K - 1 := by rw [Finset.card_erase_of_mem hk, hKc]
      have hTk_card : Tk.card = T := by
        rw [Finset.card_sdiff_of_subset hBk_sub, hEc, hBk_card]; omega
      have hstep1 : ∀ (u : Fin numRand) (θ : Fin M),
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (ℓ : Fin L) => stored W j.1 θ ℓ)) ≥
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥Tk) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) := by
        intro u θ
        have h1 : Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) ≤
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (ℓ : Fin L) => stored W j.1 θ ℓ)) := by
          apply Hcond_cond_le_of_comp P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (ℓ : Fin L) => stored W j.1 θ ℓ))
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ))
            (fun p => (p.1, fun j ℓ => p.2 j θ ℓ))
          funext W; rfl
        have h2 : Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) =
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥Tk) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) := by
          apply Hcond_cond_eq_of_factors P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ))
            (fun W => (fun (j : ↥Tk) => ansOf (query θ u) W j.1,
                       fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ))
            (fun p => (fun j =>
              if hj : j.1 ∈ Bk then ans j.1 (p.2 ⟨j.1, hj⟩) (query θ u j.1)
              else p.1 ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩, p.2))
            (fun p => (fun j => p.1 ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩, p.2))
          · funext W; apply Prod.ext
            · funext ⟨j, hj⟩
              dsimp only [Function.comp_apply]
              by_cases hjb : j ∈ Bk
              · simp only [hjb, ↓reduceDIte, ansOf]
              · simp only [hjb, ↓reduceDIte, ansOf]
            · rfl
          · funext W; rfl
        linarith
      have hsum1 :
          ∑ u : Fin numRand, ∑ θ : Fin M,
            Hcond P (fun W : DB => W θ)
              (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                         fun (j : ↥Bk) (ℓ : Fin L) => stored W j.1 θ ℓ)) ≥
          ∑ θ : Fin M, ∑ u : Fin numRand,
            Hcond P (fun W : DB => W θ)
              (fun W => (fun (j : ↥Tk) => ansOf (query θ u) W j.1,
                         fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun u _ => hstep1 u θ
      let θ0 : Fin M := ⟨0, hM⟩
      have hstep2 : ∀ θ : Fin M,
          ∑ u : Fin numRand,
            Hcond P (fun W : DB => W θ)
              (fun W => (fun (j : ↥Tk) => ansOf (query θ u) W j.1,
                         fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) =
          ∑ u : Fin numRand,
            Hcond P (fun W : DB => W θ)
              (fun W => (fun (j : ↥Tk) => ansOf (query θ0 u) W j.1,
                         fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) := by
        intro θ
        let φ (qT : ↥Tk → Fin Q) : ℝ :=
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥Tk) => ans j.1 (stored W j.1) (qT j),
                       fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ))
        have hfib : ∀ (θ' : Fin M),
            ∑ u : Fin numRand,
              Hcond P (fun W : DB => W θ)
                (fun W => (fun (j : ↥Tk) => ansOf (query θ' u) W j.1,
                           fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) =
            ∑ qT : ↥Tk → Fin Q,
              ((Finset.univ.filter (fun u : Fin numRand =>
                (fun j : ↥Tk => query θ' u j.1) = qT)).card : ℝ) * φ qT := by
          intro θ'
          calc ∑ u : Fin numRand, φ (fun j : ↥Tk => query θ' u j.1)
              = ∑ qT : ↥Tk → Fin Q,
                  ∑ u ∈ Finset.univ.filter (fun u : Fin numRand =>
                    (fun j : ↥Tk => query θ' u j.1) = qT), φ (fun j : ↥Tk => query θ' u j.1) := by
                rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
            _ = ∑ qT : ↥Tk → Fin Q,
                  ((Finset.univ.filter (fun u : Fin numRand =>
                    (fun j : ↥Tk => query θ' u j.1) = qT)).card : ℝ) * φ qT := by
                refine Finset.sum_congr rfl fun qT _ => ?_
                rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])]
                simp [nsmul_eq_mul]
        rw [hfib θ, hfib θ0]
        refine Finset.sum_congr rfl fun qT _ => ?_
        congr 1
        let qObs : Fin N → Fin Q := fun j => if hj : j ∈ Tk then qT ⟨j, hj⟩ else ⟨0, hQ⟩
        have hfilt : ∀ θ',
            Finset.univ.filter (fun u : Fin numRand => (fun j : ↥Tk => query θ' u j.1) = qT) =
            Finset.univ.filter (fun u : Fin numRand => ∀ j ∈ Tk, query θ' u j = qObs j) := by
          intro θ'
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Subtype.forall, qObs]
          constructor
          · intro h j hj; simp [hj, h j hj]
          · intro h j hj; simpa [hj] using h j hj
        rw [hfilt θ, hfilt θ0]
        exact_mod_cast hpriv Tk (le_of_eq hTk_card) θ θ0 qObs
      have hstep3 : ∀ u : Fin numRand,
          ∑ θ : Fin M,
            Hcond P (fun W : DB => W θ)
              (fun W => (fun (j : ↥Tk) => ansOf (query θ0 u) W j.1,
                         fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) ≥
          ((M * L : ℕ) : ℝ) * logq - ∑ j ∈ Tk, dVec j := by
        intro u
        let Z (W : DB) := (fun (j : ↥Tk) => ansOf (query θ0 u) W j.1,
                           fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)
        let S_B (W : DB) := fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ
        let A_T (W : DB) := fun (j : ↥Tk) => ansOf (query θ0 u) W j.1
        have hsub : Hcond P (fun W : DB => W) Z ≤ ∑ θ : Fin M, Hcond P (fun W : DB => W θ) Z := by
          have heq : Hcond P (fun W : DB => W) Z =
              Hcond P (fun W (θ : ↥(Finset.univ : Finset (Fin M))) => W θ.1) Z := by
            apply Hcond_eq_of_det_iff P
              (fun W : DB => W)
              (fun W (θ : ↥(Finset.univ : Finset (Fin M))) => W θ.1) Z
              (fun p θ => p.1 ⟨θ, Finset.mem_univ θ⟩)
              (fun p θ => p.1 θ.1) <;> intro W <;> rfl
          rw [heq]
          exact Hcond_subadd_finset P Finset.univ (fun θ (W : DB) => W θ) Z
        have hch : Hcond P (fun W : DB => W) Z =
            Hcond P (fun W : DB => W) S_B - Hcond P A_T S_B := by
          have hpair : Hcond P (fun W : DB => (A_T W, W)) S_B =
              Hcond P (fun W : DB => W) S_B := by
            apply Hcond_eq_of_det_iff P
              (fun W : DB => (A_T W, W)) (fun W : DB => W) S_B
              (fun p => (A_T p.1, p.1)) (fun p => p.1.2) <;> intro W <;> rfl
          have h1 := Hcond_chain P A_T (fun W : DB => W) S_B
          rw [hpair] at h1
          linarith
        have hAT : Hcond P A_T S_B ≤ ∑ j ∈ Tk, dVec j := by
          refine (Hcond_subadd_finset P Tk (fun j W => ansOf (query θ0 u) W j) S_B).trans ?_
          exact Finset.sum_le_sum fun j _ => by
            simpa [dVec, Fintype.card_fin] using Hcond_le_log2_card P (fun W => ansOf (query θ0 u) W j) S_B
        have hgap := hStorageGap Bk hBk_card
        linarith
      calc ∑ u : Fin numRand, ∑ θ : Fin M,
              Hcond P (fun W : DB => W θ)
                (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                           fun (j : ↥Bk) (ℓ : Fin L) => stored W j.1 θ ℓ))
          ≥ ∑ θ : Fin M, ∑ u : Fin numRand,
              Hcond P (fun W : DB => W θ)
                (fun W => (fun (j : ↥Tk) => ansOf (query θ u) W j.1,
                           fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) := hsum1
        _ = ∑ θ : Fin M, ∑ u : Fin numRand,
              Hcond P (fun W : DB => W θ)
                (fun W => (fun (j : ↥Tk) => ansOf (query θ0 u) W j.1,
                           fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) := by
            refine Finset.sum_congr rfl fun θ _ => hstep2 θ
        _ = ∑ u : Fin numRand, ∑ θ : Fin M,
              Hcond P (fun W : DB => W θ)
                (fun W => (fun (j : ↥Tk) => ansOf (query θ0 u) W j.1,
                           fun (j : ↥Bk) (m : Fin M) (ℓ : Fin L) => stored W j.1 m ℓ)) := Finset.sum_comm
        _ ≥ ∑ _u : Fin numRand, (((M * L : ℕ) : ℝ) * logq - ∑ j ∈ Tk, dVec j) :=
            Finset.sum_le_sum fun u _ => hstep3 u
        _ = (numRand : ℝ) * (((M * L : ℕ) : ℝ) * logq - ∑ j ∈ Tk, dVec j) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hStepMDS : ∀ (u : Fin numRand) (θ : Fin M),
        ∑ k ∈ Kset,
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥(Kset.erase k)) (ℓ : Fin L) => stored W j.1 θ ℓ)) ≤
        ∑ j ∈ Eᶜ, dVec j := by
      intro u θ
      let encFile : (Fin L → Fin K → F) → (↥Kset → Fin L → F) :=
        fun w j ℓ => ∑ r : Fin K, w ℓ r * G r j.1
      have henc_inj : Function.Injective encFile := by
        intro w₁ w₂ hw
        funext ℓ
        exact hG Kset hKc (w₁ ℓ) (w₂ ℓ) fun j hj => congrFun (congrFun hw ⟨j, hj⟩) ℓ
      let decFile : (↥Kset → Fin L → F) → (Fin L → Fin K → F) := Function.invFun encFile
      have hdec_enc : ∀ W : DB, W θ = decFile (fun (j : ↥Kset) (ℓ : Fin L) => stored W j.1 θ ℓ) := by
        intro W
        change W θ = Function.invFun encFile (encFile (W θ))
        rw [Function.leftInverse_invFun henc_inj]
      have hrew : ∀ k ∈ Kset,
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥(Kset.erase k)) (ℓ : Fin L) => stored W j.1 θ ℓ)) =
          Hcond P (fun W (j : ↥Kset) => fun ℓ => stored W j.1 θ ℓ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥(Kset.erase k)) => fun ℓ => stored W j.1 θ ℓ)) := by
        intro k _
        apply Hcond_eq_of_det_iff P
          (fun W : DB => W θ)
          (fun W (j : ↥Kset) => fun ℓ => stored W j.1 θ ℓ)
          (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                     fun (j : ↥(Kset.erase k)) => fun ℓ => stored W j.1 θ ℓ))
          (fun p => decFile p.1) (fun p => encFile p.1)
        · intro W; exact hdec_enc W
        · intro W; rfl
      rw [Finset.sum_congr rfl hrew]
      have hhan := Hcond_sum_erase_le P Kset (fun j (W : DB) ℓ => stored W j θ ℓ)
        (fun W (j : ↥E) => ansOf (query θ u) W j.1)
      have hback : Hcond P (fun W (j : ↥Kset) => fun ℓ => stored W j.1 θ ℓ)
          (fun W (j : ↥E) => ansOf (query θ u) W j.1) =
          Hcond P (fun W : DB => W θ) (fun W (j : ↥E) => ansOf (query θ u) W j.1) := by
        apply Hcond_eq_of_det_iff P
          (fun W (j : ↥Kset) => fun ℓ => stored W j.1 θ ℓ)
          (fun W : DB => W θ)
          (fun W (j : ↥E) => ansOf (query θ u) W j.1)
          (fun p => encFile p.1) (fun p => decFile p.1)
        · intro W; rfl
        · intro W; exact hdec_enc W
      rw [hback] at hhan
      have hcorr_le : Hcond P (fun W : DB => W θ) (fun W (j : ↥E) => ansOf (query θ u) W j.1) ≤
          Hcond P (fun W (j : ↥(Eᶜ)) => ansOf (query θ u) W j.1)
            (fun W (j : ↥E) => ansOf (query θ u) W j.1) := by
        apply Hcond_le_of_det P
          (fun W : DB => W θ)
          (fun W (j : ↥(Eᶜ)) => ansOf (query θ u) W j.1)
          (fun W (j : ↥E) => ansOf (query θ u) W j.1)
          (fun p => dec θ u (fun j =>
            if hj : j ∈ E then p.2 ⟨j, hj⟩ else p.1 ⟨j, Finset.mem_compl.mpr hj⟩))
        intro W
        have hEq : (fun j => if hj : j ∈ E then ansOf (query θ u) W j
            else ansOf (query θ u) W j) = fun j => ans j (stored W j) (query θ u j) := by
          funext j; split_ifs <;> rfl
        rw [hEq, hcorr W θ u]
      have hEc_le : Hcond P (fun W (j : ↥(Eᶜ)) => ansOf (query θ u) W j.1)
          (fun W (j : ↥E) => ansOf (query θ u) W j.1) ≤ ∑ j ∈ Eᶜ, dVec j := by
        refine (Hcond_subadd_finset P Eᶜ (fun j W => ansOf (query θ u) W j) _).trans ?_
        exact Finset.sum_le_sum fun j _ => by
          simpa [dVec, Fintype.card_fin] using
            Hcond_le_log2_card P (fun W => ansOf (query θ u) W j) (fun W (j : ↥E) => ansOf (query θ u) W j.1)
      linarith
    have hLHS :
        ∑ k ∈ Kset, ∑ u : Fin numRand, ∑ θ : Fin M,
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥(Kset.erase k)) (ℓ : Fin L) => stored W j.1 θ ℓ)) ≥
        (numRand : ℝ) * ((M : ℝ) * Ltilde -
          (∑ j ∈ Kset, dVec j + (K : ℝ) * ∑ j ∈ E \ Kset, dVec j)) := by
      have h1 := Finset.sum_le_sum hStepK
      have hsplit : ∀ k ∈ Kset,
          ∑ j ∈ E \ Kset.erase k, dVec j = dVec k + ∑ j ∈ E \ Kset, dVec j := by
        intro k hk
        have hset : E \ Kset.erase k = insert k (E \ Kset) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hjE, hnot⟩
            by_cases hjk : j = k
            · exact Or.inl hjk
            · exact Or.inr ⟨hjE, fun hjK => hnot ⟨hjk, hjK⟩⟩
          · rintro (rfl | ⟨hjE, hjK⟩)
            · exact ⟨hKE hk, fun h => h.1 rfl⟩
            · exact ⟨hjE, fun h => hjK h.2⟩
        rw [hset, Finset.sum_insert (by simp [hk])]
      have hrhs :
          ∑ k ∈ Kset, (numRand : ℝ) * (((M * L : ℕ) : ℝ) * logq - ∑ j ∈ E \ Kset.erase k, dVec j) =
          (numRand : ℝ) * ((M : ℝ) * Ltilde -
            (∑ j ∈ Kset, dVec j + (K : ℝ) * ∑ j ∈ E \ Kset, dVec j)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_congr rfl fun k hk => by rw [hsplit k hk]]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_const, hKc, nsmul_eq_mul, Ltilde]
        push_cast; ring
      linarith
    have hRHS :
        ∑ k ∈ Kset, ∑ u : Fin numRand, ∑ θ : Fin M,
          Hcond P (fun W : DB => W θ)
            (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                       fun (j : ↥(Kset.erase k)) (ℓ : Fin L) => stored W j.1 θ ℓ)) ≤
        (numRand : ℝ) * ((M : ℝ) * ∑ j ∈ Eᶜ, dVec j) := by
      have hcomm :
          ∑ k ∈ Kset, ∑ u : Fin numRand, ∑ θ : Fin M,
            Hcond P (fun W : DB => W θ)
              (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                         fun (j : ↥(Kset.erase k)) (ℓ : Fin L) => stored W j.1 θ ℓ)) =
          ∑ u : Fin numRand, ∑ θ : Fin M, ∑ k ∈ Kset,
            Hcond P (fun W : DB => W θ)
              (fun W => (fun (j : ↥E) => ansOf (query θ u) W j.1,
                         fun (j : ↥(Kset.erase k)) (ℓ : Fin L) => stored W j.1 θ ℓ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hcomm]
      calc ∑ u : Fin numRand, ∑ θ : Fin M, ∑ k ∈ Kset, _
          ≤ ∑ _u : Fin numRand, ∑ _θ : Fin M, ∑ j ∈ Eᶜ, dVec j :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun θ _ => hStepMDS u θ
        _ = (numRand : ℝ) * ((M : ℝ) * ∑ j ∈ Eᶜ, dVec j) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < (numRand : ℝ) := by exact_mod_cast hn
    nlinarith
  obtain ⟨E0, -, hE0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (n := K + T - 1) (by simpa using le_of_lt hKTN)
  obtain ⟨K0, hK0E0, hK0⟩ := Finset.exists_subset_card_eq (s := E0) (n := K) (by omega)
  have hPermBound : ∀ σ : Equiv.Perm (Fin N),
      (M : ℝ) * Ltilde -
        (∑ j ∈ K0.map σ.toEmbedding, dVec j +
          (K : ℝ) * ∑ j ∈ (E0.map σ.toEmbedding) \ (K0.map σ.toEmbedding), dVec j) ≤
      (M : ℝ) * ∑ j ∈ (E0.map σ.toEmbedding)ᶜ, dVec j := by
    intro σ
    exact hPairBound (E0.map σ.toEmbedding) (K0.map σ.toEmbedding)
      (Finset.map_subset_map.mpr hK0E0)
      (by rw [Finset.card_map, hK0])
      (by rw [Finset.card_map, hE0])
  have hAvgPerm : ∀ S : Finset (Fin N),
      ((N : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ S.map σ.toEmbedding, dVec j) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (S.card : ℝ) * ∑ j : Fin N, dVec j := by
    intro S
    have h1 : ∀ σ : Equiv.Perm (Fin N),
        ∑ j ∈ S.map σ.toEmbedding, dVec j = ∑ x ∈ S, dVec (σ x) := by
      intro σ; rw [Finset.sum_map]; rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hfix : ∀ x : Fin N,
        (N : ℝ) * ∑ σ : Equiv.Perm (Fin N), dVec (σ x) =
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ∑ j : Fin N, dVec j := by
      intro x
      have hcard_fib : ∀ y₁ y₂ : Fin N,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ x = y₁)).card =
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ x = y₂)).card := by
        intro y₁ y₂
        let τ : Equiv.Perm (Fin N) := Equiv.swap y₁ y₂
        refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          simp [Equiv.Perm.mul_apply, hσ, τ]
        · intro σ₁ _ σ₂ _ heq
          exact mul_left_cancel heq
        · intro σ hσ
          refine ⟨τ⁻¹ * σ, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          simp [Equiv.Perm.mul_apply, hσ, τ]
      have hNpos : 0 < N := by omega
      let y0 : Fin N := ⟨0, hNpos⟩
      let c0 := (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ x = y0)).card
      have htot : Fintype.card (Equiv.Perm (Fin N)) = N * c0 := by
        have hpart : (Finset.univ : Finset (Equiv.Perm (Fin N))).card =
            ∑ y : Fin N, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ x = y)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext σ; simp
          · intro y₁ _ y₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro σ h₁ h₂
            exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
        rw [← Finset.card_univ, hpart]
        rw [Finset.sum_congr rfl fun y _ => hcard_fib y y0]
        simp [c0]
      have hsum_y : ∑ σ : Equiv.Perm (Fin N), dVec (σ x) = (c0 : ℝ) * ∑ y : Fin N, dVec y := by
        calc ∑ σ : Equiv.Perm (Fin N), dVec (σ x)
            = ∑ y : Fin N, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => σ x = y),
                dVec (σ x) := by
              rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
          _ = ∑ y : Fin N, (c0 : ℝ) * dVec y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]]
              rw [Finset.sum_const, hcard_fib y y0, nsmul_eq_mul]
          _ = (c0 : ℝ) * ∑ y : Fin N, dVec y := by rw [← Finset.mul_sum]
      rw [hsum_y, htot]
      push_cast; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => hfix x]
    simp [nsmul_eq_mul]; ring
  have hmap_compl : ∀ σ : Equiv.Perm (Fin N),
      (E0.map σ.toEmbedding)ᶜ = E0ᶜ.map σ.toEmbedding := by
    intro σ; ext j
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h; refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      intro hm; exact h ⟨σ.symm j, hm, σ.apply_symm_apply j⟩
    · rintro ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
      exact hx (σ.injective heq ▸ hy)
  have hmap_sdiff : ∀ σ : Equiv.Perm (Fin N),
      (E0.map σ.toEmbedding) \ (K0.map σ.toEmbedding) = (E0 \ K0).map σ.toEmbedding := by
    intro σ; ext j
    simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
      exact ⟨x, ⟨hx, fun hxK => hnot ⟨x, hxK, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxE, hxK⟩, rfl⟩
      exact ⟨⟨x, hxE, rfl⟩, fun ⟨y, hyK, heq⟩ => hxK (σ.injective heq ▸ hyK)⟩
  have hSumPerm :
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((M : ℝ) * Ltilde) -
        (∑ σ : Equiv.Perm (Fin N), ∑ j ∈ K0.map σ.toEmbedding, dVec j +
          (K : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ (E0 \ K0).map σ.toEmbedding, dVec j) ≤
      (M : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ E0ᶜ.map σ.toEmbedding, dVec j := by
    have h0 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hPermBound σ
    simp_rw [hmap_compl, hmap_sdiff] at h0
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at h0
    exact h0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMulN := mul_le_mul_of_nonneg_left hSumPerm hNpos.le
  have hc1 : E0ᶜ.card = N - (K + T - 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hE0]
  have hc2 : (E0 \ K0).card = T - 1 := by
    rw [Finset.card_sdiff_of_subset hK0E0, hE0, hK0]; omega
  have hAvg1 := hAvgPerm E0ᶜ
  have hAvg2 := hAvgPerm K0
  have hAvg3 := hAvgPerm (E0 \ K0)
  rw [hc1] at hAvg1
  rw [hK0] at hAvg2
  rw [hc2] at hAvg3
  have hPpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let Dtot : ℝ := ∑ j : Fin N, dVec j
  have hMain : ((M : ℝ) * ((N - (K + T - 1) : ℕ) : ℝ) + ((K : ℝ) + (K : ℝ) * ((T - 1 : ℕ) : ℝ))) * Dtot ≥
      (N : ℝ) * (M : ℝ) * Ltilde := by
    have h1 : (N : ℝ) * ((M : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ E0ᶜ.map σ.toEmbedding, dVec j) =
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((M : ℝ) * ((N - (K + T - 1) : ℕ) : ℝ) * Dtot) := by
      have : (N : ℝ) * ((M : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ E0ᶜ.map σ.toEmbedding, dVec j) =
          (M : ℝ) * ((N : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ E0ᶜ.map σ.toEmbedding, dVec j) := by ring
      rw [this, hAvg1]; ring
    have h2 : (N : ℝ) * (∑ σ : Equiv.Perm (Fin N), ∑ j ∈ K0.map σ.toEmbedding, dVec j +
        (K : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ (E0 \ K0).map σ.toEmbedding, dVec j) =
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
          (((K : ℝ) + (K : ℝ) * ((T - 1 : ℕ) : ℝ)) * Dtot) := by
      have : (N : ℝ) * (∑ σ : Equiv.Perm (Fin N), ∑ j ∈ K0.map σ.toEmbedding, dVec j +
          (K : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ (E0 \ K0).map σ.toEmbedding, dVec j) =
          ((N : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ K0.map σ.toEmbedding, dVec j) +
          (K : ℝ) * ((N : ℝ) * ∑ σ : Equiv.Perm (Fin N), ∑ j ∈ (E0 \ K0).map σ.toEmbedding, dVec j) := by ring
      rw [this, hAvg2, hAvg3]; ring
    have h3 : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((N : ℝ) * (M : ℝ) * Ltilde) ≤
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
          (((M : ℝ) * ((N - (K + T - 1) : ℕ) : ℝ) + ((K : ℝ) + (K : ℝ) * ((T - 1 : ℕ) : ℝ))) * Dtot) := by
      linarith
    exact le_of_mul_le_mul_left h3 hPpos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hSub1 : ((N - (K + T - 1) : ℕ) : ℝ) = (N : ℝ) - ((K + T - 1 : ℕ) : ℝ) :=
    Nat.cast_sub (le_of_lt hKTN)
  have hSub2 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := Nat.cast_sub hT
  rw [hSub1, hSub2] at hMain
  have hSimpl : (N : ℝ) * (M : ℝ) * Ltilde ≤
      ((M : ℝ) * ((N : ℝ) - ((K + T - 1 : ℕ) : ℝ)) + (K : ℝ) * (T : ℝ)) * Dtot := by linarith
  have hDpos : 0 < Dtot := hpos
  have hNMpos : (0 : ℝ) < (N : ℝ) * (M : ℝ) := mul_pos hNpos hMpos
  have hLdiv : Ltilde / Dtot ≤
      1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ) + ((K * T : ℕ) : ℝ) / ((N * M : ℕ) : ℝ) := by
    rw [div_le_iff₀ hDpos]
    have hcastKT : ((K * T : ℕ) : ℝ) = (K : ℝ) * (T : ℝ) := by push_cast; rfl
    have hcastNM : ((N * M : ℕ) : ℝ) = (N : ℝ) * (M : ℝ) := by push_cast; rfl
    rw [hcastKT, hcastNM]
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hEqRHS :
        (1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ) + (K : ℝ) * (T : ℝ) / ((N : ℝ) * (M : ℝ))) * Dtot =
        (((M : ℝ) * ((N : ℝ) - ((K + T - 1 : ℕ) : ℝ)) + (K : ℝ) * (T : ℝ)) * Dtot) /
          ((N : ℝ) * (M : ℝ)) := by
      field_simp [hNne, hMne]
    rw [hEqRHS, le_div_iff₀ hNMpos]
    linarith
  exact hR.trans hLdiv

/-- Finite-`M` capacity upper bound: `C(N, K, T, M) ≤ 1 - (K + T - 1)/N + KT/(NM)`. -/
theorem capacity_le_asymp_plus_inv_M {N K T M : ℕ}
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hKTN : K + T - 1 < N) (hM : 1 ≤ M) :
    mdsTPirCapacity N K T M ≤
      1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ) + ((K * T : ℕ) : ℝ) / ((N * M : ℕ) : ℝ) := by
  have hKN : K ≤ N := by omega
  exact csSup_le (rateSet_nonempty hK hKN hM) fun _ ⟨_, _, _, _, h⟩ =>
    rate_le_asymp_plus_inv_M hK hT hKTN hM h

/-- Asymptotic converse: `C_∞(N, K, T) ≤ 1 - (K + T - 1) / N`. -/
theorem asympCapacity_le {N K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (hKTN : K + T - 1 < N) :
    mdsTPirAsympCapacity N K T ≤ 1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hKN : K ≤ N := by omega
  by_contra hlt
  have hlt' : 1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ) < mdsTPirAsympCapacity N K T :=
    lt_of_not_ge hlt
  set ε : ℝ := mdsTPirAsympCapacity N K T - (1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ))
  have hε : 0 < ε := by linarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt (((K * T : ℕ) : ℝ) / ((N : ℝ) * ε))
  let M : ℕ := max 1 M0
  have hM1 : 1 ≤ M := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMgt : ((K * T : ℕ) : ℝ) / ((N : ℝ) * ε) < (M : ℝ) :=
    lt_of_lt_of_le hM0 (by exact_mod_cast le_max_right 1 M0)
  have hfrac : ((K * T : ℕ) : ℝ) / ((N * M : ℕ) : ℝ) < ε := by
    have h1 : ((K * T : ℕ) : ℝ) < (M : ℝ) * ((N : ℝ) * ε) :=
      (div_lt_iff₀ (mul_pos hNpos hε)).mp hMgt
    have hcastNM : ((N * M : ℕ) : ℝ) = (N : ℝ) * (M : ℝ) := by push_cast; rfl
    rw [hcastNM, div_lt_iff₀ (mul_pos hNpos hMpos)]
    linarith
  have hle1 := asymp_le_capacity (T := T) hK hKN hM1
  have hle2 := capacity_le_asymp_plus_inv_M hK hT hKTN hM1
  linarith

/-! ### Section 3: Star-product achievability `1 - (K + T - 1) / N ≤ C_∞(N, K, T)` -/

/-- Evaluation map of polynomials of degree `< d` on a `Finset` `S` of cardinality `≤ d`
    at distinct points `α` is surjective. -/
private lemma vdm_eval_surjective {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {N d : ℕ} (α : Fin N → F) (hα : Function.Injective α)
    (S : Finset (Fin N)) (hS : S.card ≤ d) :
    Function.Surjective (fun (c : Fin d → F) (j : ↥S) => ∑ t : Fin d, c t * α j.1 ^ (t : ℕ)) := by
  intro y
  let r : Fin N → F := fun j => if hj : j ∈ S then y ⟨j, hj⟩ else 0
  let p : Polynomial F := Lagrange.interpolate S α r
  have hdeg : p.degree < (d : WithBot ℕ) := by
    have h1 : p.degree < (S.card : WithBot ℕ) :=
      Lagrange.degree_interpolate_lt r (fun a _ b _ hab => hα hab)
    have h2 : (S.card : WithBot ℕ) ≤ (d : WithBot ℕ) := by exact_mod_cast hS
    exact lt_of_lt_of_le h1 h2
  have hnatdeg : p.natDegree < d ∨ p = 0 := by
    by_cases hp : p = 0
    · exact Or.inr hp
    · left
      rw [Polynomial.degree_eq_natDegree hp] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
  refine ⟨fun t => p.coeff (t : ℕ), ?_⟩
  funext ⟨j, hj⟩
  have hev : p.eval (α j) = y ⟨j, hj⟩ := by
    have := Lagrange.eval_interpolate_at_node r (fun a _ b _ hab => hα hab) hj
    simpa [p, r, hj] using this
  rw [← hev]
  rcases hnatdeg with hlt | hp0
  · rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  · simp [hp0]

/-- Explicit star-product MDS-TPIR scheme achieving rate `1 - (K + T - 1) / N` for every `M ≥ 1`
    over any finite field `F` with an injective evaluation map `α : Fin N → F`. -/
theorem star_product_hasRate {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {N K T M : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (hKTN : K + T - 1 < N) (_hM : 1 ≤ M)
    (α : Fin N → F) (hα : Function.Injective α) :
    HasMDSTPIRRate F N K T M (1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ)) := by
  classical
  let S : ℕ := N - (K + T - 1)
  have hS_pos : 0 < S := by omega
  have hN_pos : 0 < N := by omega
  have hG : IsMDSGenerator F N K (vdm F α) := vandermonde_isMDS F α hα
  let RandTy := Fin K → Fin M → Fin S → Fin T → F
  let QTy := Fin K → Fin M → Fin S → F
  let AnsTy := Fin K → F
  let eRand : RandTy ≃ Fin (Fintype.card RandTy) := Fintype.equivFin RandTy
  let eQ : QTy ≃ Fin (Fintype.card QTy) := Fintype.equivFin QTy
  let eA : AnsTy ≃ Fin (Fintype.card AnsTy) := Fintype.equivFin AnsTy
  let tgt (r : Fin K) (ℓ : Fin S) : Fin N := ⟨(r.1 + ℓ.1) % N, Nat.mod_lt _ hN_pos⟩
  have htgt_inj_ell : ∀ r : Fin K, Function.Injective (tgt r) := by
    intro r ℓ₁ ℓ₂ h
    have hmod : (r.1 + ℓ₁.1) % N = (r.1 + ℓ₂.1) % N := congrArg Fin.val h
    have hlt1 : ℓ₁.1 < N := by omega
    have hlt2 : ℓ₂.1 < N := by omega
    have h1 : (ℓ₁.1 : ZMod N) = (ℓ₂.1 : ZMod N) := by
      have : ((r.1 + ℓ₁.1 : ℕ) : ZMod N) = ((r.1 + ℓ₂.1 : ℕ) : ZMod N) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact hmod
      push_cast at this
      exact add_left_cancel this
    have h2 : ℓ₁.1 % N = ℓ₂.1 % N := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h2
    exact Fin.ext h2
  have htgt_inj_r : ∀ ℓ : Fin S, Function.Injective (fun r : Fin K => tgt r ℓ) := by
    intro ℓ r₁ r₂ h
    have hmod : (r₁.1 + ℓ.1) % N = (r₂.1 + ℓ.1) % N := congrArg Fin.val h
    have hlt1 : r₁.1 < N := by omega
    have hlt2 : r₂.1 < N := by omega
    have h1 : (r₁.1 : ZMod N) = (r₂.1 : ZMod N) := by
      have : ((r₁.1 + ℓ.1 : ℕ) : ZMod N) = ((r₂.1 + ℓ.1 : ℕ) : ZMod N) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact hmod
      push_cast at this
      exact add_right_cancel this
    have h2 : r₁.1 % N = r₂.1 % N := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h2
    exact Fin.ext h2
  let qRaw (θ : Fin M) (c : RandTy) (j : Fin N) (r : Fin K) (m : Fin M) (ℓ : Fin S) : F :=
    (∑ t : Fin T, c r m ℓ t * α j ^ (t : ℕ)) + if m = θ ∧ j = tgt r ℓ then 1 else 0
  let queryFn (θ : Fin M) (u : Fin (Fintype.card RandTy)) (j : Fin N) : Fin (Fintype.card QTy) :=
    eQ (qRaw θ (eRand.symm u) j)
  let ansRaw (s : Fin M → Fin S → F) (q : QTy) (r : Fin K) : F :=
    ∑ m : Fin M, ∑ ℓ : Fin S, q r m ℓ * s m ℓ
  let ansFn (_j : Fin N) (s : Fin M → Fin S → F) (q : Fin (Fintype.card QTy)) :
      Fin (Fintype.card AnsTy) :=
    eA (ansRaw s (eQ.symm q))
  let Uset (r : Fin K) : Finset (Fin N) := (Finset.univ.image (tgt r))ᶜ
  have hUset_card : ∀ r : Fin K, (Uset r).card = K + T - 1 := by
    intro r
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ (htgt_inj_ell r),
      Finset.card_univ, Fintype.card_fin]
    omega
  let interpPoly (r : Fin K) (a : Fin N → F) : Polynomial F :=
    Lagrange.interpolate (Uset r) α a
  let recSym (a : Fin N → AnsTy) (r : Fin K) (ℓ : Fin S) : F :=
    a (tgt r ℓ) r - (interpPoly r (fun j => a j r)).eval (α (tgt r ℓ))
  let encStripe (ℓ : Fin S) : (Fin K → F) → (Fin K → F) :=
    fun x r => ∑ k : Fin K, x k * vdm F α k (tgt r ℓ)
  have hencStripe_inj : ∀ ℓ : Fin S, Function.Injective (encStripe ℓ) := by
    intro ℓ x₁ x₂ hx
    let S_ell : Finset (Fin N) := Finset.univ.image (fun r : Fin K => tgt r ℓ)
    have hS_ell : S_ell.card = K := by
      rw [Finset.card_image_of_injective _ (htgt_inj_r ℓ), Finset.card_univ, Fintype.card_fin]
    exact hG S_ell hS_ell x₁ x₂ fun j hj => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hj
      exact congrFun hx r
  let decFn (_θ : Fin M) (_u : Fin (Fintype.card RandTy))
      (a : ∀ _j : Fin N, Fin (Fintype.card AnsTy)) (ℓ : Fin S) : Fin K → F :=
    Function.invFun (encStripe ℓ) (fun r => recSym (fun j => eA.symm (a j)) r ℓ)
  refine ⟨S, Fintype.card RandTy, Fintype.card QTy, fun _ => Fintype.card AnsTy, vdm F α,
    queryFn, ansFn, decFn, hS_pos, Fintype.card_pos, Fintype.card_pos,
    fun _ => Fintype.card_pos, hG, ?_, ?_, ?_, ?_⟩
  · -- Correctness
    intro W θ u
    funext ℓ
    let c := eRand.symm u
    let stored (j : Fin N) (m : Fin M) (ℓ' : Fin S) : F :=
      ∑ k : Fin K, W m ℓ' k * vdm F α k j
    have hrec : ∀ r : Fin K,
        recSym (fun j => eA.symm (ansFn j (stored j) (queryFn θ u j))) r ℓ =
        stored (tgt r ℓ) θ ℓ := by
      intro r
      let fPoly (m : Fin M) (ℓ' : Fin S) : Polynomial F :=
        ∑ k : Fin K, Polynomial.C (W m ℓ' k) * Polynomial.X ^ (k : ℕ)
      let dPoly (m : Fin M) (ℓ' : Fin S) : Polynomial F :=
        ∑ t : Fin T, Polynomial.C (c r m ℓ' t) * Polynomial.X ^ (t : ℕ)
      let Ppoly : Polynomial F := ∑ m : Fin M, ∑ ℓ' : Fin S, dPoly m ℓ' * fPoly m ℓ'
      have hstored_eval : ∀ j m ℓ', (fPoly m ℓ').eval (α j) = stored j m ℓ' := by
        intro j m ℓ'
        simp [fPoly, stored, vdm, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hd_eval : ∀ j m ℓ', (dPoly m ℓ').eval (α j) = ∑ t : Fin T, c r m ℓ' t * α j ^ (t : ℕ) := by
        intro j m ℓ'
        simp [dPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hans_eq : ∀ j : Fin N,
          ansRaw (stored j) (qRaw θ c j) r =
          Ppoly.eval (α j) +
            ∑ ℓ' : Fin S, if j = tgt r ℓ' then stored j θ ℓ' else 0 := by
        intro j
        simp only [ansRaw, qRaw, Ppoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          hstored_eval, hd_eval]
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single θ]
        · refine Finset.sum_congr rfl fun ℓ' _ => ?_
          by_cases hj : j = tgt r ℓ' <;> simp [hj]
        · intro m _ hne
          refine Finset.sum_eq_zero fun ℓ' _ => ?_
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hagree : ∀ j ∈ Uset r,
          Ppoly.eval (α j) = ansRaw (stored j) (qRaw θ c j) r := by
        intro j hj
        rw [hans_eq j]
        have hzero : ∑ ℓ' : Fin S, (if j = tgt r ℓ' then stored j θ ℓ' else 0) = 0 := by
          refine Finset.sum_eq_zero fun ℓ' _ => ?_
          have hne : j ≠ tgt r ℓ' := by
            intro heq
            have hmem : j ∈ Finset.univ.image (tgt r) :=
              Finset.mem_image.mpr ⟨ℓ', Finset.mem_univ _, heq.symm⟩
            exact (Finset.mem_compl.mp hj) hmem
          simp [hne]
        rw [hzero, add_zero]
      have hdegP : Ppoly.degree < ((Uset r).card : WithBot ℕ) := by
        rw [hUset_card r]
        have hnat : Ppoly.natDegree ≤ K + T - 2 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ' _ => ?_
          have hd1 : (dPoly m ℓ').natDegree ≤ T - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
          have hf1 : (fPoly m ℓ').natDegree ≤ K - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
          exact (Polynomial.natDegree_mul_le).trans (by omega)
        by_cases hp0 : Ppoly = 0
        · rw [hp0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hp0]
          exact_mod_cast (by omega : Ppoly.natDegree < K + T - 1)
      have hpoly_eq : interpPoly r (fun j => ansRaw (stored j) (qRaw θ c j) r) = Ppoly :=
        (Lagrange.eq_interpolate_of_eval_eq (fun j => ansRaw (stored j) (qRaw θ c j) r)
          (fun a _ b _ hab => hα hab) hdegP hagree).symm
      simp only [recSym, ansFn, queryFn, Equiv.symm_apply_apply]
      rw [hpoly_eq, hans_eq (tgt r ℓ)]
      rw [Finset.sum_eq_single ℓ]
      · simp
      · intro ℓ' _ hne
        have : tgt r ℓ ≠ tgt r ℓ' := fun heq => hne (htgt_inj_ell r heq).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [decFn]
    have heq : (fun r => recSym (fun j => eA.symm (ansFn j (stored j) (queryFn θ u j))) r ℓ) =
        encStripe ℓ (W θ ℓ) := by
      funext r
      exact hrec r
    rw [heq, Function.leftInverse_invFun (hencStripe_inj ℓ)]
  · -- T-privacy
    intro B hB θ₁ θ₂ qObs
    have hcard_eq : ∀ θ : Fin M,
        (Finset.univ.filter (fun u : Fin (Fintype.card RandTy) =>
          ∀ j ∈ B, queryFn θ u j = qObs j)).card =
        (Finset.univ.filter (fun c : RandTy =>
          ∀ j ∈ B, qRaw θ c j = eQ.symm (qObs j))).card := by
      intro θ
      refine Finset.card_bij (fun u _ => eRand.symm u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        intro j hj
        have := hu j hj
        simp only [queryFn] at this
        exact (eQ.eq_symm_apply).mpr this
      · intro u₁ _ u₂ _ heq; exact eRand.symm.injective heq
      · intro c hc
        refine ⟨eRand c, ?_, eRand.symm_apply_apply c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        intro j hj
        simp [queryFn, hc j hj]
    rw [hcard_eq θ₁, hcard_eq θ₂]
    let LB : RandTy → (↥B → QTy) := fun c j r m ℓ => ∑ t : Fin T, c r m ℓ t * α j.1 ^ (t : ℕ)
    let shift (θ : Fin M) : ↥B → QTy := fun j r m ℓ => if m = θ ∧ j.1 = tgt r ℓ then 1 else 0
    have hLB_add : ∀ c₁ c₂, LB (c₁ + c₂) = LB c₁ + LB c₂ := by
      intro c₁ c₂; funext j r m ℓ
      change ∑ t : Fin T, (c₁ r m ℓ t + c₂ r m ℓ t) * α j.1 ^ (t : ℕ) =
        (∑ t : Fin T, c₁ r m ℓ t * α j.1 ^ (t : ℕ)) + ∑ t : Fin T, c₂ r m ℓ t * α j.1 ^ (t : ℕ)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => add_mul _ _ _
    have hLB_sub : ∀ c₁ c₂, LB (c₁ - c₂) = LB c₁ - LB c₂ := by
      intro c₁ c₂; funext j r m ℓ
      change ∑ t : Fin T, (c₁ r m ℓ t - c₂ r m ℓ t) * α j.1 ^ (t : ℕ) =
        (∑ t : Fin T, c₁ r m ℓ t * α j.1 ^ (t : ℕ)) - ∑ t : Fin T, c₂ r m ℓ t * α j.1 ^ (t : ℕ)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => sub_mul _ _ _
    have hLB_surj : Function.Surjective LB := by
      intro y
      have hsurj1 := vdm_eval_surjective α hα B hB
      choose g hg using fun r m ℓ => hsurj1 (fun j : ↥B => y j r m ℓ)
      refine ⟨fun r m ℓ => g r m ℓ, ?_⟩
      funext j r m ℓ
      exact congrFun (hg r m ℓ) j
    let target : ↥B → QTy := fun j => eQ.symm (qObs j.1)
    obtain ⟨c₁, hc₁⟩ := hLB_surj (target - shift θ₁)
    obtain ⟨c₂, hc₂⟩ := hLB_surj (target - shift θ₂)
    refine Finset.card_bij (fun c _ => c - c₁ + c₂) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hL : LB c + shift θ₁ = target := by
        funext ⟨j, hj⟩ r m ℓ
        exact congrFun (congrFun (congrFun (hc j hj) r) m) ℓ
      have hL2 : LB (c - c₁ + c₂) + shift θ₂ = target := by
        rw [hLB_add, hLB_sub, hc₁, hc₂]
        have : LB c = target - shift θ₁ := eq_sub_of_add_eq hL
        rw [this]; abel
      intro j hj
      funext r m ℓ
      exact congrFun (congrFun (congrFun (congrFun hL2 ⟨j, hj⟩) r) m) ℓ
    · intro a _ b _ hab
      have h1 : a - c₁ = b - c₁ := add_right_cancel hab
      exact sub_left_inj.mp h1
    · intro c hc
      refine ⟨c - c₂ + c₁, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hL : LB c + shift θ₂ = target := by
        funext ⟨j, hj⟩ r m ℓ
        exact congrFun (congrFun (congrFun (hc j hj) r) m) ℓ
      have hL1 : LB (c - c₂ + c₁) + shift θ₁ = target := by
        rw [hLB_add, hLB_sub, hc₁, hc₂]
        have : LB c = target - shift θ₂ := eq_sub_of_add_eq hL
        rw [this]; abel
      intro j hj
      funext r m ℓ
      exact congrFun (congrFun (congrFun (congrFun hL1 ⟨j, hj⟩) r) m) ℓ
  · -- Total download > 0
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hcardA : Fintype.card AnsTy = (Fintype.card F) ^ K := by
      simp [AnsTy, Fintype.card_fin]
    have hlogA : log2 (Fintype.card AnsTy : ℝ) = (K : ℝ) * log2 (Fintype.card F : ℝ) := by
      rw [hcardA, Nat.cast_pow, log2_pow']
    simp_rw [hlogA]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlq : 0 < log2 (Fintype.card F : ℝ) := log2_pos_of_one_lt (by exact_mod_cast hq)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    positivity
  · -- Download rate equals `S / N = 1 - (K + T - 1) / N`
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hlq : 0 < log2 (Fintype.card F : ℝ) := log2_pos_of_one_lt (by exact_mod_cast hq)
    have hcardA : Fintype.card AnsTy = (Fintype.card F) ^ K := by
      simp [AnsTy, Fintype.card_fin]
    have hlogA : log2 (Fintype.card AnsTy : ℝ) = (K : ℝ) * log2 (Fintype.card F : ℝ) := by
      rw [hcardA, Nat.cast_pow, log2_pow']
    simp_rw [hlogA]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hS_cast : (S : ℝ) = (N : ℝ) - ((K + T - 1 : ℕ) : ℝ) := Nat.cast_sub (le_of_lt hKTN)
    apply le_of_eq
    push_cast
    rw [hS_cast]
    field_simp [hNpos.ne', hKpos.ne', hlq.ne']

/-- Asymptotic achievability: `1 - (K + T - 1) / N ≤ C_∞(N, K, T)`. -/
theorem le_asympCapacity {N K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (hKTN : K + T - 1 < N) :
    1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ) ≤ mdsTPirAsympCapacity N K T := by
  refine le_csInf (asympSet_nonempty N K T) ?_
  rintro c ⟨M, hM, rfl⟩
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (Fin N) ≤ Fintype.card (ZMod p) := by
    rw [Fintype.card_fin, ZMod.card]; exact hNp
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hmem : 1 - ((K + T - 1 : ℕ) : ℝ) / (N : ℝ) ∈ rateSet N K T M :=
    ⟨ZMod p, inferInstance, inferInstance, inferInstance,
      star_product_hasRate hK hT hKTN hM α α.injective⟩
  exact le_csSup (rateSet_bddAbove N K T M hM) hmem

/-! ### Section 4: Resolution of the Asymptotic MDS-TPIR Capacity Conjecture -/

/-- Full formal proof of `InfoTheory.Problems.PirCodedCollusionCapacity.Statement`:
    for all `1 ≤ K`, `1 ≤ T` with `K + T - 1 < N`,
    `C_∞(N, K, T) = 1 - (K + T - 1) / N`. -/
theorem proof : InfoTheory.Problems.PirCodedCollusionCapacity.Statement := by
  intro N K T hK hT hKTN
  exact le_antisymm (asympCapacity_le hK hT hKTN) (le_asympCapacity hK hT hKTN)

end InfoTheory.Solutions.PirCodedCollusionCapacity

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.PirCodedCollusionCapacity.proof
  let axioms ← Lean.collectAxioms decl
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "unexpected axioms in {decl}: {extra}"
