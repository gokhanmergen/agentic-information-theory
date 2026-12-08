import InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic
import InfoTheory.PaperProofs.QuantumLePrivateCapacity

/-!
# Entanglement-breaking channels: `E_C(N) = E_F(N) = 0` on the frozen Core objects

For a channel `N : M_{d₁} → M_{d₂}` whose Kraus operators are all rank one
(`K_a = |u_a⟩⟨v_a|`, the Holevo/measure-and-prepare form of an entanglement-breaking channel),
every output `(id_R ⊗ N^{⊗n})(ρ)` is a mixture of product pure states, so its entanglement of
formation is `0`. Hence, for the exact objects of the frozen statement
`InfoTheory.Problems.QuantumReverseShannonNonCatalytic.Statement`,

* `channelEF N = 0` and `channelEntanglementCost N = 0`, so
* `channelEntanglementCost N = channelEF N` (the frozen identity) on this class,

for all dimensions `d₁, d₂` (in particular for qubit channels). This is an unconditional
(hypothesis-free) instance of the frozen identity and an explicit-value certificate for the
`sInf`/`sSup` objects, which the existing certificate lists as not yet certified.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QuantumReverseShannonEB

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.QuantumReverseShannonNonCatalytic
open InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic Matrix

/-! ### Index helpers -/

theorem divFin_lt {a b : ℕ} (i : Fin (a * b)) : i.1 / b < a :=
  Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)

theorem pos_of_fin {a b : ℕ} (i : Fin (a * b)) : 0 < b :=
  Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ i.2)

/-- First (outer) index of `i ∈ Fin (a·b)`. -/
def divFin {a b : ℕ} (i : Fin (a * b)) : Fin a := ⟨i.1 / b, divFin_lt i⟩

/-- Second (inner) index of `i ∈ Fin (a·b)`. -/
def modFin {a b : ℕ} (i : Fin (a * b)) : Fin b := ⟨i.1 % b, Nat.mod_lt _ (pos_of_fin i)⟩

theorem kronMat_apply' {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℂ)
    (B : Matrix (Fin m₂) (Fin n₂) ℂ) (i : Fin (m₁ * m₂)) (j : Fin (n₁ * n₂)) :
    kronMat A B i j = A (divFin i) (divFin j) * B (modFin i) (modFin j) := rfl

theorem pairIdx_lt {a b : ℕ} (x : Fin a) (y : Fin b) : x.1 * b + y.1 < a * b := by
  calc x.1 * b + y.1 < x.1 * b + b := Nat.add_lt_add_left y.2 _
    _ = (x.1 + 1) * b := by ring
    _ ≤ a * b := Nat.mul_le_mul_right b x.2

theorem divFin_pair {a b : ℕ} (x : Fin a) (y : Fin b) :
    divFin (⟨x.1 * b + y.1, pairIdx_lt x y⟩ : Fin (a * b)) = x := by
  ext; simp only [divFin]
  rw [mul_comm, Nat.mul_add_div (by have := y.2; omega), Nat.div_eq_of_lt y.2, add_zero]

theorem modFin_pair {a b : ℕ} (x : Fin a) (y : Fin b) :
    modFin (⟨x.1 * b + y.1, pairIdx_lt x y⟩ : Fin (a * b)) = y := by
  ext; simp only [modFin]
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2]

theorem sum_fin_mul' {β : Type*} [AddCommMonoid β] {a b : ℕ} (f : Fin (a * b) → β) :
    ∑ i : Fin (a * b), f i = ∑ x : Fin a, ∑ y : Fin b, f ⟨x.1 * b + y.1, pairIdx_lt x y⟩ := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
  congr 1
  ext
  rw [finProdFinEquiv_apply_val]
  ring

/-! ### Product vectors and rank-one matrices -/

/-- The product vector `c ⊗ u`. -/
def prodVec {a b : ℕ} (c : Fin a → ℂ) (u : Fin b → ℂ) : Fin (a * b) → ℂ :=
  fun i => c (divFin i) * u (modFin i)

/-- The rank-one matrix `|u⟩⟨v|`. -/
def outerMat {m n : ℕ} (u : Fin m → ℂ) (v : Fin n → ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j => u i * star (v j)

/-- `|ψ⟩⟨ψ|` as an (unnormalized) matrix. -/
def projOf {d : ℕ} (x : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => x i * star (x j)

theorem prodVec_pair {a b : ℕ} (c : Fin a → ℂ) (u : Fin b → ℂ) (x : Fin a) (y : Fin b) :
    prodVec c u ⟨x.1 * b + y.1, pairIdx_lt x y⟩ = c x * u y := by
  simp only [prodVec, divFin_pair, modFin_pair]

theorem normSq_sum_prodVec {a b : ℕ} (c : Fin a → ℂ) (u : Fin b → ℂ) :
    ∑ i, ‖prodVec c u i‖ ^ 2 = (∑ x, ‖c x‖ ^ 2) * (∑ y, ‖u y‖ ^ 2) := by
  rw [sum_fin_mul', Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [prodVec_pair, norm_mul, mul_pow]

theorem kronMat_outer {m₁ n₁ m₂ n₂ : ℕ} (u : Fin m₁ → ℂ) (v : Fin n₁ → ℂ)
    (u' : Fin m₂ → ℂ) (v' : Fin n₂ → ℂ) :
    kronMat (outerMat u v) (outerMat u' v') = outerMat (prodVec u u') (prodVec v v') := by
  ext i j
  simp only [kronMat_apply', outerMat, prodVec, Matrix.of_apply, star_mul']
  ring

theorem kronPowerMat_rankOne {d₁ d₂ : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Matrix (Fin d₂) (Fin d₁) ℂ),
      (∀ i, ∃ u v, f i = outerMat u v) → ∃ u v, kronPowerMat n f = outerMat u v
  | 0, _, _ => ⟨fun _ => 1, fun _ => 1, by ext i j; simp [kronPowerMat, outerMat]⟩
  | n + 1, f, hf => by
    obtain ⟨u, v, huv⟩ := kronPowerMat_rankOne n (fun i => f i.castSucc) (fun i => hf _)
    obtain ⟨u', v', huv'⟩ := hf (Fin.last n)
    refine ⟨prodVec u u', prodVec v v', ?_⟩
    simp only [kronPowerMat]
    rw [huv, huv', kronMat_outer]
    rfl

/-! ### Entropy of reduced product states -/

theorem ptB_prod {a b : ℕ} (c : Fin a → ℂ) (u : Fin b → ℂ) :
    @partialTraceB a b (projOf (prodVec c u)) =
      projOf (fun x => c x * ((Real.sqrt (∑ y, ‖u y‖ ^ 2) : ℝ) : ℂ)) := by
  ext x₁ x₂
  simp only [partialTraceB, projOf, Matrix.of_apply]
  have hk : ((Real.sqrt (∑ y, ‖u y‖ ^ 2) : ℝ) : ℂ) * star ((Real.sqrt (∑ y, ‖u y‖ ^ 2) : ℝ) : ℂ)
      = ∑ y, u y * star (u y) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Finset.sum_nonneg fun y _ => by positivity), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : ∀ y : Fin b, prodVec c u ⟨x₁.1 * b + y.1, pairIdx_lt x₁ y⟩ *
      star (prodVec c u ⟨x₂.1 * b + y.1, pairIdx_lt x₂ y⟩) =
      c x₁ * star (c x₂) * (u y * star (u y)) := by
    intro y; rw [prodVec_pair, prodVec_pair, star_mul']; ring
  rw [Finset.sum_congr rfl fun y _ => this y, ← Finset.mul_sum, ← hk, star_mul']
  ring

theorem trace_projOf {d : ℕ} (x : Fin d → ℂ) :
    (projOf x).trace = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  unfold Matrix.trace
  simp only [projOf, Matrix.diag, Matrix.of_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem entropy_ptB_prod {a b : ℕ} (c : Fin a → ℂ) (u : Fin b → ℂ)
    (h : ∑ i, ‖prodVec c u i‖ ^ 2 = 1) :
    matEntropy (@partialTraceB a b (projOf (prodVec c u))) = 0 := by
  rw [ptB_prod]
  set z : Fin a → ℂ := fun x => c x * ((Real.sqrt (∑ y, ‖u y‖ ^ 2) : ℝ) : ℂ)
  have hz : ∑ x, ‖z x‖ ^ 2 = 1 := by
    have h1 := InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic.partialTraceB_trace (dA := a) (dB := b) (projOf (prodVec c u))
    rw [ptB_prod, trace_projOf, trace_projOf, h] at h1
    exact_mod_cast h1
  change matEntropy (pureState z hz).mat = 0
  rw [matEntropy_eq_vonNeumannEntropy, vonNeumannEntropy_pure]

/-! ### A mixture of product pure states has zero entanglement of formation -/

theorem ef_bddBelow {dA dB : ℕ} (σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    BddBelow { r : ℝ | ∃ (m : ℕ) (P : ProbDist (Fin m)) (ψ : Fin m → Fin (dA * dB) → ℂ),
      (∀ k, ∑ i, ‖ψ k i‖ ^ 2 = 1) ∧
      (σ = ∑ k : Fin m, (P.pmf k : ℂ) • Matrix.of (fun i j => ψ k i * star (ψ k j))) ∧
      r = ∑ k : Fin m, P.pmf k *
        matEntropy (@partialTraceB dA dB (Matrix.of (fun i j => ψ k i * star (ψ k j)))) } := by
  refine ⟨0, ?_⟩
  rintro r ⟨m, P, ψ, hn, -, rfl⟩
  refine Finset.sum_nonneg fun k _ => mul_nonneg (P.nonneg k) ?_
  exact matEntropy_nonneg_of_posSemidef_trace_one
    (InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic.partialTraceB_posSemidef
      (pureMat_posSemidef (ψ k)))
    (by rw [InfoTheory.Known.Certificates.QuantumReverseShannonNonCatalytic.partialTraceB_trace,
      pureMat_trace _ (hn k)])

/-- **Key lemma.** If `σ = ∑_t |y_t⟩⟨y_t|` with every `y_t = c_t ⊗ u_t` a product vector and
    `Tr σ = 1`, then `E_F(σ) = 0`. -/
theorem ef_eq_zero_of_prod {dA dB : ℕ} {T : Type} [Fintype T]
    (c : T → Fin dA → ℂ) (u : T → Fin dB → ℂ)
    (σ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ)
    (hσ : σ = ∑ t, projOf (prodVec (c t) (u t))) (htr : σ.trace = 1) :
    @entanglementOfFormation dA dB σ = 0 := by
  classical
  refine le_antisymm ?_ (entanglementOfFormation_nonneg σ)
  -- weights
  set w : T → ℝ := fun t => ∑ i, ‖prodVec (c t) (u t) i‖ ^ 2 with hw
  have hw0 : ∀ t, 0 ≤ w t := fun t => Finset.sum_nonneg fun i _ => by positivity
  have hwsum : ∑ t, w t = 1 := by
    have h := htr
    rw [hσ, Matrix.trace_sum] at h
    simp_rw [trace_projOf] at h
    exact_mod_cast h
  -- positivity of dimensions
  have hpos : 0 < dA * dB := by
    by_contra h0
    have h0' : dA * dB = 0 := by omega
    have : σ.trace = 0 := by
      unfold Matrix.trace
      apply Finset.sum_eq_zero
      intro i _
      exact absurd i.2 (by omega)
    rw [this] at htr; exact zero_ne_one htr
  have hA : 0 < dA := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
  have hB : 0 < dB := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
  let e0A : Fin dA → ℂ := fun x => if x.1 = 0 then 1 else 0
  let e0B : Fin dB → ℂ := fun y => if y.1 = 0 then 1 else 0
  have he0A : ∑ x, ‖e0A x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single ⟨0, hA⟩]
    · simp [e0A]
    · intro x _ hx
      have : x.1 ≠ 0 := fun h => hx (Fin.ext h)
      simp [e0A, this]
    · simp
  have he0B : ∑ y, ‖e0B y‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single ⟨0, hB⟩]
    · simp [e0B]
    · intro y _ hy
      have : y.1 ≠ 0 := fun h => hy (Fin.ext h)
      simp [e0B, this]
    · simp
  -- normalized product vectors
  let c' : T → Fin dA → ℂ := fun t =>
    if w t = 0 then e0A else fun x => ((Real.sqrt (w t))⁻¹ : ℝ) * c t x
  let u' : T → Fin dB → ℂ := fun t => if w t = 0 then e0B else u t
  have hnorm : ∀ t, ∑ i, ‖prodVec (c' t) (u' t) i‖ ^ 2 = 1 := by
    intro t
    by_cases ht : w t = 0
    · simp only [c', u', ht, ite_true]
      rw [normSq_sum_prodVec, he0A, he0B, one_mul]
    · simp only [c', u', ht, ite_false]
      have hwt : 0 < w t := lt_of_le_of_ne (hw0 t) (Ne.symm ht)
      have hprod : w t = (∑ x, ‖c t x‖ ^ 2) * (∑ y, ‖u t y‖ ^ 2) := normSq_sum_prodVec _ _
      rw [normSq_sum_prodVec]
      have : ∑ x, ‖((Real.sqrt (w t))⁻¹ : ℝ) * c t x‖ ^ 2 =
          (w t)⁻¹ * ∑ x, ‖c t x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt hwt.le]
      rw [this, mul_assoc, ← hprod, inv_mul_cancel₀ ht]
  have hproj : ∀ t, ((w t : ℝ) : ℂ) • projOf (prodVec (c' t) (u' t)) =
      projOf (prodVec (c t) (u t)) := by
    intro t
    by_cases ht : w t = 0
    · have hzero : ∀ i, prodVec (c t) (u t) i = 0 := by
        intro i
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp
          (show ∑ i, ‖prodVec (c t) (u t) i‖ ^ 2 = 0 from ht) i (Finset.mem_univ _)
        simpa using h
      ext i j
      simp [projOf, hzero, ht]
    · have hwt : 0 < w t := lt_of_le_of_ne (hw0 t) (Ne.symm ht)
      ext i j
      simp only [c', u', ht, ite_false, projOf, prodVec, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hs : ((w t : ℝ) : ℂ) * (((Real.sqrt (w t))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (w t))⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, ← mul_inv,
          Real.mul_self_sqrt hwt.le, mul_inv_cancel₀ ht, Complex.ofReal_one]
      linear_combination (c t (divFin i) * u t (modFin i) *
        ((starRingEnd ℂ) (c t (divFin j)) * (starRingEnd ℂ) (u t (modFin j)))) * hs
  -- reindex to `Fin m`
  let eT := Fintype.equivFin T
  let P : ProbDist (Fin (Fintype.card T)) :=
    { pmf := fun k => w (eT.symm k)
      nonneg := fun k => hw0 _
      sum_one := by rw [eT.symm.sum_comp w, hwsum] }
  apply csInf_le (ef_bddBelow σ)
  refine ⟨Fintype.card T, P, fun k => prodVec (c' (eT.symm k)) (u' (eT.symm k)),
    fun k => hnorm _, ?_, ?_⟩
  · rw [hσ]
    change _ = ∑ k, ((w (eT.symm k) : ℝ) : ℂ) • projOf (prodVec (c' (eT.symm k)) (u' (eT.symm k)))
    rw [eT.symm.sum_comp (fun t => ((w t : ℝ) : ℂ) • projOf (prodVec (c' t) (u' t)))]
    exact Finset.sum_congr rfl fun t _ => (hproj t).symm
  · symm
    refine Finset.sum_eq_zero fun k _ => ?_
    change P.pmf k * matEntropy (@partialTraceB dA dB (projOf (prodVec _ _))) = 0
    rw [entropy_ptB_prod _ _ (hnorm _), mul_zero]

/-! ### Rank-one Kraus operators act as product vectors -/

theorem kron_outer_mulVec {dR D D' : ℕ} (u : Fin D → ℂ) (v : Fin D' → ℂ)
    (x : Fin (dR * D') → ℂ) :
    (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (outerMat u v)) *ᵥ x =
      prodVec (fun r => ∑ j, (1 : Matrix (Fin dR) (Fin dR) ℂ) r (divFin j) *
        star (v (modFin j)) * x j) u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, kronMat_apply', outerMat, Matrix.of_apply, prodVec,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem conj_projOf {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    K * projOf x * Kᴴ = projOf (K *ᵥ x) := by
  have h1 : projOf x = (braRow x)ᴴ * braRow x := pureMat_eq x
  have h2 : braRow x * Kᴴ = braRow (K *ᵥ x) := by
    ext i j
    simp only [braRow, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => by ring
  calc K * projOf x * Kᴴ = (braRow x * Kᴴ)ᴴ * (braRow x * Kᴴ) := by
        rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = projOf (K *ᵥ x) := by rw [h2]; exact (pureMat_eq _).symm

/-! ### Trace preservation -/

theorem trace_kraus_sum {S : Type} [Fintype S] {m n : ℕ} (K : S → Matrix (Fin m) (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (∑ s, K s * ρ * (K s)ᴴ).trace = ((∑ s, (K s)ᴴ * K s) * ρ).trace := by
  rw [Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.trace_mul_cycle]

theorem kron_one_tp {S : Type} [Fintype S] {dR m n : ℕ} (P : S → Matrix (Fin m) (Fin n) ℂ)
    (h : ∑ s, (P s)ᴴ * P s = 1) :
    ∑ s, (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (P s))ᴴ *
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (P s) = 1 := by
  simp_rw [kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul]
  have : ∑ s, kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((P s)ᴴ * P s) =
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (∑ s, (P s)ᴴ * P s) := by
    ext i j
    simp only [Matrix.sum_apply, kronMat_apply', Finset.mul_sum]
  rw [this, h, kronMat_one]

theorem kronPower_tp {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ) :
    ∑ s : Fin n → Fin N.numKraus,
      (kronPowerMat n (fun i => N.kraus (s i)))ᴴ * kronPowerMat n (fun i => N.kraus (s i)) = 1 := by
  set X := ∑ s : Fin n → Fin N.numKraus,
      (kronPowerMat n (fun i => N.kraus (s i)))ᴴ * kronPowerMat n (fun i => N.kraus (s i))
  have hX : ∀ ρ : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ, (X * ρ).trace = ρ.trace := by
    intro ρ
    rw [← trace_kraus_sum]
    exact channelPowerApply_trace N n ρ
  ext i j
  have h := hX (Matrix.single j i 1)
  rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul] at h
  rw [h]
  by_cases hij : i = j
  · subst hij; simp [Matrix.trace]
  · rw [Matrix.one_apply_ne hij]
    unfold Matrix.trace
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.diag, Matrix.single_apply]
    split_ifs with hk
    · exact absurd (hk.2.trans hk.1.symm) hij
    · rfl

/-! ### Entanglement-breaking channels -/

/-- All Kraus operators of `N` are rank one, `K_a = |u_a⟩⟨v_a|` (Holevo form of an
    entanglement-breaking channel). -/
def RankOneKraus {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : Prop :=
  ∀ a, ∃ (u : Fin d₂ → ℂ) (v : Fin d₁ → ℂ), N.kraus a = outerMat u v

theorem density_eq_sum_projOf {d : ℕ} (ρ : DensityMatrix d) :
    ρ.mat = ∑ k, projOf (fun i => ((Real.sqrt ((QuantumLePrivateCapacity.eigDist ρ).pmf k) : ℝ) : ℂ) *
      QuantumLePrivateCapacity.eigVec ρ k i) := by
  rw [QuantumLePrivateCapacity.density_eq_sum_pure ρ]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := (QuantumLePrivateCapacity.eigDist ρ).nonneg k
  ext i j
  simp only [pureState, projOf, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  have : (((Real.sqrt ((QuantumLePrivateCapacity.eigDist ρ).pmf k)) : ℝ) : ℂ) *
      (((Real.sqrt ((QuantumLePrivateCapacity.eigDist ρ).pmf k)) : ℝ) : ℂ) =
      (((QuantumLePrivateCapacity.eigDist ρ).pmf k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk]
  linear_combination (-(QuantumLePrivateCapacity.eigVec ρ k i *
    (starRingEnd ℂ) (QuantumLePrivateCapacity.eigVec ρ k j))) * this

/-- **Core channel lemma.** Under a family of rank-one Kraus operators `I_R ⊗ |u_s⟩⟨v_s|`
    with total trace one, the output has zero entanglement of formation. -/
theorem ef_rankOne_output {S : Type} [Fintype S] {dR D D' : ℕ}
    (u : S → Fin D → ℂ) (v : S → Fin D' → ℂ) (ρ : DensityMatrix (dR * D'))
    (htp : ∑ s, (outerMat (u s) (v s))ᴴ * outerMat (u s) (v s) = 1) :
    @entanglementOfFormation dR D (∑ s,
      kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (outerMat (u s) (v s)) * ρ.mat *
        (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (outerMat (u s) (v s)))ᴴ) = 0 := by
  set x : Fin (dR * D') → Fin (dR * D') → ℂ := fun k i =>
    ((Real.sqrt ((QuantumLePrivateCapacity.eigDist ρ).pmf k) : ℝ) : ℂ) *
      QuantumLePrivateCapacity.eigVec ρ k i
  have hρ : ρ.mat = ∑ k, projOf (x k) := density_eq_sum_projOf ρ
  refine ef_eq_zero_of_prod (T := S × Fin (dR * D'))
    (fun p => fun r => ∑ j, (1 : Matrix (Fin dR) (Fin dR) ℂ) r (divFin j) *
        star (v p.1 (modFin j)) * x p.2 j)
    (fun p => u p.1) _ ?_ ?_
  · conv_lhs => rw [hρ]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conj_projOf, kron_outer_mulVec]
  · rw [trace_kraus_sum, kron_one_tp _ htp, Matrix.one_mul, ρ.trace_one]

theorem ef_idTensorChannel_zero {d₁ d₂ : ℕ} {N : QuantumChannel d₁ d₂} (hN : RankOneKraus N)
    (dR : ℕ) (ρ : DensityMatrix (dR * d₁)) :
    @entanglementOfFormation dR d₂ (idTensorChannelApply dR N ρ.mat) = 0 := by
  choose u v huv using hN
  have htp : ∑ a, (outerMat (u a) (v a))ᴴ * outerMat (u a) (v a) = 1 := by
    simp_rw [← huv]; exact N.tracePreserving
  have h := ef_rankOne_output u v ρ htp
  simp only [idTensorChannelApply, huv]
  exact h

theorem ef_idTensorPower_zero {d₁ d₂ : ℕ} {N : QuantumChannel d₁ d₂} (hN : RankOneKraus N)
    (dR n : ℕ) (ρ : DensityMatrix (dR * d₁ ^ n)) :
    @entanglementOfFormation dR (d₂ ^ n) (idTensorPowerApply dR N n ρ.mat) = 0 := by
  have hr : ∀ s : Fin n → Fin N.numKraus, ∃ (u : Fin (d₂ ^ n) → ℂ) (v : Fin (d₁ ^ n) → ℂ),
      kronPowerMat n (fun i => N.kraus (s i)) = outerMat u v :=
    fun s => kronPowerMat_rankOne n _ (fun i => hN (s i))
  choose u v huv using hr
  have htp : ∑ s, (outerMat (u s) (v s))ᴴ * outerMat (u s) (v s) = 1 := by
    simp_rw [← huv]; exact kronPower_tp N n
  have h := ef_rankOne_output u v ρ htp
  simp only [idTensorPowerApply, huv]
  exact h

/-- `E_F(N) = 0` for every channel with rank-one Kraus operators. -/
theorem channelEF_eq_zero {d₁ d₂ : ℕ} {N : QuantumChannel d₁ d₂} (hN : RankOneKraus N) :
    channelEF N = 0 := by
  refine le_antisymm ?_ (channelEF_nonneg N)
  apply Real.sSup_nonpos
  rintro r ⟨ρ, rfl⟩
  rw [ef_idTensorChannel_zero hN]

/-- `E_C(N) = 0` for every channel with rank-one Kraus operators. -/
theorem channelEntanglementCost_eq_zero {d₁ d₂ : ℕ} {N : QuantumChannel d₁ d₂}
    (hN : RankOneKraus N) : channelEntanglementCost N = 0 := by
  refine le_antisymm ?_ (channelEntanglementCost_nonneg N)
  refine (channelEntanglementCost_le_one_letter N).trans ?_
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply Real.sSup_nonpos
  rintro r ⟨ρ, rfl⟩
  rw [ef_idTensorPower_zero hN]

/-- The frozen identity `E_C(N) = E_F(N)` holds for every channel (any dimensions) with
    rank-one Kraus operators. -/
theorem cost_eq_ef_of_rankOne {d₁ d₂ : ℕ} {N : QuantumChannel d₁ d₂} (hN : RankOneKraus N) :
    channelEntanglementCost N = channelEF N := by
  rw [channelEntanglementCost_eq_zero hN, channelEF_eq_zero hN]

/-- The frozen `Statement`, restricted to qubit channels with rank-one Kraus operators. -/
theorem statement_on_rankOne :
    ∀ N : QuantumChannel 2 2, RankOneKraus N → channelEntanglementCost N = channelEF N :=
  fun _ hN => cost_eq_ef_of_rankOne hN

end InfoTheory.PaperProofs.QuantumReverseShannonEB

run_cmd do
  for result in #[``InfoTheory.PaperProofs.QuantumReverseShannonEB.channelEF_eq_zero,
      ``InfoTheory.PaperProofs.QuantumReverseShannonEB.channelEntanglementCost_eq_zero,
      ``InfoTheory.PaperProofs.QuantumReverseShannonEB.cost_eq_ef_of_rankOne,
      ``InfoTheory.PaperProofs.QuantumReverseShannonEB.statement_on_rankOne] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
