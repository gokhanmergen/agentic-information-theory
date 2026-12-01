import InfoTheory.Problems.BayesPredictiveKlConsistency

/-!
# Certificate for `InfoTheory.Problems.BayesPredictiveKlConsistency`

The frozen statement asks (Barron 1987, countable case) whether, for every law `P₀` on `ℕ` and
every countable prior (weights `w` on components `Q`) whose KL neighbourhoods of `P₀` all have
positive mass, the expected relative-entropy risk `bayesRisk P₀ w Q n = E_{P₀ⁿ} D(P₀ ‖ p̂ₙ)` of
the Bayes predictive tends to `0`.

## Certified (about exactly these objects)
* **`klNat` is relative entropy.**  `klNat_self`, `eq_of_klNat_eq_zero`, `klNat_eq_zero_iff`
  (`D(P ‖ Q) = 0 ↔ P = Q`); `klNat_eq_top` (`= ⊤` without absolute continuity);
  `klNat_eq_ofReal_tsum`, `summable_of_klNat_ne_top`, `klNat_ne_top_iff`: whenever it is finite,
  `klNat P Q = ∑ₓ p(x) log (p(x) / q(x))`, and it is finite exactly when `P ≪ Q` and that series
  converges.
* **The predictive is the posterior mean, and junk is harmless.**  `predictive_apply_of_ne`:
  `p̂(x) = ∑ₖ w(k) Lₖ Qₖ(x) / ∑ₖ w(k) Lₖ` whenever the mixture likelihood is positive;
  `mixLik_ne_zero`: under the hypothesis this holds for every sample of positive
  `P₀ⁿ`-probability; `bayesRisk_eq_of_posteriorMean`: hence `bayesRisk` does not depend on the
  choice made on null samples; `bayesRisk_ne_top`: every risk is finite under the hypothesis.
* **Indexing.**  `posterior_of_fin_zero`, `bayesRisk_zero`: at `n = 0` the risk is
  `D(P₀ ‖ ∑ₖ w(k) Qₖ)`, the divergence from the prior predictive.
* **Satisfiability and a regression test.**  `hasKLSupport_of_components`,
  `bayesRisk_eq_zero_of_components`, `pointMass_instance`: a prior all of whose components equal
  `P₀` (e.g. `w = δ₀`, `Q ≡ P₀`) satisfies the hypothesis, for every `P₀`, and has risk `0`.
* **Redundancy identity** (Barron's proof of Lemma 1; Clarke–Barron).  `redundancy P₀ w Q n` is
  `D(P₀ⁿ ‖ Mⁿ)` for the mixture marginal `Mⁿ = mixLik w Q`.  `mixLik_cons` (the mixture factors
  through the predictive), `redundancy_succ`, and `sum_bayesRisk_eq_redundancy`:
  `∑_{k<n} bayesRisk k = D(P₀ⁿ ‖ Mⁿ)`, the redundancy of the Bayes mixture code;
  `redundancy_pure`: `D(P₀ⁿ ‖ Qₖⁿ) = n D(P₀ ‖ Qₖ)`.
* **Barron's bound and Lemma 1.**  `redundancy_le`:
  `D(P₀ⁿ ‖ Mⁿ) ≤ n D(P₀ ‖ Qₖ) + log (1 / w(k))` for every component of positive weight;
  `cesaro_tendsto_zero`: under the hypothesis, `(1/n) ∑_{k<n} bayesRisk k → 0`;
  `frequently_bayesRisk_lt`: `liminf bayesRisk = 0`.
* **The atom case.**  `tsum_bayesRisk_le_of_atom`, `tendsto_of_atom`: if `P₀` is itself a
  component of positive weight `w(k)`, then `∑ₙ bayesRisk n ≤ log (1 / w(k))`, so the conclusion of
  `Statement` holds.  The open case is `P₀` in the KL closure of the components but not among them.

## Not certified
* The conclusion of `Statement` in general (the open problem), and the almost-sure version
  `D(P₀ ‖ p̂ₙ) → 0` asked by Barron, which is not part of `Statement`.
* Barron's Lemma 2 (the Cesàro-averaged estimator `(1/n) ∑_{k<n} p̂ₖ` is consistent): it needs
  convexity of `klNat` in its second argument and the marginalization of `P₀ⁿ` onto prefixes.
* The non-monotonicity of the risk (it can increase at some `n`; Barron 1987, 1998;
  Grünwald–Kotłowski 2011).
* Rates (e.g. Clarke–Barron's `(d/2) log n` redundancy for smooth parametric families), the
  general-prior version, and the posterior-consistency results (Schwartz, Barron–Schervish–
  Wasserman, Walker) quoted in the problem page.
-/

open scoped ENNReal

namespace InfoTheory.Known.Certificates.BayesPredictiveKlConsistency

open InfoTheory.Problems.BayesPredictiveKlConsistency

/-! ### The divergence `klNat` -/

/-- The real summand `p log (p / q) − p + q` of `klNat`. -/
noncomputable def phi (p q : ℝ) : ℝ := p * Real.log (p / q) - p + q

theorem phi_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ phi p q := by
  unfold phi
  rcases hp.eq_or_lt with rfl | hp
  · simpa using hq.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    have hl : Real.log (p / q) = - Real.log (q / p) := by
      rw [← Real.log_inv, inv_div]
    have h2 : p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left h hp.le
    have h3 : p * (q / p - 1) = q - p := by field_simp
    rw [hl]
    linarith

theorem phi_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) : 0 < phi p q := by
  unfold phi
  have hne' : q / p ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hp.ne').1 h).symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hq hp) hne'
  have hl : Real.log (p / q) = - Real.log (q / p) := by
    rw [← Real.log_inv, inv_div]
  have h2 : p * Real.log (q / p) < p * (q / p - 1) := mul_lt_mul_of_pos_left h hp
  have h3 : p * (q / p - 1) = q - p := by field_simp
  rw [hl]
  linarith

/-- The summand of `klNat P Q` at `x`. -/
theorem klNat_eq_tsum (P Q : PMF ℕ) : klNat P Q = ∑' x, (if P x = 0 then Q x else
    if Q x = 0 then ⊤ else ENNReal.ofReal (phi (P x).toReal (Q x).toReal)) := rfl

/-- `D(P ‖ P) = 0`. -/
theorem klNat_self (P : PMF ℕ) : klNat P P = 0 := by
  refine tsum_eq_zero_iff.2 fun x => ?_
  by_cases h : P x = 0
  · simp [h]
  · have hr : (P x).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h, P.apply_ne_top x⟩
    simp [h, div_self hr]

/-- `D(P ‖ Q) = ⊤` when `P` puts mass where `Q` puts none. -/
theorem klNat_eq_top {P Q : PMF ℕ} {x : ℕ} (hP : P x ≠ 0) (hQ : Q x = 0) : klNat P Q = ⊤ :=
  tsum_eq_top_of_eq_top ⟨x, by simp [hP, hQ]⟩

/-- Finite `D(P ‖ Q)` forces absolute continuity `P ≪ Q`. -/
theorem ne_zero_of_klNat_ne_top {P Q : PMF ℕ} (h : klNat P Q ≠ ⊤) {x : ℕ} (hP : P x ≠ 0) :
    Q x ≠ 0 :=
  fun hQ => h (klNat_eq_top hP hQ)

/-- `D(P ‖ Q) = 0` only if `P = Q`. -/
theorem eq_of_klNat_eq_zero {P Q : PMF ℕ} (h : klNat P Q = 0) : P = Q := by
  ext x
  have hx := tsum_eq_zero_iff.1 h x
  by_cases hP : P x = 0
  · simp only [hP, ite_true] at hx
    rw [hP, hx]
  · by_cases hQ : Q x = 0
    · simp [hP, hQ] at hx
    · simp only [hP, hQ, ite_false, ENNReal.ofReal_eq_zero] at hx
      have hp : 0 < (P x).toReal := ENNReal.toReal_pos hP (P.apply_ne_top x)
      have hq : 0 < (Q x).toReal := ENNReal.toReal_pos hQ (Q.apply_ne_top x)
      have hpq : (P x).toReal = (Q x).toReal := by
        by_contra hne
        have := phi_pos hp hq hne
        unfold phi at this
        linarith
      exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x) (Q.apply_ne_top x)).1 hpq

theorem klNat_eq_zero_iff {P Q : PMF ℕ} : klNat P Q = 0 ↔ P = Q :=
  ⟨eq_of_klNat_eq_zero, fun h => h ▸ klNat_self P⟩

/-- Under absolute continuity every summand of `klNat` is `ofReal (phi p q)`. -/
theorem klNat_eq_tsum_ofReal_phi {P Q : PMF ℕ} (hac : ∀ x, P x ≠ 0 → Q x ≠ 0) :
    klNat P Q = ∑' x, ENNReal.ofReal (phi (P x).toReal (Q x).toReal) := by
  refine tsum_congr fun x => ?_
  by_cases hP : P x = 0
  · simp [hP, phi, ENNReal.ofReal_toReal (Q.apply_ne_top x)]
  · simp [hP, hac x hP, phi]

/-- **`klNat` is the usual relative entropy.**  If `P ≪ Q` and `∑ p log (p / q)` converges, then
    `klNat P Q = ∑ₓ p(x) log (p(x) / q(x))` (nats). -/
theorem klNat_eq_ofReal_tsum {P Q : PMF ℕ} (hac : ∀ x, P x ≠ 0 → Q x ≠ 0)
    (hs : Summable fun x => (P x).toReal * Real.log ((P x).toReal / (Q x).toReal)) :
    klNat P Q =
      ENNReal.ofReal (∑' x, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal)) := by
  have hPs : Summable fun x => (P x).toReal :=
    ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)
  have hQs : Summable fun x => (Q x).toReal :=
    ENNReal.summable_toReal (by rw [Q.tsum_coe]; exact ENNReal.one_ne_top)
  have hP1 : ∑' x, (P x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => P.apply_ne_top x), P.tsum_coe, ENNReal.toReal_one]
  have hQ1 : ∑' x, (Q x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => Q.apply_ne_top x), Q.tsum_coe, ENNReal.toReal_one]
  have hnn : ∀ x, 0 ≤ phi (P x).toReal (Q x).toReal := by
    intro x
    by_cases hP : P x = 0
    · simp [hP, phi]
    · exact phi_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_pos (hac x hP) (Q.apply_ne_top x))
  have hphis : Summable fun x => phi (P x).toReal (Q x).toReal :=
    (hs.sub hPs).add hQs
  rw [klNat_eq_tsum_ofReal_phi hac, ← ENNReal.ofReal_tsum_of_nonneg hnn hphis]
  congr 1
  unfold phi
  rw [(hs.sub hPs).tsum_add hQs, hs.tsum_sub hPs, hP1, hQ1]
  ring

/-- Conversely, finite `klNat P Q` forces `∑ p log (p / q)` to converge (and `P ≪ Q`), so
    `klNat` agrees with the textbook relative entropy in every case. -/
theorem summable_of_klNat_ne_top {P Q : PMF ℕ} (h : klNat P Q ≠ ⊤) :
    Summable fun x => (P x).toReal * Real.log ((P x).toReal / (Q x).toReal) := by
  have hac : ∀ x, P x ≠ 0 → Q x ≠ 0 := fun x hx => ne_zero_of_klNat_ne_top h hx
  have hPs : Summable fun x => (P x).toReal :=
    ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)
  have hQs : Summable fun x => (Q x).toReal :=
    ENNReal.summable_toReal (by rw [Q.tsum_coe]; exact ENNReal.one_ne_top)
  have hnn : ∀ x, 0 ≤ phi (P x).toReal (Q x).toReal := by
    intro x
    by_cases hP : P x = 0
    · simp [hP, phi]
    · exact phi_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_pos (hac x hP) (Q.apply_ne_top x))
  rw [klNat_eq_tsum_ofReal_phi hac] at h
  have hs := ENNReal.summable_toReal h
  simp_rw [ENNReal.toReal_ofReal (hnn _)] at hs
  have heq : (fun x => (P x).toReal * Real.log ((P x).toReal / (Q x).toReal)) =
      fun x => phi (P x).toReal (Q x).toReal + (P x).toReal - (Q x).toReal := by
    funext x
    unfold phi
    ring
  rw [heq]
  exact (hs.add hPs).sub hQs

/-- `klNat P Q < ⊤` iff `P ≪ Q` and `∑ p log (p / q)` converges. -/
theorem klNat_ne_top_iff {P Q : PMF ℕ} : klNat P Q ≠ ⊤ ↔ (∀ x, P x ≠ 0 → Q x ≠ 0) ∧
    Summable fun x => (P x).toReal * Real.log ((P x).toReal / (Q x).toReal) :=
  ⟨fun h => ⟨fun _ hx => ne_zero_of_klNat_ne_top h hx, summable_of_klNat_ne_top h⟩,
    fun ⟨hac, hs⟩ => by rw [klNat_eq_ofReal_tsum hac hs]; exact ENNReal.ofReal_ne_top⟩

/-! ### Posterior and predictive -/

theorem posterior_apply_of_ne {w : PMF ℕ} {Q : ℕ → PMF ℕ} {n : ℕ} {xs : Fin n → ℕ}
    (h : mixLik w Q xs ≠ 0) (k : ℕ) :
    posterior w Q xs k = w k * (∏ i, Q k (xs i)) / mixLik w Q xs := by
  rw [posterior, dite_eq_right_of_eq_false (eq_false h)]
  exact (div_eq_mul_inv _ _).symm

/-- **The predictive is the posterior mean** (Barron's `p̂ₙ`): whenever the sample has positive
    mixture likelihood, `p̂(x) = ∑ₖ w(k) Lₖ Qₖ(x) / ∑ₖ w(k) Lₖ` with `Lₖ = ∏ᵢ Qₖ(xᵢ)`. -/
theorem predictive_apply_of_ne {w : PMF ℕ} {Q : ℕ → PMF ℕ} {n : ℕ} {xs : Fin n → ℕ}
    (h : mixLik w Q xs ≠ 0) (x : ℕ) :
    predictive w Q xs x = (∑' k, w k * (∏ i, Q k (xs i)) * Q k x) / mixLik w Q xs := by
  rw [predictive, PMF.bind_apply]
  simp_rw [posterior_apply_of_ne h, div_eq_mul_inv]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  ring

/-- Posterior weights vanish off the support of the prior (in both branches of `posterior`). -/
theorem posterior_eq_zero {w : PMF ℕ} {Q : ℕ → PMF ℕ} {n : ℕ} (xs : Fin n → ℕ) {k : ℕ}
    (hk : w k = 0) : posterior w Q xs k = 0 := by
  by_cases h : mixLik w Q xs = 0
  · rw [posterior, dite_eq_left_of_eq_true (eq_true h), hk]
  · rw [posterior_apply_of_ne h, hk, zero_mul, ENNReal.zero_div]

/-- **Junk values never matter.**  Under the KL-support hypothesis, every sample with positive
    `P₀ⁿ`-probability has positive mixture likelihood, so the `mixLik = 0` branch of `posterior`
    is used only on a `P₀ⁿ`-null set. -/
theorem mixLik_ne_zero {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ} (hS : HasKLSupport P₀ w Q) {n : ℕ}
    {xs : Fin n → ℕ} (hx : ∏ i, P₀ (xs i) ≠ 0) : mixLik w Q xs ≠ 0 := by
  obtain ⟨k, hk, hkl⟩ := hS 1 one_pos
  have hfin : klNat P₀ (Q k) ≠ ⊤ := ne_top_of_lt hkl
  have hQ : ∏ i, Q k (xs i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    ne_zero_of_klNat_ne_top hfin (Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ i))
  intro h0
  have := tsum_eq_zero_iff.1 h0 k
  rcases mul_eq_zero.1 this with h | h
  · exact hk h
  · exact hQ h

/-- Consequently `bayesRisk` is the same for *any* choice of predictive that agrees with the
    posterior-mean formula on samples of positive mixture likelihood. -/
theorem bayesRisk_eq_of_posteriorMean {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ}
    (hS : HasKLSupport P₀ w Q) {n : ℕ} (pm : (Fin n → ℕ) → PMF ℕ)
    (hpm : ∀ xs, mixLik w Q xs ≠ 0 →
      ∀ x, pm xs x = (∑' k, w k * (∏ i, Q k (xs i)) * Q k x) / mixLik w Q xs) :
    bayesRisk P₀ w Q n = ∑' xs, (∏ i, P₀ (xs i)) * klNat P₀ (pm xs) := by
  refine tsum_congr fun xs => ?_
  by_cases hx : ∏ i, P₀ (xs i) = 0
  · simp [hx]
  · have hm := mixLik_ne_zero hS hx
    have : predictive w Q xs = pm xs := by
      ext x
      rw [predictive_apply_of_ne hm, hpm xs hm]
    rw [this]

/-! ### Sanity checks on the indexing and on trivial priors -/

/-- With no data the posterior is the prior. -/
theorem posterior_of_fin_zero (w : PMF ℕ) (Q : ℕ → PMF ℕ) (xs : Fin 0 → ℕ) :
    posterior w Q xs = w := by
  have hm : mixLik w Q xs = 1 := by simp [mixLik]
  ext k
  rw [posterior_apply_of_ne (by rw [hm]; exact one_ne_zero), hm]
  simp

/-- **`n = 0`:** the risk at sample size `0` is the divergence from `P₀` of the prior predictive
    (the mixture `∑ₖ w(k) Qₖ`). -/
theorem bayesRisk_zero (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) :
    bayesRisk P₀ w Q 0 = klNat P₀ (w.bind Q) := by
  rw [bayesRisk, tsum_eq_single (Fin.elim0 : Fin 0 → ℕ)
    (fun b hb => (hb (Subsingleton.elim _ _)).elim)]
  simp [predictive, posterior_of_fin_zero]

/-- If every component of positive prior weight equals `P₀`, the predictive is `P₀` itself. -/
theorem predictive_eq_of_components {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ}
    (hQ : ∀ k, w k ≠ 0 → Q k = P₀) {n : ℕ} (xs : Fin n → ℕ) : predictive w Q xs = P₀ := by
  ext x
  rw [predictive, PMF.bind_apply]
  have : ∀ k, posterior w Q xs k * Q k x = posterior w Q xs k * P₀ x := by
    intro k
    by_cases hk : w k = 0
    · rw [posterior_eq_zero xs hk, zero_mul, zero_mul]
    · rw [hQ k hk]
  rw [tsum_congr this, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Such priors satisfy the hypothesis and have risk `0` at every sample size. -/
theorem bayesRisk_eq_zero_of_components {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ}
    (hQ : ∀ k, w k ≠ 0 → Q k = P₀) (n : ℕ) : bayesRisk P₀ w Q n = 0 := by
  simp [bayesRisk, predictive_eq_of_components hQ, klNat_self]

theorem hasKLSupport_of_components {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ}
    (hQ : ∀ k, w k ≠ 0 → Q k = P₀) : HasKLSupport P₀ w Q := by
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 :=
    w.support_nonempty.imp fun k hk => (PMF.mem_support_iff w k).1 hk
  exact ⟨k, hk, by rw [hQ k hk, klNat_self]; exact hε⟩

/-- **Regression test.**  The point-mass prior at the truth (`w = δ₀`, all components `P₀`)
    satisfies the hypothesis of `Statement` and its conclusion; in particular the hypothesis is
    satisfiable for every `P₀`. -/
theorem pointMass_instance (P₀ : PMF ℕ) :
    HasKLSupport P₀ (PMF.pure 0) (fun _ => P₀) ∧
      Filter.Tendsto (bayesRisk P₀ (PMF.pure 0) (fun _ => P₀)) Filter.atTop (nhds 0) := by
  have hQ : ∀ k, (PMF.pure 0 : PMF ℕ) k ≠ 0 → (fun _ => P₀) k = P₀ := fun _ _ => rfl
  refine ⟨hasKLSupport_of_components hQ, ?_⟩
  have : bayesRisk P₀ (PMF.pure 0) (fun _ => P₀) = fun _ => 0 :=
    funext (bayesRisk_eq_zero_of_components hQ)
  rw [this]
  exact tendsto_const_nhds

/-! ### The redundancy identity (chain rule) -/

/-- The extended-valued summand `v φ(u / v)` of a relative entropy. -/
noncomputable def phiE (u v : ℝ≥0∞) : ℝ≥0∞ :=
  if u = 0 then v else if v = 0 then ⊤ else ENNReal.ofReal (phi u.toReal v.toReal)

theorem klNat_eq_tsum_phiE (P Q : PMF ℕ) : klNat P Q = ∑' x, phiE (P x) (Q x) := rfl

/-- The redundancy `D(P₀ⁿ ‖ Mⁿ)` of the Bayes mixture code: relative entropy (same summand form as
    `klNat`) between the product law `P₀ⁿ` of `n` observations and the mixture marginal
    `Mⁿ = mixLik w Q`. -/
noncomputable def redundancy (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∑' xs : Fin n → ℕ, phiE (∏ i, P₀ (xs i)) (mixLik w Q xs)

/-- Real form of the termwise chain rule. -/
theorem phi_mul_add {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hc : 0 < c) :
    phi (p * a) (b * c) + (a * c + b * p) = p * phi a b + a * phi p c + (a * p + b * c) := by
  have hlog : Real.log (p * a / (b * c)) = Real.log (a / b) + Real.log (p / c) := by
    rw [← Real.log_mul (div_ne_zero ha.ne' hb.ne') (div_ne_zero hp.ne' hc.ne')]
    congr 1
    field_simp
  unfold phi
  rw [hlog]
  ring

/-- Termwise chain rule in `ℝ≥0∞`: `φ(pA, Bc) + Ac + Bp = p φ(A, B) + A φ(p, c) + Ap + Bc`
    (the cross terms make every summand nonnegative). -/
theorem phiE_mul_add {A B p c : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hp : p ≠ ⊤) (hc : c ≠ ⊤) :
    phiE (p * A) (B * c) + (A * c + B * p) = p * phiE A B + A * phiE p c + (A * p + B * c) := by
  by_cases hA0 : A = 0
  · subst hA0
    simp only [phiE, mul_zero, ite_true, zero_mul]
    ring
  by_cases hp0 : p = 0
  · subst hp0
    simp only [phiE, zero_mul, ite_true, mul_zero]
    ring
  have hpA : p * A ≠ 0 := mul_ne_zero hp0 hA0
  by_cases hB0 : B = 0
  · subst hB0
    simp [phiE, hpA, hA0, ENNReal.mul_top hp0]
  by_cases hc0 : c = 0
  · subst hc0
    simp [phiE, hpA, hp0, ENNReal.mul_top hA0]
  have hBc : B * c ≠ 0 := mul_ne_zero hB0 hc0
  simp only [phiE, hpA, hBc, hA0, hB0, hp0, hc0, ite_false]
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ A = ENNReal.ofReal a :=
    ⟨A.toReal, ENNReal.toReal_pos hA0 hA, (ENNReal.ofReal_toReal hA).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ B = ENNReal.ofReal b :=
    ⟨B.toReal, ENNReal.toReal_pos hB0 hB, (ENNReal.ofReal_toReal hB).symm⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 < q ∧ p = ENNReal.ofReal q :=
    ⟨p.toReal, ENNReal.toReal_pos hp0 hp, (ENNReal.ofReal_toReal hp).symm⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ c = ENNReal.ofReal d :=
    ⟨c.toReal, ENNReal.toReal_pos hc0 hc, (ENNReal.ofReal_toReal hc).symm⟩
  have h1 := phi_nonneg (mul_pos hq ha).le (mul_pos hb hd)
  have h2 := phi_nonneg ha.le hb
  have h3 := phi_nonneg hq.le hd
  simp only [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul hq.le,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal hd.le, ENNReal.toReal_ofReal (mul_pos hq ha).le,
    ENNReal.toReal_ofReal (mul_pos hb hd).le]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add h1 (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [phi_mul_add ha hb hq hd]

/-- Reindex `(n+1)`-samples as (first observation, remaining `n`). -/
theorem tsum_fin_succ {n : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ≥0∞) :
    ∑' ys, F ys = ∑' x, ∑' xs : Fin n → ℕ, F (Fin.cons x xs) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq F, tsum_prod']
  rfl

/-- The product law `P₀ⁿ` has total mass `1`. -/
theorem tsum_prod_pmf (P : PMF ℕ) : ∀ n : ℕ, ∑' xs : Fin n → ℕ, ∏ i, P (xs i) = 1
  | 0 => by
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) (fun b hb => (hb (Subsingleton.elim _ _)).elim)]
    simp
  | n + 1 => by
    rw [tsum_fin_succ]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left,
      tsum_prod_pmf P n, mul_one, P.tsum_coe]

/-- The mixture marginal `Mⁿ` has total mass `1`. -/
theorem tsum_mixLik (w : PMF ℕ) (Q : ℕ → PMF ℕ) (n : ℕ) :
    ∑' xs : Fin n → ℕ, mixLik w Q xs = 1 := by
  unfold mixLik
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, tsum_prod_pmf, mul_one, w.tsum_coe]

/-- The mixture marginal factorizes through the predictive:
    `M(x, xs) = M(xs) · p̂(x | xs)` (in all cases, including `M(xs) = 0`). -/
theorem mixLik_cons (w : PMF ℕ) (Q : ℕ → PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) (x : ℕ) :
    mixLik w Q (Fin.cons x xs : Fin (n + 1) → ℕ) = mixLik w Q xs * predictive w Q xs x := by
  have hcons : ∀ k, w k * ∏ i : Fin (n + 1), Q k ((Fin.cons x xs : Fin (n + 1) → ℕ) i) =
      w k * (∏ i, Q k (xs i)) * Q k x := by
    intro k
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  rw [mixLik, tsum_congr hcons]
  by_cases h : mixLik w Q xs = 0
  · rw [h, zero_mul]
    refine tsum_eq_zero_iff.2 fun k => ?_
    rw [tsum_eq_zero_iff.1 h k, zero_mul]
  · rw [predictive_apply_of_ne h, ENNReal.mul_div_cancel h (mixLik_ne_top w Q xs)]

/-- Chain rule for one more observation, summed over that observation. -/
theorem tsum_phiE_cons (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) :
    ∑' x, phiE (∏ i : Fin (n + 1), P₀ ((Fin.cons x xs : Fin (n + 1) → ℕ) i))
        (mixLik w Q (Fin.cons x xs : Fin (n + 1) → ℕ)) =
      phiE (∏ i, P₀ (xs i)) (mixLik w Q xs) +
        (∏ i, P₀ (xs i)) * klNat P₀ (predictive w Q xs) := by
  set A := ∏ i, P₀ (xs i) with hAdef
  set B := mixLik w Q xs
  have hA : A ≠ ⊤ := ENNReal.prod_ne_top fun i _ => P₀.apply_ne_top _
  have hB : B ≠ ⊤ := mixLik_ne_top w Q xs
  have hprod : ∀ x, ∏ i : Fin (n + 1), P₀ ((Fin.cons x xs : Fin (n + 1) → ℕ) i) = P₀ x * A := by
    intro x
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hAdef]
  simp_rw [hprod, mixLik_cons]
  set c := predictive w Q xs
  have hsum : ∑' x, (phiE (P₀ x * A) (B * c x) + (A * c x + B * P₀ x)) =
      ∑' x, (P₀ x * phiE A B + A * phiE (P₀ x) (c x) + (A * P₀ x + B * c x)) :=
    tsum_congr fun x => phiE_mul_add hA hB (P₀.apply_ne_top x) (c.apply_ne_top x)
  have hL : ∑' x, (phiE (P₀ x * A) (B * c x) + (A * c x + B * P₀ x)) =
      ∑' x, phiE (P₀ x * A) (B * c x) + (A + B) := by
    rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe,
      PMF.tsum_coe, mul_one, mul_one]
  have hR : ∑' x, (P₀ x * phiE A B + A * phiE (P₀ x) (c x) + (A * P₀ x + B * c x)) =
      phiE A B + A * klNat P₀ c + (A + B) := by
    rw [tsum_add, tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe, PMF.tsum_coe,
      klNat_eq_tsum_phiE]
    simp only [one_mul, mul_one]
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.2 ⟨hA, hB⟩)).1 (hL.symm.trans (hsum.trans hR))

theorem redundancy_zero (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) : redundancy P₀ w Q 0 = 0 := by
  rw [redundancy, tsum_eq_single (Fin.elim0 : Fin 0 → ℕ)
    (fun b hb => (hb (Subsingleton.elim _ _)).elim)]
  have hm : mixLik w Q (Fin.elim0 : Fin 0 → ℕ) = 1 := by simp [mixLik]
  simp [phiE, hm, phi]

/-- One step of the chain rule: `D(P₀ⁿ⁺¹ ‖ Mⁿ⁺¹) = D(P₀ⁿ ‖ Mⁿ) + E D(P₀ ‖ p̂ₙ)`. -/
theorem redundancy_succ (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) (n : ℕ) :
    redundancy P₀ w Q (n + 1) = redundancy P₀ w Q n + bayesRisk P₀ w Q n := by
  rw [redundancy, tsum_fin_succ, tsum_comm]
  simp_rw [tsum_phiE_cons]
  rw [tsum_add]
  rfl

/-- **Redundancy identity** (Barron 1987, proof of Lemma 1): the cumulative risk of the Bayes
    predictives equals the redundancy of the Bayes mixture code,
    `∑_{k<n} E D(P₀ ‖ p̂ₖ) = D(P₀ⁿ ‖ Mⁿ)`. -/
theorem sum_bayesRisk_eq_redundancy (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, bayesRisk P₀ w Q j = redundancy P₀ w Q n := by
  induction n with
  | zero => simp [redundancy_zero]
  | succ n ih => rw [Finset.sum_range_succ, ih, redundancy_succ]

/-! ### Barron's bound on the redundancy, Cesàro consistency, and the atom case -/

/-- Termwise comparison: if `c b' ≤ b` with `0 < c ≤ 1`, then
    `φ(a, b) + b' ≤ φ(a, b') + a log (1 / c) + b`. -/
theorem phiE_le {a b b' c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hb' : b' ≠ ⊤) (hc0 : c ≠ 0)
    (hc1 : c ≤ 1) (hle : c * b' ≤ b) :
    phiE a b + b' ≤ phiE a b' + a * ENNReal.ofReal (-Real.log c.toReal) + b := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [phiE, ite_true, zero_mul, add_zero]
    rw [add_comm]
  by_cases hb'0 : b' = 0
  · subst hb'0
    simp [phiE, ha0]
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, nonpos_iff_eq_zero] at hle
    exact (mul_ne_zero hc0 hb'0) hle
  simp only [phiE, ha0, hb0, hb'0, ite_false]
  have hcT : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
  obtain ⟨α, hα, rfl⟩ : ∃ α, 0 < α ∧ a = ENNReal.ofReal α :=
    ⟨a.toReal, ENNReal.toReal_pos ha0 ha, (ENNReal.ofReal_toReal ha).symm⟩
  obtain ⟨β, hβ, rfl⟩ : ∃ β, 0 < β ∧ b = ENNReal.ofReal β :=
    ⟨b.toReal, ENNReal.toReal_pos hb0 hb, (ENNReal.ofReal_toReal hb).symm⟩
  obtain ⟨β', hβ', rfl⟩ : ∃ β', 0 < β' ∧ b' = ENNReal.ofReal β' :=
    ⟨b'.toReal, ENNReal.toReal_pos hb'0 hb', (ENNReal.ofReal_toReal hb').symm⟩
  obtain ⟨γ, hγ, rfl⟩ : ∃ γ, 0 < γ ∧ c = ENNReal.ofReal γ :=
    ⟨c.toReal, ENNReal.toReal_pos hc0 hcT, (ENNReal.ofReal_toReal hcT).symm⟩
  have hγ1 : γ ≤ 1 := by
    have := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 (by simpa using hc1)
    exact this
  have hle' : γ * β' ≤ β := by
    rw [← ENNReal.ofReal_mul hγ.le] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hβ.le).1 hle
  simp only [ENNReal.toReal_ofReal hα.le, ENNReal.toReal_ofReal hβ.le,
    ENNReal.toReal_ofReal hβ'.le, ENNReal.toReal_ofReal hγ.le]
  have hlogγ : 0 ≤ -Real.log γ := neg_nonneg.2 (Real.log_nonpos hγ.le hγ1)
  have h1 := phi_nonneg hα.le hβ
  have h2 := phi_nonneg hα.le hβ'
  rw [← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_add h1 hβ'.le,
    ← ENNReal.ofReal_add h2 (mul_nonneg hα.le hlogγ),
    ← ENNReal.ofReal_add (add_nonneg h2 (mul_nonneg hα.le hlogγ)) hβ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog : Real.log (α / β) ≤ Real.log (α / β') - Real.log γ := by
    rw [← Real.log_div (div_pos hα hβ').ne' hγ.ne']
    refine Real.log_le_log (div_pos hα hβ) ?_
    rw [div_div, div_le_div_iff_of_pos_left hα hβ (mul_pos hβ' hγ)]
    linarith [mul_comm γ β']
  have := mul_le_mul_of_nonneg_left hlog hα.le
  unfold phi
  nlinarith

theorem mixLik_pure (k : ℕ) (Q : ℕ → PMF ℕ) {n : ℕ} (xs : Fin n → ℕ) :
    mixLik (PMF.pure k) Q xs = ∏ i, Q k (xs i) := by
  rw [mixLik, tsum_eq_single k (fun j hj => by simp [PMF.pure_apply, hj])]
  simp

/-- For the point-mass prior at component `k` the predictive is `Q k`, so the risk is constant. -/
theorem bayesRisk_pure (P₀ : PMF ℕ) (k : ℕ) (Q : ℕ → PMF ℕ) (n : ℕ) :
    bayesRisk P₀ (PMF.pure k) Q n = klNat P₀ (Q k) := by
  have hpred : ∀ xs : Fin n → ℕ, predictive (PMF.pure k) Q xs = Q k := fun xs =>
    predictive_eq_of_components (fun j hj => by
      rw [PMF.pure_apply] at hj
      split_ifs at hj with h
      · rw [h]
      · exact absurd rfl hj) xs
  simp_rw [bayesRisk, hpred, ENNReal.tsum_mul_right, tsum_prod_pmf, one_mul]

/-- **Tensorization** `D(P₀ⁿ ‖ Qₖⁿ) = n D(P₀ ‖ Qₖ)` (the redundancy identity for a point-mass
    prior). -/
theorem redundancy_pure (P₀ : PMF ℕ) (k : ℕ) (Q : ℕ → PMF ℕ) (n : ℕ) :
    redundancy P₀ (PMF.pure k) Q n = n * klNat P₀ (Q k) := by
  rw [← sum_bayesRisk_eq_redundancy]
  simp [bayesRisk_pure]

/-- **Barron's bound** (proof of Lemma 1): for every component `k` of positive weight,
    `D(P₀ⁿ ‖ Mⁿ) ≤ n D(P₀ ‖ Qₖ) + log (1 / w(k))`. -/
theorem redundancy_le (P₀ w : PMF ℕ) (Q : ℕ → PMF ℕ) {k : ℕ} (hk : w k ≠ 0) (n : ℕ) :
    redundancy P₀ w Q n ≤ n * klNat P₀ (Q k) + ENNReal.ofReal (-Real.log (w k).toReal) := by
  set L := ENNReal.ofReal (-Real.log (w k).toReal)
  have hterm : ∀ xs : Fin n → ℕ,
      phiE (∏ i, P₀ (xs i)) (mixLik w Q xs) + ∏ i, Q k (xs i) ≤
        phiE (∏ i, P₀ (xs i)) (∏ i, Q k (xs i)) + (∏ i, P₀ (xs i)) * L + mixLik w Q xs := by
    intro xs
    refine phiE_le (ENNReal.prod_ne_top fun i _ => P₀.apply_ne_top _) (mixLik_ne_top w Q xs)
      (ENNReal.prod_ne_top fun i _ => (Q k).apply_ne_top _) hk (w.coe_le_one k) ?_
    exact le_tsum (fun j => w j * ∏ i, Q j (xs i)) k
  have hsum := tsum_le_tsum hterm
  rw [tsum_add, tsum_add, tsum_add, ENNReal.tsum_mul_right, tsum_prod_pmf, tsum_prod_pmf,
    tsum_mixLik, one_mul] at hsum
  have hred : ∑' xs : Fin n → ℕ, phiE (∏ i, P₀ (xs i)) (∏ i, Q k (xs i)) =
      n * klNat P₀ (Q k) := by
    rw [← redundancy_pure P₀ k Q n, redundancy]
    simp_rw [mixLik_pure]
  rw [hred] at hsum
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hsum

/-- Under the KL-support hypothesis every risk is finite (`E D(P₀ ‖ p̂ₙ) ≤ D(P₀ⁿ⁺¹ ‖ Mⁿ⁺¹) < ⊤`),
    so convergence in `ℝ≥0∞` in `Statement` is ordinary real convergence. -/
theorem bayesRisk_ne_top {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ} (hS : HasKLSupport P₀ w Q) (n : ℕ) :
    bayesRisk P₀ w Q n ≠ ⊤ := by
  obtain ⟨k, hk, hkl⟩ := hS 1 one_pos
  have h1 : bayesRisk P₀ w Q n ≤ redundancy P₀ w Q (n + 1) := by
    rw [redundancy_succ]
    exact le_add_self
  refine ne_top_of_le_ne_top ?_ (h1.trans (redundancy_le P₀ w Q hk (n + 1)))
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ne_top_of_lt hkl),
    ENNReal.ofReal_ne_top⟩

/-- **Barron's Lemma 1, Cesàro form** (vanishing redundancy rate): under the KL-support
    hypothesis, `(1/n) ∑_{k<n} E D(P₀ ‖ p̂ₖ) = D(P₀ⁿ ‖ Mⁿ) / n → 0`. -/
theorem cesaro_tendsto_zero {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ} (hS : HasKLSupport P₀ w Q) :
    Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, bayesRisk P₀ w Q j) / n)
      Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨k, hk, hkl⟩ := hS (ε / 2) (ENNReal.half_pos hε.ne')
  set L := ENNReal.ofReal (-Real.log (w k).toReal)
  have hL : Filter.Tendsto (fun n : ℕ => L * (n : ℝ≥0∞)⁻¹) Filter.atTop (nhds 0) := by
    have := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ L ≠ ⊤)
    simpa using this
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hL) (ε / 2) (ENNReal.half_pos hε.ne'),
    Filter.eventually_ge_atTop 1] with n hn hn1
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn1)
  rw [sum_bayesRisk_eq_redundancy]
  calc redundancy P₀ w Q n / n ≤ (n * klNat P₀ (Q k) + L) / n :=
        ENNReal.div_le_div_right (redundancy_le P₀ w Q hk n) _
    _ = klNat P₀ (Q k) + L * (n : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.add_div, mul_div_assoc, ENNReal.mul_div_cancel hn0 (ENNReal.natCast_ne_top n),
          div_eq_mul_inv]
    _ ≤ ε / 2 + ε / 2 := add_le_add hkl.le hn
    _ = ε := ENNReal.add_halves ε

/-- **The atom case.**  If `P₀` itself is a component of positive prior weight, the cumulative
    risk is bounded by `log (1 / w(k))`. -/
theorem tsum_bayesRisk_le_of_atom {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ} {k : ℕ} (hk : w k ≠ 0)
    (hQk : Q k = P₀) :
    ∑' j, bayesRisk P₀ w Q j ≤ ENNReal.ofReal (-Real.log (w k).toReal) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  rw [sum_bayesRisk_eq_redundancy]
  have := redundancy_le P₀ w Q hk n
  rwa [hQk, klNat_self, mul_zero, zero_add] at this

/-- Consequently the conclusion of `Statement` holds whenever `P₀` is an atom of the prior. -/
theorem tendsto_of_atom {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ} {k : ℕ} (hk : w k ≠ 0)
    (hQk : Q k = P₀) :
    HasKLSupport P₀ w Q ∧ Filter.Tendsto (bayesRisk P₀ w Q) Filter.atTop (nhds 0) := by
  refine ⟨fun ε hε => ⟨k, hk, by rw [hQk, klNat_self]; exact hε⟩, ?_⟩
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsum_bayesRisk_le_of_atom hk hQk))

/-- **Barron's Lemma 1, `liminf` form**: under the KL-support hypothesis the risk is
    infinitely often below any `ε > 0`, i.e. `liminf E D(P₀ ‖ p̂ₙ) = 0`. -/
theorem frequently_bayesRisk_lt {P₀ w : PMF ℕ} {Q : ℕ → PMF ℕ} (hS : HasKLSupport P₀ w Q)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ᶠ n in Filter.atTop, bayesRisk P₀ w Q n < ε := by
  rw [Filter.frequently_atTop]
  intro N
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 (cesaro_tendsto_zero hS)).2 (ε / 2) hε2)
  set K := max (max N M) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKN : N ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : M ≤ 2 * K := by
    have : M ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hlt := hM (2 * K) hKM
  have hsum : (K : ℝ≥0∞) * ε ≤ ∑ j ∈ Finset.range (2 * K), bayesRisk P₀ w Q j := by
    calc (K : ℝ≥0∞) * ε = (Finset.Ico K (2 * K)).card • ε := by
          rw [Nat.card_Ico, nsmul_eq_mul]
          congr 2
          omega
      _ ≤ ∑ j ∈ Finset.Ico K (2 * K), bayesRisk P₀ w Q j :=
          Finset.card_nsmul_le_sum _ _ _ fun j hj =>
            h j (le_trans hKN (Finset.mem_Ico.1 hj).1)
      _ ≤ ∑ j ∈ Finset.range (2 * K), bayesRisk P₀ w Q j := by
          refine Finset.sum_le_sum_of_subset fun j hj => ?_
          simp only [Finset.mem_Ico] at hj
          exact Finset.mem_range.2 hj.2
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hK1)
  have hdiv : ε / 2 ≤ (∑ j ∈ Finset.range (2 * K), bayesRisk P₀ w Q j) / ((2 * K : ℕ) : ℝ≥0∞) := by
    calc ε / 2 = ((K : ℝ≥0∞) * ε) / ((K : ℝ≥0∞) * 2) :=
          (ENNReal.mul_div_mul_left _ _ hK0 (ENNReal.natCast_ne_top K)).symm
      _ ≤ (∑ j ∈ Finset.range (2 * K), bayesRisk P₀ w Q j) / ((2 * K : ℕ) : ℝ≥0∞) := by
          rw [show ((2 * K : ℕ) : ℝ≥0∞) = (K : ℝ≥0∞) * 2 by push_cast; ring]
          exact ENNReal.div_le_div_right hsum _
  exact absurd hlt (not_lt.2 hdiv)

end InfoTheory.Known.Certificates.BayesPredictiveKlConsistency
