import IVSK.LessNoisy
import IVSK.Hybrid
import IVSK.Rectangle

/-!
# IVSK.ZeroRate — `S(X; Y ‖ Z) = 0` for the PGR source

For any protocol in the definition of `secretKeyCapacity`, with error `≤ ε` and secrecy gap
`≤ nε`:
`log₂ kK − nε ≤ H(K_A | Zⁿ, T) ≤ H(K_A | Jⁿ, T) = H(K_A | K_B, Jⁿ, T) ≤ H(K_A | K_B)
  ≤ 1 + ε log₂ kK` (`ivsk_converse`). The steps are transport, the hybrid argument, the
rectangle factorization, conditioning, and Fano. A positive rate then contradicts
`log₂ kK ≥ n(R − ε)` for large `n`.
-/

open scoped BigOperators

namespace InfoTheory.Attempts.IVSK

open InfoTheory InfoTheory.Bridge

/-! ### Generic pmf bookkeeping -/

section Generic

variable {α K C : Type*} [Fintype α] [Fintype K] [Fintype C]

lemma ivsk_estErr_map [DecidableEq K] (P : ProbDist α) (u v : α → K) :
    estErrorProb (P.map (fun a => (u a, v a))) id =
      ∑ a, if v a ≠ u a then P.pmf a else 0 := by
  classical
  unfold estErrorProb
  simp only [ivsk_map_pmf]
  trans ∑ ab : K × K, ∑ a, if (u a, v a) = ab ∧ v a ≠ u a then P.pmf a else 0
  · refine Finset.sum_congr rfl fun ab _ => ?_
    split_ifs with hab
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; subst h1; exact h2 ⟨rfl, hab⟩
      · exfalso; exact h1 h2.1
      · rfl
    · symm
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h
      · exfalso; obtain ⟨h1, h2⟩ := h; subst h1; exact hab h2
      · rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (u a, v a)]
    · split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.2 h2
      · exact absurd ⟨rfl, h2⟩ h1
      · rfl
    · intro ab _ hne
      split_ifs with h
      · exact absurd h.1.symm hne
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

end Generic

section WorldGeneric

variable {Ω S O K K' F : Type*} [Fintype Ω] [Fintype S] [Fintype O] [Fintype K] [Fintype K']
  [Fintype F]

lemma ivskWorld_sum_ite {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (c : Fin n → Bool) (q : Ω → Prop) [DecidablePred q] :
    ∑ p, (if q p.1 then (ivskWorld μ src W c).pmf p else 0) =
      ∑ ω, if q ω then μ.pmf ω else 0 := by
  have h := ivskWorld_sum_fst μ src W c (fun ω => if q ω then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  exact h

/-- Marginalizing the second key out of the column. -/
lemma ivskCol_marg {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (κ' : Ω → K') (φ : Ω → F) (c : Fin n → Bool) (o : Fin n → O) (f : F) (k : K) :
    ivskCol μ src W κ φ c o f k =
      ∑ k', ((ivskWorld μ src W c).map
        (fun p => (κ p.1, (p.2, (φ p.1, κ' p.1))))).pmf (k, (o, (f, k'))) := by
  classical
  rw [Finset.sum_congr rfl fun k' _ =>
    ivskWorld_map_pmf μ src W c κ (fun ω => (φ ω, κ' ω)) k o (f, k')]
  unfold ivskCol
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (κ' ω)]
  · split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; refine ⟨h1.1, ?_⟩; simp [h1.2]
    · exfalso; apply h1; refine ⟨h2.1, ?_⟩
      have := h2.2; simp only [Prod.mk.injEq] at this; exact this.1
    · rfl
  · intro k'' _ hne
    split_ifs with h
    · exfalso; apply hne
      have := h.2; simp only [Prod.mk.injEq] at this; exact this.2.symm
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end WorldGeneric

/-! ### The protocol world -/

/-- i.i.d. law of `(Xⁿ, Yⁿ)`. -/
noncomputable def ivskIid (n : ℕ) : ProbDist (Fin n → Fin 2 × Fin 2) where
  pmf s := ∏ i, ivskPXY (s i)
  nonneg s := Finset.prod_nonneg fun i _ => ivskPXY_nonneg _
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => ivskPXY_sum

/-- `W true = W_Z`, `W false = W_J`. -/
noncomputable def ivskW : Bool → DMC (Fin 2 × Fin 2) (Fin 3) := fun b => cond b ivskWZ ivskWJ

/-- `(Fin n → X × Y × Z) × R_A × R_B ≃ ((Fin n → X × Y) × R_A × R_B) × (Fin n → Z)`. -/
def ivskSplit (n kRA kRB : ℕ) :
    (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB ≃
      ((Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) × (Fin n → Fin 3) where
  toFun w := ((fun i => ((w.1 i).1, (w.1 i).2.1), w.2.1, w.2.2), fun i => (w.1 i).2.2)
  invFun p := ((fun i => ((p.1.1 i).1, (p.1.1 i).2, p.2 i)), p.1.2.1, p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `(Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y)`. -/
def ivskPair (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin n → Fin 2 × Fin 2) where
  toFun p := fun i => (p.1 i, p.2 i)
  invFun s := (fun i => (s i).1, fun i => (s i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A condition that splits into an `A`-part and a `B`-part, with product mass. -/
lemma ivsk_ite_rect {c PA PB : Prop} {ic : Decidable c} {ia : Decidable PA} {ib : Decidable PB}
    (hc : c ↔ PA ∧ PB) {X a b : ℝ} (hX : X = a * b) :
    (if c then X else 0) = (if PA then a else 0) * (if PB then b else 0) := by
  by_cases hA : PA <;> by_cases hB : PB <;> simp [hA, hB, hc, hX]

lemma ivsk_sum_rect {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → C → ℝ) (b : B → D → ℝ) :
    ∑ x : A, ∑ y : B, ∑ u : C, ∑ v : D, a x u * b y v =
      (∑ x, ∑ u, a x u) * (∑ y, ∑ v, b y v) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]

section Protocol

variable {n r kK kM kRA kRB : ℕ} (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB))
  (aliceMsg : (t : ℕ) → (Fin n → Fin 2) → Fin kRA → (Fin t → Fin kM) → Fin kM)
  (bobMsg : (t : ℕ) → (Fin n → Fin 2) → Fin kRB → (Fin t → Fin kM) → Fin kM)
  (keyA : (Fin n → Fin 2) → Fin kRA → (Fin r → Fin kM) → Fin kK)
  (keyB : (Fin n → Fin 2) → Fin kRB → (Fin r → Fin kM) → Fin kK)

/-- The world law `μ` of `(Xⁿ Yⁿ, R_A, R_B)`. -/
noncomputable def ivskMu : ProbDist ((Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) :=
  (ivskIid n).prod (Pa.prod Pb)

/-- The transcript as a function of the world. -/
def ivskTr (r : ℕ) (ω : (Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) : Fin r → Fin kM :=
  publicDiscussionTranscript aliceMsg bobMsg (fun i => (ω.1 i).1) (fun i => (ω.1 i).2)
    ω.2.1 ω.2.2 r

/-- Alice's key as a function of the world. -/
def ivskKA (ω : (Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) : Fin kK :=
  keyA (fun i => (ω.1 i).1) ω.2.1 (ivskTr aliceMsg bobMsg r ω)

/-- Bob's key as a function of the world. -/
def ivskKB (ω : (Fin n → Fin 2 × Fin 2) × Fin kRA × Fin kRB) : Fin kK :=
  keyB (fun i => (ω.1 i).2) ω.2.2 (ivskTr aliceMsg bobMsg r ω)

/-- Core's `fullDist` for the PGR source. -/
noncomputable def ivskFull (n kRA kRB : ℕ) (Pa : ProbDist (Fin kRA)) (Pb : ProbDist (Fin kRB)) :
    ProbDist ((Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) :=
  (sourcePower ivskP n).prod (Pa.prod Pb)

/-- Core's `transOf`. -/
def ivskTrW (r : ℕ) (w : (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) : Fin r → Fin kM :=
  publicDiscussionTranscript aliceMsg bobMsg (fun i => (w.1 i).1) (fun i => (w.1 i).2.1)
    w.2.1 w.2.2 r

/-- Core's `kAOf`. -/
def ivskKAW (w : (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) : Fin kK :=
  keyA (fun i => (w.1 i).1) w.2.1 (ivskTrW aliceMsg bobMsg r w)

/-- Core's `kBOf`. -/
def ivskKBW (w : (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) : Fin kK :=
  keyB (fun i => (w.1 i).2.1) w.2.2 (ivskTrW aliceMsg bobMsg r w)

lemma ivskFull_pmf (w : (Fin n → Fin 2 × Fin 2 × Fin 3) × Fin kRA × Fin kRB) :
    (ivskFull n kRA kRB Pa Pb).pmf w =
      (ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => true)).pmf
        (ivskSplit n kRA kRB w) := by
  show (∏ i, ivskPXY ((w.1 i).1, (w.1 i).2.1) * ivskWZ.trans ((w.1 i).1, (w.1 i).2.1)
      (w.1 i).2.2) * (Pa.pmf w.2.1 * Pb.pmf w.2.2) =
    (∏ i, ivskPXY ((w.1 i).1, (w.1 i).2.1)) * (Pa.pmf w.2.1 * Pb.pmf w.2.2) *
      ∏ i, ivskWZ.trans ((w.1 i).1, (w.1 i).2.1) (w.1 i).2.2
  rw [Finset.prod_mul_distrib]
  ring

/-- **Transport.** The Core secrecy term is `H(κ_A | Zⁿ, T)` of the all-`Z` world. -/
lemma ivsk_transport_sec :
    condEntropy ((ivskFull n kRA kRB Pa Pb).map (fun w =>
      (ivskKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, ivskTrW aliceMsg bobMsg r w)))) =
    ivskHC (ivskMu Pa Pb) (fun ω => ω.1) ivskW (ivskKA aliceMsg bobMsg keyA)
      (ivskTr aliceMsg bobMsg r) (fun _ => true) := by
  unfold ivskHC
  exact ivsk_condEntropy_congr fun x =>
    ivsk_map_pmf_equiv (ivskSplit n kRA kRB) _ _ (ivskFull_pmf Pa Pb)
      (fun w => (ivskKAW aliceMsg bobMsg keyA w,
        (fun i => (w.1 i).2.2, ivskTrW aliceMsg bobMsg r w)))
      (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, ivskTr aliceMsg bobMsg r p.1)))
      (fun w => rfl) x

/-- **Transport** of the error probability. -/
lemma ivsk_transport_err :
    (∑ w, if ivskKAW aliceMsg bobMsg keyA w ≠ ivskKBW aliceMsg bobMsg keyB w then
      (ivskFull n kRA kRB Pa Pb).pmf w else 0) =
    ∑ ω, if ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω then
      (ivskMu Pa Pb).pmf ω else 0 := by
  refine Eq.trans ?_ (Eq.trans ((ivskSplit n kRA kRB).sum_comp (fun p =>
    if ivskKB aliceMsg bobMsg keyB p.1 ≠ ivskKA aliceMsg bobMsg keyA p.1 then
      (ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => true)).pmf p else 0))
    (ivskWorld_sum_ite (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => true)
      (fun ω => ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω)))
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : ivskKAW aliceMsg bobMsg keyA w = ivskKBW aliceMsg bobMsg keyB w
  · have h' : ¬ (ivskKAW aliceMsg bobMsg keyA w ≠ ivskKBW aliceMsg bobMsg keyB w) :=
      not_not.mpr h
    have h'' : ¬ (ivskKB aliceMsg bobMsg keyB (ivskSplit n kRA kRB w).1 ≠
        ivskKA aliceMsg bobMsg keyA (ivskSplit n kRA kRB w).1) := not_not.mpr h.symm
    rw [if_neg h', if_neg h'']
  · have h' : ivskKAW aliceMsg bobMsg keyA w ≠ ivskKBW aliceMsg bobMsg keyB w := h
    have h'' : ivskKB aliceMsg bobMsg keyB (ivskSplit n kRA kRB w).1 ≠
        ivskKA aliceMsg bobMsg keyA (ivskSplit n kRA kRB w).1 := fun hh => h hh.symm
    rw [if_pos h', if_pos h'', ivskFull_pmf Pa Pb w]

/-- **Exact factorization under the virtual eavesdropper.** Given `Jⁿ = o` and `T = f`, the
    joint mass of `(K_A, K_B)` is a product `g_A(k) g_B(k')`. -/
lemma ivsk_factor (o : Fin n → Fin 3) (f : Fin r → Fin kM) :
    ∃ gA gB : Fin kK → ℝ, (∀ k, 0 ≤ gA k) ∧ (∀ k', 0 ≤ gB k') ∧ ∀ k k',
      ((ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => false)).map
        (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, (ivskTr aliceMsg bobMsg r p.1,
          ivskKB aliceMsg bobMsg keyB p.1))))).pmf (k, (o, (f, k'))) = gA k * gB k' := by
  classical
  obtain ⟨A, B, hAB⟩ := ivsk_transcript_rect aliceMsg bobMsg r f
  refine ⟨fun k => ∑ x : Fin n → Fin 2, ∑ ra : Fin kRA,
      if A x ra ∧ keyA x ra f = k then (∏ i, ivskAlpha (x i) (o i)) * Pa.pmf ra else 0,
    fun k' => ∑ y : Fin n → Fin 2, ∑ rb : Fin kRB,
      if B y rb ∧ keyB y rb f = k' then (∏ i, ivskBeta (y i) (o i)) * Pb.pmf rb else 0,
    ?_, ?_, ?_⟩
  · intro k
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ra _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => ivskAlpha_nonneg _ _) (Pa.nonneg _)
    · exact le_rfl
  · intro k'
    refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun rb _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => ivskBeta_nonneg _ _) (Pb.nonneg _)
    · exact le_rfl
  · intro k k'
    refine Eq.trans (ivskWorld_map_pmf _ _ _ _ (ivskKA aliceMsg bobMsg keyA)
      (fun ω => (ivskTr aliceMsg bobMsg r ω, ivskKB aliceMsg bobMsg keyB ω)) k o (f, k')) ?_
    beta_reduce
    rw [← ivsk_sum_rect]
    simp only [Fintype.sum_prod_type]
    refine Eq.trans ((ivskPair n).sum_comp _).symm ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => ?_
    have hiff : (keyA x ra (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r) = k ∧
        (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r,
          keyB y rb (publicDiscussionTranscript aliceMsg bobMsg x y ra rb r)) = (f, k')) ↔
        (A x ra ∧ keyA x ra f = k) ∧ (B y rb ∧ keyB y rb f = k') := by
      rw [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hab := (hAB x y ra rb).1 h2
        rw [h2] at h1 h3
        exact ⟨⟨hab.1, h1⟩, ⟨hab.2, h3⟩⟩
      · rintro ⟨⟨hA, h1⟩, ⟨hB, h3⟩⟩
        have h2 := (hAB x y ra rb).2 ⟨hA, hB⟩
        rw [h2]
        exact ⟨h1, rfl, h3⟩
    have hmass : (∏ i, ivskPXY (x i, y i)) * (Pa.pmf ra * Pb.pmf rb) *
        ∏ i, ivskWJ.trans (x i, y i) (o i) =
        ((∏ i, ivskAlpha (x i) (o i)) * Pa.pmf ra) * ((∏ i, ivskBeta (y i) (o i)) * Pb.pmf rb) := by
      have hr1 : ∀ i, ivskPXY (x i, y i) * ivskWJ.trans (x i, y i) (o i) =
          ivskAlpha (x i) (o i) * ivskBeta (y i) (o i) := fun i => ivsk_rank_one _ _
      calc (∏ i, ivskPXY (x i, y i)) * (Pa.pmf ra * Pb.pmf rb) *
            ∏ i, ivskWJ.trans (x i, y i) (o i)
          = (∏ i, (ivskPXY (x i, y i) * ivskWJ.trans (x i, y i) (o i))) *
              (Pa.pmf ra * Pb.pmf rb) := by rw [Finset.prod_mul_distrib]; ring
        _ = _ := by simp only [hr1, Finset.prod_mul_distrib]; ring
    exact ivsk_ite_rect hiff hmass

/-- **Conditional independence given `(Jⁿ, T)`:** `H(K_A | Jⁿ, T) = H(K_A | Jⁿ, T, K_B)`. -/
lemma ivsk_CI :
    ivskHC (ivskMu Pa Pb) (fun ω => ω.1) ivskW (ivskKA aliceMsg bobMsg keyA)
      (ivskTr aliceMsg bobMsg r) (fun _ => false) =
    condEntropy ((ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => false)).map
      (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, (ivskTr aliceMsg bobMsg r p.1,
        ivskKB aliceMsg bobMsg keyB p.1))))) := by
  rw [ivskHC_eq, ivsk_condEntropy_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  obtain ⟨gA, gB, hA, hB, hfac⟩ := ivsk_factor Pa Pb aliceMsg bobMsg keyA keyB o f
  have hL : ivskCol (ivskMu Pa Pb) (fun ω => ω.1) ivskW (ivskKA aliceMsg bobMsg keyA)
      (ivskTr aliceMsg bobMsg r) (fun _ => false) o f = fun k => ∑ k', gA k * gB k' := by
    funext k
    rw [ivskCol_marg _ _ _ _ (ivskKB aliceMsg bobMsg keyB)]
    exact Finset.sum_congr rfl fun k' _ => hfac k k'
  rw [hL]
  simp only [hfac]
  exact (ivsk_colEnt_product gA gB hA hB).symm

/-- **Conditioning and Fano:** `H(K_A | Jⁿ, T, K_B) ≤ H(K_A | K_B) ≤ 1 + P_e log₂ kK`. -/
lemma ivsk_fano (hkK : 0 < kK) :
    condEntropy ((ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => false)).map
      (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, (ivskTr aliceMsg bobMsg r p.1,
        ivskKB aliceMsg bobMsg keyB p.1))))) ≤
    1 + (∑ ω, if ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω then
      (ivskMu Pa Pb).pmf ω else 0) * log2 (kK : ℝ) := by
  set Wd := ivskWorld (ivskMu Pa Pb) (fun ω => ω.1) ivskW (fun _ => false) with hWd
  have h1 := condEntropy_le_map_right (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1,
    (p.2, (ivskTr aliceMsg bobMsg r p.1, ivskKB aliceMsg bobMsg keyB p.1)))))
    (fun c => c.2.2)
  rw [map_comp_eq] at h1
  have h2 : Wd.map ((Prod.map id (fun c : (Fin n → Fin 3) × (Fin r → Fin kM) × Fin kK => c.2.2)) ∘
      (fun p => (ivskKA aliceMsg bobMsg keyA p.1, (p.2, (ivskTr aliceMsg bobMsg r p.1,
        ivskKB aliceMsg bobMsg keyB p.1))))) =
      Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1)) := rfl
  rw [h2] at h1
  have : Nonempty (Fin kK) := ⟨⟨0, hkK⟩⟩
  have h3 := fano_inequality_card
    (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1))) id
  rw [Fintype.card_fin] at h3
  have e1 : estErrorProb
      (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1))) id =
      ∑ ω, if ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω then
        (ivskMu Pa Pb).pmf ω else 0 := by
    rw [ivsk_estErr_map]
    exact ivskWorld_sum_ite _ _ _ _
      (fun ω => ivskKB aliceMsg bobMsg keyB ω ≠ ivskKA aliceMsg bobMsg keyA ω)
  have hpe0 := estErrorProb_nonneg
    (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1))) id
  have hpe1 := estErrorProb_le_one
    (Wd.map (fun p => (ivskKA aliceMsg bobMsg keyA p.1, ivskKB aliceMsg bobMsg keyB p.1))) id
  have hb := Known.binaryEntropy_le_one hpe0 hpe1
  rw [e1] at h3 hb
  linarith

/-- **The converse inequality** for one protocol of Core's `secretKeyCapacity`: error `≤ ε`
    and secrecy gap `≤ nε` force `log₂ kK ≤ nε + 1 + ε log₂ kK`. -/
theorem ivsk_converse (hkK : 0 < kK) (ε : ℝ)
    (herr : (∑ w, if ivskKAW aliceMsg bobMsg keyA w ≠ ivskKBW aliceMsg bobMsg keyB w then
      (ivskFull n kRA kRB Pa Pb).pmf w else 0) ≤ ε)
    (hsec : log2 (kK : ℝ) - condEntropy ((ivskFull n kRA kRB Pa Pb).map (fun w =>
      (ivskKAW aliceMsg bobMsg keyA w, (fun i => (w.1 i).2.2, ivskTrW aliceMsg bobMsg r w)))) ≤
      (n : ℝ) * ε) :
    log2 (kK : ℝ) ≤ (n : ℝ) * ε + 1 + ε * log2 (kK : ℝ) := by
  rw [ivsk_transport_sec] at hsec
  have hH := ivskHC_mono (ivskMu Pa Pb) (fun ω => ω.1) ivskW (ivskKA aliceMsg bobMsg keyA)
    (ivskTr aliceMsg bobMsg r) (fun P hP => ivsk_less_noisy P hP)
  rw [ivsk_CI Pa Pb aliceMsg bobMsg keyA keyB] at hH
  have hF := ivsk_fano Pa Pb aliceMsg bobMsg keyA keyB hkK
  rw [← ivsk_transport_err] at hF
  have hlog : 0 ≤ log2 (kK : ℝ) := by
    unfold log2
    have : (1 : ℝ) ≤ kK := by exact_mod_cast hkK
    exact div_nonneg (Real.log_nonneg this) (Real.log_pos one_lt_two).le
  have hpe := mul_le_mul_of_nonneg_right herr hlog
  linarith

end Protocol

/-- **Zero secret-key rate** for the PGR source: `S(X; Y ‖ Z) = 0`. -/
theorem ivsk_secretKeyCapacity_eq_zero : secretKeyCapacity ivskP = 0 := by
  refine le_antisymm ?_ (Real.sSup_nonneg fun _ hR => hR.1)
  refine Real.sSup_nonpos fun R hR => ?_
  by_contra hpos
  push_neg at hpos
  obtain ⟨_, hRall⟩ := hR
  set ε := min (R / 4) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hε2 : ε ≤ R / 4 := min_le_left _ _
  obtain ⟨N, hN⟩ := hRall ε hε0
  set n := max N (⌈8 / R⌉₊ + 1) with hn
  obtain ⟨r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg, keyA, keyB, hkK, -, -, -, hrate,
    hrest⟩ := hN n (le_max_left _ _)
  have hconv := ivsk_converse Pa Pb aliceMsg bobMsg keyA keyB hkK ε hrest.1 hrest.2
  have hnge : ((⌈8 / R⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
  have hceil : 8 / R ≤ (⌈8 / R⌉₊ : ℝ) := Nat.le_ceil _
  push_cast at hnge
  have hn_pos : (0 : ℝ) < n := by
    have : 0 ≤ 8 / R := by positivity
    linarith
  have hnR : 8 < (n : ℝ) * R := by
    have h8 : 8 / R < (n : ℝ) := by linarith
    rw [div_lt_iff₀ hpos] at h8
    linarith
  have hL : (n : ℝ) * (R - ε) ≤ log2 (kK : ℝ) := by
    have := hrate
    rw [ge_iff_le, le_div_iff₀ hn_pos] at this
    linarith
  have hL0 : 0 ≤ log2 (kK : ℝ) := by
    have : 0 ≤ (n : ℝ) * (R - ε) := mul_nonneg hn_pos.le (by linarith)
    linarith
  have p1 : 0 ≤ (1 / 2 - ε) * log2 (kK : ℝ) := mul_nonneg (by linarith) hL0
  have p2 : 0 ≤ (R / 4 - ε) * (n : ℝ) := mul_nonneg (by linarith) hn_pos.le
  nlinarith

end InfoTheory.Attempts.IVSK
