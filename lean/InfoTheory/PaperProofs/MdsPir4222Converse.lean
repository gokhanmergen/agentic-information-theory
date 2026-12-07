import Mathlib
import InfoTheory.Problems.PirCodedCollusionCapacity
import InfoTheory.Known.Certificates.PirCodedCollusionCapacity
import InfoTheory.PaperProofs.MdsPir4222ConverseSupport.Entropy
import InfoTheory.PaperProofs.MdsPirSubfieldRate

/-!
# The converse `C(4,2,2,2) ≤ 8/13` in the frozen model, and `C(4,2,2,2) = 8/13`

For every finite field `F` and every scheme in the sense of the catalog predicate
`InfoTheory.Problems.PirCodedCollusionCapacity.HasMDSTPIRRate F 4 2 2 2 R`
(zero-error decoding for every database and seed, exact 2-privacy, fixed answer alphabets,
arbitrary nonlinear answer maps, any `[4,2]` MDS generator matrix over `F`) we prove
`R ≤ 8/13` (`rate_le_8_13`). With the rate-`8/13` scheme of
`InfoTheory.PaperProofs.MdsPirSubfieldRate` this gives `mdsTPirCapacity 4 2 2 2 = 8/13`
(`capacity_eq_8_13`).

## Proof

The database `W` is uniform; for a fixed seed `u` every answer is a deterministic function of
`W`, and all entropies below are computed at a fixed query vector. Write `λ = L log₂ |F|`
(entropy of one share), `W₀ = W 0`, `S_b = W 1 · g_b` (server `b`'s share of file `1`), and
`A_j` for the answer of server `j`. With `X_j = H(A_j | W₀)` and
`Z_{bkt} = H(A_t | A_k, S_b, W₀)` (each a function of the queries of at most two servers):

* demand `0`, any `b ≠ k` and `t` (`demand0_bound`):
  `H(A) ≥ 2λ + X_b + X_k + Z_{bkt}`; the step `H(A_k | S_b, W₀) ≥ H(A_k | W₀)` is the MDS
  independence `I(S_k ; S_b | W₀) = 0` (`indep_bound`);
* demand `1`, `{b,k,t,s} = {0,1,2,3}` (`demand1_bound`): `λ ≤ X_k + Z_{bkt} + Z_{bks}`;
* demand `1` (`xsum_bound`): `2λ ≤ ∑_j X_j`.

Summing over seeds, exact 2-privacy (`sum_query_eq`) makes the seed-sums of `X_j` and
`Z_{bkt}` demand-independent. For each of the four cyclic rotations `(b,k,t,s)` one gets
`2n(D − 2λ) ≥ 2X_b + X_k + nλ`; adding the four gives `8n(D − 2λ) ≥ 3∑_j X_j + 4nλ ≥ 10nλ`,
i.e. `D ≥ 13λ/4`, and the rate `2λ/D` is at most `8/13`. This is the `(N,K,T,M) = (4,2,2,2)`
case of the two-file Shannon bound `KN/(KN + K² + T − 1)` (Sun–Jafar 2018, Theorem 4).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MdsPir4222Converse

open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.PirCodedCollusionCapacity
open InfoTheory.PaperProofs.MdsPir4222ConverseSupport
open InfoTheory.Known.Certificates.PirCodedCollusionCapacity (log2_pow' log2_prod)

/-! ### A conditional-entropy helper -/

theorem ent_cond_le_of_det {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (x : Ω → α) (T : Ω → β) (z : Ω → γ)
    (hz : ∀ ω ω', T ω = T ω' → z ω = z ω') :
    ent P (fun ω => (x ω, T ω)) - ent P T ≤ ent P (fun ω => (x ω, z ω)) - ent P z := by
  have h := ent_submod P x T z
  have e1 : ent P (fun ω => (x ω, T ω, z ω)) = ent P (fun ω => (x ω, T ω)) :=
    ent_eq_of_det P _ _
      (fun ω ω' h => by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2, hz _ _ h.2⟩)
      (fun ω ω' h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩)
  have e2 : ent P (fun ω => (T ω, z ω)) = ent P T :=
    ent_eq_of_det P _ _
      (fun ω ω' h => by simp only [Prod.mk.injEq]; exact ⟨h, hz _ _ h⟩)
      (fun ω ω' h => by simp only [Prod.mk.injEq] at h; exact h.1)
  rw [e1, e2] at h
  linarith

/-! ### The per-seed model -/

section PerSeed

variable {F : Type} [Field F] [Fintype F] {L Q : ℕ} {D : Fin 4 → ℕ}

/-- Databases: two files, each `L` stripes of `K = 2` symbols. -/
abbrev DB (F : Type) (L : ℕ) := Fin 2 → Fin L → Fin 2 → F

/-- The uniform database. -/
noncomputable abbrev U (F : Type) [Field F] [Fintype F] (L : ℕ) : ProbDist (DB F L) :=
  ProbDist.uniform

/-- Entropy of one share, `λ = L log₂ |F|`. -/
noncomputable def lam (F : Type) [Fintype F] (L : ℕ) : ℝ :=
  (L : ℝ) * log2 (Fintype.card F : ℝ)

/-- Server `j`'s stored data (as in the frozen predicate). -/
def stored (G : Matrix (Fin 2) (Fin 4) F) (W : DB F L) (j : Fin 4) : Fin 2 → Fin L → F :=
  fun m ℓ => ∑ r : Fin 2, W m ℓ r * G r j

/-- Server `b`'s share of file `1`. -/
def Sh (G : Matrix (Fin 2) (Fin 4) F) (b : Fin 4) (W : DB F L) : Fin L → F :=
  fun ℓ => stored G W b 1 ℓ

/-- Answer of server `j` to query value `c`. -/
def Ans (G : Matrix (Fin 2) (Fin 4) F) (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j))
    (j : Fin 4) (c : Fin Q) (W : DB F L) : Fin (D j) :=
  ans j (stored G W j) c

/-- The full answer vector for the query vector `q`. -/
def AA (G : Matrix (Fin 2) (Fin 4) F) (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j))
    (q : Fin 4 → Fin Q) (W : DB F L) : ∀ j : Fin 4, Fin (D j) :=
  fun j => Ans G ans j (q j) W

/-- `X_j(c) = H(A_j | W₀)`. -/
noncomputable def Xf (G : Matrix (Fin 2) (Fin 4) F)
    (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j)) (j : Fin 4) (c : Fin Q) : ℝ :=
  ent (U F L) (fun W => (Ans G ans j c W, W 0)) - ent (U F L) (fun W : DB F L => W 0)

/-- `Z_{bkt}(c_k, c_t) = H(A_t | A_k, S_b, W₀)`. -/
noncomputable def Zf (G : Matrix (Fin 2) (Fin 4) F)
    (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j)) (b k t : Fin 4)
    (ck ct : Fin Q) : ℝ :=
  ent (U F L) (fun W => (Ans G ans t ct W, Ans G ans k ck W, Sh G b W, W 0)) -
    ent (U F L) (fun W => (Ans G ans k ck W, Sh G b W, W 0))

/-! #### Cardinalities -/

theorem ent_W0_le : ent (U F L) (fun W : DB F L => W 0) ≤ 2 * lam F L := by
  refine (ent_le_card _ _).trans (le_of_eq ?_)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [log2_pow', log2_pow', lam]
  push_cast; ring

theorem ent_W1_le : ent (U F L) (fun W : DB F L => W 1) ≤ 2 * lam F L := by
  refine (ent_le_card _ _).trans (le_of_eq ?_)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [log2_pow', log2_pow', lam]
  push_cast; ring

theorem ent_Sh_le (G : Matrix (Fin 2) (Fin 4) F) (b : Fin 4) :
    ent (U F L) (Sh G b) ≤ lam F L := by
  refine (ent_le_card _ _).trans (le_of_eq ?_)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [log2_pow', lam]

theorem ent_id_eq : ent (U F L) (fun W : DB F L => W) = 4 * lam F L := by
  rw [U, ent_id_uniform]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [log2_pow', log2_pow', log2_pow', lam]
  push_cast; ring

theorem ent_AA_le (G : Matrix (Fin 2) (Fin 4) F)
    (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j)) (hD : ∀ j, 0 < D j)
    (q : Fin 4 → Fin Q) :
    ent (U F L) (AA G ans q) ≤ ∑ j : Fin 4, log2 (D j : ℝ) := by
  have : Nonempty (∀ j : Fin 4, Fin (D j)) := ⟨fun j => ⟨0, hD j⟩⟩
  refine (ent_le_card _ _).trans (le_of_eq ?_)
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  push_cast
  exact log2_prod _ _ (fun j _ => by have := hD j; positivity)

/-- `W₀` has entropy at least `2λ`. -/
theorem ent_W0_ge : 2 * lam F L ≤ ent (U F L) (fun W : DB F L => W 0) := by
  have h1 : ent (U F L) (fun W : DB F L => W) = ent (U F L) (fun W : DB F L => (W 0, W 1)) :=
    ent_eq_of_det _ _ _
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h
        funext m
        match m with
        | 0 => exact h.1
        | 1 => exact h.2)
      (fun W W' h => by rw [h])
  have h2 := ent_pair_le (U F L) (fun W : DB F L => W 0) (fun W : DB F L => W 1)
  have h3 := ent_W1_le (F := F) (L := L)
  rw [ent_id_eq] at h1
  linarith

/-! #### Storage facts -/

omit [Fintype F] in
theorem stored_eq_of (G : Matrix (Fin 2) (Fin 4) F) {b : Fin 4} {W W' : DB F L}
    (h0 : W 0 = W' 0) (hb : Sh G b W = Sh G b W') : stored G W b = stored G W' b := by
  funext m ℓ
  match m with
  | 0 => simp only [stored, h0]
  | 1 => exact congrFun hb ℓ

omit [Fintype F] in
theorem Ans_det (G : Matrix (Fin 2) (Fin 4) F)
    (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j)) {j : Fin 4} (c : Fin Q)
    {W W' : DB F L} (h0 : W 0 = W' 0) (hb : Sh G j W = Sh G j W') :
    Ans G ans j c W = Ans G ans j c W' := by
  unfold Ans; rw [stored_eq_of G h0 hb]

/-- MDS: `W₀` and two shares of file `1` determine the database. -/
theorem db_eq_of (G : Matrix (Fin 2) (Fin 4) F) (hG : IsMDSGenerator F 4 2 G) {b k : Fin 4}
    (hbk : b ≠ k) {W W' : DB F L} (h0 : W 0 = W' 0) (hb : Sh G b W = Sh G b W')
    (hk : Sh G k W = Sh G k W') : W = W' := by
  funext m
  match m with
  | 0 => exact h0
  | 1 =>
    funext ℓ
    refine hG {b, k} (Finset.card_pair hbk) (W 1 ℓ) (W' 1 ℓ) ?_
    intro j hj
    rw [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact congrFun hb ℓ
    · exact congrFun hk ℓ

/-! #### Per-seed inequalities -/

/-- MDS independence: `H(A_k | S_b, W₀) ≥ H(A_k | W₀)` for `b ≠ k`. -/
theorem indep_bound (G : Matrix (Fin 2) (Fin 4) F) (hG : IsMDSGenerator F 4 2 G)
    (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j)) {b k : Fin 4} (hbk : b ≠ k)
    (c : Fin Q) :
    Xf G ans k c ≤ ent (U F L) (fun W => (Ans G ans k c W, Sh G b W, W 0)) -
      ent (U F L) (fun W => (Sh G b W, W 0)) := by
  have hsub : ent (U F L) (fun W => (Sh G k W, Sh G b W, (Ans G ans k c W, W 0))) +
      ent (U F L) (fun W => (Ans G ans k c W, W 0)) ≤
      ent (U F L) (fun W => (Sh G k W, (Ans G ans k c W, W 0))) +
      ent (U F L) (fun W => (Sh G b W, (Ans G ans k c W, W 0))) :=
    ent_submod _ _ _ _
  have e1 : ent (U F L) (fun W => (Sh G k W, Sh G b W, (Ans G ans k c W, W 0))) =
      ent (U F L) (fun W : DB F L => W) :=
    ent_eq_of_det _ _ _ (fun W W' h => by rw [h])
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h
        exact db_eq_of G hG hbk h.2.2.2 h.2.1 h.1)
  have e2 : ent (U F L) (fun W => (Sh G k W, (Ans G ans k c W, W 0))) =
      ent (U F L) (fun W => (Sh G k W, W 0)) :=
    ent_eq_of_det _ _ _
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, Ans_det G ans c h.2 h.1, h.2⟩)
      (fun W W' h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩)
  have e3 : ent (U F L) (fun W => (Sh G b W, (Ans G ans k c W, W 0))) =
      ent (U F L) (fun W => (Ans G ans k c W, Sh G b W, W 0)) :=
    ent_eq_of_det _ _ _
      (fun W W' h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩)
      (fun W W' h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩)
  have b1 := ent_pair_le (U F L) (Sh G k) (fun W : DB F L => W 0)
  have b2 := ent_pair_le (U F L) (Sh G b) (fun W : DB F L => W 0)
  have c1 := ent_Sh_le (L := L) G k
  have c2 := ent_Sh_le (L := L) G b
  have c3 := ent_W0_le (F := F) (L := L)
  rw [e1, e2, e3, ent_id_eq] at hsub
  unfold Xf
  linarith

/-- Demand `0`: `H(A) ≥ 2λ + X_b + X_k + Z_{bkt}`. -/
theorem demand0_bound (G : Matrix (Fin 2) (Fin 4) F) (hG : IsMDSGenerator F 4 2 G)
    (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j)) (q : Fin 4 → Fin Q)
    {b k : Fin 4} (t : Fin 4) (hbk : b ≠ k)
    (dec0 : (∀ j : Fin 4, Fin (D j)) → (Fin L → Fin 2 → F))
    (hdec : ∀ W, dec0 (AA G ans q W) = W 0) :
    2 * lam F L + Xf G ans b (q b) + Xf G ans k (q k) + Zf G ans b k t (q k) (q t) ≤
      ent (U F L) (AA G ans q) := by
  set Ab := Ans G ans b (q b)
  set Ak := Ans G ans k (q k)
  set At := Ans G ans t (q t)
  have hAA : ent (U F L) (fun W => (At W, Ak W, Ab W, W 0)) ≤ ent (U F L) (AA G ans q) :=
    ent_le_of_det _ _ _ (fun W W' h => by
      have h0 : W 0 = W' 0 := by rw [← hdec W, ← hdec W', h]
      simp only [Prod.mk.injEq]
      exact ⟨congrFun h t, congrFun h k, congrFun h b, h0⟩)
  -- step (i)
  have s1 : ent (U F L) (fun W => (Ak W, Sh G b W, (Ab W, W 0))) +
      ent (U F L) (fun W => (Ab W, W 0)) ≤
      ent (U F L) (fun W => (Ak W, (Ab W, W 0))) +
      ent (U F L) (fun W => (Sh G b W, (Ab W, W 0))) := ent_submod _ _ _ _
  have s1a : ent (U F L) (fun W => (Ak W, Sh G b W, (Ab W, W 0))) =
      ent (U F L) (fun W => (Ak W, Sh G b W, W 0)) :=
    ent_eq_of_det _ _ _
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2.1, Ans_det G ans _ h.2.2 h.2.1, h.2.2⟩)
      (fun W W' h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1, h.2.2.2⟩)
  have s1b : ent (U F L) (fun W => (Sh G b W, (Ab W, W 0))) =
      ent (U F L) (fun W => (Sh G b W, W 0)) :=
    ent_eq_of_det _ _ _
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, Ans_det G ans _ h.2 h.1, h.2⟩)
      (fun W W' h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2⟩)
  -- step (ii)
  have s2 : ent (U F L) (fun W => (At W, Sh G b W, (Ak W, Ab W, W 0))) +
      ent (U F L) (fun W => (Ak W, Ab W, W 0)) ≤
      ent (U F L) (fun W => (At W, (Ak W, Ab W, W 0))) +
      ent (U F L) (fun W => (Sh G b W, (Ak W, Ab W, W 0))) := ent_submod _ _ _ _
  have s2a : ent (U F L) (fun W => (At W, Sh G b W, (Ak W, Ab W, W 0))) =
      ent (U F L) (fun W => (At W, Ak W, Sh G b W, W 0)) :=
    ent_eq_of_det _ _ _
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, h.2.2.1, h.2.1, Ans_det G ans _ h.2.2.2 h.2.2.1, h.2.2.2⟩)
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2⟩)
  have s2b : ent (U F L) (fun W => (Sh G b W, (Ak W, Ab W, W 0))) =
      ent (U F L) (fun W => (Ak W, Sh G b W, W 0)) :=
    ent_eq_of_det _ _ _
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.2.1, h.1, Ans_det G ans _ h.2.2 h.2.1, h.2.2⟩)
      (fun W W' h => by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2.2⟩)
  have hind := indep_bound G hG ans hbk (q k)
  have hW0 := ent_W0_ge (F := F) (L := L)
  rw [s1a, s1b] at s1
  rw [s2a, s2b] at s2
  unfold Xf Zf at *
  linarith

/-- Demand `1`: `λ ≤ X_k + Z_{bkt} + Z_{bks}`. -/
theorem demand1_bound (G : Matrix (Fin 2) (Fin 4) F)
    (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j)) (q : Fin 4 → Fin Q)
    {b k t s : Fin 4} (hcover : ∀ j, j = b ∨ j = k ∨ j = t ∨ j = s)
    (dec1 : (∀ j : Fin 4, Fin (D j)) → (Fin L → Fin 2 → F))
    (hdec : ∀ W, dec1 (AA G ans q W) = W 1) :
    lam F L ≤ Xf G ans k (q k) + Zf G ans b k t (q k) (q t) + Zf G ans b k s (q k) (q s) := by
  set Ak := Ans G ans k (q k)
  set At := Ans G ans t (q t)
  set As := Ans G ans s (q s)
  have e0 : ent (U F L) (fun W => (As W, At W, Ak W, Sh G b W, W 0)) =
      ent (U F L) (fun W : DB F L => W) :=
    ent_eq_of_det _ _ _ (fun W W' h => by rw [h])
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h
        obtain ⟨hs, ht, hk, hb, h0⟩ := h
        have hA : AA G ans q W = AA G ans q W' := by
          funext j
          rcases hcover j with rfl | rfl | rfl | rfl
          · exact Ans_det G ans _ h0 hb
          · exact hk
          · exact ht
          · exact hs
        have h1 : W 1 = W' 1 := by rw [← hdec W, ← hdec W', hA]
        funext m
        match m with
        | 0 => exact h0
        | 1 => exact h1)
  have sa : ent (U F L) (fun W => (Ak W, Sh G b W, W 0)) + ent (U F L) (fun W : DB F L => W 0) ≤
      ent (U F L) (fun W => (Ak W, W 0)) + ent (U F L) (fun W => (Sh G b W, W 0)) :=
    ent_submod _ _ _ _
  have sb : ent (U F L) (fun W => (As W, At W, (Ak W, Sh G b W, W 0))) +
      ent (U F L) (fun W => (Ak W, Sh G b W, W 0)) ≤
      ent (U F L) (fun W => (As W, (Ak W, Sh G b W, W 0))) +
      ent (U F L) (fun W => (At W, (Ak W, Sh G b W, W 0))) := ent_submod _ _ _ _
  have b1 := ent_pair_le (U F L) (Sh G b) (fun W : DB F L => W 0)
  have c1 := ent_Sh_le (L := L) G b
  have c3 := ent_W0_le (F := F) (L := L)
  rw [ent_id_eq] at e0
  unfold Xf Zf
  linarith

/-- Demand `1`: `2λ ≤ ∑_j X_j`. -/
theorem xsum_bound (G : Matrix (Fin 2) (Fin 4) F)
    (ans : ∀ j : Fin 4, (Fin 2 → Fin L → F) → Fin Q → Fin (D j)) (q : Fin 4 → Fin Q)
    (dec1 : (∀ j : Fin 4, Fin (D j)) → (Fin L → Fin 2 → F))
    (hdec : ∀ W, dec1 (AA G ans q W) = W 1) :
    2 * lam F L ≤ ∑ j : Fin 4, Xf G ans j (q j) := by
  set A0 := Ans G ans 0 (q 0)
  set A1 := Ans G ans 1 (q 1)
  set A2 := Ans G ans 2 (q 2)
  set A3 := Ans G ans 3 (q 3)
  have e0 : ent (U F L) (fun W => (A0 W, A1 W, A2 W, A3 W, W 0)) =
      ent (U F L) (fun W : DB F L => W) :=
    ent_eq_of_det _ _ _ (fun W W' h => by rw [h])
      (fun W W' h => by
        simp only [Prod.mk.injEq] at h
        obtain ⟨h0', h1', h2', h3', h0⟩ := h
        have hA : AA G ans q W = AA G ans q W' := by
          funext j
          match j with
          | 0 => exact h0'
          | 1 => exact h1'
          | 2 => exact h2'
          | 3 => exact h3'
        have h1 : W 1 = W' 1 := by rw [← hdec W, ← hdec W', hA]
        funext m
        match m with
        | 0 => exact h0
        | 1 => exact h1)
  have l0 := ent_cond_le_of_det (U F L) A0 (fun W => (A1 W, A2 W, A3 W, W 0))
    (fun W : DB F L => W 0) (fun W W' h => by simp only [Prod.mk.injEq] at h; exact h.2.2.2)
  have l1 := ent_cond_le_of_det (U F L) A1 (fun W => (A2 W, A3 W, W 0))
    (fun W : DB F L => W 0) (fun W W' h => by simp only [Prod.mk.injEq] at h; exact h.2.2)
  have l2 := ent_cond_le_of_det (U F L) A2 (fun W => (A3 W, W 0))
    (fun W : DB F L => W 0) (fun W W' h => by simp only [Prod.mk.injEq] at h; exact h.2)
  have c3 := ent_W0_le (F := F) (L := L)
  rw [ent_id_eq] at e0
  simp only [Fin.sum_univ_four]
  unfold Xf
  linarith

end PerSeed

/-! ### Privacy: seed-sums of functions of at most two queries are demand-independent -/

theorem sum_query_eq {n Q : ℕ} (hQ : 0 < Q) (query : Fin 2 → Fin n → Fin 4 → Fin Q)
    (S : Finset (Fin 4))
    (hpriv : ∀ θ₁ θ₂ : Fin 2, ∀ qObs : Fin 4 → Fin Q,
      (Finset.univ.filter (fun u : Fin n => ∀ j ∈ S, query θ₁ u j = qObs j)).card =
      (Finset.univ.filter (fun u : Fin n => ∀ j ∈ S, query θ₂ u j = qObs j)).card)
    (φ : (Fin 4 → Fin Q) → ℝ) (hφ : ∀ q q', (∀ j ∈ S, q j = q' j) → φ q = φ q')
    (θ₁ θ₂ : Fin 2) :
    ∑ u, φ (query θ₁ u) = ∑ u, φ (query θ₂ u) := by
  classical
  let r : (Fin 4 → Fin Q) → (Fin 4 → Fin Q) := fun q j => if j ∈ S then q j else ⟨0, hQ⟩
  have hr : ∀ q, φ q = φ (r q) := fun q => hφ q (r q) (fun j hj => by simp [r, hj])
  have hrr : ∀ q, r (r q) = r q := fun q => by
    funext j; by_cases hj : j ∈ S <;> simp [r, hj]
  have key : ∀ θ, ∑ u, φ (query θ u) = ∑ c : Fin 4 → Fin Q,
      ((Finset.univ.filter (fun u => r (query θ u) = c)).card : ℝ) * φ c := by
    intro θ
    calc ∑ u, φ (query θ u) = ∑ u, φ (r (query θ u)) := Finset.sum_congr rfl fun u _ => hr _
      _ = ∑ c : Fin 4 → Fin Q, ∑ u ∈ Finset.univ.filter (fun u => r (query θ u) = c),
            φ (r (query θ u)) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      _ = _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])]
          simp [nsmul_eq_mul]
  have hcard : ∀ θ c, (Finset.univ.filter (fun u => r (query θ u) = c)).card =
      if r c = c then (Finset.univ.filter (fun u => ∀ j ∈ S, query θ u j = c j)).card
      else 0 := by
    intro θ c
    split_ifs with hc
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h j hj
        rw [← h]
        simp [r, hj]
      · intro h
        rw [← hc]
        funext j
        by_cases hj : j ∈ S
        · simp [r, hj, h j hj]
        · simp [r, hj]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ h
      apply hc
      rw [← h, hrr]
  rw [key θ₁, key θ₂]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hcard θ₁ c, hcard θ₂ c]
  split_ifs
  · rw [hpriv θ₁ θ₂ c]
  · rfl

/-! ### The converse -/

/-- **Main theorem.** Every scheme of the frozen model at `(N, K, T, M) = (4, 2, 2, 2)`, over any
finite field, has rate at most `8/13`. -/
theorem rate_le_8_13 {F : Type} [Field F] [Fintype F] [DecidableEq F] {R : ℝ}
    (h : HasMDSTPIRRate F 4 2 2 2 R) : R ≤ 8 / 13 := by
  classical
  obtain ⟨L, n, Q, D, G, query, ans, dec, hL, hn, hQ, hD, hG, hcorr, hpriv, hpos, hR⟩ := h
  set Dt : ℝ := ∑ j : Fin 4, log2 (D j : ℝ) with hDt
  set lm : ℝ := lam F L with hlm
  have hdec : ∀ (θ : Fin 2) (u : Fin n) (W : DB F L),
      dec θ u (AA G ans (query θ u) W) = W θ := fun θ u W => hcorr W θ u
  -- seed sums
  let X : Fin 4 → Fin 2 → ℝ := fun j θ => ∑ u, Xf G ans j (query θ u j)
  let Z : Fin 4 → Fin 4 → Fin 4 → Fin 2 → ℝ := fun b k t θ =>
    ∑ u, Zf G ans b k t (query θ u k) (query θ u t)
  have hX : ∀ j, X j 1 = X j 0 := by
    intro j
    exact sum_query_eq hQ query {j}
      (fun θ₁ θ₂ qObs => hpriv {j} (by simp) θ₁ θ₂ qObs)
      (fun q => Xf G ans j (q j))
      (fun q q' hq => by rw [hq j (Finset.mem_singleton_self j)]) 1 0
  have hZ : ∀ b k t, Z b k t 1 = Z b k t 0 := by
    intro b k t
    exact sum_query_eq hQ query {k, t}
      (fun θ₁ θ₂ qObs => hpriv {k, t} ((Finset.card_insert_le _ _).trans (by simp)) θ₁ θ₂ qObs)
      (fun q => Zf G ans b k t (q k) (q t))
      (fun q q' hq => by
        rw [hq k (Finset.mem_insert_self k {t}),
          hq t (Finset.mem_insert_of_mem (Finset.mem_singleton_self t))]) 1 0
  have hAA : ∑ u : Fin n, ent (U F L) (AA G ans (query 0 u)) ≤ n * Dt := by
    calc ∑ u : Fin n, ent (U F L) (AA G ans (query 0 u)) ≤ ∑ _u : Fin n, Dt :=
          Finset.sum_le_sum fun u _ => ent_AA_le G ans hD _
      _ = n * Dt := by simp
  have d0 : ∀ b k t : Fin 4, b ≠ k →
      n * (2 * lm) + X b 0 + X k 0 + Z b k t 0 ≤ n * Dt := by
    intro b k t hbk
    have := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) =>
      demand0_bound G hG ans (query 0 u) t hbk (dec 0 u) (hdec 0 u))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    simp only [X, Z]
    linarith
  have d1 : ∀ b k t s : Fin 4, (∀ j, j = b ∨ j = k ∨ j = t ∨ j = s) →
      n * lm ≤ X k 1 + Z b k t 1 + Z b k s 1 := by
    intro b k t s hcov
    have := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) =>
      demand1_bound G ans (query 1 u) hcov (dec 1 u) (hdec 1 u))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    simp only [X, Z]
    linarith
  have xs : n * (2 * lm) ≤ X 0 1 + X 1 1 + X 2 1 + X 3 1 := by
    have := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) =>
      xsum_bound G ans (query 1 u) (dec 1 u) (hdec 1 u))
    rw [Finset.sum_comm] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fin.sum_univ_four] at this
    simp only [X]
    linarith
  -- one cyclic rotation
  have rot : ∀ b k t s : Fin 4, b ≠ k → (∀ j, j = b ∨ j = k ∨ j = t ∨ j = s) →
      2 * X b 0 + X k 0 + n * lm ≤ 2 * (n * Dt - n * (2 * lm)) := by
    intro b k t s hbk hcov
    have h1 := d0 b k t hbk
    have h2 := d0 b k s hbk
    have h3 := d1 b k t s hcov
    rw [hX, hZ, hZ] at h3
    linarith
  have r0 := rot 0 1 2 3 (by decide) (by decide)
  have r1 := rot 1 2 3 0 (by decide) (by decide)
  have r2 := rot 2 3 0 1 (by decide) (by decide)
  have r3 := rot 3 0 1 2 (by decide) (by decide)
  rw [hX 0, hX 1, hX 2, hX 3] at xs
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hkey : n * (13 * lm) ≤ n * (4 * Dt) := by nlinarith
  have hDt13 : 13 * lm ≤ 4 * Dt := le_of_mul_le_mul_left hkey hnpos
  have hnum : ((L * 2 : ℕ) : ℝ) * log2 (Fintype.card F : ℝ) = 2 * lm := by
    rw [hlm, lam]; push_cast; ring
  rw [hnum] at hR
  refine hR.trans ?_
  rw [div_le_iff₀ hpos]
  linarith

/-- `C(4, 2, 2, 2) ≤ 8/13` for the frozen capacity. -/
theorem capacity_le_8_13 : mdsTPirCapacity 4 2 2 2 ≤ 8 / 13 :=
  csSup_le ⟨8 / 13, InfoTheory.PaperProofs.MdsPirSubfieldRate.F4, inferInstance, inferInstance,
      inferInstance, InfoTheory.PaperProofs.MdsPirSubfieldRate.hasRate_8_13⟩
    (fun _ ⟨_, _, _, _, h⟩ => rate_le_8_13 h)

/-- **`C(4, 2, 2, 2) = 8/13`** in the frozen model. -/
theorem capacity_eq_8_13 : mdsTPirCapacity 4 2 2 2 = 8 / 13 :=
  le_antisymm capacity_le_8_13 InfoTheory.PaperProofs.MdsPirSubfieldRate.capacity_ge_8_13

end InfoTheory.PaperProofs.MdsPir4222Converse

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.MdsPir4222Converse.indep_bound,
      ``InfoTheory.PaperProofs.MdsPir4222Converse.demand0_bound,
      ``InfoTheory.PaperProofs.MdsPir4222Converse.demand1_bound,
      ``InfoTheory.PaperProofs.MdsPir4222Converse.xsum_bound,
      ``InfoTheory.PaperProofs.MdsPir4222Converse.sum_query_eq,
      ``InfoTheory.PaperProofs.MdsPir4222Converse.rate_le_8_13,
      ``InfoTheory.PaperProofs.MdsPir4222Converse.capacity_le_8_13,
      ``InfoTheory.PaperProofs.MdsPir4222Converse.capacity_eq_8_13] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
