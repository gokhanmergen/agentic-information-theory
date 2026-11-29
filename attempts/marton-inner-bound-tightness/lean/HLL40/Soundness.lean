import HLL40.Analysis
import HLL40.Checker

/-!
# Soundness of the scheme-K box checker

`checkBox_sound`: if `checkBox M lo hi Tn Td = true`, then the real objective `Gval M p` is
`< Tn / Td` at every point `p` of the box slice `{lo/2^64 ≤ p ≤ hi/2^64, p ≥ 0, Σ p = 1}`,
provided the model is well formed and the log table is correct (`TableOK`, a closed
proposition about 514 explicit integers, discharged separately by kernel evaluation of the
atanh series, see `log_one_add_mem`).

`bnb_sound` lifts this to the in-kernel branch and bound over the whole simplex.
-/

namespace InfoTheory.HLL40

open Real

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

/-! ### Real semantics -/

/-- `Σ cᵢ xᵢ`. -/
noncomputable def dotR : List Int → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: cs, x :: xs => (c : ℝ) * x + dotR cs xs

/-- `loᵢ ≤ 2^64 xᵢ ≤ hiᵢ`, lists of equal length. -/
def InBox : List Int → List Int → List ℝ → Prop
  | [], [], [] => True
  | l :: ls, h :: hs, x :: xs => ((l : ℝ) ≤ x * 2 ^ 64 ∧ x * 2 ^ 64 ≤ h) ∧ InBox ls hs xs
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False

/-- The box slice: in the box, nonnegative, summing to one. -/
def Dom (lo hi : List Int) (p : List ℝ) : Prop :=
  InBox lo hi p ∧ p.sum = 1 ∧ ∀ x ∈ p, 0 ≤ x

noncomputable def termArg (t : Term) (p : List ℝ) : ℝ := dotR t.C p / 10 ^ 12

noncomputable def hVal (t : Term) (p : List ℝ) : ℝ := ((t.W : ℝ) / 10 ^ 12) * negMulLog (termArg t p)

noncomputable def gVal (t : Term) (p : List ℝ) : ℝ :=
  ((t.W : ℝ) / 10 ^ 12) * (termArg t p * log (termArg t p))

/-- The objective `G_M(p) = Σ_h W h(C·p) + Σ_g W g(C·p) + lin·p` in nats (`W`, `C` over
    `10^12`, `lin` over `DC = 10^24 · 2^64`). -/
noncomputable def Gval (M : Model) (p : List ℝ) : ℝ :=
  (M.hs.map (fun t => hVal t p)).sum + (M.gs.map (fun t => gVal t p)).sum +
    dotR M.lin p / (10 ^ 24 * 2 ^ 64)

/-- Well-formed term on `n` coordinates: `W ≥ 0`, `C ≥ 0`, `|C| = n`. -/
def Term.WF (n : Nat) (t : Term) : Prop :=
  t.C.length = n ∧ 0 ≤ t.W ∧ ∀ c ∈ t.C, 0 ≤ c

def Model.WF (n : Nat) (M : Model) : Prop :=
  (∀ t ∈ M.hs, t.WF n) ∧ (∀ t ∈ M.gs, t.WF n) ∧ M.lin.length = n

/-- Correctness of the log table (scaled by `2^64`). -/
def TableOK : Prop :=
  (∀ i < 256, ((LA.get i).1 : ℝ) ≤ 2 ^ 64 * log (1 + (i : ℝ) / 256) ∧
      2 ^ 64 * log (1 + (i : ℝ) / 256) ≤ (LA.get i).2) ∧
  (∀ j < 257, ((LB.get j).1 : ℝ) ≤ 2 ^ 64 * log (1 + (j : ℝ) / 65536) ∧
      2 ^ 64 * log (1 + (j : ℝ) / 65536) ≤ (LB.get j).2) ∧
  ((ln2lo : ℝ) ≤ 2 ^ 64 * log 2 ∧ 2 ^ 64 * log 2 ≤ ln2hi)

/-! ### Constants -/

theorem ONE_eq : (ONE : ℝ) = 2 ^ 64 := by norm_num [ONE]
theorem TWOP_eq : (TWOP : ℝ) = 2 ^ 64 := by norm_num [TWOP]
theorem DC_eq : (DC : ℝ) = 10 ^ 24 * 2 ^ 64 := by norm_num [DC]
theorem DK_eq : (DK : ℝ) = 10 ^ 12 * 2 ^ 148 := by norm_num [DK]
theorem denT_eq : (denT : ℝ) = 10 ^ 12 * 2 ^ 64 := by norm_num [denT]
theorem pow2_eq (k : Nat) : (pow2 k : ℝ) = 2 ^ k := by simp [pow2]

/-! ### Integer division -/

theorem le_cdiv (a b : Int) (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  unfold cdiv
  have h := Int.ediv_mul_le (-a) hb.ne'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : ((-a / b : Int) : ℝ) * b ≤ -a := by exact_mod_cast h
  push_cast
  linarith

theorem ediv_le (a b : Int) (hb : 0 < b) : ((a / b : Int) : ℝ) ≤ (a : ℝ) / b := by
  have h := Int.ediv_mul_le a hb.ne'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast h

/-! ### Lists -/

theorem dotR_nil_right (C : List Int) : dotR C [] = 0 := by cases C <;> rfl

theorem dotR_neg : ∀ (C : List Int) (p : List ℝ), dotR (C.map (fun c => -c)) p = - dotR C p
  | [], p => by simp [dotR]
  | c :: cs, [] => by simp [dotR]
  | c :: cs, x :: xs => by
    simp only [List.map_cons, dotR, dotR_neg cs xs]; push_cast; ring

theorem dotR_nonneg : ∀ (C : List Int) (p : List ℝ), (∀ c ∈ C, 0 ≤ c) → (∀ x ∈ p, 0 ≤ x) →
    0 ≤ dotR C p
  | [], _, _, _ => by simp [dotR]
  | _ :: _, [], _, _ => by simp [dotR]
  | c :: cs, x :: xs, hC, hp => by
    simp only [dotR]
    have h1 : (0 : ℝ) ≤ c := by exact_mod_cast hC c (by simp)
    have h2 : 0 ≤ x := hp x (by simp)
    have := dotR_nonneg cs xs (fun c hc => hC c (by simp [hc])) (fun x hx => hp x (by simp [hx]))
    positivity

theorem dotR_addScaled (s : Int) : ∀ (a c : List Int) (p : List ℝ), a.length = c.length →
    dotR (addScaled s a c) p = dotR a p + s * dotR c p
  | [], [], p, _ => by simp [addScaled, dotR]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | a :: as, c :: cs, [], _ => by simp [addScaled, dotR]
  | a :: as, c :: cs, x :: xs, h => by
    simp only [addScaled, dotR]
    rw [dotR_addScaled s as cs xs (by simpa using h)]
    push_cast; ring

theorem length_addScaled (s : Int) : ∀ (a c : List Int), a.length = c.length →
    (addScaled s a c).length = a.length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, c :: cs, h => by
    simp only [addScaled, List.length_cons]
    rw [length_addScaled s as cs (by simpa using h)]

/-! ### The LP bound -/

theorem lpAcc_bound (ck : Int) : ∀ (p : List ℝ) (C lo hi : List Int), InBox lo hi p →
    C.length = p.length → (dotR C p - ck * p.sum) * 2 ^ 64 ≤ lpAcc ck C lo hi
  | [], C, lo, hi, _, hlen => by
    have hC : C = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hC
    simp [dotR, lpAcc]
  | x :: xs, C, lo, hi, hb, hlen => by
    cases C with
    | nil => simp at hlen
    | cons c cs =>
      cases lo with
      | nil => cases hi <;> simp [InBox] at hb
      | cons l ls =>
        cases hi with
        | nil => simp [InBox] at hb
        | cons h hs =>
          obtain ⟨⟨hl, hh⟩, hb⟩ := hb
          have ih := lpAcc_bound ck xs cs ls hs hb (by simpa using hlen)
          simp only [dotR, List.sum_cons, lpAcc]
          have key : ((c : ℝ) - ck) * (x * 2 ^ 64) ≤
              ((if 0 < c - ck then (c - ck) * h else if c - ck < 0 then (c - ck) * l else 0 : Int) : ℝ) := by
            split_ifs with h1 h2
            · have : (0 : ℝ) < c - ck := by exact_mod_cast h1
              push_cast; exact mul_le_mul_of_nonneg_left hh this.le
            · have : (c : ℝ) - ck < 0 := by exact_mod_cast h2
              push_cast; exact mul_le_mul_of_nonpos_left hl this.le
            · have : (c : ℝ) - ck = 0 := by
                have : c - ck = 0 := by omega
                exact_mod_cast this
              rw [this]; simp
          push_cast at key ih ⊢
          linarith

theorem foldl_min_ge {f : Int → Int} {v : ℝ} : ∀ (cs : List Int) (x0 : Int), v ≤ x0 →
    (∀ c ∈ cs, v ≤ f c) → v ≤ (cs.foldl (fun b ck => min b (f ck)) x0 : Int)
  | [], _, h0, _ => by simpa using h0
  | c :: cs, x0, h0, hc => by
    simp only [List.foldl_cons]
    refine foldl_min_ge cs _ ?_ (fun c' hc' => hc c' (by simp [hc']))
    push_cast
    exact le_min h0 (hc c (by simp))

theorem lpMax_bound (C lo hi : List Int) (p : List ℝ) (hb : InBox lo hi p)
    (hlen : C.length = p.length) (hs : p.sum = 1) : dotR C p * 2 ^ 64 ≤ lpMax C lo hi := by
  have cand : ∀ ck : Int, dotR C p * 2 ^ 64 ≤ ((ck * ONE + lpAcc ck C lo hi : Int) : ℝ) := by
    intro ck
    have := lpAcc_bound ck p C lo hi hb hlen
    rw [hs] at this
    push_cast; rw [ONE_eq]; linarith
  cases C with
  | nil =>
    cases p with
    | nil => simp at hs
    | cons _ _ => simp at hlen
  | cons c0 cs =>
    simp only [lpMax]
    exact foldl_min_ge cs _ (cand c0) (fun c _ => cand c)

theorem lpMin_bound (C lo hi : List Int) (p : List ℝ) (hb : InBox lo hi p)
    (hlen : C.length = p.length) (hs : p.sum = 1) : (lpMin C lo hi : ℝ) ≤ dotR C p * 2 ^ 64 := by
  have := lpMax_bound (C.map (fun c => -c)) lo hi p hb (by simpa using hlen) hs
  rw [dotR_neg] at this
  simp only [lpMin]; push_cast; linarith

theorem lpCand_bound (ck : Int) (C lo hi : List Int) (p : List ℝ) (hb : InBox lo hi p)
    (hlen : C.length = p.length) (hs : p.sum = 1) : dotR C p * 2 ^ 64 ≤ lpCand ck C lo hi := by
  have := lpAcc_bound ck p C lo hi hb hlen
  rw [hs] at this
  unfold lpCand; push_cast; rw [ONE_eq]; linarith

theorem lpMaxO_bound (C : List Int) (ord : List Nat) (lo hi : List Int) (cap : Int) (p : List ℝ)
    (hb : InBox lo hi p) (hlen : C.length = p.length) (hs : p.sum = 1) :
    dotR C p * 2 ^ 64 ≤ lpMaxO C ord lo hi cap :=
  lpCand_bound _ C lo hi p hb hlen hs

theorem lpMinO_bound (C : List Int) (ord : List Nat) (lo hi : List Int) (cap : Int) (p : List ℝ)
    (hb : InBox lo hi p) (hlen : C.length = p.length) (hs : p.sum = 1) :
    (lpMinO C ord lo hi cap : ℝ) ≤ dotR C p * 2 ^ 64 := by
  have := lpCand_bound ((C.map (fun c => -c)).getD (breakIdx lo hi cap ord.reverse) 0)
    (C.map (fun c => -c)) lo hi p hb (by simpa using hlen) hs
  rw [dotR_neg] at this
  unfold lpMinO; push_cast; linarith

/-! ### Grid points and the log table -/

theorem gridFloor_aux (num den E qi qj : ℕ) (hqi : qi = num * 2 ^ (E + 8) / den)
    (hqj : qj = num * 2 ^ (E + 24) / (qi * den)) (h1 : 256 ≤ qi) (h2 : 65536 ≤ qj) :
    (256 + (qi - 256)) * (65536 + (qj - 65536)) * den ≤ num * 2 ^ (24 + E) := by
  have e1 : 256 + (qi - 256) = qi := by omega
  have e2 : 65536 + (qj - 65536) = qj := by omega
  rw [e1, e2, hqj, show 24 + E = E + 24 from Nat.add_comm _ _]
  calc qi * (num * 2 ^ (E + 24) / (qi * den)) * den
      = num * 2 ^ (E + 24) / (qi * den) * (qi * den) := by ring
    _ ≤ num * 2 ^ (E + 24) := Nat.div_mul_le_self _ _

theorem gridFloor_spec {num den e i j : Nat} (h : gridFloor num den = some (e, i, j)) :
    e ≤ EMAX ∧ i < 256 ∧ j < 256 ∧ (256 + i) * (65536 + j) * den ≤ num * 2 ^ (24 + e) := by
  simp only [gridFloor, Nat.shiftLeft_eq] at h
  split_ifs at h with h0 h1 h2 h3 <;>
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨he, hi, hj⟩ := h
    subst he hi hj
    refine ⟨by simp only [EMAX] at *; omega, by omega, by omega, ?_⟩
    exact gridFloor_aux num den _ _ _ rfl rfl (by omega) (by omega)

theorem gridFloor_getD_spec {a b e i j : Nat} (h : (gridFloor a b).getD (EMAX, 0, 0) = (e, i, j)) :
    e ≤ EMAX ∧ i < 256 ∧ j < 256 := by
  cases hg : gridFloor a b with
  | none =>
    rw [hg] at h; simp only [Option.getD_none, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨le_rfl, by norm_num, by norm_num⟩
  | some v =>
    rw [hg] at h; simp only [Option.getD_some] at h; subst h
    obtain ⟨h1, h2, h3, -⟩ := gridFloor_spec hg; exact ⟨h1, h2, h3⟩

/-- The grid point `m(e,i,j)` as a real number. -/
noncomputable def gridVal (e i j : Nat) : ℝ := ((256 + i : ℕ) : ℝ) * ((65536 + j : ℕ) : ℝ) / 2 ^ (24 + e)

theorem gridVal_pos (e i j : Nat) : 0 < gridVal e i j := by unfold gridVal; positivity

theorem log_gridVal (e i j : Nat) : log (gridVal e i j) =
    log (1 + (i : ℝ) / 256) + log (1 + (j : ℝ) / 65536) - e * log 2 := by
  have h : gridVal e i j = (1 + (i : ℝ) / 256) * (1 + (j : ℝ) / 65536) / 2 ^ e := by
    unfold gridVal; push_cast; rw [pow_add]; field_simp; try ring
  rw [h, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow]

theorem logLo_le (hT : TableOK) {e i j : Nat} (hi : i < 256) (hj : j < 256) :
    (logLo e i j : ℝ) ≤ 2 ^ 64 * log (gridVal e i j) := by
  obtain ⟨hA, hB, h2⟩ := hT
  have a := (hA i hi).1
  have b := (hB j (by omega)).1
  have c := h2.2
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hL : (logLo e i j : ℝ) = ((LA.get i).1 : ℝ) + ((LB.get j).1 : ℝ) - (e : ℝ) * (ln2hi : ℝ) := by
    unfold logLo; push_cast; ring
  generalize ((LA.get i).1 : ℝ) = A at a hL
  generalize ((LB.get j).1 : ℝ) = B at b hL
  generalize (ln2hi : ℝ) = L at c hL
  have hm := mul_le_mul_of_nonneg_left c he
  rw [hL, log_gridVal]
  linarith

theorem le_logHi (hT : TableOK) {e i j : Nat} (hi : i < 256) (hj : j < 256) :
    2 ^ 64 * log (gridVal e i j) ≤ (logHi e i j : ℝ) := by
  obtain ⟨hA, hB, h2⟩ := hT
  have a := (hA i hi).2
  have b := (hB j (by omega)).2
  have c := h2.1
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hL : (logHi e i j : ℝ) = ((LA.get i).2 : ℝ) + ((LB.get j).2 : ℝ) - (e : ℝ) * (ln2lo : ℝ) := by
    unfold logHi; push_cast; ring
  generalize ((LA.get i).2 : ℝ) = A at a hL
  generalize ((LB.get j).2 : ℝ) = B at b hL
  generalize (ln2lo : ℝ) = L at c hL
  have hm := mul_le_mul_of_nonneg_left c he
  rw [hL, log_gridVal]
  linarith

/-- `xlogxUp num den / 2^148 ≥ t log t` for `t = num/den ≥ 0`. -/
theorem xlogxUp_spec (hT : TableOK) {num den : Int} (hnum : 0 ≤ num) (hden : 0 < den) :
    ((num : ℝ) / den) * log ((num : ℝ) / den) ≤ (xlogxUp num den : ℝ) / 2 ^ 148 := by
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hnum' : (0 : ℝ) ≤ num := by exact_mod_cast hnum
  set t := (num : ℝ) / den with ht
  have ht0 : 0 ≤ t := div_nonneg hnum' hden'.le
  unfold xlogxUp
  cases hg : gridFloor num.toNat den.toNat with
  | none =>
    simp only
    split_ifs with hle
    · have : t ≤ 1 := by rw [ht, div_le_one hden']; exact_mod_cast hle
      have := mul_nonpos_of_nonneg_of_nonpos ht0 (log_nonpos ht0 this)
      simpa using this
    · have hc := le_cdiv (num * (num - den) * pow2 (P + QA)) (den * den) (by positivity)
      push_cast at hc
      rw [pow2_eq] at hc
      have hlog : t * log t ≤ t * (t - 1) := by
        rcases ht0.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos h0]) ht0
      have : t * (t - 1) = ((num * (num - den) * 2 ^ (P + QA) : ℤ) : ℝ) / ((den * den : ℤ) : ℝ) / 2 ^ 148 := by
        rw [ht]; push_cast; unfold P QA; field_simp <;> ring
      rw [this] at hlog
      have h148 : (0 : ℝ) < 2 ^ 148 := by positivity
      calc t * log t ≤ _ := hlog
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ h148.le
          push_cast at hc ⊢; exact hc
  | some v =>
    obtain ⟨e, i, j⟩ := v
    obtain ⟨_, hi, hj, hle⟩ := gridFloor_spec hg
    simp only
    have hnt : (num.toNat : ℝ) = num := by exact_mod_cast Int.toNat_of_nonneg hnum
    have hdt : (den.toNat : ℝ) = den := by exact_mod_cast Int.toNat_of_nonneg hden.le
    have hle' : ((256 + i : ℕ) : ℝ) * ((65536 + j : ℕ) : ℝ) * den ≤ num * 2 ^ (24 + e) := by
      rw [← hnt, ← hdt]; exact_mod_cast hle
    set s := gridVal e i j with hs
    have hs0 : 0 < s := gridVal_pos e i j
    have hst : s ≤ t := by
      rw [hs, gridVal, ht, div_le_div_iff₀ (by positivity) hden']; linarith
    have ht0' : 0 < t := lt_of_lt_of_le hs0 hst
    have hlog := log_le_of_le hs0 ht0'
    have hLh := le_logHi hT (e := e) hi hj
    rw [← hs] at hLh
    -- t log t ≤ t (Lh/2^64 + (t/s - 1))
    have hb1 : t * log t ≤ t * ((logHi e i j : ℝ) / 2 ^ 64 + (t / s - 1)) := by
      apply mul_le_mul_of_nonneg_left _ ht0
      have : log s ≤ (logHi e i j : ℝ) / 2 ^ 64 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    set mn : Int := (256 + (i : Int)) * (65536 + (j : Int)) with hmn
    have hmn' : (mn : ℝ) = ((256 + i : ℕ) : ℝ) * ((65536 + j : ℕ) : ℝ) := by
      rw [hmn]; push_cast; ring
    have hmn0 : (0 : ℝ) < mn := by rw [hmn']; positivity
    have hbot : 0 < den * den * mn := by
      have : (0 : Int) < mn := by exact_mod_cast hmn0
      positivity
    have hc := le_cdiv ((num * logHi e i j * den * mn + (num * (num * pow2 (24 + e) - mn * den)) * TWOP) *
      pow2 QA) (den * den * mn) hbot
    have hval : t * ((logHi e i j : ℝ) / 2 ^ 64 + (t / s - 1)) =
        (((num * logHi e i j * den * mn + (num * (num * pow2 (24 + e) - mn * den)) * TWOP) *
          pow2 QA : Int) : ℝ) / ((den * den * mn : Int) : ℝ) / 2 ^ 148 := by
      rw [ht, hs, gridVal, ← hmn']
      push_cast
      rw [pow2_eq, pow2_eq, TWOP_eq]
      unfold QA
      field_simp; try ring
    rw [hval] at hb1
    calc t * log t ≤ _ := hb1
      _ ≤ _ := div_le_div_of_nonneg_right hc (by positivity)

theorem xlogxUp_ite_spec (hT : TableOK) {t1 den : Int} (ht1 : 0 ≤ t1) (hden : 0 < den) :
    ((t1 : ℝ) / den) * log ((t1 : ℝ) / den) ≤
      ((if 0 < t1 then xlogxUp t1 den else 0 : Int) : ℝ) / 2 ^ 148 := by
  by_cases hp1 : 0 < t1
  · rw [if_pos hp1]; exact xlogxUp_spec hT ht1 hden
  · rw [if_neg hp1]
    have : t1 = 0 := by omega
    simp [this]

/-! ### One term -/

/-- `acc` dominates `v` at `p`. -/
def Dominates (p : List ℝ) (acc : Int × List Int) (v : ℝ) : Prop :=
  acc.2.length = p.length ∧ v ≤ (acc.1 : ℝ) / (10 ^ 12 * 2 ^ 148) + dotR acc.2 p / (10 ^ 24 * 2 ^ 64)

theorem termArg_mem {lo hi : List Int} {p : List ℝ} (hp : Dom lo hi p) {t : Term} (ht : t.WF p.length)
    (cap : Int) :
    0 ≤ termArg t p ∧ (lpMinO t.C t.ord lo hi cap : ℝ) ≤ termArg t p * denT ∧
      termArg t p * denT ≤ (lpMaxO t.C t.ord lo hi cap : ℝ) := by
  obtain ⟨hb, hs, hnn⟩ := hp
  obtain ⟨hlen, -, hC⟩ := ht
  have e : termArg t p * denT = dotR t.C p * 2 ^ 64 := by
    rw [termArg, denT_eq]; field_simp; try ring
  refine ⟨div_nonneg (dotR_nonneg _ _ hC hnn) (by positivity), ?_, ?_⟩
  · rw [e]; exact lpMinO_bound _ _ _ _ _ _ hb hlen hs
  · rw [e]; exact lpMaxO_bound _ _ _ _ _ _ hb hlen hs

theorem hPoint_spec (t : Term) (lo hi : List Int) (cap t2 : Int) (a : Option (List Int))
    {e i j : Nat} (h : hPoint t lo hi cap t2 a = (e, i, j)) : e ≤ EMAX ∧ i < 256 ∧ j < 256 := by
  cases a with
  | none => exact gridFloor_getD_spec h
  | some a => exact gridFloor_getD_spec h

theorem hStep_sound (hT : TableOK) {lo hi : List Int} {p : List ℝ} (hp : Dom lo hi p) (cap : Int)
    (a : Option (List Int))
    {t : Term} (ht : t.WF p.length) {acc : Int × List Int} {v : ℝ} (hacc : Dominates p acc v) :
    Dominates p (hStep lo hi cap a acc t) (v + hVal t p) := by
  obtain ⟨hτ0, hτ1, hτ2⟩ := termArg_mem hp ht cap
  obtain ⟨hlenC, hW, -⟩ := ht
  have hW' : (0 : ℝ) ≤ t.W := by exact_mod_cast hW
  have hW10 : (0 : ℝ) ≤ (t.W : ℝ) / 10 ^ 12 := div_nonneg hW' (by positivity)
  have hdT : (0 : ℝ) < denT := by rw [denT_eq]; positivity
  have hlen' : acc.2.length = t.C.length := by rw [hacc.1, hlenC]
  obtain ⟨hacc1, hacc2⟩ := hacc
  unfold hStep
  simp only
  split_ifs with h2
  · -- the term vanishes
    have hz : termArg t p = 0 := by
      have : (lpMaxO t.C t.ord lo hi cap : ℝ) ≤ 0 := by exact_mod_cast h2
      have := mul_nonneg hτ0 hdT.le
      nlinarith
    refine ⟨hacc1, ?_⟩
    have : hVal t p = 0 := by simp [hVal, hz]
    rw [this, add_zero]; exact hacc2
  · rcases hg : hPoint t lo hi cap (lpMaxO t.C t.ord lo hi cap) a with ⟨e, i, j⟩
    obtain ⟨he, hi, hj⟩ := hPoint_spec _ _ _ _ _ _ hg
    refine ⟨by simp only [length_addScaled _ _ _ hlen']; exact hacc1, ?_⟩
    simp only [dotR_addScaled _ _ _ _ hlen']
    have hm := gridVal_pos e i j
    have hLl := logLo_le hT (e := e) hi hj
    have htan := negMulLog_le_tangent hm hτ0
    have hk : ((t.W * ((256 + (i : Int)) * (65536 + (j : Int))) * pow2 (P + QA - (24 + e)) : Int) : ℝ) /
        (10 ^ 12 * 2 ^ 148) = (t.W : ℝ) / 10 ^ 12 * gridVal e i j := by
      unfold EMAX at he
      have h2' : (2 : ℝ) ^ 148 = 2 ^ (P + QA - (24 + e)) * 2 ^ (24 + e) := by
        rw [← pow_add]; congr 1; unfold P QA; omega
      push_cast
      rw [pow2_eq, gridVal, h2']
      push_cast
      field_simp
      try ring
    have hc : ((-(TWOP + logLo e i j) * t.W : Int) : ℝ) * dotR t.C p / (10 ^ 24 * 2 ^ 64) =
        -((t.W : ℝ) / 10 ^ 12 * ((1 + (logLo e i j : ℝ) / 2 ^ 64) * termArg t p)) := by
      rw [termArg]; push_cast; rw [TWOP_eq]; field_simp; try ring
    have hv : hVal t p ≤ (t.W : ℝ) / 10 ^ 12 * gridVal e i j -
        (t.W : ℝ) / 10 ^ 12 * ((1 + (logLo e i j : ℝ) / 2 ^ 64) * termArg t p) := by
      unfold hVal
      have hl : (logLo e i j : ℝ) / 2 ^ 64 ≤ log (gridVal e i j) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h3 : (1 + (logLo e i j : ℝ) / 2 ^ 64) * termArg t p ≤ (1 + log (gridVal e i j)) * termArg t p :=
        mul_le_mul_of_nonneg_right (by linarith) hτ0
      have h1 : negMulLog (termArg t p) ≤
          gridVal e i j - (1 + (logLo e i j : ℝ) / 2 ^ 64) * termArg t p := by linarith
      have := mul_le_mul_of_nonneg_left h1 hW10
      rw [mul_sub] at this
      exact this
    rw [Int.cast_add]
    linarith [hacc2, hv, hk, hc]

theorem gStep_sound (hT : TableOK) {lo hi : List Int} {p : List ℝ} (hp : Dom lo hi p) (cap : Int)
    {t : Term} (ht : t.WF p.length) {acc : Int × List Int} {v : ℝ} (hacc : Dominates p acc v) :
    Dominates p (gStep lo hi cap acc t) (v + gVal t p) := by
  obtain ⟨hτ0, hτ1, hτ2⟩ := termArg_mem hp ht cap
  obtain ⟨hlenC, hW, -⟩ := ht
  have hW' : (0 : ℝ) ≤ t.W := by exact_mod_cast hW
  have hW10 : (0 : ℝ) ≤ (t.W : ℝ) / 10 ^ 12 := div_nonneg hW' (by positivity)
  have hdT : (0 : ℝ) < denT := by rw [denT_eq]; positivity
  have hdT' : (0 : Int) < denT := by unfold denT; norm_num
  have hlen' : acc.2.length = t.C.length := by rw [hacc.1, hlenC]
  obtain ⟨hacc1, hacc2⟩ := hacc
  unfold gStep
  simp only
  generalize ht2 : lpMaxO t.C t.ord lo hi cap = t2 at hτ2 ⊢
  generalize ht1 : max (lpMinO t.C t.ord lo hi cap) 0 = t1
  have ht1n : 0 ≤ t1 := by rw [← ht1]; exact le_max_right _ _
  have ht1τ : (t1 : ℝ) / denT ≤ termArg t p := by
    rw [div_le_iff₀ hdT, ← ht1]; push_cast
    exact max_le hτ1 (mul_nonneg hτ0 hdT.le)
  have ht2τ : termArg t p ≤ (t2 : ℝ) / denT := by rw [le_div_iff₀ hdT]; exact hτ2
  have ht2n : 0 ≤ t2 := by
    have : (0 : ℝ) ≤ t2 := le_trans (mul_nonneg hτ0 hdT.le) hτ2
    exact_mod_cast this
  have hA := xlogxUp_ite_spec hT ht1n hdT'
  have hB := xlogxUp_spec hT ht2n hdT'
  generalize hAN : (if 0 < t1 then xlogxUp t1 denT else 0 : Int) = AN at hA ⊢
  generalize hBN : xlogxUp t2 denT = BN at hB ⊢
  split_ifs with h2 h12
  · -- the term vanishes
    have hz : termArg t p = 0 := by
      have : (t2 : ℝ) ≤ 0 := by exact_mod_cast h2
      have : termArg t p * denT ≤ 0 := by linarith
      have := mul_nonneg hτ0 hdT.le
      nlinarith
    refine ⟨hacc1, ?_⟩
    have : gVal t p = 0 := by simp [gVal, hz]
    rw [this, add_zero]; exact hacc2
  · -- t1 = t2: the argument is pinned
    have hpin : termArg t p = (t1 : ℝ) / denT := by
      apply le_antisymm _ ht1τ
      rw [h12]; exact ht2τ
    refine ⟨hacc1, ?_⟩
    dsimp only
    have hg : gVal t p ≤ (t.W : ℝ) / 10 ^ 12 * ((AN : ℝ) / 2 ^ 148) := by
      unfold gVal; rw [hpin]
      exact mul_le_mul_of_nonneg_left hA hW10
    have e : ((t.W * AN : Int) : ℝ) / (10 ^ 12 * 2 ^ 148) = (t.W : ℝ) / 10 ^ 12 * ((AN : ℝ) / 2 ^ 148) := by
      push_cast; field_simp; try ring
    rw [Int.cast_add]
    linarith [hacc2, hg, e]
  · -- chord
    have hlt : t1 < t2 := by
      have : (t1 : ℝ) ≤ t2 := by
        have := ht1τ.trans ht2τ
        rwa [div_le_div_iff_of_pos_right hdT] at this
      have : t1 ≤ t2 := by exact_mod_cast this
      omega
    have hpq : (0 : Int) < pow2 QA := by simp only [pow2, Int.ofNat_eq_coe]; positivity
    have hden : 0 < (t2 - t1) * pow2 QA := mul_pos (by omega) hpq
    have hSG' := le_cdiv ((BN - AN) * denT) ((t2 - t1) * pow2 QA) hden
    generalize hSG : cdiv ((BN - AN) * denT) ((t2 - t1) * pow2 QA) = SG at hSG' ⊢
    have hσ : ((BN : ℝ) / 2 ^ 148 - (AN : ℝ) / 2 ^ 148) / ((t2 : ℝ) / denT - (t1 : ℝ) / denT) ≤
        (SG : ℝ) / 2 ^ 64 := by
      have hne : (t2 : ℝ) - t1 ≠ 0 := by
        have : (t1 : ℝ) < t2 := by exact_mod_cast hlt
        linarith
      have e : ((BN : ℝ) / 2 ^ 148 - (AN : ℝ) / 2 ^ 148) / ((t2 : ℝ) / denT - (t1 : ℝ) / denT) =
          ((((BN - AN) * denT : Int) : ℝ) / (((t2 - t1) * pow2 QA : Int) : ℝ)) / 2 ^ 64 := by
        push_cast; rw [pow2_eq]; unfold QA
        field_simp
        try ring
      rw [e]
      exact div_le_div_of_nonneg_right hSG' (by positivity)
    have hlt' : (t1 : ℝ) / denT < (t2 : ℝ) / denT := by
      apply div_lt_div_of_pos_right _ hdT; exact_mod_cast hlt
    have hch := mul_log_le_chord (div_nonneg (by exact_mod_cast ht1n) hdT.le) ht1τ ht2τ hlt' hA hB hσ
    have hf := ediv_le (SG * t1 * pow2 QA) denT hdT'
    generalize hq : SG * t1 * pow2 QA / denT = q at hf ⊢
    have hKN : (AN : ℝ) / 2 ^ 148 - (SG : ℝ) / 2 ^ 64 * ((t1 : ℝ) / denT) ≤
        ((AN - q : Int) : ℝ) / 2 ^ 148 := by
      have e : (SG : ℝ) / 2 ^ 64 * ((t1 : ℝ) / denT) = ((SG * t1 * pow2 QA : Int) : ℝ) / denT / 2 ^ 148 := by
        push_cast; rw [pow2_eq]; unfold QA; field_simp; try ring
      rw [e, Int.cast_sub]
      have h148 : (0 : ℝ) < 2 ^ 148 := by positivity
      have := div_le_div_of_nonneg_right hf h148.le
      rw [sub_div]
      linarith
    refine ⟨by simp only [length_addScaled _ _ _ hlen']; exact hacc1, ?_⟩
    simp only [dotR_addScaled _ _ _ _ hlen']
    have hg : gVal t p ≤ (t.W : ℝ) / 10 ^ 12 * (((AN - q : Int) : ℝ) / 2 ^ 148) +
        (t.W : ℝ) / 10 ^ 12 * ((SG : ℝ) / 2 ^ 64 * termArg t p) := by
      unfold gVal
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hW10
      have : (AN : ℝ) / 2 ^ 148 + (SG : ℝ) / 2 ^ 64 * (termArg t p - (t1 : ℝ) / denT) =
          (AN : ℝ) / 2 ^ 148 - (SG : ℝ) / 2 ^ 64 * ((t1 : ℝ) / denT) + (SG : ℝ) / 2 ^ 64 * termArg t p := by
        ring
      linarith
    have e1 : ((t.W * (AN - q) : Int) : ℝ) / (10 ^ 12 * 2 ^ 148) =
        (t.W : ℝ) / 10 ^ 12 * (((AN - q : Int) : ℝ) / 2 ^ 148) := by
      push_cast; field_simp; try ring
    have e2 : ((t.W * SG : Int) : ℝ) * dotR t.C p / (10 ^ 24 * 2 ^ 64) =
        (t.W : ℝ) / 10 ^ 12 * ((SG : ℝ) / 2 ^ 64 * termArg t p) := by
      rw [termArg]; push_cast; field_simp; try ring
    rw [Int.cast_add]
    linarith [hacc2, hg, e1, e2]

/-! ### The box -/

theorem foldl_hStep (hT : TableOK) {lo hi : List Int} {p : List ℝ} (hp : Dom lo hi p) (cap : Int)
    (a : Option (List Int)) :
    ∀ (ts : List Term), (∀ t ∈ ts, t.WF p.length) → ∀ (acc : Int × List Int) (v : ℝ),
    Dominates p acc v →
      Dominates p (ts.foldl (hStep lo hi cap a) acc) (v + (ts.map (fun t => hVal t p)).sum)
  | [], _, acc, v, h => by simpa using h
  | t :: ts, hts, acc, v, h => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := foldl_hStep hT hp cap a ts (fun t' ht' => hts t' (by simp [ht'])) _ _
      (hStep_sound hT hp cap a (hts t (by simp)) h)
    simpa [add_assoc] using this

theorem foldl_gStep (hT : TableOK) {lo hi : List Int} {p : List ℝ} (hp : Dom lo hi p) (cap : Int) :
    ∀ (ts : List Term), (∀ t ∈ ts, t.WF p.length) → ∀ (acc : Int × List Int) (v : ℝ),
    Dominates p acc v →
      Dominates p (ts.foldl (gStep lo hi cap) acc) (v + (ts.map (fun t => gVal t p)).sum)
  | [], _, acc, v, h => by simpa using h
  | t :: ts, hts, acc, v, h => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have := foldl_gStep hT hp cap ts (fun t' ht' => hts t' (by simp [ht'])) _ _
      (gStep_sound hT hp cap (hts t (by simp)) h)
    simpa [add_assoc] using this

theorem boxBound_sound (hT : TableOK) {M : Model} {p : List ℝ} (hM : M.WF p.length)
    {lo hi : List Int} (u : Option (List Nat)) (hp : Dom lo hi p) :
    Dominates p (boxBound M lo hi u) (Gval M p) := by
  obtain ⟨hh, hg, hl⟩ := hM
  have h0 : Dominates p (0, M.lin) (dotR M.lin p / (10 ^ 24 * 2 ^ 64)) := ⟨hl, by simp⟩
  have h1 := foldl_hStep hT hp (ONE - lo.foldl (· + ·) 0) (u.map (anchorPt lo hi)) M.hs hh _ _ h0
  have h2 := foldl_gStep hT hp (ONE - lo.foldl (· + ·) 0) M.gs hg _ _ h1
  unfold boxBound Gval
  refine ⟨h2.1, le_trans (le_of_eq (by ring)) h2.2⟩

/-- **Soundness of the box check.** -/
theorem checkBox_sound (hT : TableOK) {M : Model} {lo hi : List Int} {Tn Td : Int} (hTd : 0 < Td)
    {u : Option (List Nat)} (h : checkBox M lo hi Tn Td u = true) {p : List ℝ} (hM : M.WF p.length)
    (hp : Dom lo hi p) : Gval M p < (Tn : ℝ) / Td := by
  have hD := boxBound_sound hT hM u hp
  unfold checkBox at h
  generalize boxBound M lo hi u = r at h hD
  obtain ⟨k, coef⟩ := r
  have hlen : coef.length = p.length := hD.1
  have hv : Gval M p ≤ (k : ℝ) / (10 ^ 12 * 2 ^ 148) + dotR coef p / (10 ^ 24 * 2 ^ 64) := hD.2
  simp only [decide_eq_true_eq] at h
  have hL := lpMax_bound coef lo hi p hp.1 hlen hp.2.1
  generalize lpMax coef lo hi = L at h hL
  have h' : (((k * DC * ONE + L * DK) * Td : Int) : ℝ) < ((Tn * DK * DC * ONE : Int) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  rw [DC_eq, DK_eq, ONE_eq] at h'
  have hTd' : (0 : ℝ) < Td := by exact_mod_cast hTd
  rw [lt_div_iff₀ hTd']
  have hcoef : dotR coef p / (10 ^ 24 * 2 ^ 64) ≤ (L : ℝ) / (10 ^ 24 * 2 ^ 64 * 2 ^ 64) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hG : Gval M p ≤ (k : ℝ) / (10 ^ 12 * 2 ^ 148) + (L : ℝ) / (10 ^ 24 * 2 ^ 64 * 2 ^ 64) := by
    linarith
  have hpos : (0 : ℝ) < 10 ^ 24 * 2 ^ 64 * 2 ^ 64 * (10 ^ 12 * 2 ^ 148) := by positivity
  have hG' : Gval M p * Td ≤ ((k : ℝ) / (10 ^ 12 * 2 ^ 148) + (L : ℝ) / (10 ^ 24 * 2 ^ 64 * 2 ^ 64)) * Td :=
    mul_le_mul_of_nonneg_right hG hTd'.le
  have e : ((k : ℝ) / (10 ^ 12 * 2 ^ 148) + (L : ℝ) / (10 ^ 24 * 2 ^ 64 * 2 ^ 64)) * Td =
      (((k : ℝ) * (10 ^ 24 * 2 ^ 64) * 2 ^ 64 + L * (10 ^ 12 * 2 ^ 148)) * Td) /
        (10 ^ 24 * 2 ^ 64 * 2 ^ 64 * (10 ^ 12 * 2 ^ 148)) := by
    field_simp; try ring
  have e2 : (Tn : ℝ) = (Tn * (10 ^ 12 * 2 ^ 148) * (10 ^ 24 * 2 ^ 64) * 2 ^ 64) /
      (10 ^ 24 * 2 ^ 64 * 2 ^ 64 * (10 ^ 12 * 2 ^ 148)) := by
    field_simp; try ring
  rw [e] at hG'
  have : (((k : ℝ) * (10 ^ 24 * 2 ^ 64) * 2 ^ 64 + L * (10 ^ 12 * 2 ^ 148)) * Td) /
        (10 ^ 24 * 2 ^ 64 * 2 ^ 64 * (10 ^ 12 * 2 ^ 148)) < (Tn : ℝ) := by
    rw [e2]; exact div_lt_div_of_pos_right (by linarith) hpos
  linarith

end InfoTheory.HLL40

#print axioms InfoTheory.HLL40.checkBox_sound
