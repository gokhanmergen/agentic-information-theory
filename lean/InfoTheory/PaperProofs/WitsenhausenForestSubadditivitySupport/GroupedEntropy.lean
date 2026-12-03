import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.BlockIid
import InfoTheory.PaperProofs.WitsenhausenForestSubadditivitySupport.Perfect

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.GraphEntropySubadditivity
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

variable {V : Type*} [Fintype V] [Nonempty V]

private theorem iidProb_pull_groupedPrefix (P : ProbDist V) (q m r : ℕ)
    (U : Finset (Fin q → Fin m → V)) :
    iidProb P (q * m + r) (Finset.univ.filter (fun x => groupedPrefix q m r x ∈ U)) =
      iidProb (iidDist P m) q U := by
  classical
  have h := InfoTheory.Known.MarkovSource.sum_map_mul (groupedPrefix q m r)
    (iidDist P (q * m + r)) (fun y => if y ∈ U then 1 else 0)
  rw [iidDist_map_groupedPrefix] at h
  calc
    _ = ∑ y : Fin q → Fin m → V, if y ∈ U then ∏ i, ∏ j, P.pmf (y i j) else 0 := by
      simpa only [iidProb, iidDist, Finset.sum_filter, mul_ite, mul_one, mul_zero] using h.symm
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [iidProb, iidDist]

private def terminalLetters (q m r : ℕ) (x : Fin (q * m + r) → V) : Fin r → V :=
  fun i => x (Fin.natAdd (q * m) i)

/-- Color the complete blocks by an OR-power code, and transmit the
remaining fewer than one block of letters without compression. -/
private theorem padded_powBlock_le (G : SimpleGraph V) (P : ProbDist V)
    {ε : ℝ} (hε : 0 < ε) {q m r : ℕ} (hq : 0 < q) (hm : 0 < m) :
    powBlock (strongPower G) P ε (q * m + r) ≤
      ((q : ℝ) * powBlock (orPower (strongPower G m)) (iidDist P m) ε q +
        (r : ℝ) * log2 (Fintype.card V)) / ((q * m + r : ℕ) : ℝ) := by
  classical
  let n := q * m + r
  let rate := powBlock (strongPower G) P ε n
  let L := log2 (Fintype.card V : ℝ)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (Nat.mul_pos hq hm) (Nat.le_add_right _ _))
  have hbase : ((n : ℝ) * rate - (r : ℝ) * L) / (q : ℝ) ≤
      powBlock (orPower (strongPower G m)) (iidDist P m) ε q := by
    apply le_powBlock _ _ hε
    intro U cₙ c hU hc₀ hc
    let U' : Finset (Fin n → V) := Finset.univ.filter (fun x => groupedPrefix q m r x ∈ U)
    let colors := Fin cₙ × (Fin r → V)
    let enc (x : Fin n → V) := Fintype.equivFin colors
      (c (groupedPrefix q m r x), terminalLetters q m r x)
    have hpos : 0 < Fintype.card colors := by
      letI : Nonempty (Fin cₙ) := ⟨⟨0, hc₀⟩⟩
      exact Fintype.card_pos
    have hr := powBlock_le (strongPower G) P (ε := ε) U' enc
      (by simpa only [U', n, iidProb_pull_groupedPrefix] using hU) hpos (by
        intro x hx y hy hxy hcol
        have hp := (Fintype.equivFin colors).injective hcol
        have htail := congrArg Prod.snd hp
        have hhead : groupedPrefix q m r x ≠ groupedPrefix q m r y := by
          intro heq
          apply hxy.1
          funext k
          refine Fin.addCases (fun i => ?_) (fun i => ?_) k
          · let z := finProdFinEquiv.symm i
            have hh := congrFun (congrFun heq z.1) z.2
            change x ((finProdFinEquiv z).castAdd r) = y ((finProdFinEquiv z).castAdd r) at hh
            rw [show finProdFinEquiv z = i from finProdFinEquiv.apply_symm_apply i] at hh
            exact hh
          · exact congrFun htail i
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hhead
        exact hc _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2
          ⟨j, hj, fun i => hxy.2 ((finProdFinEquiv (j, i)).castAdd r)⟩
          (congrArg Prod.fst hp))
    have hlog : log2 (Fintype.card colors : ℝ) =
        (q : ℝ) * (log2 (cₙ : ℝ) / (q : ℝ)) + (r : ℝ) * L := by
      have hcR : (cₙ : ℝ) ≠ 0 := by exact_mod_cast hc₀.ne'
      have hV : (Fintype.card V : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (Fintype.card_pos (α := V)))
      dsimp [colors, L]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow]
      unfold log2
      rw [Real.log_mul hcR (pow_ne_zero _ hV), Real.log_pow, add_div, mul_div_cancel₀ _ hqR.ne', mul_div_assoc]
    change rate ≤ log2 (Fintype.card colors : ℝ) / (n : ℝ) at hr
    have hh := (le_div_iff₀ hnR).mp hr
    rw [hlog] at hh
    apply (div_le_iff₀ hqR).mpr
    linarith
  have h := (div_le_iff₀ hqR).mp hbase
  apply (le_div_iff₀ hnR).mpr
  linarith

/-- Upper half of the regularization lemma, in the operational form.
The conversion to single-letter graph entropy uses Körner's coding theorem. -/
theorem coEntropy_le_grouped_operational (G : SimpleGraph V) (P : ProbDist V)
    {m : ℕ} (hm : 0 < m) :
    complementaryGraphEntropy G P ≤
      kornerOpEntropy (strongPower G m) (iidDist P m) / (m : ℝ) := by
  rw [complementaryGraphEntropy_eq_powEntropy]
  refine csSup_le ⟨_, 1 / 2, by norm_num, by norm_num, rfl⟩ ?_
  rintro s ⟨ε, hε₀, hε₁, rfl⟩
  let H := kornerOpEntropy (strongPower G m) (iidDist P m)
  let L := log2 (Fintype.card V : ℝ)
  have hH : 0 ≤ H := kornerOp_nonneg _ _
  have hL : 0 ≤ L := by
    unfold L log2
    have hV : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := V)))
    exact div_nonneg (Real.log_nonneg hV) (Real.log_pos one_lt_two).le
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let A := H / (m : ℝ) + δ / 2
  have hA : 0 ≤ A := add_nonneg (div_nonneg hH hmR.le) (by positivity)
  let rate := powBlock (orPower (strongPower G m)) (iidDist P m) ε
  have hh : tailLimsup rate ≤ H :=
    powLimsup_le_powEntropy (orPower (strongPower G m)) (iidDist P m) hε₀ hε₁
  have hδ' : 0 < δ / 2 := by positivity
  have ht : tailLimsup rate < H + (m : ℝ) * (δ / 2) :=
    hh.trans_lt (lt_add_of_pos_right _ (mul_pos hmR hδ'))
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt
    (show {s : ℝ | ∃ N : ℕ, s = tailSup rate N}.Nonempty from ⟨_, 0, rfl⟩) ht
  obtain ⟨N', hN'⟩ := exists_nat_gt ((m : ℝ) * L / (δ / 2))
  let K := max (m * (N + 1)) N'
  have hbound (n : ℕ) (hKn : K ≤ n) (hn : 0 < n) :
      powBlock (strongPower G) P ε n ≤ H / (m : ℝ) + δ := by
    let q := n / m
    let r := n % m
    have hdecomp : q * m + r = n := by
      simpa [q, r, Nat.mul_comm] using Nat.div_add_mod n m
    have hq : N + 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr <|
      by simpa only [Nat.mul_comm] using (le_max_left (m * (N + 1)) N').trans hKn
    have hq₀ : 0 < q := (Nat.succ_pos N).trans_le hq
    have hR : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt n hm).le
    have hlen : (q : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show q * m ≤ n by omega)
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hNn : (N' : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right (m * (N + 1)) N').trans hKn
    have hloss : (r : ℝ) * L ≤ (n : ℝ) * (δ / 2) :=
      (mul_le_mul_of_nonneg_right hR hL).trans
        (by exact (div_lt_iff₀ hδ').mp (hN'.trans_le hNn) |>.le)
    have hqRate : rate q ≤ H + (m : ℝ) * (δ / 2) :=
      (le_tailSup (a := rate) (B := log2 (Fintype.card (Fin m → V) : ℝ))
        (fun _ h => powBlock_le_log2_card _ _ hε₀ h)
        ((Nat.le_succ N).trans hq) hq₀).trans hN.le
    have hb := padded_powBlock_le (r := r) G P hε₀ hq₀ hm
    rw [hdecomp] at hb
    change powBlock (strongPower G) P ε n ≤
      ((q : ℝ) * rate q + (r : ℝ) * L) / (n : ℝ) at hb
    have hscale : H + (m : ℝ) * (δ / 2) = (m : ℝ) * A := by
      dsimp [A]
      rw [mul_add, mul_div_cancel₀ _ hmR.ne']
    have hmain := (mul_le_mul_of_nonneg_left hqRate (Nat.cast_nonneg q)).trans
      (show (q : ℝ) * (H + (m : ℝ) * (δ / 2)) ≤ (n : ℝ) * A by
        rw [hscale, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hlen hA)
    refine hb.trans ((div_le_iff₀ hnR).mpr ?_)
    dsimp [A] at hmain
    linarith
  refine (tailLimsup_le_tailSup (fun n _ => powBlock_nonneg _ _ _ n)
    (fun _ h => powBlock_le_log2_card _ _ hε₀ h) K).trans ?_
  exact csSup_le (tail_nonempty _ K) (by rintro s ⟨n, hnK, hn, rfl⟩; exact hbound n hnK hn)

/-- Upper bound in Lemma 1 at any positive block length, with the exact
single-letter graph entropy of the strong block power. -/
theorem coEntropy_le_grouped_korner [DecidableEq V] (G : SimpleGraph V) (P : ProbDist V)
    {m : ℕ} (hm : 0 < m) (coding : KornerCoding (Fin m → V)) :
    complementaryGraphEntropy G P ≤
      kornerGraphEntropy (strongPower G m) (iidDist P m) / (m : ℝ) :=
  (coEntropy_le_grouped_operational G P hm).trans_eq
    (congrArg (fun h : ℝ => h / (m : ℝ)) (coding _ _))

end InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
