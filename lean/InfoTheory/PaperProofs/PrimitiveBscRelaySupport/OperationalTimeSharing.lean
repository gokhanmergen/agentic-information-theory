import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.RareEventLimits
import InfoTheory.PaperProofs.PrimitiveBscRelaySupport.DestinationCut

/-! Operational time sharing by concatenating physical code blocks. -/

open InfoTheory InfoTheory.Bridge Filter
open InfoTheory.Problems.PrimitiveRelayChannelBsc
open InfoTheory.Known.Certificates.PrimitiveRelayChannelBsc
open InfoTheory.Solutions.PrimitiveRelayChannelBscSupport (exists_inj_avg_le)
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.PrimitiveBscRelay

section Concatenation

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private theorem primitive_power_append (W : DMC X (Y × Z)) {n m : ℕ}
    (x : Fin n → X) (x' : Fin m → X) (y : Fin n → Y × Z) (y' : Fin m → Y × Z) :
    (W.power (n+m)).trans (Fin.append x x') (Fin.append y y') =
      (W.power n).trans x y * (W.power m).trans x' y' := by
  change (∏ i : Fin (n+m), W.trans (Fin.append x x' i) (Fin.append y y' i)) =
    (∏ i : Fin n, W.trans (x i) (y i))*(∏ i : Fin m, W.trans (x' i) (y' i))
  rw [Fin.prod_univ_add]
  simp

/-- Concatenation adds average errors and multiplies both alphabet sizes. -/
theorem primitive_concat_code (W : DMC X (Y × Z)) {n m A B K L : ℕ}
    (hA : 0 < A) (hB : 0 < B)
    (enc₁ : Fin A → Fin n → X) (enc₂ : Fin B → Fin m → X)
    (r₁ : (Fin n → Z) → Fin K) (r₂ : (Fin m → Z) → Fin L)
    (d₁ : (Fin n → Y) → Fin K → Fin A) (d₂ : (Fin m → Y) → Fin L → Fin B) :
    ∃ (enc : Fin (A*B) → Fin (n+m) → X) (r : (Fin (n+m) → Z) → Fin (K*L))
      (d : (Fin (n+m) → Y) → Fin (K*L) → Fin (A*B)),
      (1/((A*B:ℕ):ℝ))*∑ i, primitiveMessageError W enc r d i ≤
        (1/(A:ℝ))*∑ i, primitiveMessageError W enc₁ r₁ d₁ i +
        (1/(B:ℝ))*∑ i, primitiveMessageError W enc₂ r₂ d₂ i := by
  classical
  let e : Fin A × Fin B ≃ Fin (A*B) := finProdFinEquiv
  let k : Fin K × Fin L ≃ Fin (K*L) := finProdFinEquiv
  let enc (i : Fin (A*B)) := Fin.append (enc₁ (e.symm i).1) (enc₂ (e.symm i).2)
  let r (z : Fin (n+m) → Z) :=
    k (r₁ (fun i => z (Fin.castAdd m i)),r₂ (fun i => z (Fin.natAdd n i)))
  let d (y : Fin (n+m) → Y) (b : Fin (K*L)) :=
    e (d₁ (fun i => y (Fin.castAdd m i)) (k.symm b).1,
      d₂ (fun i => y (Fin.natAdd n i)) (k.symm b).2)
  refine ⟨enc,r,d,?_⟩
  have hbound (ij : Fin A × Fin B) :
      primitiveMessageError W enc r d (e ij) ≤
        primitiveMessageError W enc₁ r₁ d₁ ij.1 +
        primitiveMessageError W enc₂ r₂ d₂ ij.2 := by
    let W₁ := W.power n
    let W₂ := W.power m
    let f₁ (y : Fin n → Y × Z) : Prop :=
      d₁ (fun i => (y i).1) (r₁ (fun i => (y i).2)) ≠ ij.1
    let f₂ (y : Fin m → Y × Z) : Prop :=
      d₂ (fun i => (y i).1) (r₂ (fun i => (y i).2)) ≠ ij.2
    let e₁ (y : Fin n → Y × Z) := if f₁ y then W₁.trans (enc₁ ij.1) y else 0
    let e₂ (y : Fin m → Y × Z) := if f₂ y then W₂.trans (enc₂ ij.2) y else 0
    unfold primitiveMessageError
    rw [← (Fin.appendEquiv (α := Y × Z) n m).sum_comp, Fintype.sum_prod_type]
    have hb (y : Fin n → Y × Z) (y' : Fin m → Y × Z) :
        d (fun i => (Fin.append y y' i).1) (r (fun i => (Fin.append y y' i).2)) ≠ e ij ↔
          f₁ y ∨ f₂ y' := by
      simp [d,r,f₁,f₂,Prod.ext_iff]
      tauto
    have hsum : (∑ y : Fin n → Y × Z, ∑ y' : Fin m → Y × Z,
        (e₁ y * W₂.trans (enc₂ ij.2) y' + W₁.trans (enc₁ ij.1) y * e₂ y')) =
        (∑ y, e₁ y)+(∑ y', e₂ y') := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        DMC.sum_one, mul_one, one_mul]
    apply le_trans ?_ (le_of_eq hsum)
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk]
    have henc : enc (e ij) = Fin.append (enc₁ ij.1) (enc₂ ij.2) := by simp [enc]
    simp only [henc, primitive_power_append, hb, W₁, W₂]
    have hn₁ := W₁.nonneg (enc₁ ij.1) y
    have hn₂ := W₂.nonneg (enc₂ ij.2) y'
    by_cases h₁ : f₁ y <;> by_cases h₂ : f₂ y' <;>
      simp [h₁,h₂,e₁,e₂,W₁,W₂] <;> nlinarith only [mul_nonneg hn₁ hn₂]
  rw [← e.sum_comp]
  have hs : (∑ i : Fin A × Fin B, primitiveMessageError W enc r d (e i)) ≤
      ∑ i : Fin A × Fin B, (primitiveMessageError W enc₁ r₁ d₁ i.1 +
        primitiveMessageError W enc₂ r₂ d₂ i.2) :=
    Finset.sum_le_sum fun i _ => hbound i
  have hsum :
      (∑ i : Fin A × Fin B, (primitiveMessageError W enc₁ r₁ d₁ i.1 +
        primitiveMessageError W enc₂ r₂ d₂ i.2)) =
      (B:ℝ)*(∑ i, primitiveMessageError W enc₁ r₁ d₁ i) +
        (A:ℝ)*(∑ i, primitiveMessageError W enc₂ r₂ d₂ i) := by
    rw [Finset.sum_add_distrib]
    have h₁ := Fintype.sum_prod_type (f := fun i : Fin A × Fin B =>
      primitiveMessageError W enc₁ r₁ d₁ i.1)
    have h₂ := Fintype.sum_prod_type_right (f := fun i : Fin A × Fin B =>
      primitiveMessageError W enc₂ r₂ d₂ i.2)
    rw [h₁,h₂]
    simp [← Finset.mul_sum, nsmul_eq_mul]
  rw [hsum] at hs
  have hAr : (0:ℝ) < A := Nat.cast_pos.mpr hA
  have hBr : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1:ℝ)/((A*B:ℕ):ℝ) by positivity)
  convert hm using 1
  rw [Nat.cast_mul]
  field_simp [hAr.ne',hBr.ne']

private theorem primitiveCodeSize_lower {n : ℕ} {R : ℝ} :
    (2:ℝ)^((n:ℝ)*R)/2 ≤ primitiveCodeSize n R := by
  let a := (2:ℝ)^((n:ℝ)*R)
  have hf := Nat.lt_floor_add_one a
  have hfloor : (⌊a⌋₊:ℝ) ≤ primitiveCodeSize n R := Nat.cast_le.mpr (le_max_right _ _)
  have hone : (1:ℝ) ≤ primitiveCodeSize n R := by
    exact_mod_cast (le_max_left 1 ⌊a⌋₊ : 1 ≤ primitiveCodeSize n R)
  change a/2 ≤ _
  by_cases h : a ≤ 2
  · linarith only [h,hone]
  · linarith only [h,hf,hfloor]

private theorem primitiveCodeSize_upper {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (primitiveCodeSize n R:ℝ) ≤ (2:ℝ)^((n:ℝ)*R) := by
  let a := (2:ℝ)^((n:ℝ)*R)
  have ha : 1 ≤ a := by
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)
  change ((max 1 ⌊a⌋₊ : ℕ):ℝ) ≤ a
  rw [Nat.cast_max]
  exact max_le (by simpa using ha) (Nat.floor_le (by linarith only [ha]))

private theorem primitiveCodeSize_zero (n : ℕ) : primitiveCodeSize n 0 = 1 := by
  simp [primitiveCodeSize]

private theorem primitive_restrict_code (W : DMC X (Y × Z)) {n M N K L : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) (hKL : L ≤ K) (hL : 0 < L)
    (enc : Fin N → Fin n → X) (relay : (Fin n → Z) → Fin L)
    (dec : (Fin n → Y) → Fin L → Fin N) :
    ∃ (enc' : Fin M → Fin n → X) (relay' : (Fin n → Z) → Fin K)
      (dec' : (Fin n → Y) → Fin K → Fin M),
      (1/(M:ℝ))*∑ m, primitiveMessageError W enc' relay' dec' m ≤
        (1/(N:ℝ))*∑ m, primitiveMessageError W enc relay dec m := by
  classical
  obtain ⟨g, hginj, havg⟩ := exists_inj_avg_le hM hMN (primitiveMessageError W enc relay dec)
  let j (i : Fin L) : Fin K := i.castLE hKL
  have hjinj : Function.Injective j := fun _ _ h => Fin.ext (congrArg (fun a : Fin K => a.val) h)
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let g' := Function.invFun g
  let j' := Function.invFun j
  have hg : Function.LeftInverse g' g := Function.leftInverse_invFun hginj
  have hj : Function.LeftInverse j' j := Function.leftInverse_invFun hjinj
  refine ⟨fun m => enc (g m),fun y => j (relay y),fun y a => g' (dec y (j' a)),?_⟩
  apply le_trans ?_ havg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun m _ => ?_
  unfold primitiveMessageError
  refine Finset.sum_le_sum fun y _ => ?_
  dsimp only
  by_cases hd : dec (fun i => (y i).1) (relay (fun i => (y i).2)) = g m
  · have hgood : g' (dec (fun i => (y i).1) (j' (j (relay (fun i => (y i).2))))) = m := by
      rw [hj (relay (fun i => (y i).2)), hd]
      exact hg m
    simp [hgood, hd]
  · rw [if_pos hd]
    split
    · exact le_rfl
    · exact (W.power n).nonneg _ _

set_option maxHeartbeats 900000 in
/-- Time sharing with the direct link preserves the exact hard pipe budget.
The active block is rounded down and the silent block uses a single relay
symbol. Only the message rate needs slack. -/
theorem primitiveAchievable_timeShare_zero (W : DMC X (Y × Z))
    {q R₁ R₂ S t : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (ht' : t < 1)
    (h₁ : IsPrimitiveAchievable W q R₁) (h₂ : IsPrimitiveAchievable W 0 R₂)
    (hS : 0 ≤ S) (hS' : S < t*R₁+(1-t)*R₂) :
    IsPrimitiveAchievable W (t*q) S := by
  classical
  refine ⟨hS, fun ε hε => ?_⟩
  obtain ⟨N₁,hN₁⟩ := h₁.2 (ε/2) (half_pos hε)
  obtain ⟨N₂,hN₂⟩ := h₂.2 (ε/2) (half_pos hε)
  let g := t*R₁+(1-t)*R₂-S
  have hg : 0 < g := sub_pos.mpr hS'
  let A := ⌈((N₁:ℝ)+1)/t⌉₊
  let B := ⌈(N₂:ℝ)/(1-t)⌉₊
  let G := ⌈(R₁+2)/g⌉₊
  refine ⟨max (max A B) G,fun n hn => ?_⟩
  dsimp only
  let n₁ := ⌊(n:ℝ)*t⌋₊
  let n₂ := n-n₁
  have hn₁ : n₁ ≤ n := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hsplit : n₁+n₂ = n := Nat.add_sub_cancel' hn₁
  have hf : (n₁:ℝ) ≤ (n:ℝ)*t := Nat.floor_le (by positivity)
  have hf' : (n:ℝ)*t-1 ≤ n₁ := by linarith [Nat.lt_floor_add_one ((n:ℝ)*t)]
  have hc₂ : (n₂:ℝ) = (n:ℝ)-n₁ := Nat.cast_sub hn₁
  have hAn : A ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hBn : B ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hGn : G ≤ n := (le_max_right _ _).trans hn
  have h₁Large : N₁ ≤ n₁ := by
    have h : ((N₁:ℝ)+1)/t ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hAn)
    exact_mod_cast (show (N₁:ℝ) ≤ n₁ by linarith [(div_le_iff₀ ht).mp h])
  have h₂Large : N₂ ≤ n₂ := by
    have h : (N₂:ℝ)/(1-t) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hBn)
    exact_mod_cast (show (N₂:ℝ) ≤ n₂ by linarith [(div_le_iff₀ (sub_pos.mpr ht')).mp h])
  obtain ⟨enc₁,r₁,d₁,he₁⟩ := hN₁ n₁ h₁Large
  obtain ⟨enc₂,r₂,d₂,he₂⟩ := hN₂ n₂ h₂Large
  let M₁ := primitiveCodeSize n₁ R₁
  let M₂ := primitiveCodeSize n₂ R₂
  let K₁ := primitiveCodeSize n₁ q
  let K₂ := primitiveCodeSize n₂ 0
  let M := primitiveCodeSize n S
  let K := primitiveCodeSize n (t*q)
  obtain ⟨enc,r,d,herr⟩ := primitive_concat_code W
    (primitiveCodeSize_pos n₁ R₁) (primitiveCodeSize_pos n₂ R₂) enc₁ enc₂ r₁ r₂ d₁ d₂
  have hSize : M ≤ M₁*M₂ := by
    have hgn : (R₁+2)/g ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hGn)
    have hsl := (div_le_iff₀ hg).mp hgn
    have hmul₁ := mul_le_mul_of_nonneg_right hf' h₁.1
    have hmul₂ := mul_le_mul_of_nonneg_right (show (n:ℝ)*(1-t) ≤ n₂ by linarith) h₂.1
    have he : (n:ℝ)*S ≤ (n₁:ℝ)*R₁+(n₂:ℝ)*R₂-2 := by
      dsimp only [g] at hsl
      linarith only [hsl,hmul₁,hmul₂]
    have hle : (M:ℝ) ≤ (M₁:ℝ)*(M₂:ℝ) := by
      calc
        _ ≤ (2:ℝ)^((n:ℝ)*S) := primitiveCodeSize_upper hS
        _ ≤ (2:ℝ)^((n₁:ℝ)*R₁+(n₂:ℝ)*R₂-2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) he
        _ = ((2:ℝ)^((n₁:ℝ)*R₁)/2)*((2:ℝ)^((n₂:ℝ)*R₂)/2) := by
          rw [Real.rpow_sub (by norm_num),Real.rpow_add (by norm_num)]
          norm_num
          ring
        _ ≤ _ := mul_le_mul primitiveCodeSize_lower primitiveCodeSize_lower (by positivity)
          (Nat.cast_nonneg _)
    exact_mod_cast hle
  have hPipe : K₁*K₂ ≤ K := by
    unfold K₁ K₂ K
    rw [primitiveCodeSize_zero, mul_one]
    exact max_le_max le_rfl (Nat.floor_le_floor
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have hq' := mul_le_mul_of_nonneg_right hf hq
        nlinarith only [hq'])))
  obtain ⟨enc',r',d',herr'⟩ := primitive_restrict_code W
    (primitiveCodeSize_pos _ _) hSize hPipe
    (Nat.mul_pos (primitiveCodeSize_pos _ _) (primitiveCodeSize_pos _ _)) enc r d
  have hex : ∃ (e : Fin M → Fin (n₁+n₂) → X)
      (r : (Fin (n₁+n₂) → Z) → Fin K) (d : (Fin (n₁+n₂) → Y) → Fin K → Fin M),
      (1/(M:ℝ))*∑ m, primitiveMessageError W e r d m ≤ ε := by
    exact ⟨enc',r',d',by linarith only [herr,herr',he₁,he₂]⟩
  rw [hsplit] at hex
  exact hex

end Concatenation

/-- Operational time sharing with the direct link on the symmetric BSC,
at the exact budget obtained by scaling the active fraction. -/
theorem primitiveBscRelayCapacity_zero_timeShare {p q t : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 ≤ q) (ht : 0 < t) (ht' : t < 1) :
    let C := primitiveBscRelayCapacity p p hp.le (by linarith) hp.le (by linarith)
    t*C q+(1-t)*C 0 ≤ C (t*q) := by
  let hp1 : p ≤ 1 := by linarith
  let C := primitiveBscRelayCapacity p p hp.le hp1 hp.le hp1
  let Ach r := IsPrimitiveBscAchievable p p hp.le hp1 hp.le hp1 r
  change t*C q+(1-t)*C 0 ≤ sSup {s | Ach (t*q) s}
  apply le_csSup_of_forall_Ico (isPrimitive_bddAbove hp.le hp1 hp.le hp1 _)
    (isPrimitive_zero hp.le hp1 hp.le hp1 _)
  intro S hS hS'
  let ε := (t*C q+(1-t)*C 0-S)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hS')
  have e₁ : C q-ε < sSup {s | Ach q s} := sub_lt_self _ hε
  have e₂ : C 0-ε < sSup {s | Ach 0 s} := sub_lt_self _ hε
  obtain ⟨R₁,h₁,hR₁⟩ := exists_lt_of_lt_csSup
    ⟨0,isPrimitive_zero hp.le hp1 hp.le hp1 q⟩ e₁
  obtain ⟨R₂,h₂,hR₂⟩ := exists_lt_of_lt_csSup
    ⟨0,isPrimitive_zero hp.le hp1 hp.le hp1 0⟩ e₂
  apply (primitiveAchievable_bsc_iff hp.le hp1 hp.le hp1).mp
  apply primitiveAchievable_timeShare_zero _ hq ht ht'
    ((primitiveAchievable_bsc_iff hp.le hp1 hp.le hp1).mpr h₁)
    ((primitiveAchievable_bsc_iff hp.le hp1 hp.le hp1).mpr h₂) hS
  have ha := mul_lt_mul_of_pos_left hR₁ ht
  have hb := mul_lt_mul_of_pos_left hR₂ (sub_pos.mpr ht')
  linarith only [ha,hb,hε,show ε = (t*C q+(1-t)*C 0-S)/2 by rfl]

end InfoTheory.PaperProofs.PrimitiveBscRelay
