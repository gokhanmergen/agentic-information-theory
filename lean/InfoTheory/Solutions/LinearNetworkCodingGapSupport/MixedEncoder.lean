import InfoTheory.Solutions.LinearNetworkCodingGapSupport.Bottleneck

/-! Realization of mixed-characteristic broadcasts on the frozen index bottleneck. -/

namespace InfoTheory.Solutions.LinearNetworkCodingGapSupport

open InfoTheory.Problems.LinearNetworkCodingGap

def DecodesOn {I A B : Type*} (side : I → I → Bool) (encode : (I → A) → B) : Prop :=
  ∀ i x y, encode x = encode y → (∀ j, side i j = true → x j = y j) → x i = y i

def sideSum {I J : Type*} (left : I → I → Bool) (right : J → J → Bool) :
    I ⊕ J → I ⊕ J → Bool
  | .inl i, .inl j => left i j
  | .inr i, .inr j => right i j
  | _, _ => false

def mixedSide {I J : Type*} {n : ℕ} (index : Fin n ≃ I ⊕ J)
    (left : I → I → Bool) (right : J → J → Bool) (i j : Fin n) : Bool :=
  sideSum left right (index i) (index j)

private def extendLeft {I J F A : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    {n : ℕ} (index : Fin n ≃ I ⊕ J) : (I → A) →ₗ[F] (Fin n → A) where
  toFun x j := (index j).elim x (fun _ => 0)
  map_add' x y := by
    funext j
    cases h : index j <;> simp [h]
  map_smul' c x := by
    funext j
    cases h : index j <;> simp [h]

private theorem extendLeft_apply_inl {I J F A : Type*}
    [Semiring F] [AddCommMonoid A] [Module F A] {n : ℕ} (index : Fin n ≃ I ⊕ J)
    (x : I → A) (i : I) :
    (extendLeft (F := F) index x) (index.symm (Sum.inl i)) = x i := by
  change (index (index.symm (Sum.inl i))).elim x (fun _ => 0) = x i
  simp

theorem mixed_linear_restrict_left {I J F : Type*} [Field F] {n k t : ℕ}
    (index : Fin n ≃ I ⊕ J) (left : I → I → Bool) (right : J → J → Bool)
    (e : (Fin n → Fin k → F) →ₗ[F] (Fin t → F)) (he : Decodes (mixedSide index left right) e) :
    ∃ e' : (I → Fin k → F) →ₗ[F] (Fin t → F), DecodesOn left e' := by
  refine ⟨e.comp (extendLeft index), ?_⟩
  intro i x y heq hknown
  suffices h : (extendLeft (F := F) index x) (index.symm (Sum.inl i)) =
      (extendLeft (F := F) index y) (index.symm (Sum.inl i)) by
    simpa only [extendLeft_apply_inl] using h
  apply he (index.symm (Sum.inl i)) (extendLeft index x) (extendLeft index y) heq
  intro j hj
  change (index j).elim x (fun _ => 0) = (index j).elim y (fun _ => 0)
  cases h : index j with
  | inl j' =>
    apply hknown j'
    simpa only [mixedSide, Equiv.apply_symm_apply, h, sideSum] using hj
  | inr j' => rfl

theorem mixed_linear_restrict_right {I J F : Type*} [Field F] {n k t : ℕ}
    (index : Fin n ≃ I ⊕ J) (left : I → I → Bool) (right : J → J → Bool)
    (e : (Fin n → Fin k → F) →ₗ[F] (Fin t → F)) (he : Decodes (mixedSide index left right) e) :
    ∃ e' : (J → Fin k → F) →ₗ[F] (Fin t → F), DecodesOn right e' := by
  have hswap : mixedSide (index.trans (Equiv.sumComm I J)) right left =
      mixedSide index left right := by
    funext i j
    change sideSum right left ((Equiv.sumComm I J) (index i))
      ((Equiv.sumComm I J) (index j)) = sideSum left right (index i) (index j)
    cases index i <;> cases index j <;> rfl
  exact mixed_linear_restrict_left (index.trans (Equiv.sumComm I J)) right left e
    (hswap.symm ▸ he)

private theorem reindex_decodes {I J A B : Type*} (index : I ≃ J)
    (side : J → J → Bool) {encode : (J → A) → B} (hdecode : DecodesOn side encode) :
    DecodesOn (fun i j => side (index i) (index j)) (fun x => encode (x ∘ index.symm)) := by
  intro i x y hcode hside
  have h := hdecode (index i) (x ∘ index.symm) (y ∘ index.symm) hcode
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  apply h
  intro j hj
  apply hside (index.symm j)
  simpa only [Equiv.apply_symm_apply] using hj

theorem mixed_linear_capacity_upper {I J : Type*} {n : ℕ}
    (index : Fin n ≃ I ⊕ J) (left : I → I → Bool) (right : J → J → Bool) {R : ℝ}
    (hbound : ∀ (F : Type) [Field F] [Fintype F] (t k : ℕ), 0 < t →
      (∀ e : (I → Fin k → F) →ₗ[F] (Fin t → F),
        DecodesOn left e → (k : ℝ) / (t : ℝ) ≤ R) ∨
      (∀ e : (J → Fin k → F) →ₗ[F] (Fin t → F),
        DecodesOn right e → (k : ℝ) / (t : ℝ) ≤ R)) :
    dagLinearCapacity (bottleneck (mixedSide index left right)) ≤ R := by
  apply linear_capacity_upper
  intro F _ _ t k ht e he
  rcases hbound F t k ht with h | h
  · obtain ⟨e', he'⟩ := mixed_linear_restrict_left index left right e he
    exact h e' he'
  · obtain ⟨e', he'⟩ := mixed_linear_restrict_right index left right e he
    exact h e' he'

private theorem sum_decodes {I J A B C : Type*} (left : I → I → Bool) (right : J → J → Bool)
    {e : (I → A) → B} {f : (J → A) → C} (he : DecodesOn left e) (hf : DecodesOn right f) :
    DecodesOn (sideSum left right) (fun x => (e (x ∘ Sum.inl), f (x ∘ Sum.inr))) := by
  intro i x y hcode hside
  cases i with
  | inl i =>
    apply he i (x ∘ Sum.inl) (y ∘ Sum.inl) (congrArg Prod.fst hcode)
    intro j hj
    exact hside (Sum.inl j) hj
  | inr i =>
    apply hf i (x ∘ Sum.inr) (y ∘ Sum.inr) (congrArg Prod.snd hcode)
    intro j hj
    exact hside (Sum.inr j) hj

private theorem injective_input_decodes {I A B C : Type*} (side : I → I → Bool)
    {e : (I → A) → B} (he : DecodesOn side e) (embed : C → A)
    (hinj : Function.Injective embed) : DecodesOn side (fun x => e (embed ∘ x)) := by
  intro i x y hcode hside
  apply hinj
  exact he i (embed ∘ x) (embed ∘ y) hcode (fun j hj => congrArg embed (hside j hj))

private theorem injective_output_decodes {I A B C : Type*} (side : I → I → Bool)
    {e : (I → A) → B} (he : DecodesOn side e) (embed : B → C)
    (hinj : Function.Injective embed) : DecodesOn side (embed ∘ e) := by
  intro i x y hcode hside
  exact he i x y (hinj hcode) hside

open scoped BigOperators

private noncomputable def featureEncode {I F : Type*} [Fintype I] [CommRing F] {r : ℕ}
    (v : Fin r → I → F) (x : I → F) (l : Fin r) : F :=
  ∑ j, v l j * x j

private theorem feature_decodes {I F : Type*} [Fintype I] [CommRing F] {r : ℕ}
    (side : I → I → Bool) (u : I → Fin r → F) (v : Fin r → I → F)
    (hdiag : ∀ i, ∑ l, u i l * v l i = 1)
    (hzero : ∀ i j, i ≠ j → side i j = false → ∑ l, u i l * v l j = 0) :
    DecodesOn side (featureEncode v) := by
  classical
  intro i x y hcode hside
  have forecast (z : I → F) :
      (∑ l, u i l * featureEncode v z l) =
        z i + ∑ j ∈ Finset.univ.erase i, (∑ l, u i l * v l j) * z j := by
    simp_rw [featureEncode, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, one_mul]
  have h := congrArg (fun w : Fin r → F => ∑ l, u i l * w l) hcode
  change (∑ l, u i l * featureEncode v x l) = ∑ l, u i l * featureEncode v y l at h
  rw [forecast x, forecast y] at h
  have heq : (∑ j ∈ Finset.univ.erase i, (∑ l, u i l * v l j) * x j) =
      ∑ j ∈ Finset.univ.erase i, (∑ l, u i l * v l j) * y j := by
    apply Finset.sum_congr rfl
    intro j hj
    cases hbit : side i j with
    | true => rw [hside j hbit]
    | false => simp [hzero i j (Finset.ne_of_mem_erase hj).symm hbit]
  rw [heq] at h
  exact add_right_cancel h

private def bitToZMod (q : ℕ) (x : Fin 2) : ZMod q := (x.val : ZMod q)

private theorem bitToZMod_injective {q : ℕ} (hq : 2 ≤ q) :
    Function.Injective (bitToZMod q) := by
  intro x y h
  have hv := congrArg ZMod.val h
  change ((x.val : ℕ) : ZMod q).val = ((y.val : ℕ) : ZMod q).val at hv
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (x.isLt.trans_le hq),
    Nat.mod_eq_of_lt (y.isLt.trans_le hq)] at hv
  exact Fin.ext hv

private theorem mixed_card_le {r s : ℕ} :
    Fintype.card ((Fin r → ZMod 2) × (Fin s → ZMod 3)) ≤ 2 ^ (r + 2 * s) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ZMod.card, ZMod.card, pow_add, pow_mul]
  gcongr
  norm_num

theorem mixed_binary_encoder {I J : Type*} [Fintype I] [Fintype J] {n r s : ℕ}
    (index : Fin n ≃ I ⊕ J) (left : I → I → Bool) (right : J → J → Bool)
    (u₂ : I → Fin r → ZMod 2) (v₂ : Fin r → I → ZMod 2)
    (u₃ : J → Fin s → ZMod 3) (v₃ : Fin s → J → ZMod 3)
    (hd₂ : ∀ i, ∑ l, u₂ i l * v₂ l i = 1)
    (hz₂ : ∀ i j, i ≠ j → left i j = false → ∑ l, u₂ i l * v₂ l j = 0)
    (hd₃ : ∀ i, ∑ l, u₃ i l * v₃ l i = 1)
    (hz₃ : ∀ i j, i ≠ j → right i j = false → ∑ l, u₃ i l * v₃ l j = 0) :
    ∃ e : (Fin n → Fin 2) → Fin (2 ^ (r + 2 * s)), Decodes (mixedSide index left right) e := by
  classical
  have h₂ := injective_input_decodes left (feature_decodes left u₂ v₂ hd₂ hz₂)
    (bitToZMod 2) (bitToZMod_injective (by decide : 2 ≤ 2))
  have h₃ := injective_input_decodes right (feature_decodes right u₃ v₃ hd₃ hz₃)
    (bitToZMod 3) (bitToZMod_injective (by decide : 2 ≤ 3))
  let emb : ((Fin r → ZMod 2) × (Fin s → ZMod 3)) → Fin (2 ^ (r + 2 * s)) :=
    (Fin.castLE mixed_card_le) ∘ Fintype.equivFin _
  have hemb : Function.Injective emb := by
    apply Function.Injective.comp _ (Fintype.equivFin _).injective
    intro a b h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  exact ⟨_, injective_output_decodes (mixedSide index left right)
    (reindex_decodes index (sideSum left right) (sum_decodes left right h₂ h₃)) emb hemb⟩

theorem mixed_nonlinear_capacity_lower {I J : Type*} [Fintype I] [Fintype J] {n r s : ℕ}
    (index : Fin n ≃ I ⊕ J) (i : Fin n) (left : I → I → Bool) (right : J → J → Bool)
    (u₂ : I → Fin r → ZMod 2) (v₂ : Fin r → I → ZMod 2)
    (u₃ : J → Fin s → ZMod 3) (v₃ : Fin s → J → ZMod 3)
    (hd₂ : ∀ i, ∑ l, u₂ i l * v₂ l i = 1)
    (hz₂ : ∀ i j, i ≠ j → left i j = false → ∑ l, u₂ i l * v₂ l j = 0)
    (hd₃ : ∀ i, ∑ l, u₃ i l * v₃ l i = 1)
    (hz₃ : ∀ i j, i ≠ j → right i j = false → ∑ l, u₃ i l * v₃ l j = 0)
    (ht : 0 < r + 2 * s) :
    1 / ((r + 2 * s : ℕ) : ℝ) ≤
      dagNonlinearCapacity (bottleneck (mixedSide index left right)) := by
  obtain ⟨e, he⟩ := mixed_binary_encoder index left right u₂ v₂ u₃ v₃ hd₂ hz₂ hd₃ hz₃
  have hm : 2 ≤ 2 ^ (r + 2 * s) := by
    calc
      2 = (2 : ℕ) ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ht
  apply nonlinear_capacity_lower _ i hm e he (by positivity) ht (by decide)
  have htR : 0 < ((r + 2 * s : ℕ) : ℝ) := by exact_mod_cast ht
  have hprod : ((r + 2 * s : ℕ) : ℝ) * (1 / ((r + 2 * s : ℕ) : ℝ)) = 1 := by
    field_simp
  rw [hprod, Real.rpow_one]
  norm_num

#print axioms mixed_nonlinear_capacity_lower
#print axioms mixed_linear_restrict_left
#print axioms mixed_linear_restrict_right
#print axioms mixed_linear_capacity_upper

end InfoTheory.Solutions.LinearNetworkCodingGapSupport
