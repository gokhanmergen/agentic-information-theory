import InfoTheory.Known.Certificates.CodedCachingExactTradeoff
import Mathlib.Data.Sym.Card

/-! The Maddah-Ali–Niesen pairwise XOR scheme, with one bit per subfile. -/

namespace InfoTheory.PaperProofs.CodedCachingAnalyticT1

open InfoTheory.Known.Certificates.CodedCachingExactTradeoff
open InfoTheory.Problems.CodedCachingExactTradeoff

private abbrev Files (N K : ℕ) := Fin N → Fin K → Bool

private abbrev UserPair (K : ℕ) := { p : Sym2 (Fin K) // ¬ p.IsDiag }

private def pair {K : ℕ} (i j : Fin K) (h : i ≠ j) : UserPair K :=
  ⟨Sym2.mk i j, by simpa using h⟩

private def pairXor {N K : ℕ} (d : Fin K → Fin N) (W : Files N K) :
    Sym2 (Fin K) → Bool :=
  Sym2.lift ⟨fun i j => Bool.xor (W (d i) j) (W (d j) i), fun i j => Bool.xor_comm (W (d i) j) (W (d j) i)⟩

private theorem pairXor_pair {N K : ℕ} (d : Fin K → Fin N) (W : Files N K)
    (i j : Fin K) (h : i ≠ j) : pairXor d W (pair i j h).1 = (Bool.xor (W (d i) j) (W (d j) i)) := rfl

theorem man_achievable (N K : ℕ) (hK : 0 < K) :
    IsCodedCachingAchievable N K ((N : ℝ) / K) (((K : ℝ) - 1) / 2) := by
  let C := Fin N → Bool
  let B := UserPair K → Bool
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine achievable_of_scheme (by positivity) (by linarith) K hK C B ?_ ?_
    (fun i W n => W n i) (fun d W p => pairXor d W p.1)
    (fun i d c b j => if h : i = j then c (d i) else Bool.xor (b (pair i j h)) (c (d j))) ?_
  · simp [C, log2_two_pow, show (K : ℝ) ≠ 0 by positivity]
  · simp only [B, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      log2_two_pow, Sym2.card_subtype_not_diag, Fintype.card_fin]
    by_cases ht : 2 ≤ K
    · have he : 2 * K.choose 2 = K * (K-1) := by
        rw [Nat.choose_two_right]
        have h_even : 2 ∣ K * (K-1) := by
          rcases Nat.even_or_odd K with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
          · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
        exact Nat.mul_div_cancel' h_even
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) he
      push_cast [Nat.cast_sub (show 1 ≤ K by omega)] at hcast
      nlinarith
    · have : K = 1 := by omega
      subst K
      norm_num
  · intro d W i
    funext j
    split
    · rename_i h
      rw [← h]
    · dsimp only
      rw [pairXor_pair]
      cases W (d i) j <;> cases W (d j) i <;> rfl

end InfoTheory.PaperProofs.CodedCachingAnalyticT1
