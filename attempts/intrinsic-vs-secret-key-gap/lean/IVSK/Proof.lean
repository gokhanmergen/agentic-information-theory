import InfoTheory.Problems.IntrinsicVsSecretKeyGap
import IVSK.Intrinsic
import IVSK.ZeroRate

/-!
# IVSK.Proof — bipartite classical bound information exists

The Pauwels–Gisin–Renner source (`kX = kY = 2`, `kZ = 3`) has `I(X; Y ↓ Z) > 0` and
`S(X; Y ‖ Z) = 0`, so `InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement` holds.
-/

namespace InfoTheory.Attempts.IVSK

theorem ivsk_statement : InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement :=
  ⟨2, 2, 3, ivskP, by norm_num, by norm_num, by norm_num, ivsk_intrinsicInfo_pos,
    ivsk_secretKeyCapacity_eq_zero⟩

end InfoTheory.Attempts.IVSK

#print axioms InfoTheory.Attempts.IVSK.ivsk_statement
