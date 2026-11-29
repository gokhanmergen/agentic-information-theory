"""Concatenate the IVSK modules into lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean.

Usage: python3 -I mksol.py <this dir> <out.lean>
"""
import re
import sys

src, out = sys.argv[1], sys.argv[2]
mods = ["Basic", "Witness", "Intrinsic", "Convex", "LessNoisy", "Hybrid", "Rectangle", "ZeroRate"]
NS_OLD = "InfoTheory.Attempts.IVSK"
NS_NEW = "InfoTheory.Solutions.IntrinsicVsSecretKeyGap"

header = '''import InfoTheory.Problems.IntrinsicVsSecretKeyGap
import InfoTheory.Bridge
import InfoTheory.Known
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Bipartite classical bound information exists: a formal proof

`InfoTheory.Solutions.IntrinsicVsSecretKeyGap.proof` proves
`InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement`. The witness is the
Pauwels–Gisin–Renner source (arXiv:2607.25838v2), with `X, Y ∈ Fin 2` and `Z ∈ Fin 3`. Its
slices, in units of 1/36, are `M₀ = [[5,2],[2,0]]`, `M₁ = [[0,2],[2,5]]` and
`M_⊥ = [[5,4],[4,5]]`. For this source we prove `I(X; Y ↓ Z) ≥ 1/(5832 ln 2) > 0` and
`S(X; Y ‖ Z) = 0`.

The modules below were developed separately in
`attempts/intrinsic-vs-secret-key-gap/lean/IVSK/`.

1. **Basic.** The homogeneous column functional
   `colEnt v = Σ negPLogP (v a) − negPLogP (Σ v a)`. It satisfies
   `condEntropy P = Σ_b colEnt (P(·, b))`.
2. **Witness.** The source is a latent bit `L` with `P(L = 1 | x, y) = (x + y)/2`. Eve sees `L`
   through BEC(1/2). A virtual eavesdropper `J` sees `L` through BSC(1/5), and every slice of
   `P_{XYJ}` has rank one.
3. **Intrinsic.** For every channel `Z → Z̄`, `TV(Q, Q_{X|Z̄} Q_{Y|Z̄} Q_{Z̄}) ≥ 1/108`
   (2×2 slice identity). Pinsker then gives `I(X; Y | Z̄) ≥ 1/(5832 ln 2)`.
4. **Convex.** `h(1/5 + 3q/5) − ½ h(q)` is convex. So BEC(1/2) is less noisy than BSC(1/5),
   in column form.
5. **LessNoisy.** The single-letter comparison `H(U | Z) ≤ H(U | J)`, for unnormalized
   `P_{U,XY}`.
6. **Hybrid.** Tensorization by replacing `Zᵢ` with `Jᵢ` one coordinate at a time:
   `H(K | Zⁿ, T) ≤ H(K | Jⁿ, T)`.
7. **Rectangle.** Each public-discussion transcript event is a rectangle `A(x, r_A) ∧ B(y, r_B)`.
8. **ZeroRate.** Under `J`, the joint law of `(K_A, K_B)` given `(Jⁿ, T)` is a product. So
   `H(K_A | Jⁿ, T) = H(K_A | K_B, Jⁿ, T) ≤ H(K_A | K_B) ≤ 1 + ε log₂ kK` (Fano). With the
   secrecy condition this gives `log₂ kK ≤ nε + 1 + ε log₂ kK`, hence every achievable rate is
   `0`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

'''

body = []
for m in mods:
    text = open(f"{src}/IVSK/{m}.lean").read()
    lines = [l for l in text.splitlines() if not l.startswith("import ")]
    text = "\n".join(lines)
    text = text.replace(NS_OLD, NS_NEW)
    # drop the leading module docstring (keep one-line provenance comment)
    text = re.sub(r"^\s*/-!.*?-/\s*", "", text, count=1, flags=re.S)
    text = text.replace("open scoped BigOperators\n", "")
    body.append(f"/-! ## Module `{m}` -/\n\n" + text.strip() + "\n")

footer = f'''
namespace {NS_NEW}

/-- **Bipartite classical bound information exists**: the PGR source has
    `I(X; Y ↓ Z) > 0` and `S(X; Y ‖ Z) = 0`. -/
theorem proof : InfoTheory.Problems.IntrinsicVsSecretKeyGap.Statement :=
  ⟨2, 2, 3, ivskP, by norm_num, by norm_num, by norm_num, ivsk_intrinsicInfo_pos,
    ivsk_secretKeyCapacity_eq_zero⟩

end {NS_NEW}
'''

with open(out, "w") as f:
    f.write(header + "\n".join(body) + footer)
print("wrote", out)
