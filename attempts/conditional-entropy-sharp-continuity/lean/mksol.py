import sys
src = sys.argv[1]; out = sys.argv[2]
mods = ["Basic", "Bipartite", "Main", "Regularize", "Final", "JointConvexity", "Twirl"]
header = '''import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.Matrix.Order
import InfoTheory.Problems.ConditionalEntropySharpContinuity

/-!
# Sharp continuity of quantum conditional entropy: a formal proof

`InfoTheory.Solutions.ConditionalEntropySharpContinuity.proof` proves
`InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement`: for `d_A ≥ 2`, `d_B ≥ 1`
and density matrices `ρ, σ` on `ℂ^{d_A} ⊗ ℂ^{d_B}` with `ε = ½‖ρ - σ‖₁ ≤ 1 - 1/d_A²`,

  `|S(A|B)_ρ - S(A|B)_σ| ≤ ε log₂(d_A² - 1) + h(ε)`.

This formalizes the proof of Theorem 1.1 of M. Berta, P. Costa Rico, G. Kossmann, L. Lami,
J. A. Zeiss, *Sharp continuity of quantum conditional entropy*, arXiv:2607.24687v2 (2026).
It also proves the one external ingredient that proof uses: the data-processing inequality
for the Umegaki relative entropy under the partial trace.

Structure (each part was developed as a separate module in
`attempts/conditional-entropy-sharp-continuity/lean/CESC/`):

1. **Basic**: matrix log, entropy, relative entropy and trace norm via the CFC;
   `Tr f(X) = ∑ f(λᵢ)`; `Tr(AB) ≥ 0` for `A, B ≥ 0`; the Jordan-decomposition bound
   `Re Tr(ΔG) ≤ ½‖Δ‖₁ (c₂ - c₁)`; entropy along `(1-s)X + cs·1`.
2. **Bipartite**: partial trace `ptA`, `lift = 1 ⊗ ·`, `Tr(X(1⊗Y)) = Tr(ptA X · Y)`, positivity
   of `ptA`, the pinching inequality `X ≤ d_A (1 ⊗ ptA X)`, `log(1 ⊗ Y) = 1 ⊗ log Y`.
3. **Main**: the paper's argument for faithful states, assuming DPI (`main_ineq`). Operator
   monotonicity of `log` is Mathlib's `CFC.log_le_log`.
4. **Regularize**: removes the faithfulness assumption by mixing with `1/N`.
5. **Final**: matches Core's base-2 definitions on `Fin (dA*dB)` to the natural-log CFC
   quantities on `Fin dA × Fin dB`; `statement_of_dpi`.
6. **JointConvexity**: joint convexity of the relative entropy (Lindblad 1974), via
   the Nussbaum–Szkoła representation, the affine minorants
   `β_s(W;X,Y) = 2Re Tr(W*X) - Re Tr(W*YW) - s Re Tr(W*WX)` whose supremum `ψ_s` is attained,
   and `D(X‖Y) = ∫₀^∞ (ψ_s(X,Y) - Tr X/(1+s)) ds`.
7. **Twirl**: DPI under `Tr_A`, from joint convexity, unitary invariance and the
   sign-and-shift twirl `∑_{m,s} G X G* = 2^d (1 ⊗ Tr_A X)`.
-/

open scoped Matrix ComplexOrder MatrixOrder Kronecker Topology

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace InfoTheory.Solutions.ConditionalEntropySharpContinuity

'''
body = []
for m in mods:
    s = open(f"{src}/CESC/{m}.lean").read()
    keep = []
    for ln in s.split("\n"):
        if ln.startswith("import "):
            continue
        if ln.strip() in ("namespace CESC", "end CESC"):
            continue
        if ln.startswith("set_option linter.unusedSectionVars") or \
                ln.startswith("set_option linter.unusedSimpArgs"):
            continue
        if ln.startswith("#print axioms"):
            continue
        if ln.strip() == "/-! ### Axiom audit -/":
            continue
        keep.append(ln)
    txt = "\n".join(keep).strip("\n")
    txt = txt.replace("# CESC.", "## Part: CESC.", 1)
    body.append(f"section {m}\n\n{txt}\n\nend {m}\n")
footer = '''
/-- **Sharp continuity of quantum conditional entropy** (Berta–Costa Rico–Kossmann–Lami–Zeiss
2026, Thm 1.1 with `δ = ε`). -/
theorem proof : InfoTheory.Problems.ConditionalEntropySharpContinuity.Statement :=
  statement_of_dpi fun dA dB => dpi_fin dA (Fin dB)

end InfoTheory.Solutions.ConditionalEntropySharpContinuity
'''
open(out, "w").write(header + "\n".join(body) + footer)
