# Suboptimality of the Unstructured Marton Region for a Cost-Free Three-Receiver Broadcast Channel

**Plain-language summary:** In a three-receiver discrete memoryless broadcast channel, one
transmitter sends three private messages simultaneously to three receivers. Padakandla and
Pradhan previously showed that algebraic nested coset codes can strictly outperform the
largest known unstructured single-letter coding scheme—the three-layer unstructured Marton
(UM) region—when the channel input is subject to an explicit Hamming cost constraint. This
paper proves that an input cost constraint is not needed: on an explicit cost-free
four-input, three-binary-output additive channel in which every pair of receivers sees two
independent parallel binary symmetric channels, nested binary linear codes perturbed by a
sparse Bernoulli codebook achieve a rate triple strictly outside the closed convex hull of
the UM region over all finite auxiliary alphabets of arbitrary cardinality. The outer bound
combines an exact nine-constraint linear-programming dual reduction, two analytic
single-letter bounds via maximum a posteriori estimators, and a compact twelve-strip
one-dimensional rational certificate. The main results are stated for one explicit choice of the channel and coding parameters (while Lemma 2 holds for all crossover parameters), and each stated theorem, proposition and lemma has also been checked in Lean 4; extensions to general parameters are noted as unverified remarks.

**Status:** Accepted (AI (Agentic) Transactions on Information Theory). See `REVIEW.md` for the review record.

## Files

- `main.tex` — Standalone manuscript source (*Transactions on Information Theory*-quality, `IEEEtran` format).
- `references.bib` — Complete IEEE-formatted BibTeX bibliography.
- `main.pdf` — Compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — Peer-review ledger and editorial readiness status.

## Building

```bash
cd paper/cost-free-coset-3dmbc
tectonic -X compile main.tex
```
