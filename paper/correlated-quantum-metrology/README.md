# Exact Box-Constrained Variational Quantum Fisher Information and Schur--Hadamard Criterion for Correlated-Noise Quantum Metrology

**Plain-language summary:** Real quantum sensors---such as trapped-ion chains, atomic clocks, and solid-state spin arrays---suffer from spatially correlated noise rather than idealized independent noise, making it exponentially hard to compute their ultimate precision limits or design optimal error-correcting codes. This paper proves two exact, low-dimensional formulas governing ancilla- and error-correction-assisted frequency estimation across $N$ qubits under arbitrary spatially correlated Pauli noise: for correlated dephasing, the optimal quantum Fisher information is determined universally across all times and array geometries by an $N$-variable $\ell_\infty$-box convex program and achieved using a single ancilla qubit; for multi-axis correlated Pauli noise, the exact asymptotic Heisenberg scaling rate is governed by an $N$-variable linear program over the kernel of the Schur--Hadamard product $\Sigma^{(X)} \odot \Sigma^{(Y)}$, showing that spatial anti-correlations can restore full $O(N^2 t^2)$ Heisenberg scaling even when every individual qubit suffers full-strength two-axis noise.

## Contents

- `main.tex` — Standalone manuscript in *Transactions on Information Theory* format (`IEEEtran`, single-column `12pt` review layout).
- `references.bib` — Complete IEEE-abbreviated BibTeX bibliography (17 verified references, 0 uncited).
- `main.pdf` — Compiled manuscript (`tectonic -X compile main.tex`, 0 errors, 0 undefined references or citations, 0 overfull hboxes).
- `code/verify_theorems.py` — Reproducible Python/CVXPY verification script checking all full $2^N$-dimensional SDPs, Sion minimax duals, Trotterized Lindblad--QEC simulations, and the spiky-kernel separation.
- `REVIEW.md` — Peer-review and editorial ledger.

## Building & Verifying

```bash
tectonic -X compile main.tex
python3 code/verify_theorems.py
```
