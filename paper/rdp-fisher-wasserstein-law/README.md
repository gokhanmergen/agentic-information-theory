# The Universal Fisher--Wasserstein Quadratic Overhead Law and Barycenter Geometry of High-Rate Rate--Distortion--Perception Tradeoffs

**Plain-language summary:** Modern generative compression seeks reconstructions that are not only close to the original signal in mean-squared error ($D$), but also statistically indistinguishable from natural data in Wasserstein-2 distance ($P$). Classical universal bounds overestimate the extra bitrate required for perceptual realism by a constant factor of $\frac{d}{2}\ln 2$ nats even at high bitrates. Here we prove that for every smooth continuous source in $\mathbb{R}^d$ with finite Fisher information $J(X)$, the exact high-rate perceptual rate overhead obeys a universal quadratic law $\Delta R_{P_X}(D,P) = \frac{D}{8d} J(X)\bigl(1 - 2d\sqrt{P}/(D\sqrt{J(X)})\bigr)_+^2 + o(D)$, vanishing linearly in $D$. Among all sources of fixed covariance, Gaussian distributions minimize the leading coefficient and are the unique minimizers below their critical budget scaling. We also prove an exact finite-distortion Euler--Lagrange barycenter equation and show that optimal reconstructions localize around smooth score-displacement Wasserstein-2 barycenters, even when unconstrained rate--distortion minimizers become purely discrete due to the Fix--Rose phenomenon.

## Files in This Directory

- `main.tex` — Standalone manuscript in *Transactions on Information Theory* format (`12pt`, single-column `IEEEtran`).
- `references.bib` — Complete, verified IEEEtran BibTeX bibliography (29 references, 0 uncited).
- `main.pdf` — Freshly compiled PDF via `tectonic -X compile main.tex` (0 errors, 0 warnings, 0 overfull hboxes).
- `fig_universal_law.pdf` — Convergence to $J(X)$ across five unit-variance sources and universal quadratic collapse across 1-D and 2-D anisotropic sources.
- `fig_fix_rose_barycenter.pdf` — Fix--Rose discrete spikes vs. smooth RDP marginal and smooth MMSE barycenter localization on skewed $\mathrm{Gamma}(k=4)$.
- `code/verify_rdp_law.py` — Self-contained Python script (NumPy/Matplotlib) reproducing all tables (`code/results.json`) and both figures.
- `REVIEW.md` — Structured peer-review and editorial ledger.

## Reproducing Numerical Results and Compiling

```bash
python3 code/verify_rdp_law.py
tectonic -X compile main.tex
```
