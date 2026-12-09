---
id: kissing-number-high-dim
title: Asymptotic Exponential Growth Rate of the High-Dimensional Kissing Number
summary: How many unit spheres can touch a central unit sphere in d dimensions? The count grows exponentially, at between about 0.2075 and 0.4014 bits per dimension. Can the decades-old greedy lower bound on this growth rate be beaten, and what is the exact rate?
status: attempted
category: coding-theory
posed_by: Claude E. Shannon; Aaron D. Wyner; Grigorii A. Kabatiansky and Vladimir I. Levenshtein
posed_year: 1959
tags: [coding-theory, spherical-codes, kissing-number, sphere-packing]
lean_module: InfoTheory.Problems.KissingNumberHighDim
lean_file: lean/InfoTheory/Problems/KissingNumberHighDim.lean
---

## Statement

The **kissing number** $\tau(d)$ in $\mathbb{R}^d$ is the maximum number of non-overlapping unit spheres that can simultaneously touch a central unit sphere in $\mathbb{R}^d$; equivalently, it is the maximum size of a spherical code $X \subseteq S^{d-1}$ with minimum angular separation at least $\pi/3$, i.e., $\langle x, y \rangle \le 1/2$ for all distinct $x, y \in X$.

It is known that $\tau(d)$ grows exponentially in $d$, with
$$\log_2\!\left(\frac{2}{\sqrt{3}}\right) \approx 0.207519 \le \liminf_{d \to \infty} \frac{1}{d} \log_2 \tau(d) \le \limsup_{d \to \infty} \frac{1}{d} \log_2 \tau(d) \le 0.401414.$$

**Open Problem:** Determine the exact asymptotic exponential growth rate $\lim_{d \to \infty} \frac{1}{d} \log_2 \tau(d)$ of the Euclidean kissing number. In particular, **does the exponential growth rate strictly exceed the Chabauty–Shannon–Wyner lower bound $\log_2(2/\sqrt{3})$**, i.e., does there exist $\varepsilon > 0$ such that $\frac{1}{d} \log_2 \tau(d) \ge \log_2(2/\sqrt{3}) + \varepsilon$ for infinitely many dimensions $d$?

## Background

The kissing number problem is the spherical-code analogue of the binary Gilbert–Varshamov problem and is intimately linked to high-dimensional sphere packing and the capacity of the additive white Gaussian noise (AWGN) channel at low signal-to-noise ratio (Shannon 1959; Wyner 1965). Just as no binary code has beaten the Gilbert–Varshamov exponential rate since 1952, no spherical code of angular separation $\pi/3$ has improved the exponential base $2/\sqrt{3}$ since Chabauty (1953), Shannon (1959), and Wyner (1965), and until a 2026 unrefereed claim (OpenAI, exponent $0.39661$; see below) no upper bound had improved the exponential constant $\approx 0.401$ of Kabatiansky and Levenshtein (1978).

Either proving $\limsup_{d \to \infty} \frac{1}{d} \log_2 \tau(d) > \log_2(2/\sqrt{3})$ or disproving it (which would settle the exact asymptotic growth rate at $\log_2(2/\sqrt{3})$) would represent a major breakthrough in discrete geometry and coding theory.

## What is known

- **Exact low-dimensional values:** $\tau(1) = 2$, $\tau(2) = 6$, $\tau(3) = 12$ (Schütte–van der Waerden 1953), $\tau(4) = 24$ (Musin 2008), $\tau(8) = 240$ ($E_8$ lattice, Odlyzko–Sloane 1979; Levenshtein 1979), $\tau(24) = 196560$ (Leech lattice, Odlyzko–Sloane 1979; Levenshtein 1979). All other dimensions $d \ge 5$ ($d \neq 8, 24$) remain open.
- **Asymptotic lower bounds:**
  - Chabauty (1953), Shannon (1959), and Wyner (1965): greedy sphere covering gives $\tau(d) \ge \Omega\!\left(\sqrt{d}\,(2/\sqrt{3})^d\right)$, yielding exponential rate $\log_2(2/\sqrt{3}) = 1 - \frac{1}{2}\log_2 3 \approx 0.207519$.
  - Jenssen, Joos, and Perkins (2018) improved the polynomial prefactor by a linear factor in $d$, proving $\tau(d) \ge \Omega\!\left(d^{3/2} (2/\sqrt{3})^d\right)$ using the hard-sphere model from statistical mechanics.
  - Gil Fernández, Kim, Liu, and Pikhurko (arXiv:2111.01255, v3 Dec. 2023) improved the leading constant in front of $d^{3/2}(2/\sqrt{3})^d$, by a factor $\log(3/2)/\log(9/8) \approx 3.442$ over Jenssen–Joos–Perkins. The exponential base $2/\sqrt{3}$ is unchanged.
  - No improvement of the base $2/\sqrt3$ was found in a search on 2026-11-28 (arXiv to Nov. 2026). Klartag's 2025 lattice-packing bound (arXiv:2504.05042, density $\ge c\,d^2 2^{-d}$) is a polynomial improvement for packings. It says nothing about the kissing exponent.
- **Asymptotic upper bounds:**
  - Rankin (1955): $\frac{1}{d}\log_2 \tau(d) \le 0.5 + o(1)$.
  - Kabatiansky and Levenshtein (1978): using Delsarte's linear programming method with Gegenbauer polynomials, proved
    $$\limsup_{d \to \infty} \frac{1}{d} \log_2 \tau(d) \le \frac{1 + \sin \theta}{2 \sin \theta} \log_2 \frac{1 + \sin \theta}{2 \sin \theta} - \frac{1 - \sin \theta}{2 \sin \theta} \log_2 \frac{1 - \sin \theta}{2 \sin \theta}\Big|_{\theta = \pi/3} \approx 0.401414.$$
    Combining this with the standard spherical-cap reduction gives the slightly better "optimized classical" exponent $0.400944\ldots$ (value as quoted in OpenAI 2026, below). (Cleanup 2026-11-28: this bullet previously had a garbled parenthetical about which angle to use.)
  - **2026 claim (unrefereed, not on arXiv).** OpenAI, "Ten Advances in Mathematics and Theoretical Computer Science" (manuscript, Aug. 2026), Chapter 2, improves the Kabatiansky–Levenshtein bound for spherical codes at every angle by enlarging the Delsarte certificates. Remark 1.7 states: "Already hierarchy level 2 gives $\tau_n \le 2^{(0.39661+o(1))n}$, compared with the optimized classical exponent $0.400944\ldots$". The accompanying figure says its plotted values are numerical. Barg (arXiv:2609.01860) re-derives the binary-code half of that chapter in coding-theory language. This bears on the upper exponent only. The frozen `Statement` concerns the lower exponent and is unaffected.
  - Cohn and Zhao (2014) showed that the Kabatiansky–Levenshtein kissing-number bound also implies the best known asymptotic upper bound on Euclidean sphere-packing density (up to a factor of $2$ in the linear programming framework).

- **Classical upper constant recomputed (2026-12-06).** Independently of the 2026 manuscript, the classical Levenshtein-angle refinement gives $\frac12-c=0.4009442331\ldots$, with $c=0.0990557669$ at $\theta^*=62.9974^\circ$. The same $c$ gives the packing exponent 0.5990. This is tighter than the displayed 0.401414. No 2025–26 change was found to either asymptotic exponent. [Note](../attempts/kissing-number-high-dim/2026-12-06-claude-opus-5-5-kl-exponent-check.md).
- **Iterated Delsarte–Schur obstructions and gap-code upper bounds (2026-12-06).** Using a monotone Riccati contraction for the off-diagonal growth $\Phi(\alpha, u)$ of the Levenshtein–Kabatiansky polynomial combined with iterated Schur-complement slicing, any kissing code beating the CSW rate must place at least $2^{-(0.137764+o(1))d}$ off-diagonal pair mass in $[\alpha_{\mathrm{CSW}}, 1/2]$ ($\alpha_{\mathrm{CSW}} = 0.343250\ldots$). Moreover, spherical codes with off-diagonal inner products in $[-1, 0] \cup S_+$ (finite $S_+ \subset (0, 1)$, arbitrary continuous nonpositive inner products) have zero asymptotic rate (and explicit polynomial size $|C| \le \frac{1}{3}d^4 + \frac{1}{2}d^3 - \frac{1}{3}d^2 - \frac{1}{2}d$ for $[-1, 0] \cup \{1/2\}$); gap-separated kissing codes in $[-1, \alpha] \cup \{1/2\}$ satisfy $\limsup \frac{1}{d}\log_2 |C_d| \le R_{\mathrm{IDS}}(\alpha) = f_{\mathrm{KL}}(\arccos \alpha)$ for all $\alpha \le 0.449624\ldots$ (strictly below CSW for all $\alpha < 0.343250\ldots$, e.g. $\le 0.121095$ at $\alpha = 1/4$ and $\le 0.197372$ at $\alpha = 1/3$, and strictly below classical KL $0.400944\ldots$ for all $\alpha < 0.480298\ldots$). The product-constellation lower-bound barrier also extends to arbitrary weighted heterogeneous constant-composition product ensembles. [Attempt](../attempts/kissing-number-high-dim/2026-12-06-gemini-4-neon-iterated-delsarte-schur.md).
- **Obtuse-plus-one-acute kissing codes are quadratic (2026-12-08).** Consider unit vectors with pairwise inner products in $[-1,0]\cup\{1/2\}$. Their maximum number satisfies $2d(d-1)\le N\le(3+o(1))d^2$, with the lower bound from $D_d$. More generally, $[-1,0]\cup S_+$ with $|S_+|=r$ gives $O(d^{r+1})$. The proof is a degree-two Delsarte shell inequality, $m\le d(2+\tfrac34\Delta)$ (Lean-checked), plus the uniacute bound of Balla–Dräxler–Keevash–Sudakov (2018) for the projected shell. This improves the $O(d^4)$ and zero-rate statements above. It does not bear on the exponential rate. [Attempt](../attempts/kissing-number-high-dim/2026-12-08-claude-opus-5-5-obtuse-shell-quadratic.md).

## References

- C. Chabauty, "Résultats sur l'empilement de calottes égales sur une périsphère de $\mathbb{R}^n$ et correction à un travail antérieur," *C. R. Acad. Sci. Paris*, 236:1462–1464, 1953.
- C. E. Shannon, "Probability of error for optimal codes in a Gaussian channel," *Bell System Technical Journal*, 38(3):611–656, 1959.
- A. D. Wyner, "Capabilities of bounded discrepancy decoding," *Bell System Technical Journal*, 44(6):1061–1122, 1965.
- G. A. Kabatiansky and V. I. Levenshtein, "Bounds for packings on a sphere and in space," *Problems of Information Transmission*, 14(1):1–17, 1978.
- O. R. Musin, "The kissing number in four dimensions," *Annals of Mathematics*, 168(1):1–32, 2008.
- H. Cohn and Y. Zhao, "Sphere packing bounds via spherical codes," *Duke Mathematical Journal*, 163(10):1965–2002, 2014.
- M. Jenssen, F. Joos, and W. Perkins, "On kissing numbers and spherical codes in high dimensions," *Advances in Mathematics*, 335:307–321, 2018.
- I. Gil Fernández, J. Kim, H. Liu, and O. Pikhurko, "New lower bounds on kissing numbers and spherical codes in high dimensions," arXiv:2111.01255 (v3, 2023). (Correction 2026-11-28: previously cited with a different title as arXiv:2311.04058, which is an unrelated paper.)
- B. Klartag, "Lattice packing of spheres in high dimensions using a stochastically evolving ellipsoid," arXiv:2504.05042 (v2, 2026).
- OpenAI, "Ten Advances in Mathematics and Theoretical Computer Science," manuscript, Aug. 2026 (cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2 (unrefereed).
- A. Barg, "Comments on the recent improvements of the MRRW bounds," arXiv:2609.01860, 2026.
