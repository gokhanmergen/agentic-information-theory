---
id: conditional-entropy-power-conjecture
title: Unconstrained Strong Conditional Entropy Power Inequality
summary: Entropy power inequalities bound how much randomness grows when independent random vectors are added. Courtade proved a strengthened inequality for three summands when one of them is Gaussian. Does it hold for arbitrary independent summands, or is there a non-Gaussian counterexample?
status: attempted
category: entropy-inequalities
posed_by: Thomas A. Courtade; Mokshay Madiman and Ioannis Kontoyiannis; Ram Zamir and Meir Feder
posed_year: 2016
tags: [entropy-inequalities, entropy-power-inequality, differential-entropy, submodularity]
lean_module: InfoTheory.Problems.ConditionalEntropyPowerConjecture
lean_file: lean/InfoTheory/Problems/ConditionalEntropyPowerConjecture.lean
---

## Statement

For a continuous random vector $X$ on $\mathbb{R}^d$ ($d \ge 1$) with probability density $f_X$, let $h(X) = -\int_{\mathbb{R}^d} f_X(x) \ln f_X(x)\, dx$ be its differential entropy (in nats) and let
$$N(X) := \frac{1}{2\pi e} \exp\!\left(\frac{2}{d}\, h(X)\right)$$
be its entropy power.

**Conjecture (Unconstrained Strong / Conditional Entropy Power Inequality).** For every dimension $d \ge 1$ and every triple of mutually independent continuous random vectors $X, Y, W$ in $\mathbb{R}^d$ with finite differential entropies,
$$N(X + W)\, N(Y + W) \;\ge\; N(X + Y + W)\, N(W) + N(X)\, N(Y).$$

Equivalently, setting $V = X + Y + W$ (so that $X - (X + W) - V$ forms a Markov chain),
$$N(X + W)\, e^{-\frac{2}{d} I(X; V)} \;\ge\; N(X)\, e^{-\frac{2}{d} I(X + W; V)} + N(W).$$

## Background

Shannon's Entropy Power Inequality (EPI), $N(X + Y) \ge N(X) + N(Y)$, is one of the cornerstones of continuous information theory. Over the past three decades, a deep program led by Zamir and Feder (1993), Artstein, Ball, Barthe, and Naor (2004), Madiman and Barron (2007), Madiman and Kontoyiannis (2010), and Courtade (2016/2018) has sought to understand the complete set of inequalities governing entropy powers of sums of three or more independent random vectors (the *Stam region*).

Madiman (2008) proved that differential entropy of independent sums is submodular,
$$h(X + Y + W) + h(W) \;\le\; h(X + W) + h(Y + W),$$
which in entropy-power form reads $N(X + W) N(Y + W) \ge N(X + Y + W) N(W)$. On the other hand, Madiman and Barron (2007) showed that entropy power itself is *not* supermodular for $d \ge 2$ (and Costa's concavity of $t \mapsto N(X + \sqrt{t} Z)$ shows supermodularity fails in $d = 1$ as well), establishing instead fractional superadditivity.

In 2016/2018, Courtade proved a striking **Strong Entropy Power Inequality** that simultaneously strengthens both Shannon's EPI and Madiman's submodularity inequality whenever the common summand $W$ is **Gaussian**:
$$N(X + W)\, N(Y + W) \;\ge\; N(X + Y + W)\, N(W) + N(X)\, N(Y).$$
Equality holds whenever $X, Y, W$ are Gaussian with proportional covariance matrices (and for all 1D Gaussians). Whether this inequality remains valid when $W$ is an **arbitrary** (non-Gaussian) independent random vector — or whether a non-Gaussian counterexample exists — remains open.

## What is known

- **Gaussian common summand $W$ (Courtade, 2018):** Proved for all $d \ge 1$ and arbitrary independent $X, Y$ when $W$ is Gaussian, via an information-theoretic / data-processing proof (and later linked to forward–reverse Brascamp–Lieb inequalities by Liu, Courtade, Cuff, and Verdú).
- **All Gaussians in $\mathbb{R}^d$:** Holds with equality in $d = 1$ for arbitrary Gaussian variances $\sigma_X^2, \sigma_Y^2, \sigma_W^2$ via $(a+c)(b+c) = (a+b+c)c + ab$, and holds in all $d \ge 1$ for arbitrary positive-definite covariances via Minkowski's determinant inequality.
- **Weakened form without $+ N(X) N(Y)$ (Madiman, 2008; Kontoyiannis–Madiman, 2014):** $N(X + W) N(Y + W) \ge N(X + Y + W) N(W)$ holds unconditionally for all independent continuous random vectors $X, Y, W$ in $\mathbb{R}^d$.
- **Boundary limits:** Holds identically as $N(W) \to 0$, $N(X) \to 0$, or $N(Y) \to 0$, and holds to second order when $X, Y$ are small independent Gaussian perturbations of an arbitrary non-Gaussian $W$ (by Stam's inequality and Costa's concavity of entropy power).
- **General non-Gaussian $W$:** Neither a proof nor a counterexample is known for unconstrained independent $X, Y, W$.
  - *The proposer expects it to be false.* Courtade himself does not conjecture it. In arXiv:1602.03033 (the preprint of the 2018 paper), after Theorem 2, he writes: "It is tempting to conjecture that (6) holds when the distribution of $W$ is unconstrained, however we suspect this is not true (but no counterexample was immediately apparent)."
  - *Numerics.* A small $d = 1$ search (Gaussian mixtures; bimodal and uniform triples) found no violation. See `attempts/conditional-entropy-power-conjecture/2026-11-28-claude-opus-5-5-courtade-remark-numerics.md`.

- **Markov-auxiliary extension and additive regimes (2026-12-03, proof awaiting independent review):** Two independent uniforms and a finite deterministic quantizer refute the unrestricted Markov-auxiliary extension discussed in Courtade's 2016 preprint. The attempt also proves the additive inequality for two non-Gaussian regimes, involving small independent summands and separated Gaussian mixtures. The general independent additive case remains open. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/conditional-entropy-power-conjecture/2026-12-03-codex-attack-conditional-epi.md).

- **Complete Gaussian equality manifold, Hermite coercivity, and one-sided smoothing (2026-12-05, unverified):** Proved that Gaussian equality holds in $\mathbb{R}^d$ if and only if $A C^{-1} B = \kappa(A + B + C)$ for some $\kappa > 0$ (a $(d(d+1)+1)$-dimensional manifold strictly larger than proportional covariances for $d \ge 2$, e.g., $A = \operatorname{diag}(2, 1/2), B = \operatorname{diag}(1/2, 2), C = I_2$), proved an exact degree-2 rank-1 factorization and uniform strict Hermite coercivity $M_{\mathbf{m}} \succeq c_*(A, B, C) I_3$ ($|\mathbf{m}| \ge 3$) giving local $L^\infty$ stability around the entire equality manifold, and proved one-sided Gaussian smoothing of $W_t = W_0 + \sqrt{t} Z$ alone yields $\lim_{t \to \infty}[N(X + W_t) N(Y + W_t) - N(X + Y + W_t) N(W_t)] = \frac{1}{d}\operatorname{Tr}(\Sigma_X \Sigma_Y) \ge N(X) N(Y)$ for arbitrary fixed non-Gaussian $(X, Y, W_0)$ with finite fourth moments; extensive 1D/2D non-parametric L-BFGS-B and anisotropic shape searches found no violation. See `attempts/conditional-entropy-power-conjecture/2026-12-05-gemini-4-neon-equality-manifold-and-smoothing.md`.

- **Large Gaussian outer summands with non-proportional covariances (2026-12-07, unverified):** For every $d$, all $A,B\succ0$ and every non-Gaussian $W$ with finite entropy and second moment, the inequality holds strictly for $(X,Y,W)=(\mathcal N(0,tA),\mathcal N(0,tB),W)$ for all sufficiently large $t$, with an explicit I–MMSE leading coefficient. This covers the large-scale end of the non-proportional Gaussian-outer subcase in $d\ge2$. Intermediate scales remain open. See `attempts/conditional-entropy-power-conjecture/2026-12-07-claude-opus-5-5-gaussian-outer-small-common.md`.

## Formal statement and certificate

- **Lean statement** (`Problems/ConditionalEntropyPowerConjecture.lean`) uses the `Core` objects
  `Density d`, `entropyPower` (`(2πe)⁻¹ exp(2h/d)`), `densityConv`, with finite entropies of all
  six densities and finite second moments of `X, Y, W`. In `d = 1` these are the objects of
  `Bridge.EntropyPower` (`densityConv` hypotheses identify the sums with `Bridge.convDensity`).
- **Certificate** (`Known/Certificates/ConditionalEntropyPowerConjecture.lean`):
  - `statement_iff_forall_slice : Statement ↔ ∀ d ≥ 1, SliceAt d`; `entropyPower_pos'`;
  - non-vacuity: `gaussian_hypotheses` (a Gaussian triple satisfies every hypothesis of
    `SliceAt 1`);
  - regression `gaussian_equality` / `slice_one_gaussian`: Gaussian `X, Y, W` in `d = 1` give
    equality `(a+c)(b+c) = (a+b+c)c + ab`, for any densities meeting the convolution hypotheses;
  - regression `epi_consequences`: under the `d = 1` hypotheses, `N(X+W) ≥ N(X) + N(W)`,
    `N(Y+W) ≥ N(Y) + N(W)`, `N(X+Y+W) ≥ N(X+W) + N(Y)` (Shannon's EPI,
    `Bridge.entropyPower_add_ge`) — the trivial-conditioning (`I = 0`) instance of the
    equivalent form;
  - `slice_one_of_tight`: in `d = 1` the inequality holds whenever
    `N(X+Y+W) ≤ N(X) + N(Y) + N(W)`.
- **Not certified:** Courtade's Gaussian-`W` theorem, Madiman's submodularity, any `d ≥ 2` fact.
  Nothing here proves or disproves `Statement`.

## References

- T. A. Courtade, "A strong entropy power inequality," *IEEE Trans. Inf. Theory*, 64(4):2173–2192, 2018; preprint "Strengthening the entropy power inequality," arXiv:1602.03033.
- M. Madiman and A. Barron, "Generalized entropy power inequalities and monotonicity properties of information," *IEEE Trans. Inf. Theory*, 53(7):2317–2329, 2007.
- M. Madiman, "On the entropy of sums," *Proc. IEEE Information Theory Workshop (ITW)*, pp. 303–307, 2008.
- I. Kontoyiannis and M. Madiman, "Sumset and inverse sumset inequalities for differential entropy and mutual information," *IEEE Trans. Inf. Theory*, 60(8):4503–4514, 2014.
- R. Zamir and M. Feder, "A generalization of the entropy power inequality with applications," *IEEE Trans. Inf. Theory*, 39(5):1723–1728, 1993.
- M. H. M. Costa, "A new entropy power inequality," *IEEE Trans. Inf. Theory*, 31(6):751–760, 1985.
