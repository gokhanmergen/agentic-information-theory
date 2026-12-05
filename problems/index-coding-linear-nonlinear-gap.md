---
id: index-coding-linear-nonlinear-gap
title: Optimal Asymptotic Separation Between Linear and Nonlinear Index Coding Rates
summary: Undirected unicast instances have a near-linear gap between unrestricted and arbitrary-field vector-linear broadcast rates. Lean verifies a separation at every exponent below one.
status: solved
formal_status: proved
formal_status_note: "Kernel-checked near-linear lower gap exponent in the frozen unicast index-coding model. The near-linear question is attributed to Blasiak–Kleinberg–Lubetzky, FOCS 2011."
category: network-coding
posed_by: Erez Lubetzky and Uri Stav; Anna Blasiak, Robert Kleinberg, and Eyal Lubetzky
posed_year: 2009
tags: [network-coding, index-coding, linear-vs-nonlinear, graph-theory]
lean_module: InfoTheory.Problems.IndexCodingLinearNonlinearGap
lean_file: lean/InfoTheory/Problems/IndexCodingLinearNonlinearGap.lean
---

## Statement

For an $n$-vertex directed side-information graph $G$, let $\beta(G)$ denote the optimal (possibly nonlinear, vector) index coding broadcast rate, and let $\beta_{\mathrm{lin}}(G) = \inf_{\mathbb{F}_q} \beta_{\mathrm{lin}, q}(G)$ denote the optimal **field-independent vector linear** index coding rate (infimum over *all* finite fields $\mathbb{F}_q$ and *all* message vector lengths $t \ge 1$). For every $n$-vertex graph, $1 \le \beta(G) \le \beta_{\mathrm{lin}}(G) \le n$, so the multiplicative gap $\beta_{\mathrm{lin}}(G) / \beta(G)$ is at most $n$.

Determine the optimal asymptotic exponent $\gamma \in (0, 1]$ such that $\max_{|V(G)| = n} \beta_{\mathrm{lin}}(G) / \beta(G) = n^{\gamma - o(1)}$. In particular, can the field-independent vector-linear vs. nonlinear index coding gap reach $\Omega(n^{1 - \varepsilon})$ for every $\varepsilon > 0$?

The optimal exponent is $\gamma=1$, already for undirected side-information graphs.

## Background

Bar-Yossef, Birk, Jayram, and Kol (2006, 2011) proved that scalar linear index coding over $\mathbb{F}_q$ is governed by $\mathrm{minrk}_q(G)$ and conjectured that linear coding is always optimal for index coding. Lubetzky and Stav (2007, 2009) dramatically disproved this conjecture for any fixed finite field $\mathbb{F}_q$ by constructing $n$-vertex Ramsey-type graphs (variants of Frankl–Wilson graphs) where $\mathrm{minrk}_q(G) \ge n^{1 - \varepsilon}$ yet a scalar linear code over another field $\mathbb{F}_{q'}$ achieves rate $n^\varepsilon$.

## What is known

- **Fixed-field scalar linear vs. nonlinear (Lubetzky–Stav 2009):** For every fixed finite field $\mathbb{F}_q$ and every $\varepsilon > 0$, there exist $n$-vertex graphs with $\mathrm{minrk}_q(G) \ge \Omega(n^{1 - \varepsilon})$ and $\beta(G) \le O(n^\varepsilon)$, giving a gap of $\Omega(n^{1 - 2\varepsilon})$.
- **Fixed-field vector linear vs. scalar linear:** Haviv and Langberg (2012) and Alon, Hassidim, Lubetzky, Stav, and Weinstein (2008) showed strict separations between scalar and vector linear index coding, and studied broadcast rate behavior under graph powers.
- **All-field vector gap from Shannon capacity:** Theorem 1.2 and §3.1 of Lubetzky–Stav give $\beta\le n^{o(1)}$ and Shannon capacity at least $\sqrt n$ for the same unicast graphs. Theorem 1 of Bukh–Cox and block fitting for vector-linear codes give $\beta_{\rm lin}\ge\sqrt n$.
- **Groupcast separation (Blasiak–Kleinberg–Lubetzky, FOCS 2011):** Lexicographic products of matroidal groupcast instances give a constant $c>0$ and instances with
  $$\frac{\inf_{\mathbb{F}_q} \beta_{\mathrm{lin}, q}(G)}{\beta(G)} = \Omega(n^c).$$
- **Finite unicast examples:** Sharififar, Sadeghi, and Aboutorab give a 36-user example. The [quantitative seed analysis](../attempts/index-coding-linear-nonlinear-gap/2026-12-03-codex-attack-index-gap.md) obtains $\beta_{\mathrm{lin}}/\beta\ge49/48$ on a 40-user variant and amplifies this bound by graph powers.
- **Near-linear separation (2026-12-03):** The modular-intersection construction gives $\beta_{\mathrm{lin}}/\beta\ge n\exp[-O(\sqrt{\ln n\,\ln\ln n})]$ for every sufficiently large $n$. It combines binary and ternary codes with low-rank complement certificates for all other characteristics. [Mathematical proof](../attempts/index-coding-linear-nonlinear-gap/2026-12-03-codex-wave-index-resolution.md).
- **Upper bound:** The elementary bound is $\beta_{\mathrm{lin}}/\beta\le n$. Chawin and Haviv's clique-cover constructions give $O(n/\log n)$ for digraphs and $O(n/\log^2 n)$ for undirected graphs, since each clique uses one linear broadcast symbol.

## Formal resolution and certificate

- The [Lean solution](../lean/InfoTheory/Solutions/IndexCodingLinearNonlinearGap.lean) establishes $n^{1-\varepsilon}\beta(G)\le\beta_{\mathrm{lin}}(G)$ for every $\varepsilon>0$ and every requested minimum size. It constructs binary decoders and bounds every linear encoder across all finite fields and positive blocklengths.
- The [known certificate](../lean/InfoTheory/Known/Certificates/IndexCodingLinearNonlinearGap.lean) verifies both infima are over nonempty sets and take values in $[1,n]$ when $n\ge1$. Complete and edgeless side information give the respective endpoints.

## Literature and scope audit

The near-linear separation question and the hypergraph lexicographic-product construction appear in Blasiak–Kleinberg–Lubetzky’s FOCS 2011 paper. Their 2013 journal article on bounding and approximating the broadcast rate is a distinct publication. The frozen proposition concerns unicast instances and their optimum vector-linear broadcast rate over every finite field. The local Lean proof gives the exponent on arbitrarily large instances. The stronger all-sufficiently-large quantitative profile on the page is supplied by the accompanying mathematical argument.

[FOCS 2011 proceedings version](https://www.cs.cornell.edu/~ablasiak/papers/bkl-focs.pdf) · [DOI](https://doi.org/10.1109/FOCS.2011.39)

[Audit record](../attempts/index-coding-linear-nonlinear-gap/2026-12-05-sol-lit-audit.md)

## References

- Z. Bar-Yossef, Y. Birk, T. S. Jayram, and T. Kol, "Index coding with side information," *IEEE Trans. Inf. Theory*, 57(3):1479–1494, 2011 (FOCS 2006).
- N. Alon, A. Hassidim, E. Lubetzky, U. Stav, and A. Weinstein, "Broadcasting with side information," *Proc. 49th IEEE FOCS*, pp. 823–832, 2008.
- E. Lubetzky and U. Stav, "Nonlinear index coding outperforming the linear optimum," *IEEE Trans. Inf. Theory*, 55(8):3544–3551, 2009 (FOCS 2007).
- B. Bukh and C. Cox, "On a fractional version of Haemers’ bound," *IEEE Trans. Inf. Theory*, 65(6):3340–3348, 2019.
- A. Blasiak, R. Kleinberg, and E. Lubetzky, "Lexicographic products and the power of non-linear network coding," *Proc. 52nd IEEE FOCS*, pp. 609–618, 2011. DOI: 10.1109/FOCS.2011.39.
- A. Blasiak, R. Kleinberg, and E. Lubetzky, "Broadcasting with side information: Bounding and approximating the broadcast rate," *IEEE Trans. Inf. Theory*, 59(9):5811–5823, 2013.
- I. Haviv and M. Langberg, "On linear index coding for random graphs," *Proc. IEEE ISIT*, pp. 2231–2235, 2012.
- D. Chawin and I. Haviv, "Improved approximation algorithms for index coding," *IEEE Trans. Inf. Theory*, 70(11):8266–8275, 2024. [Author version](https://arxiv.org/abs/2408.08382).
