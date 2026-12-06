---
id: linear-network-coding-gap
title: Maximum Multiplicative Gap Between Nonlinear and Linear Network Coding Capacity
summary: Simple directed acyclic networks exhibit a near-linear gap between nonlinear and arbitrary-field vector-linear capacity. Lean verifies the separation at every exponent below one.
status: solved
formal_status: proved
formal_status_note: "Kernel-checked near-linear lower gap exponent in the frozen directed network model. The near-linear question is attributed to Blasiak–Kleinberg–Lubetzky, FOCS 2011."
category: network-coding
posed_by: Randall Dougherty, Chris Freiling, and Kenneth Zeger; Anna Blasiak, Robert Kleinberg, and Eyal Lubetzky
posed_year: 2005
tags: [network-coding, linear-network-coding, matroids, capacity-gap]
lean_module: InfoTheory.Problems.LinearNetworkCodingGap
lean_file: lean/InfoTheory/Problems/LinearNetworkCodingGap.lean
---

## Statement

Consider a finite directed acyclic multiple-unicast network $\mathcal{N}$ on $V$ vertices with unit-capacity directed edges and $s$ source–destination pairs $(a_i, b_i)$. Let $C_{\mathrm{nl}}(\mathcal{N})$ denote its symmetric (equal-rate) **nonlinear network coding capacity**, and let $C_{\mathrm{lin}}(\mathcal{N})$ denote its supremum symmetric **vector linear network coding capacity** over *all* finite fields $\mathbb{F}_q$ and *all* vector dimensions $t \ge 1$.

Dougherty, Freiling, and Zeger (2005) proved that $C_{\mathrm{nl}}(\mathcal{N}) / C_{\mathrm{lin}}(\mathcal{N})$ can strictly exceed $1$ (obtaining $11/10$), and Blasiak, Kleinberg, and Lubetzky (FOCS 2011) amplified this separation to a polynomial gap $V^{\Omega(1)}$ via lexicographic products. Time-sharing over source vertices gives an $O(V)$ upper bound.

**Open Problem:** Determine the optimal asymptotic exponent $\gamma \in (0, 1]$ of the maximum multiplicative capacity gap $\max_{|\mathcal{N}| = V} C_{\mathrm{nl}}(\mathcal{N}) / C_{\mathrm{lin}}(\mathcal{N})$ over arbitrary finite fields as a function of network size $V$. In particular, **can the multiplicative gap between nonlinear and arbitrary-field linear network coding approach linear growth $V^{1 - \varepsilon}$** for every $\varepsilon > 0$?

## Background

For single-source multicast networks, Ahlswede, Cai, Li, and Yeung (2000) and Li, Yeung, and Cai (2003) proved that linear network coding over a sufficiently large finite field achieves the exact max-flow/min-cut capacity. This sparked the natural question of whether linear codes always suffice for general multi-source, multiple-unicast networks.

In a landmark 2005 paper, Dougherty, Freiling, and Zeger refuted the sufficiency of linear network coding by combining the Fano matroid (representable only in characteristic $2$) and the non-Fano matroid (representable only in odd characteristic) into a single network with nonlinear capacity $1$ and linear capacity at most $10/11$ over *every* finite field. Subsequent constructions amplified the gap to arbitrary constants and then to a polynomial in network size. The construction below establishes the largest possible exponent.

## What is known

- **Single-source multicast:** Linear network coding is always optimal ($C_{\mathrm{nl}} = C_{\mathrm{lin}}$; Li–Yeung–Cai 2003; Koetter–Médard 2003).
- **Constant gap (Dougherty–Freiling–Zeger 2005):** Constructed an explicit directed acyclic network (based on the Fano and non-Fano matroids, and separately the Vámos matroid) with $C_{\mathrm{nl}}(\mathcal{N}) = 1$ and $C_{\mathrm{lin}}(\mathcal{N}) \le 10/11$ over every finite field and every vector dimension.
- **Arbitrarily large constant gaps:** Dougherty, Freiling, and Zeger (2007) and Lovett (2014) showed via network composition that the multiplicative gap $C_{\mathrm{nl}} / C_{\mathrm{lin}}$ is unbounded (linear network coding cannot approximate network coding capacity within any constant factor).
- **Polynomial gaps:** Blasiak, Kleinberg, and Lubetzky (FOCS 2011) used hypergraph lexicographic products to amplify matroidal separations into polynomial multiplicative gaps $V^{c}$ (for a small constant $c > 0$) between nonlinear coding and arbitrary-field vector linear coding.
- **Upper bound:** Group the demands by source vertex. For one source group, freezing other messages gives the cut conditions for single-source routing at the original common rate. Time-sharing over at most $V$ groups gives a linear code at no less than $C_{\rm nl}/V$. The analogous destination grouping also applies.
- **Near-linear separation (2026-12-03):** A construction on $V$ vertices gives $C_{\rm nl}/C_{\rm lin}\ge V\exp[-O(\sqrt{\ln V\,\ln\ln V})]$ for all sufficiently large $V$, so the optimal exponent is one. It uses modular-intersection graphs with low-degree fitting matrices in the selected characteristic and for their complements in every other characteristic. The corresponding index code uses one bottleneck edge. [Mathematical proof](../attempts/linear-network-coding-gap/2026-12-03-codex-wave-network-coding.md)

## Formal resolution and certificate

- [Lean solution](../lean/InfoTheory/Solutions/LinearNetworkCodingGap.lean) proves the frozen proposition for every $\varepsilon>0$ and every minimum vertex count $V_0$. Its construction has positive nonlinear capacity and satisfies $V^{1-\varepsilon}C_{\rm lin}\le C_{\rm nl}$ for the exact zero-error network capacities. It uses a division-free binomial-basis complement construction and a direct injection on vector-linear codewords.
- The asymptotic upper bound and the sharper lower profile stated above are supplied by the mathematical attempt. The frozen proposition asks for the lower exponent.
- [Known certificate](../lean/InfoTheory/Known/Certificates/LinearNetworkCodingGap.lean) verifies boundedness for networks with a nonlocal session and the single-edge regression $C_{\rm nl}=C_{\rm lin}=1$.

## Literature and scope audit

The near-linear separation question and the hypergraph lexicographic-product construction appear in Blasiak–Kleinberg–Lubetzky’s FOCS 2011 paper. Their 2013 journal article on bounding and approximating the broadcast rate is a distinct publication. The frozen proposition concerns directed multiple-unicast networks with a positive nonlinear rate and their optimum vector-linear rate over every finite field. The local Lean proof gives the exponent on arbitrarily large instances. The stronger all-sufficiently-large quantitative profile on the page is supplied by the accompanying mathematical argument.

[FOCS 2011 proceedings version](https://www.cs.cornell.edu/~ablasiak/papers/bkl-focs.pdf) · [DOI](https://doi.org/10.1109/FOCS.2011.39)

[Audit record](../attempts/linear-network-coding-gap/2026-12-05-sol-lit-audit.md)

## References

- R. Ahlswede, N. Cai, S.-Y. R. Li, and R. W. Yeung, "Network information flow," *IEEE Trans. Inf. Theory*, 46(4):1204–1216, 2000.
- S.-Y. R. Li, R. W. Yeung, and N. Cai, "Linear network coding," *IEEE Trans. Inf. Theory*, 49(2):371–381, 2003.
- R. Dougherty, C. Freiling, and K. Zeger, "Insufficiency of linear coding in network information flow," *IEEE Trans. Inf. Theory*, 51(8):2745–2759, 2005.
- R. Dougherty, C. Freiling, and K. Zeger, "Networks, matroids, and non-Shannon information inequalities," *IEEE Trans. Inf. Theory*, 53(6):1949–1969, 2007.
- A. Blasiak, R. Kleinberg, and E. Lubetzky, "Lexicographic products and the power of non-linear network coding," *Proc. 52nd IEEE FOCS*, pp. 609–618, 2011. DOI: 10.1109/FOCS.2011.39.
- S. Lovett, "Network coding cannot be approximated within any constant factor by linear codes," *arXiv:1408.0596*, 2014.
